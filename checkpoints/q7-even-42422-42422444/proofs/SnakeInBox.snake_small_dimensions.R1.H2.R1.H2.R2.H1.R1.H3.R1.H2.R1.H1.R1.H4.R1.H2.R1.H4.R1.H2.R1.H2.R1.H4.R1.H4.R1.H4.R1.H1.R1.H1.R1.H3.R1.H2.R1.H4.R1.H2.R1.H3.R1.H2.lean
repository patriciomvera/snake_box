import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1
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
private def s35150 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539285) (lf 7453376399873705295892) (lf 57349)) (node (lf 10805829783) (lf 136348502524006) (lf 10805829783) (lf 10805829783)) (node (lf 69823350956079) (lf 1026920777310076982) (lf 69823350956079) (lf 69823350956079)) (node (lf 123709890896033) (lf 1103492971191943216) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1187977) (lf 85767007469579) (lf 7453250302382673575962) (lf 1187977)) (node (lf 125906229436579) (lf 1008892084881031196) (lf 125906229436579) (lf 125906229436579)) (node (lf 97926681079912863791333380) (lf 1026940568519524410) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 974931) (lf 7305604282303086018568) (lf 974931) (lf 974931))) (node (node (lf 1812111379) (lf 963870384875814966) (lf 1044936279626416164) (lf 1812111379)) (node (lf 97318390292645) (lf 8412580083304722071596) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396576851988690042896) (lf 116556688949320) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3187075) (lf 7674737322161552801800) (lf 3187075) (lf 3187075))) (node (node (lf 1515669) (lf 123154362794056) (lf 999903583229689918) (lf 1515669)) (node (lf 34638307680295) (lf 8265006135112823734324) (lf 34638307680295) (lf 34638307680295)) (node (lf 2040033) (lf 8265123247394833252438) (lf 2040033) (lf 2040033)) (node (lf 3227943) (lf 936849886958714892) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1204357) (lf 3514795) (lf 7674566193072293806102) (lf 1204357)) (node (lf 53330676293649) (lf 810733698726395932) (lf 53330676293649) (lf 53330676293649)) (node (lf 175926222913568) (lf 8412679167994082541622) (lf 175926222913568) (lf 175926222913568)) (node (lf 6778806341) (lf 1103503967650562116) (lf 6778806341) (lf 6778806341))) (node (node (lf 95118293082253) (lf 85770967695388) (lf 828752502127362080) (lf 95118293082253)) (node (lf 10847144907794593103878) (lf 8412697168098940895260) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630687883331) (lf 1008911876090298432) (lf 56630687883331) (lf 56630687883331)) (node (lf 1108019663920054450) (lf 6272631650169745866760) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 46732801187861) (lf 4832313355) (lf 891813892429758502) (lf 46732801187861)) (node (lf 4228259887) (lf 94564845715500) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 125352782102600) (lf 14295916691) (lf 14295916691)) (node (lf 3260681) (lf 828743704692031500) (lf 3260681) (lf 3260681))) (node (node (lf 120407060603027) (lf 125351037075463) (lf 1044957171689521246) (lf 120407060603027)) (node (lf 105015642742935) (lf 1026919677798481972) (lf 105015642742935) (lf 105015642742935)) (node (lf 999920078253867162) (lf 1026943867188707424) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3424565) (lf 7231799298206673846292) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483101701) (lf 3424633) (lf 7674638250666331865110) (lf 2483101701)) (node (lf 12953329809) (lf 8264961085922410414108) (lf 12953329809) (lf 12953329809)) (node (lf 9445602264933595545760) (lf 954868679756480570) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 57731273252903) (lf 7305541231908302716936) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 647215) (lf 94564845453323) (lf 7674638256163890004000) (lf 647215)) (node (lf 12416589989) (lf 7822230229749414133804) (lf 12416589989) (lf 12416589989)) (node (lf 57729259970569) (lf 8412670166292385923136) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712130775) (lf 8560036922513145774088) (lf 16712130775) (lf 16712130775))) (node (node (lf 117108525670533) (lf 8456192011) (lf 891813892698193962) (lf 117108525670533)) (node (lf 1581233) (lf 9150593961442522431532) (lf 1581233) (lf 1581233)) (node (lf 9003002017000365523092) (lf 1008926169741606988) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195157) (lf 7231817308207136849932) (lf 3195157) (lf 3195157))) (node (node (lf 88521223397525) (lf 116556688949259) (lf 8560226107782356140102) (lf 88521223397525)) (node (lf 16711622839) (lf 981883681659109428) (lf 16711622839) (lf 16711622839)) (node (lf 53332690001999) (lf 1103489669972656136) (lf 53332690001999) (lf 53332690001999)) (node (lf 3408193) (lf 7453205263087864905748) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1105927) (lf 9060286475) (lf 7674755344256643710998) (lf 1105927)) (node (lf 12013854883) (lf 7822284264148849655836) (lf 12013854883) (lf 12013854883)) (node (lf 15235342531) (lf 119852807847994) (lf 15235342531) (lf 15235342531)) (node (lf 15168258218) (lf 5903633718300100444168) (lf 15168258218) (lf 15168258218))) (node (node (lf 3288604689) (lf 963869282075574283) (lf 7674737335355692335136) (lf 3288604689)) (node (lf 10994466657705893576714) (lf 864785690750566444) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5436448837) (lf 1026926276613275712) (lf 5436448837) (lf 5436448837)) (node (lf 2007261) (lf 909828288926007304) (lf 2007261) (lf 2007261))) (node (node (lf 118209782210711) (lf 105559961894923) (lf 999900284157935664) (lf 118209782210711)) (node (lf 1482805) (lf 819754096684089396) (lf 1482805) (lf 1482805)) (node (lf 16577716439) (lf 8265105231896812109908) (lf 16577716439) (lf 16577716439)) (node (lf 3391773) (lf 7231871351402665394188) (lf 3391773) (lf 3391773))) (node (node (lf 8117414157133615939724) (lf 1026943867054456843) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1414162721943142426) (lf 1008906378532044854) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610177982622) (lf 1103509462121775126) (lf 122610177982622) (lf 122610177982622)) (node (lf 3162443) (lf 7231916391796985692180) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 548869) (lf 3359067) (lf 8560226080294565445652) (lf 548869)) (node (lf 12819095707) (lf 8456552459) (lf 12819095707) (lf 12819095707)) (node (lf 96111964126363120197550110) (lf 981884780365316150) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9445746397716005126304) (lf 134703329247300) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 352267) (lf 963856087935844363) (lf 855785094605422618) (lf 352267)) (node (lf 12148056197) (lf 8043735265026314502172) (lf 12148056197) (lf 12148056197)) (node (lf 116561454579844) (lf 1117015860944044090) (lf 116561454579844) (lf 116561454579844)) (node (lf 679987) (lf 6051252706886319079432) (lf 679987) (lf 679987))) (node (node (lf 10403094675) (lf 1026920777309929483) (lf 7453376408669798318116) (lf 10403094675)) (node (lf 103915460059277) (lf 94563100852268) (lf 103915460059277) (lf 103915460059277)) (node (lf 15034097808) (lf 117654589980744) (lf 15034097808) (lf 15034097808)) (node (lf 3252619) (lf 8191264170624869285896) (lf 3252619) (lf 3252619))) (node (node (lf 1515657) (lf 125353654517832) (lf 936856486981271620) (lf 1515657)) (node (lf 65424633159703) (lf 864790092957876276) (lf 65424633159703) (lf 65424633159703)) (node (lf 50033349713947) (lf 1026938369630568534) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195179) (lf 7305766414088694906892) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335431) (lf 3457383) (lf 7453223278585886048278) (lf 1335431)) (node (lf 10625756967207516225552) (lf 7822230220953321111580) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115691389105) (lf 981884781170737206) (lf 106115691389105) (lf 106115691389105)) (node (lf 6778560549) (lf 1103496271471706186) (lf 6778560549) (lf 6778560549))) (node (node (lf 774698310208405636) (lf 810742494416699403) (lf 7674584212968361459744) (lf 774698310208405636)) (node (lf 12282290339) (lf 8412724189696705167388) (lf 12282290339) (lf 12282290339)) (node (lf 98531217821735768159698950) (lf 105561572573248) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2007221) (lf 7305649318299359805448) (lf 2007221) (lf 2007221))) (node (node (lf 10182981059645083369476) (lf 116557561364538) (lf 1044936279760633894) (lf 10182981059645083369476)) (node (lf 1450033) (lf 8265096202707324796972) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 981901273039798348) (lf 14698569923) (lf 14698569923)) (node (lf 3195149) (lf 7453151215494289850380) (lf 3195149) (lf 3195149))) (node (node (lf 981871590655615114) (lf 136347495530507) (lf 8560172060188781084734) (lf 981871590655615114)) (node (lf 9076653869361651925158) (lf 7896161325630509187124) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305051) (lf 123153758863456) (lf 15101305051) (lf 15101305051)) (node (lf 3359031) (lf 8191029990041315360788) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630618117) (lf 3539321) (lf 936849887629803542) (lf 4630618117)) (node (lf 1335331) (lf 864776894657544220) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 105559961894970) (lf 1597507) (lf 1597507)) (node (lf 1908841) (lf 5682263782215928414216) (lf 1908841) (lf 1908841))) (node (node (lf 1302673) (lf 94567060717612) (lf 909828290536620064) (lf 1302673)) (node (lf 15637717129) (lf 8412526040109193527340) (lf 15637717129) (lf 15637717129)) (node (lf 12101532526851584983048) (lf 8043744292016778559552) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 2039929) (lf 7305676339897124077576) (lf 2039929) (lf 2039929))) (node (node (lf 1237015) (lf 105558217064459) (lf 8560145027595900534826) (lf 1237015)) (node (lf 3691421747) (lf 1026915281496997932) (lf 3691421747) (lf 3691421747)) (node (lf 47834326425623) (lf 119855223881804) (lf 47834326425623) (lf 47834326425623)) (node (lf 3162391) (lf 828750301761896460) (lf 3162391) (lf 3162391))) (node (node (lf 86322065875085) (lf 1026938371845161046) (lf 86322065875085) (lf 86322065875085)) (node (lf 1515701) (lf 1008905279423381556) (lf 1515701) (lf 1515701)) (node (lf 52232909938767) (lf 1103503963624030216) (lf 52232909938767) (lf 52232909938767)) (node (lf 3547567) (lf 7305649324896429572116) (lf 3547567) (lf 3547567)))) (node (node (node (lf 581639) (lf 123154362793995) (lf 6125039693076896153626) (lf 581639)) (node (lf 8338730055520019054755) (lf 864776897207730204) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1613893) (lf 136347495530554) (lf 1613893) (lf 1613893)) (node (lf 2105577) (lf 828744803935240200) (lf 2105577) (lf 2105577))) (node (node (lf 10805715085) (lf 98962892029963) (lf 8560199065293870940192) (lf 10805715085)) (node (lf 94569476931722) (lf 963864884029112364) (lf 94569476931722) (lf 94569476931722)) (node (lf 5436465227) (lf 116553870311496) (lf 5436465227) (lf 5436465227)) (node (lf 210015244697694) (lf 7231979435594699227144) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 12416376981) (lf 1116998268757737483) (lf 7453367408067613327408) (lf 12416376981)) (node (lf 1387137825643986964) (lf 954862082686664756) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122609976631495) (lf 8412697198885266473044) (lf 122609976631495) (lf 122609976631495)) (node (lf 3490079) (lf 7305676342096147333132) (lf 3490079) (lf 3490079))) (node (node (lf 2214846491) (lf 1117015860944044043) (lf 2214846491) (lf 2214846491)) (node (lf 12685058221) (lf 864791188845625398) (lf 12685058221) (lf 12685058221)) (node (lf 193520556818464) (lf 1103489671583268896) (lf 193520556818464) (lf 193520556818464)) (node (lf 3391821) (lf 855785094202769428) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 286731) (lf 3539291) (lf 6051252714582900473878) (lf 286731)) (node (lf 14966841503) (lf 774704902646890524) (lf 14966841503) (lf 14966841503)) (node (lf 12886466718) (lf 1116992771199696950) (lf 12886466718) (lf 12886466718)) (node (lf 6913024067) (lf 134705074077790) (lf 6913024067) (lf 6913024067))) (node (node (lf 1400971) (lf 1008892084880637963) (lf 1044936278955327514) (lf 1400971)) (node (lf 125906229502117) (lf 954848891365916700) (lf 125906229502117) (lf 125906229502117)) (node (lf 125358554259588) (lf 125352782102586) (lf 125358554259588) (lf 125358554259588)) (node (lf 2007251) (lf 7010483398720960593928) (lf 2007251) (lf 2007251))) (node (node (lf 12013723795) (lf 1116992771199516683) (lf 8560226089090658467876) (lf 12013723795)) (node (lf 103915460010125) (lf 1026915279751938092) (lf 103915460010125) (lf 103915460010125)) (node (lf 5704933443) (lf 1117012562409111624) (lf 5704933443) (lf 5704933443)) (node (lf 3326211) (lf 8560289124092278980616) (lf 3326211) (lf 3326211))) (node (node (lf 50031738724379) (lf 136348502523976) (lf 936857586492899398) (lf 50031738724379)) (node (lf 101717107957927) (lf 981883680853655604) (lf 101717107957927) (lf 101717107957927)) (node (lf 1558295504352788506) (lf 117656200724566) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3457325) (lf 7453367388276404027404) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597579) (lf 3391859) (lf 7305658333195195957270) (lf 1597579)) (node (lf 12953329823) (lf 810733701679185948) (lf 12953329823) (lf 12953329823)) (node (lf 141300197744801) (lf 1008906380545622070) (lf 141300197744801) (lf 141300197744801)) (node (lf 128108474179749) (lf 1103509466953613406) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 253969) (lf 94561892663307) (lf 7453232291282698944544) (lf 253969)) (node (lf 11208532105) (lf 1026906483793362972) (lf 11208532105) (lf 11208532105)) (node (lf 44535120453701) (lf 1008911876090331200) (lf 44535120453701) (lf 44535120453701)) (node (lf 8121147479) (lf 6494001586253917896712) (lf 8121147479) (lf 8121147479))) (node (node (lf 99516339626131) (lf 119856096297018) (lf 8191237165519779430438) (lf 99516339626131)) (node (lf 11215908654132681342992) (lf 8412679162496524402732) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 186922681647172) (lf 1117009263874179148) (lf 186922681647172) (lf 186922681647172)) (node (lf 3326221) (lf 5903633720499123699724) (lf 3326221) (lf 3326221))) (node (node (lf 18143888236565) (lf 963886874261880843) (lf 7674755366246876266558) (lf 18143888236565)) (node (lf 106115288719541) (lf 9150539922645040398388) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101304989) (lf 1117018060370149476) (lf 15101304989) (lf 15101304989)) (node (lf 3359035) (lf 7231817312605183361044) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221568645) (lf 3359103) (lf 7453340372176197894166) (lf 13221568645)) (node (lf 2886000675) (lf 981870486714007580) (lf 2886000675) (lf 2886000675)) (node (lf 5570617411) (lf 117653516124218) (lf 5570617411) (lf 5570617411)) (node (lf 66527500738633) (lf 828743704423596040) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1187857) (lf 98959939239947) (lf 7305766425083811184672) (lf 1187857)) (node (lf 15637880969) (lf 7084369473998944649260) (lf 15637880969) (lf 15637880969)) (node (lf 14698504387) (lf 9150566950839874437184) (lf 14698504387) (lf 14698504387)) (node (lf 25233924200) (lf 7010555456314998652936) (lf 25233924200) (lf 25233924200))) (node (node (lf 10256777044238822162438) (lf 963875882433953856) (lf 7674755355251759988778) (lf 10256777044238822162438)) (node (lf 3959873587) (lf 819754092120686644) (lf 3959873587) (lf 3959873587)) (node (lf 65426780905495) (lf 123153758814284) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293463) (lf 7453205258689818394636) (lf 3293463) (lf 3293463))) (node (node (lf 88521223348365) (lf 1117010363385823243) (lf 88521223348365) (lf 88521223348365)) (node (lf 16711688377) (lf 9150611980239078457396) (lf 16711688377) (lf 16711688377)) (node (lf 105785658223678075989245982) (lf 134702523645972) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3211591) (lf 7231871355800711905300) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1630343) (lf 819740897712504843) (lf 7231844337501482516506) (lf 1630343)) (node (lf 55528894275589) (lf 954848888547246108) (lf 55528894275589) (lf 55528894275589)) (node (lf 46734412128323) (lf 1026937269984591930) (lf 46734412128323) (lf 46734412128323)) (node (lf 2105521) (lf 7674521149379438624776) (lf 2105521) (lf 2105521))) (node (node (lf 11879456905) (lf 98964502642699) (lf 7010528450110397169700) (lf 11879456905)) (node (lf 3288703019) (lf 1116987273641410604) (lf 3288703019) (lf 3288703019)) (node (lf 6375989323) (lf 125351037075528) (lf 6375989323) (lf 6375989323)) (node (lf 1720444884563509310) (lf 8191210127429340741640) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1319063) (lf 105562445430848) (lf 7674737344151785357360) (lf 1319063)) (node (lf 103916265447589) (lf 1026919677798334516) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101255893) (lf 9150593983432754987092) (lf 15101255893) (lf 15101255893)) (node (lf 3277089) (lf 7010555458514021908492) (lf 3277089) (lf 3277089))) (node (node (lf 2080595991) (lf 125351171489803) (lf 2080595991) (lf 2080595991)) (node (lf 1564735) (lf 8265006136212335362102) (lf 1564735) (lf 1564735)) (node (lf 15101321437) (lf 134702523777060) (lf 15101321437) (lf 15101321437)) (node (lf 3260753) (lf 1044936278552674324) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 548899) (lf 3375457) (lf 7010483406417541988374) (lf 548899)) (node (lf 53330676293663) (lf 8412490002516081475612) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738356162593) (lf 8412670160794827784246) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789603) (lf 1103509464806129726) (lf 15369789603) (lf 15369789603))) (node (node (lf 80999653353768227677749252) (lf 85768752300043) (lf 7674755346455666966554) (lf 80999653353768227677749252)) (node (lf 1368103) (lf 963856089010061340) (lf 1368103) (lf 1368103)) (node (lf 56630151028807) (lf 105558217130048) (lf 56630151028807) (lf 56630151028807)) (node (lf 2023603) (lf 7674566185375712411656) (lf 2023603) (lf 2023603))) (node (node (lf 1220629) (lf 105562176487482) (lf 7453277330577507614758) (lf 1220629)) (node (lf 846771849111306380) (lf 963864884029259820) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6107586627) (lf 1117015860944044104) (lf 6107586627) (lf 6107586627)) (node (lf 3383707) (lf 6051198665889813790732) (lf 3383707) (lf 3383707))) (node (node (lf 85232590831888008332066826) (lf 116557292929100) (lf 999910180299456586) (lf 85232590831888008332066826)) (node (lf 101717107859607) (lf 954862082686812212) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066955) (lf 1026940568653824090) (lf 122610245066955) (lf 122610245066955)) (node (lf 3309873) (lf 8560199054298754662412) (lf 3309873) (lf 3309873)))) (node (node (node (lf 7158066364012550996100) (lf 3539315) (lf 8560036930209727168534) (lf 7158066364012550996100)) (node (lf 15100813469) (lf 7084369465202851627036) (lf 15100813469) (lf 15100813469)) (node (lf 141300197695665) (lf 100064014680118) (lf 141300197695665) (lf 141300197695665)) (node (lf 1099005867796758692) (lf 5903588682303826657288) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 385035) (lf 954857684640038923) (lf 828759099197227040) (lf 385035)) (node (lf 15637815463) (lf 85770363519004) (lf 15637815463) (lf 15637815463)) (node (lf 44535120453641) (lf 105561572606016) (lf 44535120453641) (lf 44535120453641)) (node (lf 8523800631) (lf 7305658325498614562824) (lf 8523800631) (lf 8523800631))) (node (node (lf 12147925125) (lf 6845579275) (lf 8191264187117543702566) (lf 12147925125)) (node (lf 106114751766673) (lf 8412697176895033917484) (lf 106114751766673) (lf 106114751766673)) (node (lf 186922681532436) (lf 1026938369496236108) (lf 186922681532436) (lf 186922681532436)) (node (lf 3260687) (lf 6125012663782550487052) (lf 3260687) (lf 3260687))) (node (node (lf 1279039888305635348) (lf 116557293076564) (lf 7674737355146901635140) (lf 1279039888305635348)) (node (lf 12953526455) (lf 963869283149594676) (lf 12953526455) (lf 12953526455)) (node (lf 53332690034775) (lf 1103469878763061256) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522875) (lf 828750302298767380) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074183301) (lf 3506559) (lf 7453376400973216923670) (lf 11074183301)) (node (lf 11476967587) (lf 1116978477548388380) (lf 11476967587) (lf 11476967587)) (node (lf 14161584323) (lf 136347495497786) (lf 14161584323) (lf 14161584323)) (node (lf 2040041) (lf 7453151213295266594824) (lf 2040041) (lf 2040041))) (node (node (lf 5435957261) (lf 98965106786356) (lf 7674728328156437577760) (lf 5435957261)) (node (lf 1044936280432230536) (lf 8264961094718503436332) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 44535388921869) (lf 9150593972437638709312) (lf 44535388921869) (lf 44535388921869)) (node (lf 9445854497302812360888) (lf 7674638242969750470664) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12282224791) (lf 1008911878707740736) (lf 882806693846089776) (lf 12282224791)) (node (lf 12148170899) (lf 8043600170231632674868) (lf 12148170899) (lf 12148170899)) (node (lf 14967038163) (lf 136347495743564) (lf 14967038163) (lf 14967038163)) (node (lf 3244315) (lf 7674584201973245181964) (lf 3244315) (lf 3244315))) (node (node (lf 121506572181645) (lf 1117012562409111563) (lf 121506572181645) (lf 121506572181645)) (node (lf 32439015923739) (lf 100060390441014) (lf 32439015923739) (lf 32439015923739)) (node (lf 123160269373654) (lf 134702523662358) (lf 123160269373654) (lf 123160269373654)) (node (lf 3342663) (lf 6494019607249497178132) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9740205138888510980100) (lf 864776894657298443) (lf 7453223280784909303834) (lf 9740205138888510980100)) (node (lf 10773348927599370608644) (lf 1116978477548503068) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 55531042054213) (lf 981902372551442490) (lf 55531042054213) (lf 55531042054213)) (node (lf 15638077617) (lf 6125012661583527231496) (lf 15638077617) (lf 15638077617))) (node (node (lf 14027202705) (lf 864791193341919286) (lf 7674638258362913259556) (lf 14027202705)) (node (lf 26941055082509) (lf 7822284272944942678060) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412361) (lf 981901273039798344) (lf 53331750412361) (lf 53331750412361)) (node (lf 2105569) (lf 7674728314962298044424) (lf 2105569) (lf 2105569))) (node (node (lf 10805747849) (lf 117653516124167) (lf 8560226095687728234544) (lf 10805747849)) (node (lf 9002839869819446395028) (lf 864790089602433076) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2040023) (lf 1026937271729553492) (lf 2040023) (lf 2040023)) (node (lf 3227941) (lf 855785093665898508) (lf 3227941) (lf 3227941))) (node (node (lf 6375596055) (lf 1117018061242564708) (lf 6375596055) (lf 6375596055)) (node (lf 69823350956091) (lf 864791192469504054) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101321377) (lf 1103503965637296166) (lf 15101321377) (lf 15101321377)) (node (lf 3391829) (lf 7305793440084505690132) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 90117) (lf 3359063) (lf 7674737328758622568468) (lf 90117)) (node (lf 12819112095) (lf 136347495743499) (lf 12819112095) (lf 12819112095)) (node (lf 34638576148527) (lf 100064014434358) (lf 34638576148527) (lf 34638576148527)) (node (lf 17248821457) (lf 1103496269726875696) (lf 17248821457) (lf 17248821457))) (node (node (lf 1138699) (lf 954848891969896476) (lf 7674611231267590848538) (lf 1138699)) (node (lf 12148121765) (lf 1026906483658948636) (lf 12148121765) (lf 12148121765)) (node (lf 125908377182403) (lf 1117012562409111610) (lf 125908377182403) (lf 125908377182403)) (node (lf 974899) (lf 7453178234893030866952) (lf 974899) (lf 974899))) (node (node (lf 3422724115) (lf 981884783653765174) (lf 7453340379872779288612) (lf 3422724115)) (node (lf 97318390292621) (lf 864785693300752428) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396644407632502292496) (lf 981902372551442504) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3195139) (lf 8191246156226359771144) (lf 3195139) (lf 3195139))) (node (node (lf 12416458889) (lf 125351037042695) (lf 1044939579503476798) (lf 12416458889)) (node (lf 30239992635415) (lf 8412580087702768582708) (lf 30239992635415) (lf 30239992635415)) (node (lf 136354475983060) (lf 8412697199984778100822) (lf 136354475983060) (lf 136354475983060)) (node (lf 3260711) (lf 999900281742016524) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335429) (lf 3539297) (lf 8191075027137100775446) (lf 1335429)) (node (lf 10625612834976808796176) (lf 7084360458003596869660) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115691421881) (lf 963870384271835190) (lf 106115691421881) (lf 106115691421881)) (node (lf 6778806309) (lf 1103509465208782916) (lf 6778806309) (lf 6778806309))) (node (node (lf 95118293049477) (lf 85770362912779) (lf 7231862355198526914592) (lf 95118293049477)) (node (lf 10847144912192639614982) (lf 981870487519576092) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 56630687948871) (lf 1026926274868215872) (lf 56630687948871) (lf 56630687948871)) (node (lf 2040053) (lf 6493992579054663139336) (lf 2040053) (lf 2040053))) (node (node (lf 46732801122309) (lf 5100748807) (lf 909828290939273254) (lf 46732801122309)) (node (lf 3154468903) (lf 1116987273641558060) (lf 3154468903) (lf 3154468903)) (node (lf 14698602707) (lf 8456552520) (lf 14698602707) (lf 14698602707)) (node (lf 3293449) (lf 7010429357724455305228) (lf 3293449) (lf 3293449))) (node (node (lf 120407194820755) (lf 125353386082380) (lf 7305793463174249873470) (lf 120407194820755)) (node (lf 135802505322663) (lf 98962892226612) (lf 135802505322663) (lf 135802505322663)) (node (lf 999920078253801626) (lf 9150612004428334268512) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3473717) (lf 7305586274501646270484) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4630585349) (lf 3449251) (lf 882806692101259286) (lf 4630585349)) (node (lf 15101075617) (lf 8412535038512355262492) (lf 15101075617) (lf 15101075617)) (node (lf 9445602264933595480224) (lf 981890277923356730) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 56631493189671) (lf 7453115184498247565320) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 81605370723245044590002182) (lf 1116987274648551468) (lf 855785095008075808) (lf 81605370723245044590002182)) (node (lf 11879620745) (lf 7896017206044386557996) (lf 11879620745) (lf 11879620745)) (node (lf 57729796874249) (lf 954868680964603968) (lf 57729796874249) (lf 57729796874249)) (node (lf 16712130743) (lf 6494019600652427411464) (lf 16712130743) (lf 16712130743))) (node (node (lf 117110136348821) (lf 9329164346) (lf 909828291207708714) (lf 117110136348821)) (node (lf 1450129) (lf 1008900882987483180) (lf 1450129) (lf 1450129)) (node (lf 1761367) (lf 1026940568519524428) (lf 1761367) (lf 1761367)) (node (lf 3227925) (lf 7305604284502109274124) (lf 3227925) (lf 3227925))) (node (node (lf 88521223397517) (lf 981902372551442443) (lf 8560289158177139441734) (lf 88521223397517)) (node (lf 12953526453) (lf 9150566944242804670516) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701911) (lf 1103490769484300296) (lf 69825498701911) (lf 69825498701911)) (node (lf 3440961) (lf 7674566191972782178324) (lf 3440961) (lf 3440961)))) (node (node (node (lf 73735) (lf 9060319243) (lf 8191264178321450680342) (lf 73735)) (node (lf 15235080355) (lf 8043645193033766928412) (lf 15235080355) (lf 15235080355)) (node (lf 14161633475) (lf 123151745384506) (lf 14161633475) (lf 14161633475)) (node (lf 827469) (lf 6051207670890045292552) (lf 827469) (lf 827469))) (node (node (lf 5436088337) (lf 981883680853491723) (lf 8191246169420499304480) (lf 5436088337)) (node (lf 10994520702001000833034) (lf 94562832302124) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 44535388872717) (lf 1116998268758048832) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007229) (lf 936849886690279432) (lf 2007229) (lf 2007229))) (node (node (lf 7896026205551422750854) (lf 105562445234240) (lf 1044936280431722544) (lf 7896026205551422750854)) (node (lf 29140480991253) (lf 864790088797077556) (lf 29140480991253) (lf 29140480991253)) (node (lf 14967038103) (lf 8412679184486756958292) (lf 14967038103) (lf 14967038103)) (node (lf 3440925) (lf 7453232280287582666764) (lf 3440925) (lf 3440925))) (node (node (lf 8117414155484147122316) (lf 123154362843232) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559221) (lf 1026920777309962294) (lf 12953559221) (lf 12953559221)) (node (lf 1843297) (lf 1103489671180615706) (lf 1843297) (lf 1843297)) (node (lf 3195211) (lf 7305703368091958116372) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 286727) (lf 3391835) (lf 8560289130689348747284) (lf 286727)) (node (lf 14966579355) (lf 9329164390) (lf 14966579355) (lf 14966579355)) (node (lf 106115691372703) (lf 1008906378532192310) (lf 106115691372703) (lf 106115691372703)) (node (lf 1859683) (lf 134703463465030) (lf 1859683) (lf 1859683))) (node (node (lf 614411) (lf 981870486713761799) (lf 891813891624452122) (lf 614411)) (node (lf 15369412773) (lf 8265096193911231774748) (lf 15369412773) (lf 15369412773)) (node (lf 125357547602052) (lf 123153758814266) (lf 125357547602052) (lf 125357547602052)) (node (lf 1666396739890462770) (lf 6125039683181291503624) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12013707411) (lf 1026920779927552054) (lf 8191246171619522560036) (lf 12013707411)) (node (lf 103915728511141) (lf 954857684640268332) (lf 103915728511141) (lf 103915728511141)) (node (lf 1728595) (lf 1117010363385823304) (lf 1728595) (lf 1728595)) (node (lf 3260675) (lf 8560199052099731406856) (lf 3260675) (lf 3260675))) (node (node (lf 828750302433935496) (lf 9060532296) (lf 999906881764573252) (lf 828750302433935496)) (node (lf 11437512784544503578662) (lf 98961147363380) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1558297154224275530) (lf 9150611998930776129622) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244331) (lf 7453340366678639755276) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597575) (lf 3285391) (lf 7674584207470803320854) (lf 1597575)) (node (lf 10805829789) (lf 8043591149838238384156) (lf 10805829789) (lf 10805829789)) (node (lf 106115691389089) (lf 8412724203990356328502) (lf 106115691389089) (lf 106115691389089)) (node (lf 13134550210374361710628) (lf 1103503968053215306) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 774704907479523466) (lf 819749693805658123) (lf 828753601639006240) (lf 774704907479523466)) (node (lf 100066766635142) (lf 1008892085283848220) (lf 100066766635142) (lf 100066766635142)) (node (lf 117661100425350) (lf 954868679756578880) (lf 117661100425350) (lf 117661100425350)) (node (lf 2023543) (lf 7453223270889304653832) (lf 2023543) (lf 2023543))) (node (node (lf 10537312403) (lf 117656804573242) (lf 7453340380972290916390) (lf 10537312403)) (node (lf 35737416622125) (lf 8412670155297269645356) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698569875) (lf 1008922871206674508) (lf 14698569875) (lf 14698569875)) (node (lf 3244301) (lf 7674512144379207122956) (lf 3244301) (lf 3244301))) (node (node (lf 981870491076804746) (lf 136348770959436) (lf 7453376422963449479230) (lf 981870491076804746)) (node (lf 9076653869361651925142) (lf 8043735278220454035508) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832853205) (lf 1117015861346893920) (lf 14832853205) (lf 14832853205)) (node (lf 3408183) (lf 6125012668180596998164) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483200005) (lf 3187075) (lf 999900282413105174) (lf 2483200005)) (node (lf 2617548835) (lf 85766739279900) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 1116998268757737530) (lf 4765294659) (lf 4765294659)) (node (lf 66527500755045) (lf 5903624711100845686792) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1302667) (lf 94566456066059) (lf 936849888300892192) (lf 1302667)) (node (lf 12416589961) (lf 9150395803058917769260) (lf 12416589961) (lf 12416589961)) (node (lf 1663051) (lf 8412679173491640680512) (lf 1663051) (lf 1663051)) (node (lf 206716307161192) (lf 7453250292487068925960) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 47832447049751) (lf 105562445021248) (lf 7453367404769078444074) (lf 47832447049751)) (node (lf 3959857203) (lf 1116987273641771052) (lf 3959857203) (lf 3959857203)) (node (lf 65427317907527) (lf 1026943867054456908) (lf 65427317907527) (lf 65427317907527)) (node (lf 3211543) (lf 7010483400919983849484) (lf 3211543) (lf 3211543))) (node (node (lf 103914386186389) (lf 117656804704342) (lf 103914386186389) (lf 103914386186389)) (node (lf 16711622837) (lf 9150593965840568942644) (lf 16711622837) (lf 16711622837)) (node (lf 69825364451415) (lf 1103509461182251016) (lf 69825364451415) (lf 69825364451415)) (node (lf 3457347) (lf 7453223277486374420500) (lf 3457347) (lf 3457347)))) (node (node (node (lf 1122439) (lf 774704900767711243) (lf 6272613645666841002010) (lf 1122439)) (node (lf 1351717) (lf 9150449837458353291292) (lf 1351717) (lf 1351717)) (node (lf 42336097181763) (lf 8456339514) (lf 42336097181763) (lf 42336097181763)) (node (lf 1908945) (lf 7231799291609604079624) (lf 1908945) (lf 1908945))) (node (node (lf 11879456909) (lf 1116991672695062580) (lf 8560226086891635212320) (lf 11879456909)) (node (lf 1417261) (lf 981879282807029804) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 117653516157000) (lf 5436465223) (lf 5436465223)) (node (lf 210015244697662) (lf 7305766411889671651336) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 1237141) (lf 1116998270033264704) (lf 7674728336952530599984) (lf 1237141)) (node (lf 169328347742228) (lf 963869282075623476) (lf 169328347742228) (lf 169328347742228)) (node (lf 135804653068487) (lf 9150566961834990714964) (lf 135804653068487) (lf 135804653068487)) (node (lf 3178785) (lf 7453250294686092181516) (lf 3178785) (lf 3178785))) (node (node (lf 2214846487) (lf 1117015862219309152) (lf 2214846487) (lf 2214846487)) (node (lf 12685058205) (lf 864791189114060854) (lf 12685058205) (lf 12685058205)) (node (lf 1585320401457250336) (lf 1103490771094913056) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3178833) (lf 891813891221798932) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548875) (lf 3277151) (lf 6125039690877872898070) (lf 548875)) (node (lf 8191210140627843104918) (lf 774704902915325980) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105565935550622) (lf 100064014467126) (lf 105565935550622) (lf 105565935550622)) (node (lf 6913024035) (lf 134705745166440) (lf 6913024035) (lf 6913024035))) (node (node (lf 1663115) (lf 1008892087766876188) (lf 7453340374375221149722) (lf 1663115)) (node (lf 125905692565637) (lf 8043744272225569259548) (lf 125905692565637) (lf 125905692565637)) (node (lf 47833655337027) (lf 136347495743546) (lf 47833655337027) (lf 47833655337027)) (node (lf 2007219) (lf 7231844327605877866504) (lf 2007219) (lf 2007219))) (node (node (lf 14161207443) (lf 1116992772475125814) (lf 828755801064947750) (lf 14161207443)) (node (lf 846773498580123812) (lf 1116987273641525292) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6107619411) (lf 119855223881800) (lf 6107619411) (lf 6107619411)) (node (lf 3449251) (lf 5534689831825006821388) (lf 3449251) (lf 3449251))) (node (node (lf 32437673615379) (lf 136348770959432) (lf 999907981276201030) (lf 32437673615379)) (node (lf 105015777091751) (lf 1008905279020531764) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610379350219) (lf 1117010363788755030) (lf 122610379350219) (lf 122610379350219)) (node (lf 3178801) (lf 8560172032700990390284) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335443) (lf 3424627) (lf 7453232285785140805654) (lf 1335443)) (node (lf 123708011454623) (lf 9150395794262824747036) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557171377) (lf 1026920777444524086) (lf 106115557171377) (lf 106115557171377)) (node (lf 1099005867797004484) (lf 5460866824533992112136) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 385041) (lf 94567060275244) (lf 7674593220167616217120) (lf 385041)) (node (lf 15637733541) (lf 9150611967044938924060) (lf 15637733541) (lf 15637733541)) (node (lf 57729259987013) (lf 1026926274868248640) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121147447) (lf 828753600028393480) (lf 8121147447) (lf 8121147447))) (node (node (lf 117110136283283) (lf 125351036928011) (lf 7674737338654227218470) (lf 117110136283283)) (node (lf 1369129474381430800) (lf 963864885103083564) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 186922681647124) (lf 116556688949324) (lf 186922681647124) (lf 186922681647124)) (node (lf 3162383) (lf 7231799293808627335180) (lf 3162383) (lf 3162383))) (node (node (lf 18143888236557) (lf 981901273039798283) (lf 8560199081786545356862) (lf 18143888236557)) (node (lf 12416639157) (lf 954862085505450036) (lf 12416639157) (lf 12416639157)) (node (lf 14832803997) (lf 136347898544230) (lf 14832803997) (lf 14832803997)) (node (lf 3391803) (lf 7305604288900155785236) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000375941) (lf 3383707) (lf 8191210135125922136086) (lf 10000375941)) (node (lf 3422871587) (lf 1008892084880883740) (lf 3422871587) (lf 3422871587)) (node (lf 97322144410151951708749891) (lf 123151745351738) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 16712016101) (lf 7010429355525432049672) (lf 16712016101) (lf 16712016101))) (node (node (lf 1140957193) (lf 98965375107124) (lf 7453340377673756033056) (lf 1140957193)) (node (lf 828759099600830600) (lf 819749695013699628) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 119860392116362) (lf 981890280339488832) (lf 119860392116362) (lf 119860392116362)) (node (lf 16712130793) (lf 7231916385199915925512) (lf 16712130793) (lf 16712130793))) (node (node (lf 10256777044239291965446) (lf 963875879145439243) (lf 8191264189316566958122) (lf 10256777044239291965446)) (node (lf 3691405347) (lf 7084369478396991160372) (lf 3691405347) (lf 3691405347)) (node (lf 12618104422856248672326) (lf 125351171489868) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3326231) (lf 7674566187574735667212) (lf 3326231) (lf 3326231))) (node (node (lf 103914654638221) (lf 117656804900950) (lf 103914654638221) (lf 103914654638221)) (node (lf 16711688377) (lf 1026919679543509044) (lf 16711688377) (lf 16711688377)) (node (lf 123710025195735) (lf 1103489670777962516) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227975) (lf 7305658332095684329492) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1122313) (lf 819740903416971292) (lf 7305631313796454940698) (lf 1122313)) (node (lf 10773132750418740527108) (lf 963856087936204828) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 55531042021443) (lf 116555078336570) (lf 55531042021443) (lf 55531042021443)) (node (lf 1712305) (lf 8191029983444245594120) (lf 1712305) (lf 1712305))) (node (node (lf 14026940553) (lf 100059450884107) (lf 7453250307880231714852) (lf 14026940553)) (node (lf 24741897609229) (lf 94566456180780) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 6845726792) (lf 6375989319) (lf 6375989319)) (node (lf 2105593) (lf 8560145008904202862600) (lf 2105593) (lf 2105593))) (node (node (lf 12416376969) (lf 5100863495) (lf 8191246178216592326704) (lf 12416376969)) (node (lf 103915996881045) (lf 98962892079156) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711868629) (lf 1008922873220038740) (lf 16711868629) (lf 16711868629)) (node (lf 3293473) (lf 7231916387398939181068) (lf 3293473) (lf 3293473))) (node (node (lf 4228112411) (lf 125353654534244) (lf 4228112411) (lf 4228112411)) (node (lf 35738356244535) (lf 8412580088802280210486) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025212113) (lf 134702523793446) (lf 123710025212113) (lf 123710025212113)) (node (lf 3293521) (lf 7305766418486741418004) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 7231844335302459260950) (lf 77978150488493595035746308)) (node (lf 35736342732817) (lf 9150359765465805717532) (lf 35736342732817) (lf 35736342732817)) (node (lf 175926223028272) (lf 954863185017077814) (lf 175926223028272) (lf 175926223028272)) (node (lf 1859779) (lf 1103490773510832196) (lf 1859779) (lf 1859779))) (node (node (lf 81000833945388945089052676) (lf 1116978478555529244) (lf 8191264180520473935898) (lf 81000833945388945089052676)) (node (lf 30239724199971) (lf 9150548916650155622428) (lf 30239724199971) (lf 30239724199971)) (node (lf 56630687899719) (lf 954868679756546112) (lf 56630687899719) (lf 56630687899719)) (node (lf 1859795) (lf 8191075019440519381000) (lf 1859795) (lf 1859795))) (node (node (lf 46732801122323) (lf 105557411708939) (lf 7674638259462424887334) (lf 46732801122323)) (node (lf 846773498580074636) (lf 981879282807177260) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14430150867) (lf 123153758814280) (lf 14430150867) (lf 14430150867)) (node (lf 3178761) (lf 6124985642184786214924) (lf 3178761) (lf 3178761))) (node (node (lf 85232590957989897477251082) (lf 117656804573260) (lf 1044946176573243466) (lf 85232590957989897477251082)) (node (lf 135802102669479) (lf 963869282075770932) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245001371) (lf 9150612001129799385178) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326257) (lf 8191291194421656813580) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1089541) (lf 3252619) (lf 7453250300183650320406) (lf 1089541)) (node (lf 106113677893777) (lf 819740899189112860) (lf 106113677893777) (lf 106113677893777)) (node (lf 141300197630113) (lf 1116992771602710582) (lf 141300197630113) (lf 141300197630113)) (node (lf 57731273482311) (lf 6272523563778688778248) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 385031) (lf 1008900880973791243) (lf 7231916398394055458848) (lf 385031)) (node (lf 12416508041) (lf 1116978477951549468) (lf 12416508041) (lf 12416508041)) (node (lf 57729259986953) (lf 7896161332227578953792) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798679) (lf 7453232278088559411208) (lf 7986798679) (lf 7986798679))) (node (node (lf 14295408773) (lf 9328967738) (lf 8560226090190170095654) (lf 14295408773)) (node (lf 12953460909) (lf 9150566939844758159404) (lf 12953460909) (lf 12953460909)) (node (lf 14295916741) (lf 117654589980748) (lf 14295916741) (lf 14295916741)) (node (lf 3293455) (lf 6272586616372495335436) (lf 3293455) (lf 3293455))) (node (node (lf 1279039888305635340) (lf 116555078336523) (lf 8560181070686570725444) (lf 1279039888305635340)) (node (lf 136902151184567) (lf 963869284760207412) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690034767) (lf 1103473177297993736) (lf 53332690034767) (lf 53332690034767)) (node (lf 3309887) (lf 7010483405318030360596) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13221666949) (lf 3539327) (lf 7674737329858134196246) (lf 13221666949)) (node (lf 12013838499) (lf 85770363158556) (lf 12013838499) (lf 12013838499)) (node (lf 15235326147) (lf 8456306746) (lf 15235326147) (lf 15235326147)) (node (lf 1859787) (lf 7674512142180183867400) (lf 1859787) (lf 1859787))) (node (node (lf 2214731785) (lf 98960878764043) (lf 8191237162221244547104) (lf 2214731785)) (node (lf 1044936280432214152) (lf 8412535047308448284716) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 5167996997) (lf 1008911878103760960) (lf 5167996997) (lf 5167996997)) (node (lf 2105589) (lf 8560081958509419560968) (lf 2105589) (lf 2105589))) (node (node (lf 14429708439) (lf 1008911876090232843) (lf 891813893100847152) (lf 14429708439)) (node (lf 12282388643) (lf 8264961099116549947444) (lf 12282388643) (lf 12282388643)) (node (lf 14430134471) (lf 8456552524) (lf 14430134471) (lf 14430134471)) (node (lf 3277083) (lf 6272640659568023879692) (lf 3277083) (lf 3277083))) (node (node (lf 6936696433977169445004) (lf 1117012563684425818) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1414164371814629418) (lf 100060658876470) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1008928926708973726) (lf 1103489670912180246) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3424585) (lf 7305676346494193844244) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1188989884648439812) (lf 864776899690758172) (lf 828753601236353050) (lf 1188989884648439812)) (node (lf 11611185315) (lf 85770363273244) (lf 11611185315) (lf 11611185315)) (node (lf 55531042086981) (lf 1008923970718318650) (lf 55531042086981) (lf 55531042086981)) (node (lf 17248690353) (lf 828747002958528520) (lf 17248690353) (lf 17248690353))) (node (node (lf 7674638256168252833928) (lf 100064618414134) (lf 891813892295540772) (lf 7674638256168252833928)) (node (lf 3288703013) (lf 7896071249239915102252) (lf 3288703013) (lf 3288703013)) (node (lf 53331750395977) (lf 1008922871206674504) (lf 53331750395977) (lf 53331750395977)) (node (lf 2105537) (lf 8191237149027105013768) (lf 2105537) (lf 2105537))) (node (node (lf 12416458901) (lf 117656804573256) (lf 882809992917844030) (lf 12416458901)) (node (lf 9002857884217955877012) (lf 7822284277342989189172) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711950549) (lf 1117009263874326612) (lf 16711950549) (lf 16711950549)) (node (lf 3309861) (lf 882806691430170636) (lf 3309861) (lf 3309861))) (node (node (lf 6375858207) (lf 125352782102535) (lf 6375858207) (lf 6375858207)) (node (lf 35738356211759) (lf 100060658991158) (lf 35738356211759) (lf 35738356211759)) (node (lf 141302345490641) (lf 1103509463195516966) (lf 141302345490641) (lf 141302345490641)) (node (lf 3424597) (lf 7674728321559367811092) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 155653) (lf 3424599) (lf 8191246162823429537812) (lf 155653)) (node (lf 14966595743) (lf 136348770959462) (lf 14966595743) (lf 14966595743)) (node (lf 34638576148511) (lf 954863182198439990) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101206689) (lf 1103509463866605616) (lf 15101206689) (lf 15101206689))) (node (node (lf 106507) (lf 954848888546885643) (lf 8191120065332397817882) (lf 106507)) (node (lf 11611185285) (lf 1116978477548535836) (lf 11611185285) (lf 11611185285)) (node (lf 125908377182341) (lf 1026943867054456890) (lf 125908377182341) (lf 125908377182341)) (node (lf 811091) (lf 7674539163777948139528) (lf 811091) (lf 811091))) (node (node (lf 5570207763) (lf 1008906381149601846) (lf 7453367401470543560740) (lf 5570207763)) (node (lf 103915460059301) (lf 9150449846254446313516) (lf 103915460059301) (lf 103915460059301)) (node (lf 12396644407632502259728) (lf 1008923970718318664) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3219847) (lf 8560181037701221892104) (lf 3219847) (lf 3219847))) (node (node (lf 1319049) (lf 125353386082376) (lf 891820490707484740) (lf 1319049)) (node (lf 34638307581975) (lf 864790091347263540) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 9150566962934502342742) (lf 1794139) (lf 1794139)) (node (lf 3309863) (lf 1044936278015803404) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597573) (lf 3391845) (lf 8560009908611962896406) (lf 1597573)) (node (lf 10625756950164884652048) (lf 810733699665920028) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115691421873) (lf 8265123229802647207990) (lf 106115691421873) (lf 106115691421873)) (node (lf 7047258181) (lf 1103496271203270726) (lf 7047258181) (lf 7047258181))) (node (node (lf 6346382602072256233604) (lf 85771236130844) (lf 7305649331493499338784) (lf 6346382602072256233604)) (node (lf 10847144912193109417990) (lf 9150566931048665137180) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98530627489893313900199942) (lf 105559961960512) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2007269) (lf 828752500516749320) (lf 2007269) (lf 2007269))) (node (node (lf 10182836931262867980292) (lf 5100748811) (lf 936849888703545382) (lf 10182836931262867980292)) (node (lf 4228243499) (lf 94566456328236) (lf 4228243499) (lf 4228243499)) (node (lf 14430134467) (lf 136347898544200) (lf 14430134467) (lf 14430134467)) (node (lf 3326217) (lf 7231790286609372577804) (lf 3326217) (lf 3326217))) (node (node (lf 711654513434574986) (lf 125353654517836) (lf 7453367415764194721854) (lf 711654513434574986)) (node (lf 135802505322647) (lf 1116991671688069172) (lf 135802505322647) (lf 135802505322647)) (node (lf 990912328639266970) (lf 1026943868799320160) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3506485) (lf 7453160227091591118868) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1409392645) (lf 3473785) (lf 891813891356016662) (lf 1409392645)) (node (lf 123708011454609) (lf 9150404801462079504412) (lf 123708011454609) (lf 123708011454609)) (node (lf 9445602264933327044768) (lf 1008911876090232890) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 65427854647335) (lf 7674476113383164837896) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1187979) (lf 1116987273641295883) (lf 882806692772347936) (lf 1187979)) (node (lf 12416491657) (lf 8043591158634331406380) (lf 12416491657) (lf 12416491657)) (node (lf 12101532530700077023300) (lf 9150539929242110165056) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16577650871) (lf 7010528434717234380808) (lf 16577650871) (lf 16577650871))) (node (node (lf 117110136283269) (lf 105562176553024) (lf 1044936280029069354) (lf 117110136283269)) (node (lf 12953460881) (lf 1026915279886385196) (lf 12953460881) (lf 12953460881)) (node (lf 52232641470535) (lf 119853613269068) (lf 52232641470535) (lf 52232641470535)) (node (lf 3277077) (lf 7453178237092054122508) (lf 3277077) (lf 3277077))) (node (node (lf 103914654638235) (lf 1008923973335646294) (lf 8560226109981379395658) (lf 103914654638235)) (node (lf 12953526453) (lf 981883683269722164) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701903) (lf 1103492968507588616) (lf 69825498701903) (lf 69825498701903)) (node (lf 3506497) (lf 6272631656766815633428) (lf 3506497) (lf 3506497)))) (node (node (node (lf 188423) (lf 116557292929035) (lf 8560226081394077073430) (lf 188423)) (node (lf 12013887651) (lf 8265006121918684200988) (lf 12013887651) (lf 12013887651)) (node (lf 15235375299) (lf 125351037075514) (lf 15235375299) (lf 15235375299)) (node (lf 827437) (lf 6124994647185017716744) (lf 827437) (lf 827437))) (node (node (lf 5436219409) (lf 1026919677798285319) (lf 8560181050895361425440) (lf 5436219409)) (node (lf 10994520702000933650442) (lf 94563100737580) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5436448781) (lf 105561572819008) (lf 5436448781) (lf 5436448781)) (node (lf 1810621) (lf 999900281473581064) (lf 1810621) (lf 1810621))) (node (node (lf 10805764245) (lf 1116998268757737479) (lf 7453340386469849055280) (lf 10805764245)) (node (lf 169328347856932) (lf 98960878813236) (lf 169328347856932) (lf 169328347856932)) (node (lf 16577650887) (lf 9150548947436481200212) (lf 16577650887) (lf 16577650887)) (node (lf 3490077) (lf 828755799320117260) (lf 3490077) (lf 3490077))) (node (node (lf 8117414157133615890572) (lf 123152148201483) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12953559213) (lf 100062403706934) (lf 12953559213) (lf 12953559213)) (node (lf 53332689952801) (lf 1103492969715548186) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244363) (lf 7453277320681902964756) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 548871) (lf 3440987) (lf 828747003898052630) (lf 548871)) (node (lf 12819095703) (lf 136348502573176) (lf 12819095703) (lf 12819095703)) (node (lf 105565935550622) (lf 1026920777310109750) (lf 105565935550622) (lf 105565935550622)) (node (lf 6913040483) (lf 134703731900490) (lf 6913040483) (lf 6913040483))) (node (node (lf 1155211) (lf 981870486713761803) (lf 909828290133966874) (lf 1155211)) (node (lf 15369281669) (lf 8412670146501176623132) (lf 15369281669) (lf 15369281669)) (node (lf 1026937276495052932) (lf 125351171489850) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2023669) (lf 6493974564656153624584) (lf 2023669) (lf 2023669))) (node (node (lf 14161191059) (lf 100064618659894) (lf 8191264186018032074788) (lf 14161191059)) (node (lf 97318390243469) (lf 963864884029227052) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839167571) (lf 117656200593480) (lf 5839167571) (lf 5839167571)) (node (lf 3293443) (lf 8191291192222633558024) (lf 3293443) (lf 3293443))) (node (node (lf 1269787) (lf 6845693963) (lf 1044942878038360132) (lf 1269787)) (node (lf 11437512784544503578646) (lf 954862082686779444) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1558297154224275482) (lf 1026938371241181270) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260715) (lf 7674701295563557027852) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1204363) (lf 3482023) (lf 8191093041535610290198) (lf 1204363)) (node (lf 106113677910173) (lf 8264952078723155656732) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691323553) (lf 1008906378935009334) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108474425541) (lf 1103503968455868496) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 774704907278172292) (lf 819749699509993516) (lf 7231871362397781671968) (lf 774704907278172292)) (node (lf 11879637157) (lf 9150593952646429409308) (lf 11879637157) (lf 11879637157)) (node (lf 13356253318) (lf 963875879145537600) (lf 13356253318) (lf 13356253318)) (node (lf 8523817079) (lf 7674584199774221926408) (lf 8523817079) (lf 8523817079))) (node (node (lf 12147925139) (lf 117653516009483) (lf 8191210143922015158310) (lf 12147925139)) (node (lf 11215908654132681342992) (lf 9150539918246993887276) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1744981) (lf 1026937269984591948) (lf 1744981) (lf 1744981)) (node (lf 3260685) (lf 8191020978444014092300) (lf 3260685) (lf 3260685))) (node (node (lf 981871590588432522) (lf 8456339463) (lf 7674737351848366751806) (lf 981871590588432522)) (node (lf 9076626847213796245654) (lf 8265096207105371308084) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832853149) (lf 1117018059967348836) (lf 14832853149) (lf 14832853149)) (node (lf 3424567) (lf 828747003763834900) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 1044936278686892054) (lf 4630683653)) (node (lf 2885984291) (lf 85767007715356) (lf 2885984291) (lf 2885984291)) (node (lf 5033730115) (lf 5100863546) (lf 5033730115) (lf 5033730115)) (node (lf 57731273498697) (lf 6124985639985762959368) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1302663) (lf 819754091852234763) (lf 999900283084193824) (lf 1302663)) (node (lf 15637881009) (lf 810742499382820908) (lf 15637881009) (lf 15637881009)) (node (lf 99739700883462732043010058) (lf 8265123235300205346880) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 206716307161192) (lf 7674611221371986198536) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10256632915856606773254) (lf 954868679756480523) (lf 7453376411968333201450) (lf 10256632915856606773254)) (node (lf 3557187619) (lf 94566456541228) (lf 3557187619) (lf 3557187619)) (node (lf 52232641372183) (lf 123152148201548) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227927) (lf 7231844329804901122060) (lf 3227927) (lf 3227927))) (node (node (lf 103914386186381) (lf 117654589980683) (lf 103914386186381) (lf 103914386186381)) (node (lf 16711622837) (lf 1008905281033994292) (lf 16711622837) (lf 16711622837)) (node (lf 69825364418591) (lf 1103463281961631756) (lf 69825364418591) (lf 69825364418591)) (node (lf 3195205) (lf 7674584206371291693076) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1237127) (lf 774704907143184412) (lf 828750302701420570) (lf 1237127)) (node (lf 55528894275619) (lf 864776898818342940) (lf 55528894275619) (lf 55528894275619)) (node (lf 46734143692867) (lf 981901273039798330) (lf 46734143692867) (lf 46734143692867)) (node (lf 1908913) (lf 7305586267904576503816) (lf 1908913) (lf 1908913))) (node (node (lf 14026940557) (lf 1116991671687872523) (lf 828753601907441700) (lf 14026940557)) (node (lf 26941055131685) (lf 1008900880973905964) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 119852807848008) (lf 6376005711) (lf 6376005711)) (node (lf 1720444884563509310) (lf 7453340364479616499720) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10805764233) (lf 105562176995392) (lf 8191237171017337569328) (lf 10805764233)) (node (lf 103915996995749) (lf 981883680853540916) (lf 103915996995749) (lf 103915996995749)) (node (lf 135804653068439) (lf 981901275455766612) (lf 135804653068439) (lf 135804653068439)) (node (lf 3211553) (lf 8560054939110678544396) (lf 3211553) (lf 3211553))) (node (node (lf 4228128799) (lf 123154363039840) (lf 4228128799) (lf 4228128799)) (node (lf 12684992669) (lf 7822284278442500816950) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401457250336) (lf 1103492970118201376) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3211601) (lf 909828289731313684) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 286739) (lf 3318163) (lf 6493974572352735019030) (lf 286739)) (node (lf 1318945) (lf 7822194192156302082076) (lf 1318945) (lf 1318945)) (node (lf 12819284126) (lf 8043735279319965663286) (lf 12819284126) (lf 12819284126)) (node (lf 1876195) (lf 1103489673596534846) (lf 1876195) (lf 1876195))) (node (node (lf 1155085) (lf 1026906483658555403) (lf 7453376403172240179226) (lf 1155085)) (node (lf 125906229436549) (lf 8265105201110486532124) (lf 125906229436549) (lf 125906229436549)) (node (lf 56629748359235) (lf 8456552506) (lf 56629748359235) (lf 56629748359235)) (node (lf 2023651) (lf 7305631303900850290696) (lf 2023651) (lf 2023651))) (node (node (lf 12013756563) (lf 100064014286859) (lf 7453250308979743342630) (lf 12013756563)) (node (lf 792728653582860428) (lf 94566456295468) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5839151171) (lf 1026943867054456904) (lf 5839151171) (lf 5839151171)) (node (lf 3514795) (lf 5682263784414951669772) (lf 3514795) (lf 3514795))) (node (node (lf 50031738740763) (lf 8456306695) (lf 1044943977549987910) (lf 50031738740763)) (node (lf 105015777091735) (lf 1026919677798449204) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610379350171) (lf 8412724223781565628506) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211569) (lf 7453376395475658784780) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597587) (lf 3473779) (lf 7674593214670058078230) (lf 1597587)) (node (lf 10805813393) (lf 810733703289798684) (lf 10805813393) (lf 10805813393)) (node (lf 106115557171361) (lf 9150611981338590085174) (lf 106115557171361) (lf 106115557171361)) (node (lf 1099005867797004452) (lf 5534653800828964536328) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 647185) (lf 94563100622855) (lf 828755800662294560) (lf 647185)) (node (lf 12416589991) (lf 1026906485403975708) (lf 12416589991) (lf 12416589991)) (node (lf 40136939708425) (lf 105559961993280) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523800679) (lf 7010510420318724866056) (lf 8523800679) (lf 8523800679))) (node (node (lf 12147990677) (lf 125353654517818) (lf 8191246172719034187814) (lf 12147990677)) (node (lf 12953460909) (lf 9150548925446248644652) (lf 12953460909) (lf 12953460909)) (node (lf 1531270608053633044) (lf 981902372551442508) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3211535) (lf 7453160222693544607756) (lf 3211535) (lf 3211535))) (node (node (lf 15944730714125) (lf 1008922873824018516) (lf 8560226103384309628990) (lf 15944730714125)) (node (lf 12416639157) (lf 8043744285419708792884) (lf 12416639157) (lf 12416639157)) (node (lf 1008927827197329564) (lf 1103463281693196296) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3440955) (lf 7453178241490100633620) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11074117765) (lf 3408255) (lf 7305793441184017317910) (lf 11074117765)) (node (lf 6644097059) (lf 1026906483658801180) (lf 6644097059) (lf 6644097059)) (node (lf 13356277955) (lf 125351037042746) (lf 13356277955) (lf 13356277955)) (node (lf 1908965) (lf 7231790284410349322248) (lf 1908965) (lf 1908965))) (node (node (lf 2214731789) (lf 864790093561856052) (lf 7305793446681575456800) (lf 2214731789)) (node (lf 1044936280432230564) (lf 819749695282135084) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 44535388921925) (lf 8412724209487914467392) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712130745) (lf 7305703361494888349704) (lf 16712130745) (lf 16712130745))) (node (node (lf 84023517546408279781031942) (lf 981890277923356683) (lf 8560199070791429079082) (lf 84023517546408279781031942)) (node (lf 12282405043) (lf 819754093328646196) (lf 12282405043) (lf 12282405043)) (node (lf 12618104422856248672278) (lf 1117018059967332428) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3162395) (lf 7010501415318493364236) (lf 3162395) (lf 3162395))) (node (node (lf 121506840682637) (lf 1008926169741606923) (lf 121506840682637) (lf 121506840682637)) (node (lf 2039993) (lf 98964503052340) (lf 2039993) (lf 2039993)) (node (lf 123710025195679) (lf 1103490770289606676) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260743) (lf 7453232284685629177876) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1188959098322862084) (lf 85765799510027) (lf 7453205266386399789082) (lf 1188959098322862084)) (node (lf 10773348923200854310916) (lf 1008892084880998428) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 46734412161093) (lf 1117009263874179130) (lf 46734412161093) (lf 46734412161093)) (node (lf 17248886993) (lf 8559964864919107715080) (lf 17248886993) (lf 17248886993))) (node (node (lf 11879587985) (lf 100064886734902) (lf 7010555471708161441828) (lf 11879587985)) (node (lf 3020251173) (lf 864785691287486508) (lf 3020251173) (lf 3020251173)) (node (lf 1712209) (lf 136347495530568) (lf 1712209) (lf 1712209)) (node (lf 17249018081) (lf 7305793433487435923464) (lf 17249018081) (lf 17249018081))) (node (node (lf 1237129) (lf 9060319304) (lf 7674755358550294872112) (lf 1237129)) (node (lf 9002857885867424759972) (lf 1116991671687921716) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761493) (lf 1026937270118940756) (lf 1761493) (lf 1761493)) (node (lf 3326241) (lf 7453277316283856453644) (lf 3326241) (lf 3326241))) (node (node (lf 6375596059) (lf 1117018060974129252) (lf 6375596059) (lf 6375596059)) (node (lf 35738356244527) (lf 864791190858891318) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101321425) (lf 1103489671985922086) (lf 15101321425) (lf 15101321425)) (node (lf 3342673) (lf 7453340371076686266388) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1106053) (lf 3440993) (lf 7305631311597431685142) (lf 1106053)) (node (lf 53328528777233) (lf 774704906270769180) (lf 53328528777233) (lf 53328528777233)) (node (lf 175926223028256) (lf 8043744286519220420662) (lf 175926223028256) (lf 175926223028256)) (node (lf 1859747) (lf 1103492972534120516) (lf 1859747) (lf 1859747))) (node (node (lf 81000834017446539126980612) (lf 1116978477548142603) (lf 8560199061995336056858) (lf 81000834017446539126980612)) (node (lf 56628540203047) (lf 963856090620674076) (lf 56628540203047) (lf 56628540203047)) (node (lf 47834057990211) (lf 963875879145504832) (lf 47834057990211) (lf 47834057990211)) (node (lf 1859763) (lf 8560009900915381501960) (lf 1859763) (lf 1859763))) (node (node (lf 29139004465157) (lf 105562444922938) (lf 855785095410728998) (lf 29139004465157)) (node (lf 3288719403) (lf 1008900880974053420) (lf 3288719403) (lf 3288719403)) (node (lf 14698586323) (lf 125351171489864) (lf 14698586323) (lf 14698586323)) (node (lf 3211529) (lf 6272559594774731063308) (lf 3211529) (lf 3211529))) (node (node (lf 85232590957989897410068490) (lf 119852807847947) (lf 999913478834339920) (lf 85232590957989897410068490)) (node (lf 105015642841255) (lf 981883680853688372) (lf 105015642841255) (lf 105015642841255)) (node (lf 120410684874907) (lf 1026940570264436826) (lf 120410684874907) (lf 120410684874907)) (node (lf 3375413) (lf 8560226075896518934540) (lf 3375413) (lf 3375413)))) (node (node (node (lf 872488965) (lf 3375481) (lf 7305703369191469744150) (lf 872488965)) (node (lf 123705863938193) (lf 7822239228152575868956) (lf 123705863938193) (lf 123705863938193)) (node (lf 7121298999747529801888) (lf 105557948629050) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 57731273482279) (lf 7010393326728413020168) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 385055) (lf 1026915282369413164) (lf 7305703374689027883040) (lf 385055)) (node (lf 15637880999) (lf 810742495758942252) (lf 15637880999) (lf 15637880999)) (node (lf 57729796874309) (lf 8043735284817523802176) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798647) (lf 7674593206973476683784) (lf 7986798647) (lf 7986798647))) (node (node (lf 14295670933) (lf 136347495383051) (lf 7010555475006696325162) (lf 14295670933)) (node (lf 11879686289) (lf 981879285223211052) (lf 11879686289) (lf 11879686289)) (node (lf 14832804037) (lf 1117010363385823308) (lf 14832804037) (lf 14832804037)) (node (lf 3326223) (lf 828747003226963980) (lf 3326223) (lf 3326223))) (node (node (lf 1279038238836817932) (lf 1117009263874179083) (lf 8560226106682844512324) (lf 1279038238836817932)) (node (lf 1515703) (lf 8265123228703135580212) (lf 1515703) (lf 1515703)) (node (lf 69825498701915) (lf 1103478674856214536) (lf 69825498701915) (lf 69825498701915)) (node (lf 3350935) (lf 7231844334202947633172) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 100064618266635) (lf 8191246163922941165590) (lf 13221798021)) (node (lf 15235063971) (lf 864776895194464284) (lf 15235063971) (lf 15235063971)) (node (lf 13624729795) (lf 116553870311482) (lf 13624729795) (lf 13624729795)) (node (lf 1859755) (lf 8191020976244990836744) (lf 1859755) (lf 1859755))) (node (node (lf 3288473609) (lf 98961147199499) (lf 8560172043696106668064) (lf 3288473609)) (node (lf 1400875) (lf 9150404810258172526636) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 1026926275002662976) (lf 42336231399437) (lf 42336231399437)) (node (lf 2105565) (lf 882806691161735176) (lf 2105565) (lf 2105565))) (node (node (lf 14429905047) (lf 1026926274868150283) (lf 909828291610361904) (lf 14429905047)) (node (lf 12282388627) (lf 8412535051706494795828) (lf 12282388627) (lf 12282388627)) (node (lf 14430134423) (lf 136347898544204) (lf 14430134423) (lf 14430134423)) (node (lf 3293467) (lf 828753600296828940) (lf 3293467) (lf 3293467))) (node (node (lf 8117288054694580748428) (lf 119856096591962) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1414164371814629402) (lf 954863182198292534) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123160269373598) (lf 1103490770423824406) (lf 123160269373598) (lf 123160269373598)) (node (lf 3457353) (lf 7453250299084138692628) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1188989885118226438) (lf 85770967253020) (lf 7453232287984164061210) (lf 1188989885118226438)) (node (lf 12148056227) (lf 954848888547278876) (lf 12148056227) (lf 12148056227)) (node (lf 55531042021381) (lf 1026938369496236090) (lf 55531042021381) (lf 55531042021381)) (node (lf 140753059315888) (lf 7010456377123196321800) (lf 140753059315888) (lf 140753059315888))) (node (node (lf 1204243) (lf 100060658843659) (lf 909828290805055524) (lf 1204243)) (node (lf 3288702989) (lf 8043645201829859950636) (lf 3288702989) (lf 3288702989)) (node (lf 53331750363153) (lf 1026937269984591944) (lf 53331750363153) (lf 53331750363153)) (node (lf 17248821441) (lf 8560172030501967134728) (lf 17248821441) (lf 17248821441))) (node (node (lf 1319061) (lf 119855827861576) (lf 891817192172601406) (lf 1319061)) (node (lf 9002857885867424645268) (lf 7896071253637961613364) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1843413) (lf 116556689096788) (lf 1843413) (lf 1843413)) (node (lf 3162407) (lf 891813890684928012) (lf 3162407) (lf 3162407))) (node (node (lf 86441664369572614550798358) (lf 125352782102539) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35738356211743) (lf 963870381587365942) (lf 35738356211743) (lf 35738356211743)) (node (lf 123710025113761) (lf 1103492970789290026) (lf 123710025113761) (lf 123710025113761)) (node (lf 3473749) (lf 8191237155624174780436) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 286725) (lf 3490135) (lf 8560181044298291658772) (lf 286725)) (node (lf 10671579287) (lf 9060728934) (lf 10671579287) (lf 10671579287)) (node (lf 69823216705591) (lf 963870381587398710) (lf 69823216705591) (lf 69823216705591)) (node (lf 141302345375905) (lf 134702926594110) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 221195) (lf 954848892238331932) (lf 7453277323980437848090) (lf 221195)) (node (lf 15369347237) (lf 85770363306012) (lf 15369347237) (lf 15369347237)) (node (lf 125358554259650) (lf 123152148201530) (lf 125358554259650) (lf 125358554259650)) (node (lf 811059) (lf 8559982879317617229832) (lf 811059) (lf 811059))) (node (node (lf 1812127763) (lf 1008906378532012043) (lf 7674728330355460833316) (lf 1812127763)) (node (lf 95119232770189) (lf 864785694911365164) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101206673) (lf 1026938369496236104) (lf 15101206673) (lf 15101206673)) (node (lf 3227907) (lf 7674755336560062316552) (lf 3227907) (lf 3227907))) (node (node (lf 1515681) (lf 125351037042699) (lf 909834889216999492) (lf 1515681)) (node (lf 65425170161703) (lf 9150449850652492824628) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232909840411) (lf 8412724221582542372950) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162411) (lf 7231979437793722482700) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1204359) (lf 3424615) (lf 7305649325995941199894) (lf 1204359)) (node (lf 87046201075363972919820304) (lf 810733699934355484) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115691421857) (lf 8412697182392592056374) (lf 106115691421857) (lf 106115691421857)) (node (lf 7047258149) (lf 1103509465343000646) (lf 7047258149) (lf 7047258149))) (node (node (lf 702640716170477700) (lf 810742499986800684) (lf 7453223284083444187168) (lf 702640716170477700)) (node (lf 88859811120685952352403462) (lf 981870489130188828) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217785703672605851654) (lf 1116998268757803072) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2007253) (lf 7010501413119470108680) (lf 2007253) (lf 2007253))) (node (node (lf 10182981046450943836164) (lf 116553870163979) (lf 999900283486847014) (lf 10182981046450943836164)) (node (lf 4228243495) (lf 8043735273822407524396) (lf 4228243495) (lf 4228243495)) (node (lf 14430134419) (lf 963886874261880908) (lf 14430134419) (lf 14430134419)) (node (lf 3178765) (lf 7305577262904345001996) (lf 3178765) (lf 3178765))) (node (node (lf 8043492070650799079562) (lf 6845726731) (lf 7674728344649111994430) (lf 8043492070650799079562)) (node (lf 7010591510958326464662) (lf 98964502839348) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 999919527894007962) (lf 1117015860944093280) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3522869) (lf 7674521155976508391444) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2483134469) (lf 3506553) (lf 909828289865531414) (lf 2483134469)) (node (lf 8265006124671624773776) (lf 819740902544556060) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 9445602263833815416992) (lf 1026926274868150330) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 13208400238713586335814) (lf 5534689829625983565832) (lf 13208400238713586335814) (lf 13208400238713586335814))) (node (node (lf 1187975) (lf 1116987274916986924) (lf 891813892027105312) (lf 1187975)) (node (lf 15637880997) (lf 8264952087519248678956) (lf 15637880997) (lf 15637880997)) (node (lf 12101424440460528091144) (lf 954868682575216704) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 136356019486902) (lf 7231889363602151653384) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 7822230220957683957892) (lf 105557948629003) (lf 7453340383171314171946) (lf 7822230220957683957892)) (node (lf 1466419) (lf 9150611975841031946284) (lf 1466419) (lf 1466419)) (node (lf 52232641470487) (lf 1117012562409111628) (lf 52232641470487) (lf 52232641470487)) (node (lf 3293461) (lf 6125039685380314759180) (lf 3293461) (lf 3293461))) (node (node (lf 121506840682651) (lf 1008923970718318603) (lf 8560289163674697580624) (lf 121506840682651)) (node (lf 136902151184565) (lf 8412724202890844700724) (lf 136902151184565) (lf 136902151184565)) (node (lf 69825498701855) (lf 1103496267042521096) (lf 69825498701855) (lf 69825498701855)) (node (lf 3522881) (lf 6493992585651732906004) (lf 3522881) (lf 3522881)))) (node (node (node (lf 319495) (lf 117656804573195) (lf 8560289131788860375062) (lf 319495)) (node (lf 15235113123) (lf 8412580074508629049372) (lf 15235113123) (lf 15235113123)) (node (lf 8338874188302428700867) (lf 6845726778) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 630829) (lf 6493929528659879837704) (lf 630829) (lf 630829))) (node (node (lf 9731940489) (lf 1026919677798285323) (lf 7674755349754201849888) (lf 9731940489)) (node (lf 11611234467) (lf 954857684640153644) (lf 11611234467) (lf 11611234467)) (node (lf 12248998395249496195084) (lf 1116998269160849472) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 140753864720572) (lf 1044936277747367944) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 10134659209) (lf 1116998269764829248) (lf 8560145030894435418160) (lf 10134659209)) (node (lf 169328347856916) (lf 98961147248692) (lf 169328347856916) (lf 169328347856916)) (node (lf 14430036119) (lf 8265123246295321624660) (lf 14430036119) (lf 14430036119)) (node (lf 3522845) (lf 7010528436916257636364) (lf 3522845) (lf 3522845))) (node (node (lf 1302559) (lf 1117015861950873696) (lf 1302559) (lf 1302559)) (node (lf 12953559197) (lf 1116992771199549494) (lf 12953559197) (lf 12953559197)) (node (lf 193520556818512) (lf 134702523744288) (lf 193520556818512) (lf 193520556818512)) (node (lf 3342667) (lf 7674638249566820237332) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 155659) (lf 3490139) (lf 7453178242589612261398) (lf 155659)) (node (lf 14966579351) (lf 136348771008632) (lf 14966579351) (lf 14966579351)) (node (lf 12886466742) (lf 100062403854390) (lf 12886466742) (lf 12886466742)) (node (lf 6778806339) (lf 134704134553680) (lf 6778806339) (lf 6778806339))) (node (node (lf 1269899) (lf 981870490002604060) (lf 936849887898239002) (lf 1269899)) (node (lf 99517413499013) (lf 9150539909450900865052) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026937276495052932) (lf 1117018059967332410) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2007267) (lf 828750301493461000) (lf 2007267) (lf 2007267))) (node (node (lf 10403111059) (lf 100064887095350) (lf 8560199067492894195748) (lf 10403111059)) (node (lf 103915728511117) (lf 1008900880974020652) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107603027) (lf 1026940568519524424) (lf 6107603027) (lf 6107603027)) (node (lf 3318163) (lf 8560226073697495678984) (lf 3318163) (lf 3318163))) (node (node (lf 32437673631771) (lf 9328967752) (lf 909835988728627270) (lf 32437673631771)) (node (lf 105015777091763) (lf 963869282075738164) (lf 105015777091763) (lf 105015777091763)) (node (lf 1558297154224209946) (lf 1117010363385954390) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3309867) (lf 8560145011103226118156) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335435) (lf 3359091) (lf 828753600967917590) (lf 1335435)) (node (lf 123705863954589) (lf 8412526031313100505116) (lf 123705863954589) (lf 123705863954589)) (node (lf 141300197744817) (lf 9150593966940080570422) (lf 141300197744817) (lf 141300197744817)) (node (lf 125909316706469) (lf 1103509466014089296) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 139275) (lf 94567060160556) (lf 7305658338692754096160) (lf 139275)) (node (lf 12416508069) (lf 1008892086894460956) (lf 12416508069) (lf 12416508069)) (node (lf 14362927238) (lf 981890277923455040) (lf 14362927238) (lf 14362927238)) (node (lf 8121147495) (lf 6272640657369000624136) (lf 8121147495) (lf 8121147495))) (node (node (lf 14295408787) (lf 119852807700491) (lf 7674728331454972461094) (lf 14295408787)) (node (lf 1369121227842879504) (lf 8043744281021662281772) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 46734814781461) (lf 116555078336588) (lf 46734814781461) (lf 46734814781461)) (node (lf 3293453) (lf 8559955859918876213260) (lf 3293453) (lf 3293453))) (node (node (lf 1286173) (lf 8456339467) (lf 8560181067388035842110) (lf 1286173)) (node (lf 9076653869361651826838) (lf 8412670159695316156468) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305045) (lf 125352782119012) (lf 15101305045) (lf 15101305045)) (node (lf 3522871) (lf 7010456383720266088468) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9463472261) (lf 3416479) (lf 7305766419586253045782) (lf 9463472261)) (node (lf 6644080675) (lf 954848888547131420) (lf 6644080675) (lf 6644080675)) (node (lf 5033746499) (lf 116553870278714) (lf 5033746499) (lf 5033746499)) (node (lf 66527500755017) (lf 6493920521460625080328) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 86871083401350) (lf 819754097556504628) (lf 1044936279357980704) (lf 86871083401350)) (node (lf 15637815433) (lf 819749694074175532) (lf 15637815433) (lf 15637815433)) (node (lf 12175202411205714526218) (lf 8412697187890150195264) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 25233924214) (lf 828759097586614280) (lf 25233924214) (lf 25233924214))) (node (node (lf 10256777031044682629126) (lf 954868683447631936) (lf 7674737340853250474026) (lf 10256777031044682629126)) (node (lf 3557187603) (lf 1116987274044571692) (lf 3557187603) (lf 3557187603)) (node (lf 65427317907479) (lf 1117015860944044108) (lf 65427317907479) (lf 65427317907479)) (node (lf 3277079) (lf 7305631306099873546252) (lf 3277079) (lf 3277079))) (node (node (lf 121506572230797) (lf 1117010364392734806) (lf 121506572230797) (lf 121506572230797)) (node (lf 1581241) (lf 1026919677932896308) (lf 1581241) (lf 1581241)) (node (lf 105784551419033653416149022) (lf 1103489670241091596) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162439) (lf 828753600833699860) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1368199) (lf 810733698323546123) (lf 7010483408616565243930) (lf 1368199)) (node (lf 55528894341157) (lf 85767007830044) (lf 55528894341157) (lf 55528894341157)) (node (lf 55530236715075) (lf 1008922871206674490) (lf 55530236715075) (lf 55530236715075)) (node (lf 2105553) (lf 7453160220494521352200) (lf 2105553) (lf 2105553))) (node (node (lf 10805715081) (lf 1116991672963498036) (lf 7453232293481722200100) (lf 10805715081)) (node (lf 26941055131661) (lf 1026915279751823404) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214727) (lf 123151745384520) (lf 5302214727) (lf 5302214727)) (node (lf 210015244501054) (lf 7674701293364533772296) (lf 210015244501054) (lf 210015244501054))) (node (node (lf 12416458903) (lf 105561572507659) (lf 7453376415266868084784) (lf 12416458903)) (node (lf 103915996995733) (lf 1008905279020417076) (lf 103915996995733) (lf 103915996995733)) (node (lf 9076798001593970114710) (lf 8412724220483030745172) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244321) (lf 828759097855049740) (lf 3244321) (lf 3244321))) (node (node (lf 6375612447) (lf 123153758814219) (lf 6375612447) (lf 6375612447)) (node (lf 864795044384964764) (lf 8043645207327418089526) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 193520556703776) (lf 1103509462792863776) (lf 193520556703776) (lf 193520556703776)) (node (lf 3244369) (lf 936849887495585812) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548883) (lf 3342687) (lf 828750302432985110) (lf 548883)) (node (lf 53328528793629) (lf 8264916049926136627228) (lf 53328528793629) (lf 53328528793629)) (node (lf 1581121) (lf 8265096208204882935862) (lf 1581121) (lf 1581121)) (node (lf 15369789635) (lf 1103492972131467326) (lf 15369789635) (lf 15369789635))) (node (node (lf 42334217805837) (lf 85770967498780) (lf 7674737332057157451802) (lf 42334217805837)) (node (lf 8412526040113556504708) (lf 8412679153700431380508) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 47834058006599) (lf 136347898544186) (lf 47834058006599) (lf 47834058006599)) (node (lf 2023635) (lf 7453205256490795139080) (lf 2023635) (lf 2023635))) (node (node (lf 7748434236364146507923) (lf 100064887291958) (lf 828759099599880230) (lf 7748434236364146507923)) (node (lf 846773498580123788) (lf 954857684640301100) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5839151123) (lf 123152148201544) (lf 5839151123) (lf 5839151123)) (node (lf 3547567) (lf 5903624713299868942348) (lf 3547567) (lf 3547567))) (node (node (lf 85231410240267290920763402) (lf 9060728904) (lf 936859785516154954) (lf 85231410240267290920763402)) (node (lf 135802505339063) (lf 98964502806580) (lf 135802505339063) (lf 135802505339063)) (node (lf 121510733373595) (lf 9150593986731289870426) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244337) (lf 8191246158425383026700) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597603) (lf 3506547) (lf 8191102048734865047574) (lf 1597603)) (node (lf 12953329821) (lf 819740897981153308) (lf 12953329821) (lf 12953329821)) (node (lf 106115557105825) (lf 1026920779055136822) (lf 106115557105825) (lf 106115557105825)) (node (lf 1099004218327990436) (lf 5682227753418909384712) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 253963) (lf 94567328743468) (lf 7453250305681208459296) (lf 253963)) (node (lf 11879637129) (lf 1116978477548748828) (lf 11879637129) (lf 11879637129)) (node (lf 57729796874311) (lf 1116998268757835840) (lf 57729796874311) (lf 57729796874311)) (node (lf 8523800663) (lf 7231871349203642138632) (lf 8523800663) (lf 8523800663))) (node (node (lf 14295474325) (lf 9060532282) (lf 8560181054193896308774) (lf 14295474325)) (node (lf 1450157) (lf 8265123224305089069100) (lf 1450157) (lf 1450157)) (node (lf 1531270608053633044) (lf 1008923970718318668) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3244303) (lf 7674521151578461880332) (lf 3244303) (lf 3244303))) (node (node (lf 18143888187405) (lf 1026937272333533268) (lf 8560289153779092930622) (lf 18143888187405)) (node (lf 12953526455) (lf 8412679166894570913844) (lf 12953526455) (lf 12953526455)) (node (lf 1826911) (lf 1103464381204840456) (lf 1826911) (lf 1826911)) (node (lf 3506491) (lf 6125039689778361270292) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221601413) (lf 3441023) (lf 7674728322658879438870) (lf 13221601413)) (node (lf 11208532131) (lf 85768752545820) (lf 11208532131) (lf 11208532131)) (node (lf 13624713411) (lf 6845694010) (lf 13624713411) (lf 13624713411)) (node (lf 16712016101) (lf 7305577260705321746440) (lf 16712016101) (lf 16712016101))) (node (node (lf 3288473613) (lf 864790088797028363) (lf 7453367399271520305184) (lf 3288473613)) (node (lf 1044936279761125512) (lf 8043600165833586163756) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 5436448843) (lf 1008911876493148224) (lf 5436448843) (lf 5436448843)) (node (lf 16712016057) (lf 7453277314084833198088) (lf 16712016057) (lf 16712016057))) (node (node (lf 12282159251) (lf 981890281211904064) (lf 8560226092389193351210) (lf 12282159251)) (node (lf 12148170915) (lf 7822239241346715402292) (lf 12148170915) (lf 12148170915)) (node (lf 12618104419007622332438) (lf 125352782102604) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3195163) (lf 7453223273088327909388) (lf 3195163) (lf 3195163))) (node (node (lf 103914386137229) (lf 119853613269003) (lf 103914386137229) (lf 103914386137229)) (node (lf 34638576050203) (lf 1116991672091082804) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245099679) (lf 1103509461987557396) (lf 122610245099679) (lf 122610245099679)) (node (lf 3293511) (lf 7674593213570546450452) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9740205138888510980100) (lf 85771235573788) (lf 828752501724708890) (lf 9740205138888510980100)) (node (lf 10773348927598900822020) (lf 1026906483658915868) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 55530505183301) (lf 116556688949306) (lf 55530505183301) (lf 55530505183301)) (node (lf 17248886961) (lf 5903651732698609958920) (lf 17248886961) (lf 17248886961))) (node (node (lf 14027071633) (lf 864791188308672523) (lf 7453277329477995986980) (lf 14027071633)) (node (lf 3020251149) (lf 864785691555921964) (lf 3020251149) (lf 3020251149)) (node (lf 53331750412365) (lf 8456339528) (lf 53331750412365) (lf 53331750412365)) (node (lf 17249018049) (lf 7453367386077380771848) (lf 17249018049) (lf 17249018049))) (node (node (lf 1515671) (lf 116557292929096) (lf 8560199074089963962416) (lf 1515671)) (node (lf 9002857885867424759956) (lf 98964502691892) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1843415) (lf 9150611997831264501844) (lf 1843415) (lf 1843415)) (node (lf 3195173) (lf 7674638245168773726220) (lf 3195173) (lf 3195173))) (node (node (lf 4228112407) (lf 1117018059967332363) (lf 4228112407) (lf 4228112407)) (node (lf 35738356244511) (lf 9150449851752004452406) (lf 35738356244511) (lf 35738356244511)) (node (lf 17248821471) (lf 1103496269055787046) (lf 17248821471) (lf 17248821471)) (node (lf 3375445) (lf 7674701299961603538964) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1138821) (lf 3490145) (lf 7453205264187376533526) (lf 1138821)) (node (lf 53330676293661) (lf 6715425576528734748700) (lf 53330676293661) (lf 53330676293661)) (node (lf 1441187619047604256) (lf 8265105215404137693238) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1876069) (lf 1103496271069052996) (lf 1876069) (lf 1876069))) (node (node (lf 81000834017453136398098442) (lf 1116978478823964700) (lf 8560226083593100328986) (lf 81000834017453136398098442)) (node (lf 10846928735012479320070) (lf 8265123215508996046876) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 56630151012419) (lf 981890277923422272) (lf 56630151012419) (lf 56630151012419)) (node (lf 1728691) (lf 6125057697579801018376) (lf 1728691) (lf 1728691))) (node (node (lf 46731190509573) (lf 9060286522) (lf 882806693175001126) (lf 46731190509573)) (node (lf 3288719399) (lf 1026915279751970860) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 1117018059967332424) (lf 14295916739) (lf 14295916739)) (node (lf 3227913) (lf 6493920523659648335884) (lf 3227913) (lf 3227913))) (node (node (lf 120407194837147) (lf 123154362794060) (lf 1044949475108126800) (lf 120407194837147)) (node (lf 105015642841239) (lf 1008905279020564532) (lf 105015642841239) (lf 105015642841239)) (node (lf 999920078253867210) (lf 119855223980122) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3391797) (lf 828744804740546580) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409359877) (lf 3408249) (lf 7453277321781414592534) (lf 1409359877)) (node (lf 123708011454621) (lf 8043600157037493141532) (lf 123708011454621) (lf 123708011454621)) (node (lf 9445602264933595545776) (lf 105558217064506) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 65427989127239) (lf 7231754255613330292744) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 647199) (lf 94567060521004) (lf 7453277327278972731424) (lf 647199)) (node (lf 15637733513) (lf 810742496027377708) (lf 15637733513) (lf 15637733513)) (node (lf 44535120437257) (lf 8265096213702441074752) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986667575) (lf 8191102041038283653128) (lf 7986667575) (lf 7986667575))) (node (node (lf 99516339626117) (lf 136348770959418) (lf 7453277332776530870314) (lf 99516339626117)) (node (lf 12953460881) (lf 8412724198492798189612) (lf 12953460881) (lf 12953460881)) (node (lf 14295802005) (lf 117656200593484) (lf 14295802005) (lf 14295802005)) (node (lf 3178773) (lf 7010456379322219577356) (lf 3178773) (lf 3178773))) (node (node (lf 1279039888305586188) (lf 1117009265149542484) (lf 8560289157077627813956) (lf 1279039888305586188)) (node (lf 16711622839) (lf 8412697181293080428596) (lf 16711622839) (lf 16711622839)) (node (lf 53332690034719) (lf 134702523547656) (lf 53332690034719) (lf 53332690034719)) (node (lf 3375425) (lf 7305631310497920057364) (lf 3375425) (lf 3375425)))) (node (node (node (lf 7231862348606289805445) (lf 105562176487435) (lf 8560181045397803286550) (lf 7231862348606289805445)) (node (lf 11476983971) (lf 864776895462899740) (lf 11476983971) (lf 11476983971)) (node (lf 14161600707) (lf 117653516156986) (lf 14161600707) (lf 14161600707)) (node (lf 1663147) (lf 8559955857719852957704) (lf 1663147) (lf 1663147))) (node (node (lf 5435957257) (lf 954862082686615563) (lf 7453376406470775062560) (lf 5435957257)) (node (lf 32438747504683) (lf 819749698637578284) (lf 32438747504683) (lf 32438747504683)) (node (lf 5167996941) (lf 9150611986836148224064) (lf 5167996941) (lf 5167996941)) (node (lf 2105533) (lf 891813890416492552) (lf 2105533) (lf 2105533))) (node (node (lf 118209782145171) (lf 105562176798784) (lf 936849889374634032) (lf 118209782145171)) (node (lf 819754100241744018) (lf 9150404814656219037748) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14967038151) (lf 8043744303011894837332) (lf 14967038151) (lf 14967038151)) (node (lf 3375389) (lf 7010510422517748121612) (lf 3375389) (lf 3375389))) (node (node (lf 8117414157133615939732) (lf 1026943869403299936) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1414164371814563866) (lf 981884780365168694) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123160269340830) (lf 1103496267982045206) (lf 123160269340830) (lf 123160269340830)) (node (lf 3490121) (lf 828759098391920660) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1122437) (lf 85770967285788) (lf 828755800259641370) (lf 1122437)) (node (lf 15369281699) (lf 981870486714155036) (lf 15369281699) (lf 15369281699)) (node (lf 97926090784102505085681668) (lf 117654589980730) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 974947) (lf 7231817306008113594376) (lf 974947) (lf 974947))) (node (node (lf 1543675923) (lf 954863185621057590) (lf 936849888569327652) (lf 1543675923)) (node (lf 11068262641749675245580) (lf 8265006130714777223212) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 101553310987325458780586000) (lf 116555078336584) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3162371) (lf 7453376393276635529224) (lf 3162371) (lf 3162371))) (node (node (lf 1220745) (lf 119852807815179) (lf 909831590682116158) (lf 1220745)) (node (lf 1499191) (lf 8043645206227906461748) (lf 1499191) (lf 1499191)) (node (lf 2040021) (lf 1117009264277127252) (lf 2040021) (lf 2040021)) (node (lf 3211559) (lf 909828289194442764) (lf 3211559) (lf 3211559))) (node (node (lf 10805829787) (lf 125353654730852) (lf 10805829787) (lf 10805829787)) (node (lf 69823350956087) (lf 1008906378532159542) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101305041) (lf 1103489672657010736) (lf 15101305041) (lf 15101305041)) (node (lf 3490133) (lf 8560172037099036901396) (lf 3490133) (lf 3490133)))))))
set_option maxRecDepth 524288 in
private def p35150 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21343f153658122033a9b1c06301861ccc425871b00f2001c39d433d867a033a004c06300114abe06192af029d002600484a4a6c301bc067535f897e13fa9aac1f3010e4d529aec5e30a094d6e20c8a5ca6b3001c03a5357870a1e129aac107070a4b6a9a9c2e5002a065a9a8c03d01394d3e96e878a8e13037427986410e11002600480768e7b1cf4061534d80c6053a9a5c0c90196029a9a4c3f3044518062f28600a68f4b743f747098976018c384534585da0cb29a1c2f105c54d0639980c2a67f0bac197473b8e760a82418c84f10621a2a99ec0dd0f094cee22a853f09114cce0319332a6734b743cb52a1a54201f299bc0db266b018c03e5333808201d2998c0db063e1e12978c06325e14ae620c8332a51f1794282478580c64ae440a8785053e0054003928ea573018c391875125714ab695682a4a65f041c0f8808907ae0e140cb931f265b4ac43ac47d98f7a1f623e9c7d301854cae39a80c2a52f0f5c0619297032d180606185050c021cca994c03f00c6036c0d880770e820492993d30908414c9696f8222a647018c069809900ee4c8696e872aa63f041c0a6531d8a2616e42c6531b8b72369298cc20908214c5e1fc841aa62b21543d9c84f0f654c4e03180db03d6088c0a692b10edd4c46415878ca61f1fd43de8730a61b1e3c40a872ea6170234075830d258d4c2642087c2a4fb030c93e80768e2b1c543ff5307a41617a2982c6ad0d994c0e42a880b909e202a980d2b10f1521064218840a5ff201c41088588ff3213c3fc52fd86960d9a900c78724020cb297dc2510eff1dfc940523b88361ec691d87b0a5f3495c1b252f78d6e170c37652f586960d92979c20908294bc6260804300f14bbe1a0843ea5db1e9c3e488490d9d4bae1a8840707b949ee074927a90a3214c428925a8e831d04426871ca5d30d2c1ee92e78f62214c41e86cca5cb039c38752d986964b6294ac2e101864a543c452e390961e1a970c83b0f014b7e3b792dd90761c7a965c06725954b6e03280c3255e055296cc36524460f7296bc8530f614b561db8414a5a70bc417052d186ca4ade92b86cc8e534adc39452cf85c24b363c492b7a56e0cba965c03f00e9496692c86cca593213439441958e661e1c061819505c94b1e02a80a4a58b02240338251257a1dfe170877f258721343c452ada55a1e02960c23f088d4aa603392bc8fa71ccc42587268e1f023402780a48e031df43c287010e1e1c6c3eb92a88e6f1cdc061470981861ccc39b87010e121c6c3e992a9a55201e295fc83b0fa54af612882a0a577030c39987010f260cba95cc075000a053295bc84d0f294ad604980cea5674abc06152aba556030a958c83b0e994abe3a692ad90761cda955c73923f205323ccc70f0f314aa600484a6a4f702340e8927aa54f212c3a4470580ca1c12952c0650082036c951c0752543030c93ed27d0e354a7e415875aa5174a2c3be529d83e2053294dc84b0ef94a6642687568f9f212c3e752978eae4a564268734a5271dac11241a9811e06a2382c10701861ccc39a87370e021c14384876b0eae1d3411281990b72053a948c74f10561e0a947c14d00ea4a363a4928b90961c6a944c76d250f21343a052858682111a941c70f0f091cee3c280c30e1e1cea0d6c08f03594a06128829e835b043c0d6527f865a030c3c9927d90961cca93dc053014949e60648414a4ef477436551e1811e06b23d7c6ad23c11c5e38b87aea4eb0d9c911d2230f6149ce13082630d4149c6299926f8ffe1b3c38ac715108d49b638c9232a4d71ab492d87198e322142934c34124cf1bec33e526587ba1a242c6526382ba0eb2930c6af0c9e1b2a92fc191037149763ff834b0e2a1e941b3525b8d5a1bb290dd21b0f6149661b39257907e1e7e427879ea4ab20fc36752498d524922389c8410e261f0c20d47198e3220f436752538e021fac280525181ee091a927c50d0a6549361f586e6a4971aec24d8552a4930d541bb52478d461bcc32c86d8a48b214438c879d06cd490e3448366a4831ab4367523f84ba00e291ec21f0bd148ee38c87bea4731fec29952378bd2207c38a87c5083948d6287858ca4671ae43765231883a0e34917c7bf0f53214c3d4522d8bce48ae3fc884f103548a610f841ca44f144c2c647a18f42107438987c2a44b2144911c8530f3948861a48366906720cc34547fb90861fea404c80910a61d7a90fc7f7243b214c404521b90a620f290cc7130f5a0e3290bc68b101a210c41952158aa61fdc401c8531005484e3b1921190861e821a2c345019d483e1f386e6a41b179c905c84110862072319c6a50c6548262868530a40f008401a8488860b096418282e8a40b11742695203865e1df4900c84b0f2547fe1f286e6a3fb01c425651fb8faa47e6415874e84bb096c12e86a0895701c425551f78d8217628fac2050bb547ce2748502a3e316f42f551ef818e033412346078f9e180642587ea89a7024c26945fb8c0e180437345f38bf617cc37351ed8d520a2c31c51eb8126115c26951e980e2115425651e780d612b214ac295050200e28f2c3ed0dcd478e12f82e8904b213c41251e18d9a477e37591dd907a476e4298850a3b31ac436751d78d661b3a8eac51f0a4200e28e9c6cf0d060d928e8c35107e60f6a8e7c25f055547362dc91cb8a26162a8e4c49b0989) (ReplayFast.packedGroup 6 0x1e5c19940c38f4620b43c8407982e601f40ca870f00f23a0c83a84ad1f6a05a4846407984a20224190806d07ae01e41728789109a1e543c08169018643223c0cfc101870bc4061470f86423aec83e90b101ba07cc1eb84190e1e3f540b49122895b03741909395259501e6190808904a20f5c172878b10761e0438f870700ce04043ab81b11d2e037401f92bd003601e42248495095a437a387c1b10e9e088a0cac089064205cc03e819504a205bc0b2870f10761e2c17283d721191c3e38f8ee11fda077606e92ca832b01f40b7912282e701f40ca817322b9065603e81950e1e4bea0edc1dd0dca076a97dc17322851c3e190808904a205b438792fb1e8a41d417782e10f1221343ca80c2a5f7094419081731efe432406b82ef03664b1a969d2d3036606c479452d39ea206d47e052cf858a3d5a963c08907ae0b943c788150e5e1d5c002809881870c84061470f8e1e05cc846470f84a2022419083d705ca1c3c3ab810102e648060b38fec8e1f039c0d7870f05d605cc9005281a19206c47f652018f1221343ca83212192030e07080c28f0f0bbc1768f568eaf02240f983d72722065a0cad11520fa05b4858841901c20f5c190819522451d3e04487710eda20ac426878d0eae4d4a0cac089058a43bc12682ed24020b9203ec07d032a44ac8b2914722fe424c3a790d3010e46ac0708786a3570bb416291028f0f09443bfc31f259d1d6e88182c522fd1d3e0c1917e832b06548439119227e40fc3a6c08707ae0c9c12882e50f160b8e41d874d0e910656190819505c61d3c81d8f6b070a1d6c87982c522851d6e06b806704960be4901829e8e9f0c8404482510e9e403c79a83d705ca1e24426879505de035c197474f870a0944044806706421d3c7a282ef0efd1d3e1c282510112019c19083d727350b8e190911520fa40cc7b1808903e60f5c08382ef05c61e3c40a875d032e06cc0da90b102f23f520cac1950eb6420481d83850e921d3c41587830642450c03382c526e643ca3adc3210eb6403c1c282510112019c940878110761e2c17082ed20f20b14846475b84a20224033832107ae0b943c587890f1e20ec42688150f021e543ae875b01c24dc48238183203d1d6e1eb81f300ce0c84940938b070a1d6c162901f205210649a2475ba71a039c99f870e8e9307cc0338385263d065683e819501c206148584195a066041c0f9911507ae02241908195035e065c3ad882b0f1a0b9412690ef058a448a0cac0e706421c3c96382eb2599030e20c833080fb4bec99e912b22ca424c8a38eed20a2030c0ca8ff500a603741288087063e019c3c3933300ea01f43a49103008603b48d291b10972130c8d591b308aa18c42454787810e1df638d884b0f0e4b4a3a4c0dd259e0a8604682eb0151065608381f101ba0944043831f00ce00fc965871b10961bfc3a4877d032a006c0a782a10892127c9acc543268712ac8d540c381ba0944043831f018606bc967808d05d60bb4881805501591cd63f585028187041c0f8808700ce06643ac87571076213438f874d0e6a01d403e934d0186010c24b9392a67b4bec99e9119222a3aec83e9033064202241eb806301ba07cc0839359033a065c2c29397216210649a19139273a1e2c3c4883b109a1d343b6934d0452150c2f185d8a73b0374031808906420b940038075272b1c7c41d879725714d0e0838089272a4d0a9cbc1af0b0a018c044832101d24b1c3c5883b0e9a4e5c89c814f0a8617e48fa539781ba018c1909394a58f022404682e505c6093417592c721dd4e563c58789107621343a68735272e053a9acc0dd00c60f5c04483210eb21d6c41d882b0e3e1e349ac82e4a67b0c9c99e938b070a403c81f8e6f2076021c06e83d704a20b943c587891076213438f8795272a4ae480f539581ba05ec9658fa4a71b021c0d781d1032e04047d2533d864e4cf47419087201e03740fb8784a67b0c9c0338087273a07cc193933d227d4bee9ca92fb27164e3488c91151d7641f47b1832101120f5c06e803d05de0b8c3c788150e5e02640d981b5216205ec7ea539986420cc29c6c385271a403a97dd39525f64e5404381f32732446488a8ebb20663d8c19083d700c60bbc171878b10761d3498f539983e6021c033832727323b5c89f903f1eea0f5c128810701a600f4172878b0f1220ec42687070e9a1e0439a801b02aa0a9c06193a18892127c9cfc543095645ba9ccc32700ce021c9cc939d87ae09449cdc2e50f1620ec3c09280a7330c9c0f9933da67a40ea9cbc5c901854e5689591652126451c7768f8b063e021c12880dd05de4b3a9c9d1a523d246aa97dd07d210e3d148408067064e021417792faa7234c44172533da67a3b2a9c7c5230b494c46988875aa71b021c1938385207e39bc81d8f3501ba0f5c12882ef259a0b923ddc8150f75111636e86e5087d10f622286df08794e2e8919389870a411a9c3c5c3165d1f9e3de87e68eab212c3aa538581fe05329c1c08f04164dda9c0c201019d4dfe01b848ea6fb055c08b537b81ca4aea9bcc06705411ce639c80c2a65f019c997537781f2033a3e9c7d301394dd62bb85e0946f28dc1ff8a48a6e7092c14f474590561d129b8c38525014dbe1c292aaa4a71f3c38d47338186494c399536d800a4dae0318074a55b4ab4061536986464a029b3c7d10fc7)) (q (ReplayFast.packedGroup 6 0x3b4191825100ce00ec021916901520bac170881f0f164b0c96e932b23d24cd424c916ea2ef0c8c128806726d61c6c953929b0fc21bfc0a793a1255112b606d81e922ee40fc10681691fca00fc9a28417095945de0838087273e010402190f722d24ee438d933509860b1c8bb53b98646019c95387e1029e13ac2a193a922dd4e7e191825100ce4dac38d92a70fc21bfc0a784eb08924e7a99ec14f23f21c2a33ac6750dcd12b606f832327864daa215c18900f24f1488a90811d96019c18f808701ba10ac7ee8169207607c4083817b216e209c1bf933d22a24ee487984ad00a6037418f93c90e461e6499f9340a297150c94d806726f2128c8a684ab23d211248a580430dfd4f26029933525e212ec8a5933b22994ee6033824b2666010438d871d0e064a9c94d8449029e4de42a184a10956453299ec169207642040f88053010e023499e927927714cf63f088430e3643cc9b593350086130c25c914b22aa4cf48a6442b81ba4204043831f00ce0fc4080803f085642dc0f481b103ba1c6c38e87210eaa1f84943877102e606640928127044a0d2c1ed850f0b761edc407858a885700fc84080dd040610ac0b7903b27464b2a9dcd3b909d601c48a653c781da076405353b18f164ec4958837f0f114f1695e93b7a6be0bc49db53c3a74a1c6a9e0c45509114efe01b848aa77b1b7c33e5203a4064de29ddc7e125254ee627680cf0422454a9dbc0e126a14ed60d78146a76717042dd932d829e4cb40cc53b183d21e343b893af84464eb620b840ea7570dfc1ca93531cdd4ea622a84aaa74f4dac01e8f7ea74b094494d829f27470dfc206539d89563e529afd2bd26be4e6e06e82f126a14e5e0cb931105c94e5612e8296a7274b7403b538d824a4e3409353918c620b629c6d2f50a224e16388879ca6e70bbc06b934ea337466c320918e8e6b1f8439a535fa6be3a5c0c490c88bf717ec123537185de4d3a3c3c787269d4da6128831d05da4ab29afc185030e3b829aac1d301494d4e3c792910f114d46128934f863a4ab29a6c63109194c9620b840ca57b4b1c85892bd1d764c94891534ba5ba4daa9a2c1e9036200fc03a5325a64a06047ea534181da02a299ec53f0c624cc622a848ca653093402082e1269e4daa992c0e1063a00fc9b587230f320bc419752bda58e4af2991c047049a4c3604c930d05c14af685880e122460c7416292bd21dd4c7e0bd9122a5f74a349b552b9863a4ae2974c45b08b21a82966c2eb01494b2e9b5928d0f114b1e0c39122a58b0c7495ec2ed25730934956d2cd05c14a963bc878aa53b06d41d7528f9026179a8f1c0f70a11473e28784750a6146ae38e92c905fa02628b2c17b1fb9214e3948098875f04043ab43a7874e1a641d7470583ea1c12427c325258d1f4e04287d28e77019c39d484d80ce4ab2425c6b325d11c2618f87088e0301a4380484383d64a923abc3250ead20ee06f935e907313b4947483786424ae241ac32726a920ce0809328905f0214991482d83d64e12415c07126ed20a60f5934c904f07ac9984821810a4d4240fc323258901ee031807a80ef018c03b4197810e065a14fc067053d0276042809c85c302241704199810e06620cec0870339129e03484a68133021404c44cf8116133a252c069094912a603484a88337021c0cd42a380ce0a8a153c067054d0a9603382a482ab01940aa414f80ca053a0a8c06502a1054e0328152829b01940a644cd8116133204dc0850135027e042809e85cb02241724817908620ca40ac843104d201642188048fb7210c3ed47ad90861eb23f4c84f0fd11d8642787608e0f20ec383477990761de23a1c83b0e851f8642593408dff212c37f47c990961f823e3c7c90f8d1ee63e487b88f4f1f243d347678f921d9a0fec82103f9204e410881e901f208440748079042201a3ffc8210ffd1f7e41087de8ecb20843b24453905a114a3fac82d10511f7641687dc8e23214c38847bd8f7a205a3e6c7bd0fe91dee40a877a8f9720ac409477190561dc2381c84d0e051e5642687cc8eef21343bb468b90721a2a3c8c8370d151da641a868a8e2320bc34544538f96114a0fec76903f9006e388801a8e1b1c3400d470b8e16006a383c70700351c0e381801a8dff1bfc00d407581b6018c03a440987ae07cc19284088f1f019c9b44789820e019494e417383d205ca3bfc05726950c160488304815b023405640a9811a02a231ac6a50c690de6354837886f71aa41bd42ab80de0aaa174c09105d11df604891e282c701b40b140a7811a029a052c08d014902ae04680aa8c731a9431c46378d4a18da2a0c6a70a810dde354837686fb1aa41be43758d520dd236cc6a30db1069e04781a6834b023c0d241ab811e06aa257c071095d1d7622e84aa80fb01bc8e7407980fa01e489591650efa434c84991470efe3bb43ae8ff502d245fa3aec0e104a2021c18f875c8eff1df4869914722ca1e2484980e104a2021c3bf4789a35645fa3bec16f22fd1d763be92ca80eb4c9403a471f9cb206d4721407980fa01e48439119227e021c0f983d7064e0944172878f102a1d748ae816f217e05cc0b48fe482e7021c08081b1032d01e60b9807d00f2420488a8ecb03e61c3c85b84190e3e3f740b491428f03186c01c471f81ba06c499292ca8e1f05bc8a144ad858e45520cac71f1076) (ReplayFast.packedGroup 6 0x1e3c95486110d7a4c349c64f09811a44aa28cc32304a2022403383d7259e0b940d7878b25864c2c96e92e126564ccc9b593352552010c24c910523d2442224fc101036a1bfc0cc809b024e184424f851908e23dd224ec32304a2127482883d7259e0b940d7878b25ba4ccc9b59029007a3c2224ec32320661e141c2917f020e1274831c2c1220512761918785070a0944044806700824ccc38d92a70fc21bfc0a784490a8612749a14f09a6163cd2382c2eb061a4ca4881419b830601e40cd87050eb53aae276867321311c1638280c901e210442148ee08e0b418c3828e6f072a3b82382cee106461c14721874f1d2e06cc8a582c11d551c16214832301121d3c74b9199275610341088f0926e21c128ccc74f1d2e06bc0d892a51cb1418e8cc9062a4034a9c9495199a3320c8c165929d24014ab630a8632a53b06cc8645199859605b48cc5201a2960b0c87e5199864646648a5874f240146660da81791fd9418e741919920c50e561068429072a10328ccd35f00d6083404680cea2330a841705063a6be0b2c046911500d60c8c04480672232466480f80cf20c61cdc39c92e10ee21e3c111837f2759418e1089062a3330b2c046806b0646022486480cf0422466494e8704a0c7418c94ec4ed0ce6465a88ac1e903e2407a741c16d26e61d3e101842d081a0dfc9a9419b83060c8c128808900ce01e40cd80f101d603d407c8e831dda3a5c7218fd51e0e0f5c0d9874f272e0b948ba8225000a4b0c393932b09ee026a0cdc07903361d6e3ad8e82909f019c416875125061e3a3adc2cb2119066e0c1825100f2066c3ad9115253a3bb417b884ea53b0c8c8a582c3059643f2900c2c32051445604a832304a206cc9698e9721a60f5c172878b25621d240b3901e8eb7094438f875b1dda4a7499791148eb70c8c8a592010eb51c7e04a832304a24ab4776871f07ae0b943c592b10e92059473752ada6464806191825107ae0b943c592e102da0b2c83ed38b0f1d066e0c1832304a2022403392ad20fa3f549008eed1c863a5c1eb932f011a1d3c1728e6f044a1e34961806d253e4cac0cd85bb1e12083c0675201830601e499182510eae4cbc0809373059648029b9c2cb208d41f6956818304a241f47768757265e040488ace6f02ca396283ed2ad030641f47c5932f222941f6956818300f20b2c83e81d1263f45fc128875702023fb2956c07903060c8c128808900ce4ab47ea931f1dda390c1eb808d05ca1e2c96192b126561d24737806d019e083c784937189da4da63398f06a63f4c7c9afc2cb1efd4c8e165917ea63f06bc963c04f014d4ab60d781830646094483e8eed1c860f5c04682e50f164ac43a48e6f225701b49c0507d83060c8c128807920fa3e2c1eb82e50f164ac43a4911582da3cd283ec32304a24b9417582e10f164ac40b682cb22fe1d24823503383e607c48284fd583e607a48694183a0fa44540c18ebb20663d8c7ea80d3007a4dac38e92c905ee026233dc67b0dcd43be06990b1807a4daa7eac1b3036a42c498f8fd4a06701e4075808d03063aec83e9115258e42c406d92ad259e44ac819803b008243bc89cc30d015140ce06d81e900ea4dac20b871b0e424a9c3aa8771044a4d14819810710521e240cc85b906fe44e4108840ca61b0bd499452cfa2ea1c6c9b58005000e1d5a8bac3d7064a1d549719175002a0b92956c0eb035e06c47ea92a580a6029a8d5c203085a10428bac3d703e6065a8b7c3ed0631060e0c19122a2bb0844067513f849a0b849528274a23306bc19b92e4a1ef112c2524183859601e603c818322b942fe02e8488903f0c8c40f92a905d64a0c0528723007601ea843c225013640fe964876c830701e40c191429fcb4ba42464f7588a61da276bc6150cc11e1e3a1872a895b4a1c093442ba5be08920c1d3b7095901e621580792232421c89f8f75010e060c85f81e901aa43dc76b803d0f0e3f940b4916f207d43de7ba91190646421c85f81b301aa452c16290f6a2970bcc9914183a27e421c7ba81831dae1e1c0bd8fe48f0f06d4080803d01a60944043832300ce4dac38d871d25364b8c37f92870f1e4aa417082e50d7a184417983d9271901e62158079095a452c3c380e12102094418f8f4505de4ab23c3c78727363dac01e81b301c246ac9b5516986960f6a429c25100ce4dac38d92a725361f8437f8829255211242a184a327391e1e07087871ed63b2c0d982c510a6011c879516589c6026a429c31f058a43cc17c88528f0f094418f878722ca45a47218e6f008a05a472c516981c245a40b48f3505de06cc99182c5205145a6070821522d11e1e128831f0f0e45d295ecf950c823e628bac0e11c860bbc0d993b105c11e1e12880e1058a1e1a8b4d2d322d245d402292cea2eb03849b88f28a2d30bb4991804b1e51459612880e1063e45947219369259d459607081b305de4c328a5c4ad0856452c8408f4504a24dca8a5c4ad08564d7c7b590b703063b2c06b831f229605bc81d514b807a4dac38e92870e364a9c043806703e2041c965814f0fc20e241c1914b04aa092c8b281b5024a049c1b2850d270912b695e9114885701e40c4842b2232421c89f8ed7030e42fc256916922e945de1b2879f0f82106a8b4c0ed01b607a4043808d22d245dc81f934580da08340675177810e45be0839176a2d3))) (q (q (ReplayFast.packedGroup 6 0x1ec9548449092a11c20c9c16f0166037c0c980af05c6040401f836320a2094405780b100ce0b348d98381004a015c8d284c100f61c6c95386ff029e112c9ac43819c2e0e040ea81d30cf50e0606880a686c7094403383d705ca1e2c96e92b125c21c1c03d87492552112424a91fd20b10b8e7fa874d1f49064e12891b107ae0b943c592b10e9241840b7919682db01e43ad803b030601e40b6819306c60e0472180d51d2e3b840b482e287030b2c0bc838886c7064c1b18ee108524eac207436382ce03441b182cb2192038c8cb82cb00a64f1c1d7904707024d4a1d7c425085e3834373436383a24b1a0c9c193075e390c06a83631d2d0ebe1658e8307133dfc06a90c88327064c72c8ee106c63a5c21483951cde213c1c0c37f081d0d8e770816f05c71d3c737419381a202cc16582510326083417182eb05c21e2c970878f06fe0cd420642e3809e02a20c9c0af0166034416190fd059e411c0278251020e3fb402581930f1644620c9c25100ce4b8438392a90892479c8cd416d832605b40c1803b00f20b8c74b80e326d10b8e165917f04a202cc1eb82e50f164b843c781672711064e0b68079030600ec0c981791dc1064e05982cb02ca064a0b6c18300f200ec059816d263e060c1288079007602cc0b682cb1dda0ebc72c419384a23bb473783d70e924c04172416d86c64a041b18ee1035e1c7c0b6825103263dfc97282eb05c21e2c8bf82e3208d0d8e1b182cb1cb206c474b436382de0b2c0c9ceed0e9a39ba01dc18300f200ec0c98381228642041b18fdd07123dac01e936b0e3a4b2424f80990cce026a24fc1b302f642da1c4cfdd02d240ec08381f10852021c03380eb0582014c879824b00824ccc965871b0e3a1c841bf838907064a9c3aa86ff0eee1dc40a78515093e066420682110406454c85b85118b72089224fc1af014a0bac139827506ce183c9c24363807e4dac38e92872102040421482c121e6127c09283630a220e5481d4511807e4dac39087710e361d54953810107e207c4965814f032e06641bf83db081a1edc101880f216e4734112449f8362061c85b43818076450c01d8183032601e484091470a223dac01e936b0e3a4a1c96481f300ce021c193871b0fc24a6c9ab903b058243cc125870526f20e041c3849f02d23f72288d1470a224202382c24b26664a2c14f451181d6023419381f326ae40ec036808700ce0b0487993330e361f84067820f22a613b43399150880b1a5436c419b86aa0dd20c9c03b00f23b2c0c7c2cb228500ee0c180790336063c01d908d064610a416090792666064c38d81e72749064e191808900ce4ccc38d87e1274a3aac108909a8077064c0f481e7080a00ec7a8803d26d61c6c94d878f09330dfc20a403b880a00ec0c981e7064610b42884405832646ac075808d268a445201dc19303ce0c8c21493a50e364ccc9b593350076010c01f840488e347f48c7419388e2064a17bc4ed0fc1064e128832309320b840c982f71efd14469d2871b274d064e21483950e0a0b04128832309320b84429808900ce1da438d87210fc24e943b88211214e064c81485112219214e191808900820bcc79a8f51020e214a3b4d33326d600f47ab4705872a10a41918203274a1034160871b06fe4ccc9a9902888e346ac19184710e36094497182e105d61c843b8929b0f1e0dfc38290c90ed23dd47f6476981d6014c05281af275d1c16238871b25361e3c1bf85198852103a288c225020e4eca238d33326d64cd401d8043007e1014075913921f910161608405220a4cec7e5440585820b3488484bb221d063e0cd818300f2063c84984710a221464202871a8a3342c47a245118336063c03c818308e23d14191825109320b84179907905824232238d09308e207b483a84050e364ccc9b59079007e4c2c0e88fb4880b0c8c128929b25c61e3c20282e488e3424c2389075211a0c8c12885110a321c6c390929b25c61dc43c7934905c9146699982c120f114460758323035e4c2c83c932905d602aa219c4330dcd11c6846909306464d5c0b7900e831f066c0c18079031e03ac07a84711f16434c0d983232296440c160917e89ef00f425f84e300ee1276990809a88e33f54191825107ae126417244538e4a1f3428241939eae06cc853418f8336060c19182510112019c03c849d029213dc0f98fd50a323e2c01e936b0e361c7494d92e325924a1c3c792a905ca0b8435e83d9031e064c179816501361bfc8818ff508921844093852d0a2211c43b491a508a6017424786410c6246ca28cc1f31faa0c8c128808900ce1c1493d8ff5020200fc9b5871b0e3a4a6c97186ff250e1e3c95482e50c221af41ec818f024e14443458717071913de03c81830336127419182510112019c28c849905ca0f5c1ec8f8b007a4dac38d871d0e424a6c3f092c9250e1dc43c792a90d7a127c7fa816521a606cc04d822509ee19cc8d8449f8eaa127a24cc3230112019c3c592c325ba4b84995936b266a4aa4021803d09323e448f48f948a3301e40c1819b093a1464784917ea06719c43734f098a320c8c3828f0921a605241948f751fea014c05281af2066418c191825126661c6c94d92e30f1e4aa417286bd07b20e34917841aa06701d4160804122053dd619182510112019c080803f03624dac9cb871b0e3a0f6494d86ff250e) (ReplayFast.packedGroup 6 0x4daa882c0ff020e3c52881c7030e3943f63e0841ca1e700fc9b550e980ca4aba873c05d0071437e18e824d05da0b82394c7290139435e2af84ae9f533ea42af8fa2a19307ac9598152a16f0d541f58376a163082420650a78bce206c40e87f9108214e429984b30d021b2a84ec5710911426e07580a8a13348443e15095880e49b2840c5c320fb4bdc83cc5e91413204c42c4a03866a111a4f2c3cd13af04d41bb49cd85060dd24ddc13d078a0dda4c6c5af0dcd2586361865311d31bcc36c48998a461682273c10903490f1e1e38813100e1ffc2738a03141241e44f2857f0af226344dd43c7a0fa26ec42c84e714060f1c2c089e4878f275c44c84e7140628240438085210237940de81bb12c2048410a86f711d20f1c1f18579088227341f892f6a103139c5018a090ec61d9c3fd8805104615e44c6c9cd0b861434904898d0bcd41f6273857f1405390e234853093af390c4eb84e7140641e44f2907d0afe26ea83eca090b7a022c0438fcb1016206c2f3880d100a1fec2738a030a1e14c44c685791399263650486b70aa612c44c6507989ce16045014e439c8616b42738a0320eb1a8c830506388ba47f2248c2871dc1121e24380250921418637986e6a0b3015c7cac45709113b863298e169cdf16f42f449f1907e4902273c4e713e138363428530934f143449cc7f90a61139e27389a6918314742a047e987f20f7a273cf95107e1fa440584e713ca39bc3528fa48fd31ecc70688c089cf3e5441f880b0fd224e427389bb1dc2269c23a898c9e130f141be4ee19f2a20fc405808712721fa427389bb0ff21ecc0448f090a61139e5048087011602147708fcb13ae16ac2a08469131a269c27d84e6a0a30574823c6c50add40fe36283aaa0770d0421e50298b8617a280fc34907fe0e3222cc69b0c6a18cc02e84590911403e1aa83789feb0f8c1bb4fed8f6a484497e4fdd8d8a05741d54fd58b6e16827d2c6f90dcd24e608c89391f4a26ea49cc119010e021449c8899037a1d8c4208f949273046450486ad028623a4367883f0f3e4bf449c4fcb8b7a163a770c0870116142c28e8ee09f83021c045878f1f6b143c91c880c9f4b021c0448f95107e1ecc3fc85331e131a247844f95a48228227c8c6fb25093dd637d86e69ed7206c40e87f9108214cc34086ce9ea33d441b34f578c32185c01c4f518d061b3a7a2c51d0b3d3cd635286e69c1b021c04483e91c19230633388c09e130f8449c4ee18b22275a765c6b10d9e3aae984841c847b08f411780ce9d0704840de4e6f810e022c2d485af13ae1e3c4dd4e59a5ae1d7a4f8c9f10cc6269a721c3ed1182199c4d34e178c2a18d2706c93911d237f61a583e09bdb0cd421f4de5810e0214429c21f0375213e1f1844090571ed440fc8410d9d1f5e28380ce8f1f143c2c8478180ce1f5c95f92830eff1cdc00893788ed3023407480ce8eb7015c053474f81be034c06e8f768e9b03dc0674749a54e1c9a38fc5b103c91c3e02184b50c1f129c2fdd25300ed127e2d481a70042029a238c207021e069221dc66d05ad10de04c903f04490ebe08a81a480eb10640f68074874b07dc1c2814c872b148c2d485d30b3d0e262b181628703036402484e30139074e0e986e685cb18743c041d1885210420c7c5b30dcd060e230845f0d4105b60448325252d01e61f58374807701e40c1803b01a202cc0b68dfd2102063c76580db01be034c85b91511ed60b94029927b03a24f1c187830d06c617ec87982030402092c8a3827320750b9684082e521e60b048a142e59fba00fc046824b05ca080c415914d070245541669142870312ec320807b25164de2172c24b228e09cc387903a84e70e143a49291053d063e03c816d031d064e139877b0ea105ee0ea80a682db00ec05880b301a2060c03c825102da036c06f80d30326379483a90991e8a0b947da805324f607449e382eb061e0d8c17085fb0f16080c100817b25c241f484942e5811a00fc172842d040620ac9d290950e3601ec25d867921390b9684982e3201e05bc84642e3870a03fc3c792910299064e01d816d01a6036c0c98f51030e3dfa0c9c03b02da037c06d80af016202cc068818300f2064c171817d21ce432402993c71bda05a4160901f214e041c020838107110b8e0c9803b02da036c0c1825101660b8c86983d705ca1e2c9588749203e05a4864438183ae19ea171c25124f60bac170878b25c21e3c0b2817b271645fa0c9c03b02da060c03c819301be036c05780b1016603441718fc121ce432401f8101059a43a41c481af072a407c1c0871b0e7e01ec09384c1097614b486b90df00ae4f021c0c25100ce4a9c94d86ff029e0e04954438988520b3487483a500f60e2438d901f041a4e921d2c08d098212ec86b90df0efe20aa1c4c25100ce01ec40f871b254e1bfc0a783818892150c25084ab21bd0b8e06f81871fda465c101808d105602cc21693a50e3600fc03d81010e7e0e040d7874f024e411c706918f0a5a103425a83a5073e0b8c8c34381840610b40688605048d0b8e02b92e90911064e01d816d01b6060c12880af0166019c0c990d31f820f5c080803f05ca1e2c96e92e10e0e112403d92a9092a47f486f4193807605b405780b3030601e40c98fed020200fc171917e86c710ec21b86e685c7094403383d705ca1e2c96e92e10e0e)) (q (ReplayFast.packedGroup 6 0x33436085de82ab0a9c9488154926f19cc16c48ff8cb20f542bc857f26be24dc47f890c926f4d7c06685790bbe4e0449b84132302257c50386bd09364e22503c99707fe25124afc95f07fe281a49bc0cd0af2177c9c08f710d564dcc8c093892716126c5038407126d4e2e06685790bbe46044cb8407123d4e264e989c5270b179c40c91db0dd14dce1f893852712126c4e9937313894e26503937313c54e164cb937313014e060389192a6e71aac9b8c6ed26d34a3c42c535f819a01bc03683a70d863dc4208535987fe48cc9a9c41b26931f1c42d53438f3e0d9a480d22f12021f823a0c1270e824daa480c3fb071523fe47d8905120223fc286924b0bce200c40c40098e421f5425c8008a6774a340a9532f863e1cea380c70126f148c60f881f324614cb62d681e4a65313fc991d3930fdd4c8607a842d0bf2091a98fc59b240907260e484e6a61b07dc0aa530383e2041c0d8932ca603121402c8636a5a73aac36852cf8396139a11ec23d25254ace40481baa55f1abc365451b8a364aa636286a0a3ff1bf48ff529782ba1b1490c486d8d021a0c43652938b62182285bc3b5216d4866291859f20c615ba87ac20326c9434e1828ed69f2b18d4319805d1f293eee1ff841c9f5f015c0564fad8b8646027bcceb3223e12d48904f718dee1b627aac8a5011a024419a828306293d2e141837c9e7f45147c282ef22c527ae04980910d2a19824eec8c70126024476b89a58cca27e245bc3cf0dee196436c48a5914a22da4b8c243088d1e463c887ff0a61229633388a49287024c0488ed6917b20fc3cf92fc916f22dc0498091117924a69768366917b198c76b88bc922f0a1c18a48ad87ce023404788ac92070bcc1768f7091f320fc3cf92f491a73d5417790f4915b16c411f81e0914b024c0488665115921de287853282df024c04785ab02dd21ce3d287ff249d21b6299884f86ce17ae3d388008abb0234048831682df14742d2416982de032c427886d10e6105401680cb02c605a42bc889f011a023c43b908902ca4a5a0b4c3d302d2227a0b7c87310da213c2ae802d0196058c206816f0bd605a41ea889e8bd715e44b5889f06a2032c0628093011e234c3dc83dd0322276c2918395114a169c12389eb135621642db821f102617ac26b90d291a7023c42d88a513b60644844487b87d221ea452c093011e148c2d38a0f0b6e48ca0b7c02d0196058c2bc891282d305bc0b488a490e721b42ae802d0196058c2bc8872910f0f9444348739226101c507486d90e621b41f888d306821b9436e844502de110a469c55d10da234c48b83f911f1234e1f9840712e1233e1c692a90d99221e0468091110d22b676b89a490db21cc2ae886d115a052495948ad8dca023404888d3115a221e19a831690ef02340478f7890db21cc2ae886d10ee23e243dc283063121de372808d0122234c456831706320ca4135841b0f821e7c97a8283119d21b643986e5109e15740a4808d01220d44359887710f60e343d587ad0f661f0c8e8841b06520bc418b886c90ef032c206884f0aba00b40b180c5012602344438877072a091c4528169252e023c84448a5811a023c447c88f1e7d21de4a18876910f1acc1a881491f5d21ce481817702e205ac427855d110e3eb443948878aba032c0168163114a240c0bb817102d615d442781491f5a221a452c17702d6213c2ae8149125227744398957080e22924eec55d02d605dc48181711f5924a61a3835106963fd44674903805a032c0b189290aba0524481835112ae101c4ee49578d664aba447d2931f7606d47a548778aba213c44789030d660d440a480cb011a10344ab83f310ee0e3494983dd0f661eaa443c6b306a2024c048888710f6143c1f9838d0f5620c43058660a0df486442b4f3f9e7e41ba959c6b306a24aba7d6c191011a023c8368f3d036e3eb2957c38d0d9e4aa638b8848a50b0b0c2234faf83220f7490c87b491a7024c048866511a5250e0b28169109e240c447928512ad24c62de858c9253024c047938e921700f403b93211041234e76b890a90ef1acc1a883f3246115762ae8877109f0234047816b02e2076a2aec8f5005a032c0b181490126023c7d789430af224fc35986fb0aba158c2ba816b02e2169c49489310a1e1b3c41f883d0ff21ea429992a902420e3446983f1109d4aa61a383491fea234a94ec81710ad280e1f28a029fd31b942234faf879e3fa279fcfaf036e3cfa949c1b103663c8a7f4c1771287247447a80cb081a4a1448e88f501961034046808f02ca250c1ff8f79a1123de40da8fe8a50b02349499285252f3de40d990c2a527023c844928587e64a0e1ff8942a5034a340a6527b80ae02a2133c26504ce1a82936c80b103617a2929d34107da029a91cc5f90bbd48be033824b0dfd479e08390e8a3a7022c27887e0a367035c0708e38a36304e41be51ab81d60c0c05451a5841206928cdc6b50dd5466610180cea32f03d48c7c205019d45fe180915584b20ba28a9d0c722b645f4101842d081945467c280451fe1453620e87c10f861e7c42091d290a3214441e49a3a29a25d423c89a2a29b11ec23a8984a297136426a8f24a28f3aac8eb51438bf6129289cd3030b19446607b80e91e55445601e84d90135443e2c384cc8e5b4a7c396809a832f07c40838196a21b4d1c280510981ba) (q (ReplayFast.packedGroup 6 0x3f5c02088ff063e3fdc884910b07861912884c41701ba0bac196934b0f2d3fde0378fd7063e03740368fa7019a061c7e181eb104e4d5c1bf84131fed230e0378fd711fe187c3188fcd0082092c46182eb04ea1ddc38e82cd22123f9a461c649018e00740548f2b11860be48b9c2cd1fcd230e88588c2a26b00ac00e86a70d4a12346e950e3807a4a8a1afc1d1018e0d7c2848fee86bf05f41af90e2a217483436850e391fe160c29f90e2a1e743cc26084b5232943ce8c284bb2319438e03881d120e643468c8862d896a46221afc1d100de01b40158027003a00a42a185751f2e12d425d90731c1e46748929049219646248cf85610ab2036c0f5848d2002187c31690ff06be1a82839c0c70a114006015801d26993f6e0eb80a49f2f031c03885092321283606692ce83a323fc038806f00da01ac0158027003a00a427e82f103a2382c76f9121208a464c2619389232a28347f5853f0b0605f424685430ac21564863861f0c5a18c40f586a121f60d7e020933304961c6c38e92a70eee054c13b837f06c20d7a506c1d100e20bc40358edf232601b4822806f224213ec27e88ff019a046401f80ff141a1c6c38e8723254e4b249438799074a45f47cb8f7d1fb6062c99081c3035e422c09381f10a5a053c2a185829fb701c40379121018e00748ad831f05420cba7cbc06b00e23b7c01f80cd0052026c41081af036e0bac86382e926424504177915a941b01ac03890f31dbd0746178807100da07447ed905c83a3283427e84fb05e207440c08187098613e406680711f2e40148038fbf0bb6161483990d1002e00140838fb30b364004266934b0fc943460388fbf21a24ccc7e4c2c71f9143460f5806f00e23f4c066871b0e424a9c3b883a5029a088c7f9837f264941ce0668071004e06bc8138f27036606947d95027818e00740534f97941a23fc27e84fb05e207442c1852d030e031c038801d007e03fc7ed90e30f0e3e5c81381af014d409e0378071226a00fc09387450e424ccc0ee910b058245ca3c3c1b70f0d3f6e506939a9f5306947a1cf4320e606d47a74f43836e06c47a14ec38da23a8638a92089d3f00ac00e8e778caa122a506c54303a212fc17884f909fa01c4036802b003a06042ba8a0d091a39da506ca0d0a8612fc038806d1cef4e2c82a8187007e03fc73b90d4941b150c261807100da283482f9007030e00fc07f8e7721c928362a1807100de01b40c38a0d206242bc7e9803f01fe39de97d8828941b061c318862d0d4a187c038806d004e00a45068fa9203a4174813803f0ac2156412593330d421c7439187770f3209dc1b08e77209e0e3c1af4e7780e201b441b82cd20792836352861f0a8601c45068e7705d63a7c038871b0e3a4a9c3bb814f000a005407f82751f9139de0388e770e363a7e99990f31f9139de038806100524a9c0a7800f01fe1f8419182e91fb528360c38071004e00a405e81f703d6434485290e30ac2156438286a106fe103c1e2835e940f1ab437448a1870a0c9c86441d185e201ac0388f03114213e427e80cd0302061c72b8e9503a2259e2a185de83a301ac038806d1cda07ac07f806f1d7203348748327063e3bac0e88ed4914301ac038808b010e3bfc740859b1141246637d920e91d7092c99742f1897212dc27c84fb019a01ac1788a071dce4e6c2a185dd096e12e403581811cbe3c4450388eb030e257a475c1eb0b0a03fc981814f1d0e1d2c2cd87e3117e3c2a178c66905e122be98386d085e312c425c84f909f623fc066806b05e23b7477d88af0bba14742d581810a81235637388c988461042457c06b096201b425c8e6b0b06061c0c085431d264e2c0f580ff029e1d2c3f188af0b0a4c0c73f859b1dee22fe22784cc915f03342ee48a783e2479a450c0cd004e478244dc147031510d60e681a485e300ac00e82f10caa1232178c53d273a12e4353864909f623fc03580290dce10d41f683eb05d20b34163865505e21914368883d23b6226c17d82f51d85226e45f86af0dd22322322c8c311d609bc4fa42f180d63a8c035806f1d3e0bc441f88550da2280432286e914190bc6035802907da0ba475083eb0f3e0bc445392f5115d225e3cf8364886b23fc324853f0a7a10d435386e711aa226c368883d23b6225c35786e91141235606680c7048e14fc47f806b004e007473b83e9034a23540538e3891ab01ac725821f12ce235448c88bd917a1b4273bc0cd018e01ac013801d014a069472444358d4e1b9c06680c700d6009c00e843507ca0f9c05281a510fe392671c8e4b1c6606cc7244e39a73e38e40da8e76a73f06dc0d88e36a73b12e40358ee50aea4e6e06685de8f0f026c3c38126a72f43a42ba8866a7034e2476f48ff8cb223fa8e1c07100d63b7c25b8ee6a30301c40358e5f096e395a307c019000e183a788c07100da01ac73a84b71cd9257e038806b1d3a12dc74a48ff87aa23fc3798f1091ff23fc06683d526be104c4cb88fb128a0ffc2bc85df230123fe1e886f711fe196436c895f140e262c9c0806f2386449a9c9c50d24954e364bb812110f94e2e038938b097212fc7fc538b80e201ac72b84b11ca94e2625c84bf23094dce38d87cf0949470e32091a087771b0c1dd8f70940f01c40358a072386130c7814f1191fe01ac36c895f2702281e25c84b71e211c3e225870e92bf) (ReplayFast.packedGroup 6 0x153c07180ff00de3ae44f3849908d2013425e8fdf0d9620f4129886900c2277c23b846f0a061f3400d44998932193c4f144c980e201ac2a180cd0bbe3c0a24cc6cb0fbe132213bc07100d6280413b8dd51c9a39ac035886709313fae320831f01c21e04254801300324cba433c66b00d612cc4334e4d9baa09dc500807100d63b7c3358e4c9bab09dc500807100d6375476f8edd09623b8a6eaca0104ee37527f1c07100d63a4c74c84b11d293f7e038806b1fbe3bd478084bd1e093f7e72a8efd09623c3a7e9c4b11d793f2672284b11c7d3e8e76984b11db13e861668e8c9cd7060472b4e5f8c061b9a6eac1811ba9396e036806b1cd612c47384e55896e3f226eac06b2716396a433c1811cbd12660c08e5484ef01c4037886704ee44840c08fd284ef3e8402184c110ce09dc06680711ff23ff42f185ff0c0a180c80280db03de37547f58e0b0dce3e8c7ef83e9259e1264215908b03663df27efc027003a15f40a34fa381b63e8a6eac0711baa3ffa7d1c1af0855375606d86030bfe0334038806d030237547d18fdf0dce401c6ea843308463f8c7fb8ff2a00f0b347f1882726ae0dfc2068ff2a00b01c47df8181218d3ffe0c090069ffb41cc7fccfa1097e219c03891910302400a7fbc385104d10ae215936a9fc31c6c9b5409d85f202727e8c6f90c113e860388a0110ce46140c08ff890cf12e4500807110ce434433590f290cf09dc50084b5097212ec7d0806f03023f447ff8ff70aee0b344338fe09ff70b348b54ff7a0e63fea7f7c5cf0f7a1d4a7d0c06d208606047d04a01818e00ac00e8a01091214fc74f8ff7097212ec7f790089fef01ac015801d091214fc06391811cb63fbe2be85089fcf01b403581ef03f2398221cc06f00d63af40718e8a886710e42194e518fc6133a500c0711fae394450090029fbf01bc0388fd3063e0b347f14e51830239427edc7150da13f5e2a890729ca300ac00e8e5109113e7e40087a706d539467eb806b04ee01c4037806d0a7e39447f58f9f1f9e12ec7f886790aea219c7ef4fd780e201ac723853f1ca23fac25c8fee9f8700ac00e853d0911397634f86990add393e38a85309c97087c2f7486789e601840fc854d10ce283606e831f0fc243a438d936c936f094439d49b58c8a44da428c8512609268e0d28e808fb70be495d4499818e00747ed435f8056007435386a5091909de4da849900d609dc1af85f503023b921afc499136a09dc1af87db030215f4258806b1c8e3b723edc49904ee01ac3ed49999346266423b89b686bf392c13bc9b5093209dc25a84bf08d201c41af85f51cb90d7e038818121a109de4da849906be01c4037806d00c200ac00e8e4f0bea17e42f885f71f86036c0c0857d1fae123435286e7141a09dc8c89049211e449425d8087020e467c80090ff0082092c999871b254e1bfc249882884ef00ac00e848d0c3e036c038806f00da009c25c84c3208a465489081eb200243ec020824b26661c7439087770ee209dc112836127693f5e9c491889f9b4bb497e4fc380e206047d3d0cb0972431a7cbd0d50972436272ec1812325393e2be8e4e9ca70b348b64e4f9c8e06048c54e478056007424449b586be23fc4f38e4713c6126c32786af138a1b2c41f87f91c9e12d42ba89b49c9f0d7c4f188ff13ce193c24c806b1c9e06047734e4f893206041af88ff13ce278c32786af0d9620fc3fc8e47093201ac3358ee309623b7429f89b58a7226d2726cee709663b72723c4991c8e39324efc65513bd3936038806b03023b7c9c48f969c971264038806b214d391e24c8e470a7e00ac00e848d00e201ac0c08edf098619548ca4e47893206047cb49cf907e1e7c910449980e201ac015801d0932395c4e790032716130c73b9006940301c40358e570986401c74f938a939f01c424c90050bea41ca461d2530ce912660638499097212ec4619009201626e62fa850891871264461907309723fbc1e782cd1fee3f9a461c499096a44d425c835f00de01b4015801d118617d47d38fd71ff617e42f885f71f86036c0f5857d200212347e686e70c3e010412593330e3a1c843bb877104ee09d4112822906c20bac0d7841707dd230e7fe85518056007429ac57d0911126629a806b00de39341af85770932397c32089e289330d7c03585350aee21a42a1806f1c9a01b47238e51019a01842a8866b1cb613ac0c38e4b01c6228486484991ca51546035806f1c9a0c7c1668e4e84a7095412987108a6b01ac7288535030e392a29ac06b1cba230c035806d0bea396c2be80e3096212dc27585811c8e154424d85348aa301ac0378e4d00da391c0308867139e22843d789d28a6b28044dc89cb0a92154429a87150d95230e035939b1cb90d7e063806b0bc607441af88c30a12396a884c7d5257e47e439b800f029d230e2f1835f00e201ac46190a783023b7a7e4c4b31df127d61638eac918707441af806b03023b8c461866b1dcd230e035835f03a201bc75988ff0966190476e853f1402429c4dc47df8fbe211a3edc1811dc51916193935686bf19140c0835e8c8b074406386450fb612ec2849008903b1e7c1b547db83a2031c0388509200519161af81d111fe19144618649221619544fa85e7103a1f6c31484c4918701c47e4464586be074425a90731ff6230c32282c71f991916324917300de))))) (q (q (q (ReplayFast.packedGroup 6 0x3acc1d2841f1dca17e417888ff13ce132642889ec84a7031c00e850924a61be426486e682f7040c06384b90976094c06d817b233e3d3c867417b84a6036c06e80d3020612e425a867722be45647b7817b217119de33c825301b6034c08184b9018e01c400e90d11c1e3e047d38fc30cee1b9c18793548e8f031c015801d091602a4461861f05d61d1c3bdc77b04e9094e13b803f26d6040c25d84b9018e094c8cf8f4f0859094e38e82530e8209dc08184b900da412407f9287007e03340158027003a1224461852d1f02049c43481af034a423a3a0cfa9085b01ac13b811900da062a20fc1f9066715340a74253820612d425c866b2311040e063807104a6040c6f583332712107a199c25300e237ac08180c706664654261841f9e9e4642199c27700e237ac1298103007e3ea48c880df1fc237ac129827700da01c482280ff02063ea48c880df066617e48c981f909da107c1f88215254e05341bf915300e201bc890806b00c200a4194831f0e810cce1298deb00e209dc081806d208a3ea48c880df00de4484035806100520ccc8c981f909da10b48ad831f03ba1c6c3a0c7e1011202148a08f7d05a60c1c174442d9bd6094c13b806d00e2411407f803f02063ea48c880df0666464c0fc84ed083e0334063842d048e06bc42e814f0a862564296874092b300ac00e848d0cae160a42ec2531bd601c413b803f020601b48228fa92322037c07f874b23f24a1c3908127266614b480090fa883f01b4038904500de448403083a722fa0c9c1c2885d25550cce6f58071020601b48228fa92322192403791210b6e23fc0e889e70666107c1f88385074e241220fc07122b608548be842d12b2107c98486d08667094c13b806d00e237ac822803f02063ea48c885b703a223fc4f380df01fe01bc890821500d60ca418f81dd0e361c7439182d3254e4a1c3cc826b20020e942968129229a0cca7d4c0c71e9f181428448c3818e00ac00e80a7091206bc7f9417b86be031c00e817b1185393617c80989bd7061c081449f893e12fc26091c0893f46e426191ba88df0b0431a446b8982386a081c25304ee01c408190c708de42f42358e4d061e127c0388deb018e130c8708f038fbe1422726c0c7003a02a224fc2cd21c911ae038806d203a03fc03790af007e0184015801d1e9e02140698e4d093e1cac04d82c1214a4ccc125871d0e064a1c235812721aa14b4244449f80e23d3c069849e9c9b01c40d78e4d1e8539ae0fb86449c9b009c06681a488df09dc0388103218e094c066802708de06bc7d4827704a6040c03890c708de06bc03790af03ba1c8c3cc831f01ba031c00e933f014911be038806d203a03fc03790af03ba1c6c38e9287007e049c2968e4721aa130423a846d21ca0b1c8528863245d040e13b8253007e01c4037806d08de39ac7268f03017a07ac0f690452062416c81e84bf098637540ee905520be1c6c38e86d725364a1c723852d024e0054081829f12ae15f44f34f0384a609dc06d803f00e201bc0368ff9232244cc82d917101fe3c0c0ee4ff984a609dc06d803f1baa10aa7f9c52d024d3936735825301b609dc01f807100da3fcc6ea8ff91c9a41127fccff31baa094c2618e6b04ee036c01f8e4d1ff137562f18dd49ff301c403682cd20bd3fce735846f04a609dc038919100da01c482d81eb01fe036c01f936b1e0710ac38d871d0bc64a9c9438829024e150c29683d50b053b560f580ff01b600fc030871b0e3a1c8495387e1250e1dc44148127044a150c29685e30b8223fc2c14e6b804e06bc0668277034a06bc03880c7003a029c7a14e5f8646210a726c1eb085539061fc88509193033420645f383d6036c2154435819a009c21a446f819a01c4036846f03d607b4822904f119211bc0f5806d00e207bc82e8ddd0be641ca237c0c708de142224fc03f269511be129827701b600fc24f846e8fbf17fc72f449fa6961dba237c5e304a609dc06d80cd00e2009c11281af1f5206bc813425380e201ac13b80c7003a370c76f8253030e3a543ef849f1e0217fc23780d51c82494c72f446f8bfe178c03580711b8611bc72f449f8bc601ac038806d1cda07ac07f814f25621dbc3a987bd1b860334063802701c6089423781af036e06c47208e81034e127c2c286e70bee3c0c27685ce8fbf01ac038806d1cda09dc76f8253030e3a540f580ff029e4ac43b790731e02038c6ea8225035e06dc3ef8e409bab17940e847df80d601c40368e6d03d603fc0a787510f321f7c6ea8ec88fbf038c035807100da39b40f580ff029e4ac43b7806f1d7203340138089064643a427c87df04493756063801d014a0bac037807100d63ae41818ed5063e038419749a3836e268a500c0c7003a0c1c05249df8112094438149a381aa026a434c045036a049a433c1270e871d0c3ac454f819a009c0e281a4899300ac00e85af0911094e12984c90afa153a237c06b00e201b473681eb01fe01bc75c80cd00c2219c112876f256220b41d2837f08dd219e066807100d6009c0d787df8362268a3c3c1b7210d153e0358071005600742448ef51fbe19544cc44c984a601ac038802b003a19ac2be84891dea4ab44cc4499808a03543c34253818e1424129446f9dd6108c206425380d601c476f83d500d601c478082771dbe01b473681871d2a13242f284ed0a8e) (ReplayFast.packedGroup 6 0x49c39f92a70eaa107c0cc8f0d0b363a121d2c59b034d0c0e0ee817b04ee040c0638493060613242848187092a1c0c1d280ff0bea15f438389990c061a943ef4603818e007492986028e0f07ac037806b1d6e3b4c77d831f01c2153427990e88c0700ac26984230dc626643018615119216741cb838f0d411c0e07f80c700de01ac00e8db91d163a3418f870320e617d474d81f909e61534874925323651c0e0638f02874b03fc03580610e06112c25983a5018202fc05a84970e821dfc383866b1d391dfe035866b1db51d06035866b1de51c1e06384190efd1c0e07f80c700de01ac0308eb71d263b4c774831f03d6038420c885c8993040c0ee8303092a124c0bd818704ee03fc037806b00c213243a084ef089e0e9475b8e931da63ba418f81eb01c24dba1d2c0ff00de01ac030804d09661c1c7458e9d1d220e943a5870304960b1c74447078966013407f806f00d601843838ed11d623b6c1d2874b0e06092c1638ea28e0f07ac259804d01fe031c037806b00c203843838eb508320c8442ec4970eff08a43b9c5e30a111c1e07081eb01fe01ac030831f0e6e4aac383838504963bcc1638ea68e8301ac77b84b30cd63c2a264c17b0e8213223a3c1eb01c243a23a0c423077a2322301c11900d638e40ed888308ea21fa264c1dd0606031c28485ff0c0615f4373806b0d4a26646e04495886a031c035850910c615f43ef886508ea370221ac087010a0224066806b004e00a41988e371c760ba41f681a48663031c00e925286070774081806b0e820c0c04280871f9210d474284b11cfd0c0e08181dd060601ac2498fa3063e05ec0c38fe301c207ac7ef827701fe018424a833100d6018477c844b009a13223a0c10303ba0c0c03584931f460c7c0bd81871fc603840f5827701fe01841988ef9089601343a08747092e125411189df0e0606bc0db8ecd04963f245008eac8e8f01ac043885f1d0a1bec1dc92f308851d06066806b082e10642088eee89931c0c12589f4892b1d2c24a932a8663040c0ee830300d6124c7d1831f02f6061c7f180e103d609dc07f802709623754198841708323ba42648225035e06c48d28e7e86630c7c07081eb00d6018401482290ee6125c3cc808906623b1c17582e8899307ac07f806b00c21dbc24b92b1010e20b473f837f21610e0e07f90e90fc2150c39f8382892f1dbc3b592b10fc2125624b814e892707740bd8673059a3f7a181c06f00d63f4c75b41dd82f6061c0818277096a12ec18184950926094c86e81dd059a42ea0eec06f04a642b407f80c703ba1c6c953841f1372436a249c4950606040c25a817b030e01bc2498fd72159124e1818fd7092a040c25d84b504ee00fc0bd818701fe018486e8f4d01a6124c16390a2892b0c0c08184bb096a09dc0bd80c700c212543a0850901b600fc07f802b003a178c2fa857d0e8e12240f580ff09924ac43b78225036e3e4c1668f728e8f036c12992fb0993107c72991be84a70d7c129449581b60c0c08184b504ee00fc07f806f20e617d42be84950992107c6fc82532261132606d92fa892b17d42f181eb04ee03fc081806f1c8e3d8489881b72402107a1c1c677024d0c0e0818277007e05ec0c38303092a036c1c184c926d612e425a806f0efe44ba264c0db096a12e401f80610e821d1c264936b1ff61dfe01f80ff0e3a4a1c46144c9897612e425a803f01fe46f426491108e8f01843a084b909760b1c16091788e8307ac06d80ff03ba0c7c38d92dd254e4a6c414849b092e1dfa1c1c4b909761d041c182c71f390e0e25d84b900de0e0c163913a870709ac06d803f07051d0606d84bb097200fc07f806f00c21d1c3a0913b092644423a3c0db097203347ac93330e364a9c20f882912ce3e6a3a0c6d701b600fc07f81b726d61c6c38e92a7250e20a409385430cef14b42c14383a6d606dc04281eb01b600fc07f80610e361c743908ed5254e4a1c3b8831f064e20b40928223070645da249c0850925125625a84b9097600fc07f807100de01847cb90b321d619dc7a9808501a60b1c8548493849612549998493220519de33b82c7215119de03790b3007e13261258746892b092c04280d326661c6c953929b245e053c24a80bd26f112b6368850f1c9d0c0e2be85e3096a12e425d8187095a132418182cd23790c0e25c84bb018e01bc00e82cd227643ac33b81af036e3e7482c80a5058247141819111011613bc72f91568cef07ac06d803f0855132601f80c700de00ac00e90c122f245ac88d80db03d61234800861f21f24ccc125842b0e3a06bc0db87771eee4b3413a44ad879e037425d84b9007e061c07f806f26d61c6c95384ad227643ac1d28827236a0dfc46444ad8afa061c16380dd007e4dac38d929b254e03fc0378e47097212d489790d9220e0c7c414824b09364de2216c2150bdd0bc6256874a82f701ac0bd827700da39a407f87411dc6040c27584b11dba0bc40fc854d09923b3c33b874b250e10b48e18dbf00560074244848b0a5a14f431883631d4a012c09381af0afa47ba264c06b00da39a40378eb30056007418f80e5272e1222178c42d02f601ac08187411dc612dc037806d1dca17e417888ff13ce217448283a707e2132242ec8ff13ce01ac0368e6900de3acc1c284c88cef10b40bd806b02061d0477184b704ee01b473480ff00de)) (q (ReplayFast.packedGroup 6 0xffc6fc429b88ea13ec14d8538942b04844368a149d7709ac1b2446588ca115c75bc6550c653ac60908eada48614da753c3370cf93a9623d92089d470d2497c4e9f90ea3a0c4934e9b9d0639643014e9982423f0274bd2fd06ce0d245f149d787ca275a50aca150d9d3a4e92b86d09d2317a490586ca9d1b170c6c1481f8d5a207a745c3f3228d3a2608189969d0b040c4c849458206251273fc21f1ce70ffc8a3493992721f02734d3270d9d399e19b831a9ccb1ae41ff86ea9cc708ac0674e61831a078a72fc8590dd1396e0908e4e9cab488c8b44e5387f24c1490d91689c9f4bf492b93049c9b119422b86329c8b48943754e3b840e043c0d34e398d9e21fe41f879f0ff221fa71bc5eb0a6538d697c86d09bf31e849104deb8cae257a6eac23107a611026afc5bd0b86357a50ac81d107d280629885530962179a4fac5270d4127b684c842093cf108498486cc938b14344e249e59bfa488c97a49e387f2323a4efc5c307f2087c83e49d7866a0c6a4e7d3092451271635892709377273c8eb49a383fe033a415c6ad1055267e1dc83a693330fe496c4967820623624afc2870c7125661438634920704844814905820621f2481cf9f0a7123ae081897691ab087c0dc48d38caa18d2464c1ff048d230e98a86ea9107195431c487fa48614ca434c0df2651219635c9094886f035421b4389841e0e220b6c1f302d90956070825483bb03540ee400981be0022431c90311a509ce1938272892b1ac424a4435811a10d204ec0470139217e25d8e548a371a9c28d485d81b2459241cc205247113de06c84f6906f038c41c482f81c220da416c03d105d0a8627482a084ef082c13b482184160e923c3c3eb13ad1dfe02289a28e831bec501471987c626ea38bc3eb13c91c561ff92328e0f03b4929470380ca20b2380c0d310411a4609a90b68c1f24cc301c087011237f22abc55f2751154638a91d88a97183c151454581ba13f229ac69f075913f63078700899308442ee449780b2051a24ac50d0aad124e35d86b10d6e36ca21ccb9519fa048453b443580d6039c067442ba522054a211c24b064e0a7a1e6c0e7258d0d7e5098a1908f628521a9c51d0b410cc635692770dd10b1e9d4915a8543113426a84cc84ef166c2ee42538de60f3436c41d18b620fb47d2417b84ae0aaa081c06d00d607440bd810304a609dc15081871cc10a8603680c7097214240c3902084ef094c0e8817b020609dc16380db097612e401f806d018e01bc015801d0a120e0c81a90650916187c31882cd2056410412593330e3a4b243bb825504ea0a8479b42c780d607440368253020641cc1c18e711d3e3c4212ac1b71c99094e0e8817b020609dc21c8255096a094c3ef806d06be376a129c4bb0bea1814066806f00da094c05e80b106a607b40f7906720a640dc1638423081a0cc48164353816202f403680cd00de404c8129023058e07ec808901908461034198c37f0e09094e25d84b5007e17d4302806d00de0184198901b202640948118253059a13cc7989015010a034c18f92a2866312d419880c700da007492985511e650cc606d803f0bc606dc2154255887201b403581d11b6e1f7c19884351c6a01b403581d10872040c0bd86050bea39cc7f384f31cc2178c13b804501aa06dc2498e7500d60744036806f1cca040c32084f304aa398c47586731ccd095603581d100da01bc73281030c8213cc0bd80610582399c7f5831f265e152c2a28739109a0d4c12a868b0ee21c5c11384190719124e035806d00de399403082cd1cce0c7c99592c91c9a0b1c731446f8e561de413a4439820607442a8838380da396c25a84b920ad0c3e348868d0add070e0e180a68607143c298429b8ff2206c2f742298e321ba20eec0450f0d0746081827702f60774181846f053612dc27584f5030e01bc03581d108723a2c75d8ec11baa022c11482cd1d6108a6035806f030e3a2c0f580ff004e08a40a790e925620c843b78eb5044a06bc0d891a51cf108a67e1806b00de061c745835f019a150c2a68ebf04520c8475a85df0bee2352114c1eb01fe01bc0358061092e4aac114837f082e10644648eb483a30c0c015801d0a6a0c0c0e885751c8d0746081827702f60774181846f053613ac0c380ff00d60c3c74b895f01160e0c0e884fd03f21534874831f1f410e0e24a8102861f09dc081817b03ba0c0c237829b1baa1252171c7750f9a140a14dc18701fe01bc0358061005600741718085008a3f5c7838ebd1d3213bc22781eb036e0354244852d0afa15fc09383830e7e4a9c37f829b10590b8e7eb818701fe01bc0358f071d7a3a6472284ef089e07ac2498ed905c6053c3a987d9095219041668f0e85c701ac2a1854d1e1a4e6c7e1818700d63a640f5806f1d7a0d7c06680290bee1b9c219830f077a0ba42068ecd05c63bba249c1eb00d63c1c277808b00de3af407f806101c20c7c3a384972556150c2a6837f070a3c34777939b0bc608a420b88c888df0c0c0ee817b030e09dc07f81030232031c037806b005600747eb848909a614b429e857d0aea132475e8e9903d611bc76c8493063e038472280a9014e0fb40ef859b1e1a13cc2a6939688df0074181802b091618540bd82cd08dd132608184c9133e266c2a681d0899313ec24ac9c50936278a249c0450b0a03fc74c81eb036e) (q (ReplayFast.packedGroup 6 0x4512854c5ad2151228603388a0a5570194955523183d248c2884c06522114b3e0f591bea28712fc02180769053002425c91f91052005c0029142914f021c45349ed93da4bf24e6c3e913994b3628981910b194b1e09092fca5530fa4373529180b61222909d21325f93aae75586cca03b40748c544658b7a48ca1bdc65508ca0fac14591530c6a1a740c0837aa513023c04985a493eb404c4fa527787f21e82938c6970d32045a48cc6a51231119632a846522b30a1c70b513d81ce02a2241c617090618ca878c6390c6a185c24444658caa4ab4937853b24de3f8c87892770caa1be433e93410a0e1a942d989190c3218548a6863508ca49c4135913ca1e349bc7f192770caa186487886df0cfa44c430a914d0e0e41cc07b863323d6471429f81a103b543c6352926f0b6624647e490f09fc712147f150f18b66195430a86330c6a120c242826b04fe43c428e913d007214fc8ac527b8d3a1a541d54269855209a293bc343068249bc2d986550c2a18cc31a848524f609ac13f90f122ee1474938913d92ce25140818e89227a247a938c16f0b664714067853f2152068410281daa4df1954768526388220eaa8ced2990e393b4630a8f951da13026108841095af2b5c3338c089f9316cc09b8fc88a4b467467344678a4a119a804c6c520113646095937c8927124c6c84e4587f2391497a51458ba62262880d1011f0a0bcc8a2525797aa193c5cb525585da106a929c6830dd9490e1769168a27b0fe44cc92f5031a1e742d091db0b6e1bba878c46522ed3b468bb8ed090c7218c89e8f6705f243c28e2c09323892b3e1ff83f9159d48e61fc83dca45b404c91150a9834242a2911c523255148360648508a4170fc43d751e7969e199c6ae485d809221728e2c4570071470e2db88509da318548a68023006e3b428dfc0ff029d119623284d2a37716f419851b988c6134a3d0c7a106c946ce06485e082c305841d6501f8d72407a8cecc9707e630ea8c5c3f90839460691292f4a2ef18543308259229945ce1aa92a8a2e3067c2d051318a1219f286cd0d922612f661fc8bd8a2db00fc03b43898712062a8b5ccc507f231d28b2c4b709863b7a8afc5590ac209724fac6c513e945660d08feaa2a718d434e8374a29b0ba43305139826200e289bc35706b200e2809c35b202542be03790aea26b015c9a050cd8a4642f2809c35d0071338e356901299271ba437786b519260fe467142298d5a08a2506c06714193b968938ee522c2412c41390cca263312c2038bf687530eb489883a89ac313ec2f74d5f9abe3582899c3f90dda4c541ef5131841a1042115c19f0456077a897c6c50a4e0d74350511b8a26172c92551078b623e920f1c1e503c608ac8f051038d8a498a87fcc7725ea2eca87dc15d074d43e609a837ca1e71a7c1d450e5a0a2160a461c3f911860f7a86ec3f907b535866b085cb1acd436e620840717d943661ff83f917cd43560b09046a1a31eb442b50cb840a177a731c2351cc543261018410a18307840be81e2a17b16b42cf50bba5ea0fe472a50b78c2a42dc4ac50b991f24c1285bc3ed050e19b418950078b7a401a857c06d019a10441d350ad81420782854c52b0b4136463578d90a14f16c48ff50a585520eb2851c4d510d142667f086caa12b0f0c7c8508fa0920dd282cc6b720b21ba2845d3490dd5421e35b85cb0a2644e4374507d8cca2cea83cc6631635419e3318b9c95831994560505d8cc62c921a2c6fb068a111a82cd2ff0aa9415e3fc900aa0ab1bec977481fa5ee207c42b504984fa0a2401c5045879e3e427fec6c51ff9410e98784fea0833b645fb503d8f921c9a79bc6b31e6d40de2f58536a06b11ec23c8cee8f971ce43e585ce902f1adc28985cb22721bb235fc3490d7e205a818c18d03bd40b683c86eca057183441850278b7a4e1a811c715244a3b62810c4790605407684c8366a03701c406750198b7217a249cc50d1271060e0c184aaa02b0b0c31a5013a3be1b3a808c3c90f0d402e42a8f32a0131494350500788ea13ec91683029e671adc799500587aa1b62800c6b51a113ffe23a92089ffb0ef49314ff98d663fe27fdc4751ff349bc1814ff3a41a1b3a7f5c1df03c603a40544fe7804600dc24449318a1e24c27f1c655051a18e27f0c6ad0d661abc61c4fd7826e15027e9c20303bd3f26047808d03c53f0e093928904493f0635689289f534d4c3754fa78b96281a7d1c5c306613e8613592d09d273a4c1b54e8d8b7a3a327cfc3ff25ed3e6e27d85e693cf087c4f34f978b96361a7c9d3070d9d186630c827f0c693e0665c8097160d3dde35686af1ab53dce2ba8d8a9edf087c7dd4f618b56147402e80590a811c4e38986cc9eb348349824f538cc62e627a7c4790a613cde1a4883124a937e610f8df8909f213c29c4f338b861ba23fac49b0c9e1fd275bc4691d6d1fd636788450fea191a798c3490d7a1c42788c3430cf93c3632a867c9403204c40387ff0d6e2802785c6b70b861c5442a885710b21fe44028813140314342e18a009e0f182c13586349c6f143471b92209d473a8c8eb4efb8de63bea781c343019d3bee36186591df30efc36c4ef780aa02b276dc26f1db30d241b24ed586523b4e27a867c9da3122431b4ecf80aa029a75dc3491d753b3619483129d8f192c9574ebf824238e64368e389bf3) (ReplayFast.packedGroup 6 0x286e542866714354f2e3598eaaa79302440498660a663014499853c78cc633d29e2c6631ab14f0e3318ceaa77f44a4826838523054ee61f991d108363b3616e8ecca76f028418d418f8d4e0fb40c753b58abe1d729d9c023277d4ec602980ac9df3064496c49f593ea00e2361c6c31df135062d885ad1a814ebe1a68366844f179411353ad863a1ce294ed29d26654c9e3539326a75716f45034099836e011406a80990cce1dfa7e1c0ff03d63f0a89ec04f22794e7e02a9340a42b48242869214a73b101c1a883da9e934e7c9ce8f48a74f042408685a0a74b16cc2a053a18766066a9cfc1b71e913ce60db81b11e7148ee8be864122390a9619382a4a1e71a5c8794c4999ca31242038bf4a0e3034c03b4fb7a3a20fcc91d4f4da6923eea7a0cf41036a06c47a64f419e8206dc8384fb39f663c9a7d5cfab1e353ece7df81b31f653eae7d581b31f6d3d267a481b11e794e760da906ca70f27e4463826f11dd11be02382f908de02729abc04100ed4d56018848aa6a7041c0a7534d820e066299cc3e703c14c1e2cd91eaa0770edc81d426784ce0ba294ed33906591e060108780a4630d441ee51ed87420e6421e51418112021c79d4781806a122a253d121070a45f200cc781094e004c00c873aa2030f9419a8312a0df0f941e790549efb04f41be45518aa248227b8c05d26fe0a5a540c23707ce4112500ca0115022c8a72fc4e90a0128061ea8a010afe2c5a500ca010b022c72500c6490de61b643608b190d562c942e18b091402397a202c3cb05163dc41ba86df080a18d27b8c69d0c69294e1e48a52964344dc01c812d06ed2a06590864f1611294e145861923da18d41bc845b00b604b401c4a17a53a1bb2449c81b08423b542f747a38462102c21e44c787c641ba163ca53098e2aa453282c7107e1e7c1c6826b05164c1a2a3c4d10b3d131e3318a80858f0b1c3248659260a2ab2163c2c7071a2aa41a09231098e29d43268aaa898f285c9828aad07a248bc16d92e522010e3632a8e16858f48c455582c7155a4c143278a74858f0d0437d8aab04d6285c1e886591df63dc433e8a410d2a1b0427a8a95071a2aa41458633145a11a489a91e9069229d41b2849b0f460b1c7be87dd05de131c8a0807300fa0b621c6c6b50c1a224c1f18a53145a0d2c20392f50f3a476c3d487110de2151c1c65307a5ea28b2918c3e5066a48c45548893155a3b1c5554893912626041e886f7087e111c10186590e9a19f2917c3d1245d48c619a83e5050e0c4c9188aad260a49f63248e16a4630f4432b922f877601f416a512d87624922837c3b10335414e1f2833b0df6110a825c05d23893a8675092409f83161c83d4545863e1512778c6b920de48ca772c1ff0349074e0ea81d29d13018c93e479b81ca0cbc28087cd0f35274e01f81010362036c0cc919d00ed25d6079806b22b925b6277844f094910c608081e90331109e21884270dcd254607989b8925703b4053802509a524069ce87c0916716ac1a9474590e64bf233bd30723b117b63588fcc8aab4e1c9a985550bda0ef49cf45eda6a64e1c2aa898123b220f48ed8e891f3e0f3c4a245559302476441e91db020603342ef85ed0aaa265a2f6c9810206265c8ec883d23b6040c037806d25ee0fc41d388fa8aab01bc2e192f72096449a28bc34b1f810ff63d987c12315018603083fd11fe3a121fec06113023a14360935680c322cc4a280611302040c1fe934d132d0ff64b383fd0b5616b408189051d7e25da1fec6ab12ce1b3c41f87b3020601842db86970b4206341fe891f09470fcc9c543fd93021aac367883f0f66040c4ba88fb0d8a0ff49c5892a87fb1b149aa89d280c322cc06689510a8601842ef83fd045225b21fec37f0d561b3c42487c700de01b403583fd083a106c10a83291dca0e5c8968ef1104e414a1fec06f00da0fc40a5c3bd074d01864c086ab0d9e211c40993a1247a25442a1883d10061ea441f879f02061b244b388fb131621841a48ed91252128c0a583fd0cee01821fec8490f8e211c40982210bda07f60728420829708640a583fd246207f2251c0ff0a2e1552030c04b020601c4037806b00c2049c39f87450e4201dc25185531d72145491744a38946128448053a1916625124a8c8b3128a254435586cf107a476c08188fb0e2a265a4a8c8b30d8a274c4a8926b26ab0fe449549d38d8a274a459c8b326aa08a4744539f820623ea9cec7b327154e6e0c8931ca72f0484910538d8b5a483a9c5c34b07b922ce4c088b326ad4e1e081897aa6df14342a9504b80da0e1482552df81b6088c96f8076a6db06349755357820626129aac8b326a726040818e8511fe26164bd89758b86265a459c8b30d823a12459c9850206265c4c0868d018e14244ba866711660f9437d833b0cfa1b9c32485ab06624d362de897ca67f4c1c93049858d822614742502b824214e24c2c9670d8a040c47d86ab0d9e20fc3cf810306924cfc9a6935326aa25dc1bd850f205626129aac10312f94d4e1f3868d0b5a3dd29a6c103271a488299fc103131526060818980a65f01bc036869d0d2a0eb2994c34b0e214c9e2d586e6a64b0d441f9838aa64309ac16e8312a5df029c18d52ed876a0dda6eac6f71ba909560228254801313ac00450f987d643e284ac3e3212910d61088434813b035c04e51458b52)))) (q (q (ReplayFast.packedGroup 6 0x219e00b84a487a70fe41ff8be080c323a403085f507a51d5e1ff8bd88e2f306c63b83f3198d127e3338b1487a71b0490685de80c3160424f92ad00c216dc2bc88390bbe08442bf83d289871adc80043d38de61b6436183d30d6a1ba442a87f90e2e33ec68284c324111c5e35a86e910aa1fe438b875720a637541f183e710be33f46838439249d217e332866316111d5e64e8c9919463a9464d47178d6a1ba442c881310aa48f438b43d399fe0f4c679847b1a391c5e35a86e910ae216494787f90d6a1c5c6788cfd1a0e138490447178c1a4f0c9ea850d0ff220c4298834708f633ac5378bfb0e2e1afc5c546d999ee198c69044c3a06a345224fc6f30cfa15fc3ab898487a7345c6848d2319fe0e0e28690570a610186379867d0986264c2bf90d7093e217c4cd84b70976018436a8ee280c31bcc86b849f00c2084442f899b097612dc777867d09860e0c75e8641070a1b644338c3912260f4c5fa491387f22f92433c6f30d850186379867d0986244c0308f0290bf217c86b849f10ce12ec25b8e7090cf217c86b849f10ce12e473a485f8986244c030820f0ac6217c067499b80c21bcc33e90d7093e130c48988670972266c779834322b9266e37990d7093e219c25c867d13360e1476082b51dcd266e86b849f10ce12e477380610de619f486b849f0986244c8cb886709723a740f580e309d60d0c15a80cf1d82082c7438327010e20d424d884c90cf0184379867d0986244c8cb8f0f21d6036c8cf8867019e4574107820b236a419484f899b0582444402092ca933719f41c282b52275219e3798f1090bf46cc4cd85de8987435c24f84c310be219c8de84b51e1d219e25c84b11df9130e379867d21ae127c16584c3233e12c48c644c3896612dc8c4449f89860184379867d10ce3c1424f891313563c0a489c01f0062250c489848c9357130c8e088671e0a037c379867d03ce083c108905f235e465415a89b490cf130c379867d05964652261c6f30cfa130c43389938586385c2bf848690cf06248c284bd232114f62c085790bb1130e03086f30cfa00ec8cb84c31e023a5425e8ef50a7a219c2bd8edf0582385c243486781c617642b983831d72264c27491eb1dfd14f6379867d00c2465c74a8585133614f475c82ad07063aa429685730a7e177c72b81e7041e082c0258e6d1d02041c0d888670331266e379867d00c2175478147578cb6269229ec6f30cfa01848cb8e950a7a1d5c1058f028eaf3a044cd865b0cbe3b2412889a50ae614fc2ef8e57042204040d887571dd526967ca84869337169434b9004932717742ec84c9041e082c2a18eeb1cda20d474044c38de619f4351849f09861b9c29ec53d12fa26162438e1722fe3b5a4bec59323d5130e03086f30cfa00ec8cb84c321c2127c372858112fa14b42b9853f0a76177c2ec9003041e0844105803f20b646b42d2909701fe197c0d8914f024e45d439f497d890e1bcc33e8e17058246421c1c2ad1c2e1b0c155802326fd01862c08071005600744c088ff12fa1b04030898520e610142458fdf093e264c2a683829327272c4cd84fb139211dc32691bc92fb23fc2db898100e201b40818997130a16f42b7852312f9226e10f925e8077250c01d889b1312193c4f948c7803e00bc14b83d9118d263e2be824692d704840df4963a3ae486c8e8487b811a024443d491d811a02448b743d9803e00bc1ec48c787da157244dc03b0ca2192c4c7448f9e9a1c521ecc337052d00ee01d803123f90f2e34d93c88767024c048808f0b4e1a6c33042f385e60bbc7e3403b87b200ec1d98355139a3bec4ee403b87b20f2c1e483d9005e0aac01d80730c920b5c1458283118d0f2e32483cb27cd0f6601d889b123a0cdc24783d892770ef416c491d928600ec44d88c7934a231a44dc0731df619249ee83d502d227ac06580c5011a00b400f808f0db216042bf86dd0dbe4304123889a922f0d2c80e4913819605bc2bd85730bb5243e0da8f4691eb06cc3d048638f3e3b6231fcf431f6500ee4a1803a891f02340488916807700bc01d848f27d2244c50282ab11ea243c9ee896b10c60234048923b058a18fa487c0cb27ba103247ad3e9140a00bc15580cb12260d04165896b10c6103491d486387e624fa31fc31510c6231a2c4c5df0b521692247cefb07b327e44c98a04807700ec1ec8efb14090f6601d93e50c7e18ec47a8efb07b2221c33288c687b3283c49f80cb012600c400f8091011e10444b583f91d8a3bb473e919b07b22154418858913b605bc4df848f135611ec77448f59df627e201dd3e511ea1904505890f0d7200bc15580cb012602340418091011e00ec277841527ba258c49d83ff211638f473e8ec503d2035419189b691eb00bc15580cb0122023c7578e79082a3ad49ee83d7123a4a0c47a53ef836608929f6c3e51bd923a61ea88e8a7cb4f949f693e987aa4fa29f6c9f9132719344c953eb8a46169a9f4c64927cf27ac47453e5940a0f5476f53e3850643e29f0c3e905060c4a845c3f92116462a9efc3f91202462a9eccdcb27b238ba9eec88711494f6e1218582a7b312e4713489781fe07e40a74687904a225c343862aa3eb166c8fa53d781be037470142a384960a8a95bc6b3256e3b629eac66319d10b1e1638aaea7a733ec0908a74a7a3037c8a153cf89b221a29e6c2432089) (ReplayFast.packedGroup 6 0x397c789808703e203f419c92aa914f47e4390807a914300d48fe483580ee001c14f47979f663c6a2f0c385053d10ae78a81e908551726013802d002a0344067442b82e23c5a19cc03306720aac19c8fb31e3e0c8482b43fb8a864ea479343399e360c7c78f8015005a0c9c7918027019e0c8c78e803305d20ce420842a5a68e3ad2130c1ef0bc1067688484a480330e1421582a4802b09840ce80191e56005479384bf1d51067600c8f2b033a13a479484ed1e5a00549da8f26833b0674130ce811c6506760ce8f1700323cac13083fb1e5a083699a872503ff1f3441b41e78f9a13fa0cec0191e560984106819d1e36079c0c281ff040638cc78a8f23010e0c9c9b1426181be038c130420d841a38cc0c28f17002a3c9c00c8f2b033a3c6c8fe84af20c6115422f85431e52022c8a5815b1e262284791820904223c542d38f2d0b0e33b2106c0151e4e079c2e491fd20c611547948f25011608322e4c19d1e360c9c14e8f231f8e416a1ccc08901160e6478e420d80863a2200ac0191e56005478982011e2e038c1038f15010e079c0ce8f1b00ce08347918327041e3cb42e48e33097217822e4c0151d890cce25890f6802b006479584eb033a3c6c0f383331e2e038c00a854d1e5a08441058f231e2a44141938385010e4aaa00ac0191e560ccc78b80e309d6005479182091e2a229c0ce8f1b063e3c7c00c8f2b06663c5c27580e31052172200ac0191e560ccc78b84eb01c620a4719819d1e360c9c00a86411d910cce00c8f2b09d6067478d818503fe08141018e331e2a3cb479180df0a9a20d200cc3331e3e00642e4ceb91c650cce0ce80191c660ccc73c832903120b52199c01904e70b4471940199cfa067478d801901b63c5c10081ff04063c4c78a8f23070a3a9413991f9000e1c8481a40198b92067478d81e70f2e3c9c32084bb00320c9c79183331f8f4a3499a4797a0c63ca41fd8f2d0f2e4bc4754d1e91e491e5e0ce8f1b00ce079c38d91d3063e19cc78f45c9816a0fec79684f309e20cb479343fb833a3c6c0f3820f04223c4c3228f228733197c794432da0c63ca20ced003033a0aee07080dd04c33aa478b419d9e420aec1308f23064238cc82f87230f32407479692dd00c60e641578f19207e1d5495387971e2e06747e3832c84c340fc953839903ce08341048f13220a053c13082aa833b079c10081ff04063a947898f15220a3c8c1fd83f3029e021c0ce85c90e6d0cce0f3820d04120844789910506663cb281fc71b207e417e801839901ba4ccc82ec17b1e310e667388398a06b01ec26084bb1e4a40068f48f2687333c641cc90029d4b08040ff900087333a94719804106fe03749b5871b254e416c79083991e264b2c81a505b841a0824800d0011e25415e1c98f22a03b0844102901ca07f3a9471950359e2a07fc80ec7971e2d400e7d98f1ea0031e2478a4fdf9ce23c6494e8fc785da3ee603e8f1c8f2f38cc06d8f231f663c7c41787971ce24b749998f189f670ad47904f4da7523c927a3c0df1d11098612f8f1d04ae3c642a18037005e00a42558f270a9a3cb48ae821104c220e477680fa9e8708340b1454b897619042a54f1181ea44aa787c4e9089a133a752c2bb1e410a9e1668f2082ab157c41c401583ee01941c281550e6e4b6c9708015054d0556007801102a9210e2af8f2c8e0b0c747524569a51601da130c0f11c66010407a8f1701f23cac06881eb0e0a3c6c13084e909d615a47948f2705561d741bf854326764daa130c0d101e238cc07a8f170e0a3c6c0f58041011237347878f2704c20aac1bf936b10861c6c19292a71e46054c1ce83a30a86060a787c0f51e2e03c471980f91e56034406484b9105215349ab85431e5a1c943e6935d0bbd098606880f11c6603d478b87051e36098413180371b9a159425545699b9a13a427584ed1e523c9c79685690eb91c160f583230e0a19141bf8f059e423c0628c8f228c0300cc1c982aa8bc313b430045898422197c2c485e09dff01ac07880ce9dfb06bc0d24ef583da0c843f04eed8bea177a76fd2e921cd3b261688f2e9d8b05d47894ec181de44647198eaf00823af24bac4f312ea3cb275ec0df00ed3ae61658f209d6b03942824eaf89723aa60c28e329d4b0bb41974e9d83063c9a1c9c3931e413a563ae8f26936f02244db4e87a1623c52740c1891e4139f63358f2e92eb13bc2758f291e56024c4ba4e79858a3c8273ace5f1e2539c61578f209cdb0af47904e5f82ee3c82168c2d11e41395e7f6938a9c7b0fb41744dd587da02840f24d17868619f407982da9a0b198c5d34cfb8cca4172675cbd31af238e46d84c95866e4f82624c9e319bd306e66083f918e12b862b58ae10cca2c1a5facc49192a0fcc61c4b07986e33841f98c9095c31994568cacf17e6101c6234acf87fe0fe45f1491398920ffc48945658aca156c350456b8ad62b445708407160d15ae5678adf07e62bca2b4c5690ad649ca5f2c17b05b5149686c852497b3475c61b4a0f97e2101c622422381b6088a502ccc514d604845c349f38cc62c8a4eec4ed0a0127362d6917093973d247dc49c9877a40fa4dfc0df26460f624dac0e1258926ae0bb8dbe9217034c485499b80a6051a4c9c05b028d0f6626a8e5e86330f6418c451183e247e494f8771029e14440cc4985a61e1402474d0e92212)) (q (ReplayFast.packedGroup 6 0x38cc03180bf01a24a8c7918e5f1e26000c00880751e32088c38d929b0bc239c478d4223817e0344740936b1c6501d60458f29001e397c7898f23017e01d478b82231e360e142118783253647e438d930d1d82150c74a4223838e02247dc40759d0238cc0438f15000600b400a8efd00e9071e72f8f131e4607dc05f80d1018e3a04719802d06fe071c78d82230112022c0078f1d1e52097c1518f2520960aec78c432d8bf247d215dc14d251a4cca151c223001e000c1bf8e5f1e2607dc05f80d11d0238cc1518f1f01f23cac25f928100ed0a8e11180871e2a022478e800f06fe397c78980bf1d0238cc01680150546446478b84191dfa4c4a151c0bf01a20a8c3918799065e0bac3be42a39d024f44719422386fe397c78981f7017e03447408e3300c61f8439b871b0ed64ac411182a327a23c92111ce5f1e2607dc05f8e811c6600b400a8f2b223203e478b8f1f0f12106478a8efd04450a8e72f8f1303ee3a047198063017e03443f0871b018e03140168dcd09ea3ecc07d8f2107220e6c14f8f191d82400214fc2571dbd071e72f8f131e4607dc05f80d11d02191471940bf817e3c9c0e3829f1e2607dc79181f11e2a023c03881f922ba3cb214fc2bb0a8a3cac05f8f2705461cec78d831f1d0238cc016801502c60dfc196871b25360a7c003875d27523ca42048f24865b0aec2a28f2b017e3c9c7408e3327a23d3215dc1c7017e3c9c15d8f1303f2210a15dc0bf0ace3c9a0e3c5451e56071c05f8f2705461cec78d831f1d0238cc15d83391e4a010c25f8e8901160cb219cc0bf1e4e115405f83388a8b02fc79380710c0113f60f58f16838f02fc7938071002a071c79684f1256a3ca20e3c0bf21ae3c9a05fc1c7017e397c27e41c78e763c6c0e38f2b0a8a3a0471982a3063e0aec32e8e7c8a8b190473e44fd9e26071c79582a30e763c6c7408e331cfa190425d83c70a8a1c2479680b5085717f428441c785461cec78d831f1d0238cc15d8015097213ac27e86411e5e10ac78e8091019e01b478981c710c21e5a215c73b1e363a0471982a3063e13ac15d84b909fa190479787511e461eec0e38f13268a023c21541c7805a00546e681f103f207ac78a8f2d1e2e023c06786690a9e1b9c0e38595034d1eee39d8f1b011213ac7408e3309720a8c18f82bb0f2f018c95047518e763c6c04484eb1d0238cc25c82a3063e0aec03192a103ee39d2300c6011cf91cee03780151cda3cbc01d80ce8ad3010c20442a385463c7a153c4b91d790a8e15182a6881312fc4df42a38f2e0a8c01d80150c82406c79342a38c0201b40378f131e360a8c48683851e090a8e3008e811c6601c479384bb00de3c6c204837f05463c641608f2085470a8c02085688cbb12ec27e46018076005406745c9877a10f2153c2a71e5d102606d8f17030e3c82168d1a505d238f418d427383de474a05acf171c6602d405f80c105a201bc1398f1b1e3e3c842048f230a320dfc3c24409816a02fc03783998c8a3c6a168c399002a4ddc16843998062024c79484ef067347f47934273802a01bc1398f1a85a33c5c7198f1f002a0b4478d83391e4617243eb837f1e2e106405f80151b9a177c2ee83990a863c540a987510f76102478e865d24460e4479045c99e46106471980b501823f7a1ccc0150732177a19ccf171c660b4419c8f1a873309dc79484ef0abe3c9a19cc01507261052168c01504e7209c7fb837f082a3c8a016c8a11e4e0b4478a802d09e613bc2758f2d1e523cac2fa8276805b0b4478a8e5f1e260ce407e8027005a00544ba8f2d04e60e6406785c91e5644649c18f170e8e3c7a2e4c3990b9209cc72f8f13067203f43008f1703d643a2300c5c911423c9c0c28eaf1c6618043ec8725266918064508f271d5e25d4796827305a23c5401a896d1d4909ce2e48e5f1e26150c4ba8f2d1d720e6472f8f130c023c6c426837f106a3c8c4508f2700ca0ce439b92dd04e6180478d82d11e2a397c7898065067200cc4db873b1e3a092c17490b11e3245fc175841724fe3c7a139c64109364cd41398f2e909b397c789833901fa0e64955483591423c9c72f8f130c023c6c0328339070a0e6439b92dd25c22134320849b1e5e108c41a8ced1e31213619c8601109a3c6a676c2c91c65180672f8f13067203f401985c919da0e64155837f25b607dc3008f2299db397c789854312ea3cb42e4833901fa00cc7548ced1d7307ac41c8f169d5325d479682d11e2a00d40458ea59e5239e62cd84d299db4aac1bf82aa92eb0e642e48e5f1e260ce40fc88a11e4e153407e90e885a30b4473c8f1b1cbe3c4c0f8808711423c9c19c80fd004e00b400a85c9019e03e479584eb1e424aac1bf83851e010b4672f8f131cf23c6c16883851e460dfc00a841485a33c7c73c8f1b11423c9c72f8f13004e00b400a8ced1e460b442758975019e446471988271e2d0b4678f8ced1e460aec72f8f1303e2021c4508f27067203f4013802d002a4b6c2a1854d1e5a457477685df107203ec2fb82d10cf933b615d8e791e3633b44508f271cbe3c4c013802d002a13ac0678f2b01e644647198ff71e2d39e601680151cf203449b04e79810e397c78981f1067201940c68e790e7247e407e803305560dfc0a64e7991423c9c72f8027005a00cc00a84f31e5a0aac067835d022e14ac29391b299db) (q (ReplayFast.packedGroup 6 0x2aa492083f90e5a3c5c41f88490b8e1ecc3e380bd262d145e3318bd3145e2f1c5d78b8317a2087c27d847507f21ab42f79371103616dc3d987f9113214c40c6868924710a6e33183ed07d20f946758517145e2f1c5d78b83172a087c14d451787ca0fa41f686631e2a145c5598d771b46337c68f821f1e4711d427d85ef1e4348ac8154f1f8ac611c444c4f1d9af22c1e75f8ab495a32b445834f1b831a3f5278cc3f927153c5e331926b2482211c4098f171f360fe46514f178cc631547cd8c849e2b2dc46388a551d7e323a789c1111e853c3e2fd85a49e1304540d54f05880e4bda780c40724653bf62ba84aa98471acc3568c229de334fc3318d8c825f04bc09d80389d2b07a474a49d383d2274a45fc4ef117d3bb626a8f0e83071a3c0c145398df614e2199c4eb06653b261e493e29d8b00f48384431836210c23d1c3b90f45124e36484929d8316ac7a24ebd810a45020d6c2070359101632b84049d7303b43ad4c93940e324a3fac6b10fe93abe354917289271ab4249422b8b5a08aa754cfef237d2f965f282d89d4b03a43ad41c381d2070a0e3c59b038d3a7602c923e9d2b03549f744a983e24d4a14ec0671d2a12a414e92a29d2b1f64392936a9d0f08c421e47db80ae115c245442f81ae1f6a212c425085e1b9a740d20508ba12ac8a285088a6b1a5c29a4e7da70246420c1c6950d3a060a73ad18b26124902738c5c326e139b61fc90809413170c7cf8a092479399e41f87b3246126364c6838e9cbf0fb483a448f843e123a71ec4f5270938ce35b83f9262e4d243764ded823240c26e6c2090351367e1f992310362451a1ccc6a7073133b61f286fb1bd92e3609081b89677021403180d321c52736663812114d926fe06789b78bae27324c6c3e520aa3e444bac0f72331243632a89589143465c33e484d81124a52421c60523c50a6614c832905a920d61a5836890530aac16948278a26135c270858b243e48223ddc2410f050bde1f882f68f2f0d4441840bda2d248e405e90de8cff19fc37547859de2215442d879f0f661f1c97e918b260648e2396c8f924811c261fc92f6868b0b9433040298e1208443968c0907ce00a404792d506891e0e19f844680530844384872d181208443c185dd0df600a23c1c2110dfa4dd4014c02907ce08442cd84150772111c997833b22991d4627588288e7707ac112472da6721042384c5ad0b62132232ec4f90b8a3d62322c64b0d5e4b42300d25b0bfb21543d9880b24c917ee0d281ab0416167a23dcb8b08f62e322f0c0e9015512a6279854d095116561f984071951153e278910e8a970a9c27593728a8b17ec4b6453987ca4c9a28cc109034d13f629585290529110e35491370d4110a686c8c3a8847199c3318b388813351c3338b3a87f716f4936858c876b012406a81b30e5a06621cdc3c921f10e6637c898c872f0a1473343939db20e469128e64871f1bec19d867c86730f8c784432f86aa0ed409c8378864f0d541da8fdc85ff0ef487d42f785ba0f6a168cd830cca2cba160c3ed03bd0aee1aa83b522050a8e35786ad1b3d0a7e1f482832741097e04993608447024c8c741c78416176a0cac085063a0bbc95d41538caa294a063c12124ba14e2061c2ff01860d92060c6a9255102fe3318c84817b4c440cc40b78b663f5a05ac2110bbd029607680a480eb0f9c221402d81c60bda00ac3e32259001e02b91c4800b001478d8fb3000e3c7a007d1a505d247842d68dd4800b3c8400283271e460c7c78f8519000a0c7c78f82cd1e5e397c7898e811c6602fc068800f1e324ccc38d929b254e0c9c79180c1017a37341bf8397071e054c2a585431d39003e002831f05823c7a003c00506423c8c18e8f1d063e3c6c1c9807c800b02fc002800f1e4e001c00a9118800f0014740802d017e03ec0038f29001e418c79340079cbe3c4c74084f1000d00b600280bf01f23cac0078f27002b13b405b400f9cbe3c4c05f8e8109d613cc7959119000f02d479640059cbe3c4c00284fd000a0a8c39187990e361f3c72f8f1303f23cb40f88f1500ea001c78d800f038e3c7c0168015073a0e8c0ca8f27018e3c641118f1d04be0b42111c0bf01a21c12063c0bf2232031c0628e811c6600b46e6829f1e4a12fc22584a50a8620e20cace5f1e2607e405bd0d71e59005605f80051cbe3c4c0f88f1500ea00b48d2823b2161001603a80071e36003c72f8f13017e03447408e3300c64a8c002804125563c641bf817a801f397c78980bf01a23a04719802d002a3734044808b010e02dc001800f1e3a3ca478a936b04be469438d82e923c24a9c2cb814d1baa109c9d14007817e03441118f1f0576105c0ca80bf01a23a04719936b0546000c00342bb80ea005420842a3817e397c78981eb1e2e44640fc8f2d01a23a047199143266a3c9475785571e4d001e1118f1f1cbe3c4c05f80d11d0238cc03187e10e6e4a8c506871b25c2001c2a1933526f2126c2578f26844701d472f8f13017e03447408e3301ea3c5c0f587851e420dfc21481c7010e3a1a0e3ce5f1e2602fc07a8f1703d603e479580d11d0238cc03187e125461c6c0028043266a43a479284b907f501d672f8f13017e03447408e331e4607dc1cc9003017e03447408e331cbe3c4c79181f70732071c7408e3300ea010482e40759cbe3c4c79181f71d02) (ReplayFast.packedGroup 6 0x18a44418aa89493193c5554a218aee0fb44af8785144204845574a2192be15dc2ba87851ae52406480841c92bf15d41f283e907da292402f857714962dbc5108b6d16d2087c287895f08d214c43fc881b16cb39bc5bb495f87d20fb4364895f07d2292c5b4805f16da143c5b28f4f0ffe211c9308b729497310402f83ed0242294428786c91496313c3ff88472482296a627c3ed07d214c47a7846912bf257c78a4c418aee31bc02f8c6d189e31043278c7298830fb41f491bb1399305e63b852d07ca0fa41f68c17149215dc669812118822dba669c52d00be0fb436483e914a228847fc850f1d4611a43148f3704d63c54305863698ef0fb460b8c770aea293a63bc3e507d20fb460b8a490aee15d46378c41843e39cc4e64a4994922d8c09085751881305e02f83e507da305c35983e918ee334c5318a230a1e3a8c79b86cf04d6188c305883f14ce1fe4721863699a704845bf819119a5344e2de860099a71acc367883f0f664bac5c44c7780be0f941f68c170d660dfc367883f0f6615d465e8a61032248c49758716982f0d44359854305d60fcc8eb914712ae20fc41e92cf0f661ea43a591d107164b0c5fbc32304a20b825f3cbad0b7a2eaa52cc19127bd2326408880f0f7221644644a399a0229ec5cb8a391a25291e20e930926090c5616e831482bf057c08b4a4599463b1c6524a39832204845f34601832218024e6cb7714b6048463b499399a62e2466389cd132528de51b83fd87fa29b42038a38948310743e087c30f3e21047a84993a4ba21da47fce3918810c5619483149193494c91c482b940a4bf45c345d387e648c200cc1f700310ff61fc83f3148d0a4e65884751941091e10f918a817b11e4063405f80be0a4c41583ed0ba616dc1fe8575017a0fa41f28efb1aaa353c5428d31196e2e9467a84791e4248f202fc2930dca0fb478f882b0bae174c2db83fd0d8a15d405e852325120fa41f283bd215e498c1a383af271e121c7bb88c90d9e24a441f81190f3e0d9413584d1202601fc0c5805f01d2091a464c6c917422e2c32888fe85270ff41de82928caf087c84542938aea20ac14986e507da3c7c2eb85b707fa1b1405e83e907ca42bc931869d075e0d6c1ae938f0cae11a44c9904b238a18d402886490316085447f88c918d22a140638d30919323245208c5d1d7e2932464c8c91955290673a8a3d950e3afc69946578d3a20ac2e985b707da02f41f483e50c6e09ac31986490cae23fe5bc8b67174e39045d24657868e195c6ae8d4f18d22a1465b821f24ed195e1a38e3485271b941f685750a460a4c01a86171e1e195c7ca429387da20ac2e985b711fe1b9478f85d707fa1b14291928907ca0a4c80983bf24c50a4e1498ee091933afc52f482b87fa1b141f686e5113211c490c478590563c62251cbc7145e087c5c14429939a490450243fd8aea02f41f683e907ca1e1452c83fd09460fcc1fc8a470e2e048471c84291806031c23484791bd62b42251c577119229641f283e907da02f42ba87850946290451e8c1717ee15e46b84a3d87da15d452c88c9094629041f283e9017a1e1410f8a3d0af22fdc5474a419ae6087c54844a391920ff452c83e507d20fb405e85750f0a16142a184a30af22904090821f1c7236aa520c34b1576291c71c895723ae4c0c73344a391920ff452c83e507d20fb405e85750f0a148c2c285430dca128c10f8a41271606342d085b70e2a15e49358a4494830fb452c87b51082391c2bc92411489128e2c2854314821c542db8899031a128c723c7b910b63992520ca41024238e42bc8c2e91930f941f483ed017a15d43c283fd0696296429185850a861b9420e87c10f8a1e7c3d9881306ce4e2c0c691450b4216dc2f488c902422abc38a8a40919335cc38a8c1687fb29641f283e907da02f42ba878507fa2d8450f857716b6087c2bc8e7516bd091e29188c9048e175c2d043fd94b20f941f483ed017a15d43c283f307fa451c5fb8a35043e15dc5e643fd87d20ff42bc8bd687fb29641f283e907da02f42ba878506a21b942bc8577179628cc10f848f0b6e22640c683fd247129661f283e914b2391c2bc8b869c8f0fa405e83e514b22d4c5c483ed0aea1e145fbc6b9080e1b9493586cf0b6e20fc44c87b326d92f9e9098b8c96a3195c4ac4a5987ca0fa41f680bd0aea1e141a5857914b2339c5fb8a0521b22d442db8e4696a30f942ba83ed07d228145fb834b0dca22640c69275246129661f283e907da02f42ba87850dca148c52c8a391d7e2fb252cc6b30d9e3f3441f883d139a1ecc8ed840725d63c6c91947858f0a31045b18a49024215e471c8c4a8f0b15dc3c28b7714422dbc5a883ff043e451c2bc8b748f0b15e43c28a590242293252cce391912296464b47858f0a2f7252ccbe706921ae46fc892914b12f9e5ee8e3917cd1e1663b8c75149e39fc637471587e60d443c287149c8f491491940bd8aea02f4723895f8caa257a723c0bd0a460fb437292071fce391c787904b07193c9e0638a6a9e4b06c48c545eb88d2031a1b4c5eb06d13c5e1fc926a99d708241d745178c2a243214dc6150c6a3e5486940bd8aee15d4331858507da0fa41f286e50af23c5414d84390a2e273c05e8ab3024235da4e7ca670242330205ec663017a2a346bc8c1b1ade273c92040bd8696198c090811b156a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x143c3d287ff052614da0f9c05f07ca0fb40dc800b03e633445318c430ae632f410e8ccf017a327a10ec1f300be0f941f6800b19a215cc65e8c4314c606e42f58dea83e715e400583e503e615d466241f38372002c1f683e907ca0bac0f985791896064453541f38af2143c2968c4b14d62594502812510ee4e2c6fe87f710020c9490e87670f4e16345c688350b7616fc10e824d109906e62bc81b8837b196403041b980be0fa41f6800b14662f0c5ba8191037206f440592350aea2ec20dec00b07d20f941f6857703722e1c5198bcb103648f20dcc3e90aee002c02f8bc3179616f45eb41258f6a1fec43b411d9e3223546d5407b8aea35c2005c1b9024a0474005807b117a1924327865107ca456466e41b9823a002c1a5807b0aee1b7c0dc81bd03e6393c92c86af1b5107ce092864f0dbe01ec08e800b037206f497e87a7109215dc9208da8837b4bf43d388490f4a204c10f86d113da17bc3248ed48373047403d800b25fa1e9c42483ed0aea490471c8a90824b15d409241939476198c5214125823a01ec005819325fa1e943b2812500be38e40dc889b19f106e603d811d07da38e45384193823a002c03d83e503264bf43d38849148906a65f9866317d5064e02f83e507da049408e800b00f615d471c92fd0f3a4b5c90e834b197a29840c88428824b15dc1f28ca1023a002c1a5807b00be04940d48191032506a62bb83ed14e9064e151892882a305744e44125823a01ec00592fd0f3a4b5c78c85771a35002e2ba857700f604740058e3918dd002e08e807b0aea04941f68e390016293a092c575023a01ec1f288fe8017087c00584211cd21f0434193428017087c36f8329024a1924005836b0f4a204c76985ee8017087c52083210c4e0544367868306ce1e943b28813037206fc6f2923d0bde07cc27684e5085e002c2374151907e211c3b0879f102606fc9d785ef09ca11ba092c21f14820c8417586d11d2620fc4238761102606e40df923d0bde07cc02380d709da139449187d2823f1d5c62d411d80f615dc02f83e907ca047408f8b6f16c62db4092857516d1049610f8f6b16c9047e2bb805f07d201ec08f8bbd0aea2eb409287f710ed04961f4805f0aee01ec08e811f0aea2ef45d68191243a1e3c092883f0ec206f426f8b9e824b2e4c9308bc8823f047402f83e907ca047c5bf821f0d01047e08e857700be0fa41f2807b0322047c10f81250aea2dec43b921f2469049610f85bd1711047e92f87630ff621dc08f857516f5047e2ba8600823b0fa41f68a2507da0fa408e8575145104761f683e900be28ac03d88770ffe211c9308a3080f70fec0ae83e9023a017c1f6895f182e150c1f283bd0352047c10a81851116064c13c8191201a39ec09280ff02a200fc3b1874b23f21fec9438721025201ec260830284f32e443278bc083271b4441f8761024a06443408b7e824b403473d81bb01fe054401f80d325f5047e1f6805f07f60ef40d4815d023a0fa42bb83e512be305c2a1811f07ae0bac7a481b106120c44806907f20ee03fc0a8804b049a064a08fc3fb02ba04641de818b07da017c0d483e90aea04741f2895f182e150c175901720da03fc0a8874b250e1ddc09283f1111606447a48b7f17562e4418892d3023e194413c90a0911704741f4857707ca257c02f83ed07af288c5168a2b062a28d2092d01701fe41b408c90c3074e0f5c15890b521420c2402589cb024906a678481a904123f72340ce75178918065d983f917ce18021fdcc1707d2047402f8b5907ca15dc1f68a1f16a62d6c10f895f032215d45ab850f07f62d8231cd0130072187428d45c58cc62e2a2c7c01f26a904762ba811c88530f8448088930b1d04761f2811d0c72257c02f8cbd07da29840c885c508521a0430a88f923d6222a47cced721a6385c16e864925ce37f2214c3e5023a0fb431c895f00be32f453081910aee32fc47c883f0851240626582dd1dad10a636483ed07d20f9421448f990161634449c5bd198d222e31b863304d61924445463987ca017c1f6811d0242298c28785c512be0d2c47c826b0c7219243688893107d18e631c863508d229a430586af0f2123e61f283ed023a04844af872d14d9171608e805f07da0f942e2852d0242273c531850f0e522972445c8f90da117162ba83e507d20fb42bb811d00be257c60b8cc117da298465e819102ba32fc1a583bd19361944368883f0f66202c9c583e107e20b7493d86611326132c7e5421987f2291a08ec95f0696017c1f68a21023a048408d890107f239d478b92410b8a1e1418a8219044220fc42480870332222c3d987c7253e0f6c9d69316920329ec553850f0e522ad4480864f157124063688e35107e09ac449c7f9060611a444147298ca23f6c7a7411d944215d44af805f07da04745448a91062b16f478b411d9442017c2ba895f043e39d46b6895f1442087c73a811d00be0fb42ba83e905d6064418a8a390c92087c0c8890107ea194444992f50f4a1e7c3b288130f82214c6b0842101ae1ca2449c21f032224041fa834b0dbe29243e0889294931ecc89f83e0862b087c1a586d11c6a20fc424826b0ec21ecc3e3885307c2108404a8314944315d44af857700be0fb45108a491ace06445454a498aee15d41f693d300be257c1a58121153e2924368883f0ff20c0c71a846904d6) (ReplayFast.packedGroup 6 0x259a38fc21520a5155636c8a410aaa101c671406d848601b203ac34100e90e262d882390e3e07449cf913d07123f42522c5ad11312906600866317f525c620391db25ae48cc2db9231031a22ca3abc5af23fd01d637e823f00e9165637e8970823f047c5f4811f0b2a30f208fc11f07e61d5c6014a3b9622199c6784a39a566164251bc3cf27d900ae09e802a946328c426c84d51ef528c68c384e31efd28b62dc8e90945308247e9441388262e5246ac0eb0155007600e88d48fa700743e94777803a1dda445c01d111518e600e8638944b007474e412f803a04ba4dfc01d137d25d600e897491430074450498d803a2632511c01d1e050d1600e834489fb007427e4153803a054a111c01d044508f600e823c888700742214a21803a4ad2003c01d000d287e00e8ede940b007482549f5803a3d5a3a6c01d0e9927ce00e8a5293db007459049cf803a398a4e5c01d2389271600e922c9347007489b499f803a404a4cbc01d2091264600e90f4931700748cb4981803a4d9219ec01d06791da600e87688faf00743eb497b803a457214ac01d0529033e00e80ce8073007401c4977803a47524b3d3c71a3d251628686bb0c1a1e423a2c1210e8923ee68f8d070872271246cc6a9249921f63318c988aab31542a3c6631899121677d8c00882710e471c4339890a4c042a042e5815a3ebc0298540820700743bb8547007103363508071803a0b92037c01d211d01b61e7843c80d7007409f9138803b00742c085790aa9009e225847e803b03341a0801d0afa0ce400ec06d00d60074066817d07c601ba00ec06d019a009c00e814707ce08dc037c6fb088d01b61e780cc80d73a14066806f00da01ac4a289810316160c10a8237020625dc43e82d90c92104c47d86b30d963a4441f85b70f3e01c47fa939711b1104e066806f00da267c20983f12386265a4a2ce85019a01bc0358945020625dc43e82d312ce09ac50a88d892cf033437e83e312e1251637e83e7258101c6038806d1cb924e62868790923f16a47d248c18b562302475c10711d5241627584a491d716140cc48618d3e15022f5c3f324aa47420efc1df0e0e076a066c0cd077a17aa2f6c3ed062517ae066810313460f544c840b1816201da2b8c1ef0449104e038806f00da14d4823429d8df20302066c0cd128a24e420985eb0ae204f42f581191d0a040c430807100de01b403588eb0bda26047b58135120a087c91e9017218e42ac747898b0bde13cc0fc844b008623ec06f829c8bdb23ac74285eb0232040c2bb89c512f515c620985eb0232033474289670ae238e44754571928a259c20980cd1d0a15c44c085eb020601c403681370aea24144bd821f0cee405c2a690c68ae317ac08c81030ae225ec2f6891e8827033474284131289050e0a183eb274a272634f8376882708540818413131701bc03683a707e2040c20e87c310821b3c357898a8827104c47d4939928a03344e489cb00da01bc1d383f10a6a273c4758215128a040c4f691ef0aee107449c897a93db08540388239130243942db9236939f251406689c913960854036806f074e0fc474281030aea3b2c4bd49cb9d0a17ac4e588eb0afa14fc09b8981218a087c48249cb8232272c71c896693974cbc036806f0a6a040c757897b1d42265a4e4c0cd1d0a268e08188fb128a10bc4cb45eb80da01ac0c5441382063a2c48f40cd819a19649af40cd8cb2033420985eb1289129e253904e8bd701c4037810311f6265c1ff85eb2476262a38cc21f210117ae037806d277d163611d90ac867315d42aa402b879e0f8c38c83391eaa49241ac802b2092033420a905480571c6434f8f550bd6115c2a0802b0dba0f3c1a0858c8bd70f3c2f587190d3e1a7434c86a713251eee1e787ba9327099c33049658cc631824afcc650cce2bba494cae30cce313247fc6630cca2b9205fc0bf18c505461ae815091f30d2c3cf92f51e0e20c2380c4d90e0123a654f8a950b962aba46ac08f134522f636d86e3088d06766cd85bd1b45004e4748013033916662cc91b89137032c20844818e961e5424048938d62308a445d00913e91f4e35087778a5614a401c410d821a125a300c431233a0c422f5c3e91e9516fe6798d2f08f2354a2ddcbff185a126c60f43fd946e0ff452d458d8dca11142238241233114de7cb8da488df16f42dc8d0c885f475c214d1dd1cc90fee0f781f92049019e032806720710f5e09581da87970f2c94442f385e60012192d1571f3a0bbc8bc42938526076a188c03f01b64daa149d32d035909a6044831d0e6d087604480851ed107ce45f936712d906e60dc8d550cce2d1a0dcc66513e501ee1f6807a823b0b9c30e826880bf0d749be400b8af20fb4005805f00f7145c55986631509017e2bb800b00be15e40f981b9043a322403d8d9703220484963879d0f4a4b5c3b2811c843b017c2bc800b043a344402f8579001608740dc829303e6087c7918d46843b0c440f9800b0af2064419287f910360872192c2930372048443b431183720a4c09081f3043e002c02f8579171a1d8c90887fb10ee4b1c641429383e6087c005805f0af215d46b58c7503220a4a184c6b50b7a1bb2149c00b0af207cc63a81b927be35fa13cc6631a8d087610f8e6f192d07ce0dc800b0aee017c1f683e503e631146668a6519b215cc65f92c70242)) (q (ReplayFast.packedGroup 6 0x1a441c4458d87ca1632113c0e3044d1d4606d8750873f0e7c789419581ae0652007c209001d14460838510937f148c4df454b8972152a5d9c0e11de900b60f7802c844f07bc1134bb1a35e3bcc25a91a8932f1a7c290851f132e0de25c9c47908ee31725c8d21b07c12e36144805b06f92e06099899706f901be1e489a300dd04de09b85b305812dde43b8e6f02e624c2037c9ed006601ba186c30d2135292e1f2833514952dce60c8b5d16cb3afc5214b638d621acc61045379d1a14da5b0c7c727712d6e97a8ed917c52d5e2c38600872f0fb4051839696a73afc60c4b49804609ec9774a4587ca2914880491392262fd2487cfab1e72243c834497586822f9211ec5b7047904fe2ea8a2280d704fc144827d00d504fe1f5807906fa04fc4d1406b87d601ac4d18376888b111433e8975088d2c0e5228312909f048442745bf88ea16fa1cdc28b07352c068b28ee30976464257acea3157921ce0908872958719442aa438987921aa480883eb026a0e241cd4ab988262b6a1d5c6c90b05044e08983aa9557015402c81e494af16c437e920e93e71ddc2cf48d9851a09fc01c429b86aa04f4976406d853615f40364853957a1d363338b8a80db01b4324915900da192476846178d4a1854897449f9956199c57c445996de0fe45c0439d9736199c561429b80da0dec14d84590aea124c28b839d11b21b3c42388130c2e127c67b46178c9e2ae46d48d5b043e35821cec06d05360dec324861908b2120c01d8fe30072055c4bb812f133e045c28b8575092606341ce86170f361d346778667161d1e6e508866714dd1d3692088490f8e211c409883f0ec2087c429923d245239a42f784ed08020bf4272879a8c2f01b43248aaa873b01b422c829b06f615d424986170c9e0e7452b8ba317922ee427d8e7107f22dca22cc06d08b2185e01d864906aa27ca22cc06d06f6116492b86170c9e340475f8a7a8c2f35f475f8ab888b31b242c1815d077a01b4324874d0d92116430b863308aa43942db82288e9b11643a6927b07e249ac2db91fd208d2aae64c861512b2199c57a474d8c6614ee85f8634873b32d4333851716050a6e1de86a50c921bec1a0867d22621d3407987bb05b21854956829b073a0e8c29d86a094a748349284a459d9e0c5a4c3c38f12ea33b24c1c5c3247923ee32492ac91b333943278ca88827490442487c7107e1ecc1fc872d24864c5a036c4130afa01b23c2cb490cce355a38cca830cce28622ebcb2b0cce34b224acb010cce32ca209c06d0df2175c20984930e32193c67e8d070f0a16c446c850d0c9e260c4c3837f172a476441e88031c72048c08d8495265231523c2c5d70e32193c67e84130d9223ec14f8a3a8e33104c2eb8d1d1aea36248ec883f0ff23ffc6a9461199ba193c65145d78c96194467f84130c223422209c57700d90e86286932880db0e843c283a100da294c3278d2080db01b4529864f0742104c34885d71729104e03684130e31175e2eb8c54882715d4209406d94a6193c1d0806d1945104e1d084130f0b294c3278d1488270e84529864f1a420dfc1d08a5308261e145228a530c9e0e8438c869117291c66529864f07422aac1fc8718968b199c69c471994ee1c646834aab94a6193c1d08c54948b1abc5228c9113fa27ec6bc8d8d069638e428691d90246046c41f883d1062200c24a4a458bae298463e478588260e840368ce114c2332a209ca530c9e0e842098d148baf490442487c7107e1ecc1fc872d1cea4c5c8b482212589104e529864f074201b46908c5519460fe42098b950d220c9c53b8d13263210446048d0f27d6418c2eb441399fa0d843c283151e2e104c0c68a451a1d294e1d08c8d074236bc529806d19ba36841fc881f0aea3622529c3a100da36bc6d08d7514a62f3c14f8a99968a199c6a94a5399ba0fe41b0878514a60c5440f926b031a36646c48a458b6e2912548c6631a75295e92088490f8e211c409883d23b61ab452b8c87155639d43c281b11f99295e54885c30e1248f452b4a9198fe091c54c498d8b86087c81643a18c96194469186510c9601b46528c57048b0fe4671413b8b521b9a086c095062d01b601d810d00da102c1db813b1f220914067413b868200ec32487d7277901b6086834100d9043637d803b0c920ee4086802b0e9a102c4c683410cfa00ec3248975019e03cc68b82d907420aa40c5813b052d04360868015117b05f484a410d8d9204342c1474d86821e8c1dc8a90821b19241dc83410f461bec362815d0cfa2a041a0803b0c92263437d874d019e22f40798d17031601640869394952300ec3248a910e9a10f2590c64f1b5d14de29b8d94936f148c4db4aaf806e0ba2116c22d08812a5628491e301f210f2548c6fb277a10fa2d2cf0f021216922ebc5230bae4352545c0c90bb92a2606485de94eb1a9c28e86a0947b28f45d341458db619f2099c145026529c62ef820b0b490d0e1a1801c94d31ab42de8ff28c770d2c13592f88c4b04240d54611a3b220fc3fc8625241104ce0998038892b1434357863b0c26184424a85530e1607e48fc814c94cb102c06743698a1a04841b48532865f0a241974a618b8608a252ec5c30ced294e5e78ebf15611e0e1228782949f0d247d04a4b879e16522fec40708ca16f40c885fc9493143c81b92fc87130d641c44a418aaa) (q (ReplayFast.packedGroup 6 0x4e42c0826302f201ac1f4816915c22904207835f095e121c0ca435f80d605e420783e902d204e42c08ae11482121c1b6866b08290b5e207835f13d60a4e3338a8284c715dc09c4067a36e0fec033419587362ec209cc139248e1a64131837902f201ac1f486df080a05a45708659081e0db42438193026a19cc2538be480cf46bc8a48f8f22ce019c0ca91b684c705e403583e9027210140b4857915c21964207837302fe0b5c01b8fe70956460c1cd8192827304e403586df04c6129c1bc826302ea06140b4858300d60fa41b683eb02f2103c09c846714822b84972807f090e1aa434f86990d3a0d5c1ac856f2792264c01c895104ee134409a888f0c9206e43d78b811569098e03583e902f2103c0b4813908ce121c5208ae106da0a4a09cc06b02d20dcc09c836f02fe098a1b7c65521e10db683191fd006e1c5a131c17900d60fa40b48ae11482121c09c812d06e60dbc20786a90b060db4017826305ad0db6038856505270e6c20a866b176105a609e846700d61b942ba83e907d61b7c0b4858f27661e042bf86c708c21a741b68c4b00a210ea0b4c13d02f20a4c1be80c5019605a42be898f0316129e1618cb488cf0a2c469869d06f1118e145838c88c31aa450f837887370e6c77484bb23450e6e26084b31dd50dd603e83750c9e16fa131c66d07360b4c13182aa873719ac20a8565095d0e2641085fa86fb21841bc4293932e15020edc1db080e0ffc61f41db97b60fe45f5406f993e1502035c06f071201aa09ac13518e6468c25e91ac826b46bc63a91b480d701bc09a806b10f6229209ac06f026a076c01b84611d9245320edc09308ba01aa0a1cc8b19b60fcc618413580de04d43c3869f1d921a743548699132504d609a806f19421e1a09ac06f012601ac22b81430b0605e403787870d3204d4764839b012601ac22b8463004a103c5208ae103b610549a0920d23c60a4c23341dba27a06140ba81db04ee15ba0cac4f303290dde6918d250c9634821bac64f0ca235d2168c64f0ca218446d7842f18650a0e43b924f05a1084e2eb86630cca2c5a0c9c85f147501f645e89c91aed01be0378283066e325418d83cd00f901be109858100de0a2c32a915280df084c3548fa50afa05e4207848714822adc568837504fa1aa47d285a906ee02b4452806f006a186c0d5914d08ba17fc545819286eb2b44520857d090e103c354837d06ea129c34f86990d3a264c22e8a8b8bfe2a2a55bc1791482084c2be8487081e2b844f549ed8ca2193445e89ec94b7025c7c349ed9f0e35645a58097156d27ae33283e322f51c5e30d914c8cf71aa409d43c58e2e436c1fc83ff17b90dde14491b085af0aac16b421386ee084c253827d051227b44f5924684270ddc35482130789129e1be8375025a04e434e8357279200e21e2c61b006e1bcc8a683c50dcd0dde0bc840f06ee084c1458ae1094e290233aca5b18d6025c57944a7851209f4253861b114a27b2253cef70516121c144827d0d5245349e4906300de00d426881ab0b6a129c20a817f0325129e284867b0cea02045f24193882a06140ba82c90562223c63b84a703252e063328cfb0cc6284c5728ad5163a17f458d4a8b82fe10524e4c47508f2355245ec47708f234c21bbc21306fa0dd434f86990d3a0d5c2c188d3148205fc09c812d02f2103c8a693c920c6272c0378bf509a22a2c5708c4e84273df414582130afe06e2109c13d06ee0d6434e869f1efa0a2c13e8179081e1b245c08f090aea29042ec914d279227243ae8ef7117a1b746208ae10426288c65a818b14a6105265ac2c9194b020489842138192084c0c28c4e988305c40ba8163241a31025c0c16f188a2e02650c699248d327e34d93c912ed326e8a4916705de3e3a64bcdb31b4e170c6c74c7798e6467c63ac4b1235131ce25b84b3234d315e2b086c6989f142420a4c4b93964532622c0350b5613447874c41881e18fc1fe841488770aac21d82d2987b4c6c6ce4c238bbe168260bc6671ab1177611b844688cf009434e86990d3e119c2b782770bba16b47f54c019ade11d46a543e388ee11e458b43c388ee11e4695417987c60f0c0bc83410b29111637d844497eb05ac2b7417986821bec1e1817907c6111c1208bf5098e0aec159913097eb0f8c37d83c3088e080c21f441597ea105425a84bf23592fd68d38ee90972468a31fc63f1c9212d47a0800517ea06cc7d84bf59f7a12d47df4b8d8b66121a20aceeb09623bba0bcc02b02f1080e101841493932e3404984571391261e4c3874084a7094c75949c99346300245ec9c90a8111063338cf4878b13442da4253a24212e4892417987c60f141298179078a1bec1f182c317ea111c21f924904621052129cc23117a0f1437d83e306ee1a6412993db078a0f8c60b8440930f221c4c3417986fa05e47c84c2387c64f3460fc6590b05305e1bb839f0315300e01f803d00092ffe6c58d9b0b9636c23c1c6fd0f052c065808c028c5b39f45ff862d1dc5300e773919f09724652600c13306ed2ffe9c484b11db92fd60bc928497d3317c2dc8c6297cf3c6479292fc86334bd45ef43178122023418c83169793247419e93b7019d220e441801f006212220a9c15305161a744694bc58cc632aa14ec5a905392ef616e939c8a97112c2a5445988b22f325dcc4b51dcd01f603e82d28713) (ReplayFast.packedGroup 6 0x124e03384928a672e7c1238b668927198c1198493150e2e9c036832f1a65131e090836b0c523ab2249c23300da199433180790876124c982883f0ff21e7c26d8b6718ba131c75844db87f21eba263cb931899124e6558b791cb630fa21dd30510921f1c41f879f14be293451393172316394c97a80e1257110b62c29204867f2de45aa8b9f144e087c9e583ff174d08ce1c68ac304650cd6243918c846701e403382330cc62e9c6098cb9150e31ac359834907e64f2c42581b124b108ce03c86630407076c3d74079867e0e3403c820304662ad41c6806717a6059c1f28335062614e46488daf05ba36741a592af03222e42119c20300f208cc1c6842d1a96136c1c685392376350a216c42d040614e4119838d00f241bc1f885750a6e2142216c233071a01e410193050cce211c59f881316223e6c2e184058aea2cc21f1c0670b1d01e603c833f84660cfa1abc067174501e603c83570cc608cc6a883e5040614e48228d49042a15d47bb8a2d1a7d0d5e03c838d02cd01e637d9305107e1ecc1ab82030466198c26d91010a720b7451b83f10aea21448b4807886af080c03382331a0a019c982883d0cc6163c8ed8b9f0a7210ea101c233071a0d041f1833f04061bec1ab87a3085a1b240b38213260a0db441f883d0ff2476c38c81210a66142c87285b7140d0d5e119838d079e0d041f1833f0df6019c1ab8167260a20fc3cf8404885b221c1f287bb019d0f8e119833f04060f3c1c686631eee1b2c41f87610f661fe41f1910113ae41bc3a082dd012a0fc410a9169149a25ac62e43e38cca198c0c9821314260f8c815435787ca275c3dd8356867f0f3c1a086fb0c920cfc89842038466019c1e7838d04062f1c5e98ba1172a4c1427d8667108e2b24409842d0e810d5e5a483cd1051080e1a082030f460f3c033858f13ae44043a080e91301080e1e780670b1e41bc1018740864f11e47614233846601b4263838d0b2a15f42bb835709261b2c2118213107e1fe4193435786820d5c1f8806d0f5e33ea2cac3b70dfa44041f293ed0e821e0c4c8458f8cca15be3318abe867f020419f82da864f05a4333924f1742048454142338dfa0e341a082331496136a119c649007619f428380cf04660ddc67183270add0dde36483770ca22c822b7c6c9148219443278a988acb147462245418cd63b42130c0e304c10ece19d8a4482070ecc081412582420492293c6b71ce10ed60f483b489b70e340b383cf06821ebc1f893dd09b610f420ac241019d101620a840489b70f3c74344a7948630643a28c2088cf29541978c7088c73afc63844618d4e1d5a21dd3ab1739108e1d48b1e882b4c1441f879f0426199c5418ba1272e3032202cb2b159228649cb8ada87f72b243338ba0812f28d404b8ba687d73a5c5e943d381e644c21e4cab5065e2f4a1e1c3c318010ece04780930b45054e0a9866520f10ea633182130cce2b2475f8a18874f272c4f9439b825e23021c4c61523d619821bec3e7077217721bcc3b719d90dce1a0835683c716cc010814103c50dbe68b913086bf0ee42ca4359876e0b4c8f6818a86af090c2e443458b5a2462197c12110da21fc365432787e2414a186c323227d0aee543866714390aa637e813a854f198c3328ad4853f2b6c3338c0c851716a42d0428983f23aa2065c0ad01560084065427d8192176a02ac0550619097e41385e6832b1acc1a888ce82d319945a241599b462acc10f8cde80d70ac41d340678792019c77d83c900ce0a7c231806a827b134c8a6412d989236c208bcc47190a087c52a406b80d606e2065c0c9034901ae035829f032901e65f48c6080830104153406b88c601aa037c2f31f8901ae0ca807900d60a2413e83c9019604f492486e500de122c3c089cb0e2d01e61aa8179064e057403c812d0a4e4c6408b40cb8792032c0ca815900da05ac12f40cb80d60acc1568159025a0dcc08c8195051209f4036877d01961b7414583cb05a1032e34886a90dce19f42ff86e70b6a0b4406585df076505660ca83c924921b940ac816900da05d412fc16724160e9a0b4c1690cd624da0b4c06d0d92160c0b383310f5e16dc1f88fd102e20e9a0acc3c900d6065492486e50dbe1a4477b82ad05660ac433e836d00da1b2442185830316141c2fa815908e2097c2d1817102ce4c1441f87f9090e084c0c9863f02d211d423c8a8282cf33ec3c2406b832a0f24807812d00d601e6197835502f21aa419382bb11360aa4038888a80d70f243548179032a0d54807807927421b94197813d025a124c0b3806d023201aa145c49300d5059e1e5807105161a5c2d284d100720aa416b83a702ce056451182d285af4c6460485a085a300e4268834485171f4c15483a88507198c572426386a20fcc4ab41958792019a0a1c14307a6283a0b4c169042619943318303163505a6109830302a7108c6a1413989b6077209ac6630cca2bda035c6cd107e1fe4141821280cf05a4033828b1106054a033c17900d604e42c08a4107d60fa40b4819505ae121c570840f04c612bc09a835705860ac41828487026a4b940c2817512a2019c16889ed06ea35545598a5b168d0d5e33982d505560d5c0bf837885af05a42438195059201ac1f483eb027216040bc86e515c2290436f866b25ca103c0bf818506f2182434f83590712223c16b917a832b)))) (q (q (ReplayFast.packedGroup 6 0x16a42cd83431fa104fe09f828b04fe1dda163c0930c2a4ab470b82c723d6115c2ef8507134a22cc51081a311b1177e9568e1723d60b1c30a89a523c6142445980f30bbe095c5028109021e0abc0c545df8a1203e4079893b255a1a9430a8e1723d6269428e82c711660e1c28480f901e6177c36386d517c9177e30a85d5a55a15d44d243878d42097408a8a04858f4ab470b805d0d4a47ac04984570c2a17543eb85df138a478c030837b1d7226942cd897d0b3216dc2b0915f0a7e1a8422183470556256413584f50c7e0fbc20b82c7111e243c1c382290c922f347518c30870f479c1c385e71912101c6174387903620643cf91db06ca1ba41c38b5e858f0b1c50d86499fc23fca31fc66f0dcd175695691eb0baa483230dc3f922d63c9c5c345e981d23b3a2e4c069011613bc39b45378b9214dc6c6425984b2019c14b455390b61c22250c3cf1405120628686b50b863ccc1c1905910aa215c42c87f9100a204c92785530bd2013438184a10901185e137806716bd035e06b82688c2313a426a883a8bbb4a9c3e7854d09e6219c20f45d7808601dc9e880db2165172629b8c3c83ef07dc74445bf8dba3fa2019d18322c63b9c8ca91a11f0a0c8427981fb167500860198021052d16d603687ae888335ec6bf8d711aca2a3c8b586b5131908ce2de82328227044c35043a388822c4a19cc6550c320e3430b9177140a4ab209ec3410df63c342a0837b0672195424186190c2a04f21abc1211f6a0d5a19cc65506821bec786913106722a5407983a305b11696146827f090604bc4bb805f11b1060e0c193a90c650ce628e85ab0c2a29d42b28339133d111e319863500ba222a179c85b25ed08ee1fc85bd06ae0644464422d8322421a002c00505e60be47ec41bf845a0f9c223823b019d0436086883504d60c6c189809505ba06fc72c9168821b1e743d292d70eca45a40df82dd021904761ad811c845b0f9c205822c8b4711e45cc45958a1a1aec3c8458f8d6a126c2e19214824b0644092938a8a6716ac299411d84f60472299c51d1845136e0d8931c894f172c96644939dee01e2231c2e70205078e05181e287671d0412083b287ef11e423b8caa825700840d0812b1fd50fae3cf87b30751040e2d690a902050f261f383cf0bb90ea697e8ded27150e46540811686af0644498433f8c1a1fd2119c5c31525045e03381170cc60cfc08b82330d66293c03c4233822e198c03c826b181e1abc11992d0867f01e4325826b1d46303a119c34b17b5045e33183570466198c08b833e8467198c11983578ca22e2a119c66316aa1acc366883f104a01e41358ba30c1a18ac5c584790afa2e6208bc663022e192c1ab41178cc6045c03c826b16aa1acc366883f0cca2afc412883d23b62e8c306862b174e2e7c5c5847927562e6429c8b9c822f198c03c826b06ae192c763860d0b1e11845cc883f104a18ac23c8b8a80f30e3411981171aae0ea40368079071a08cc08b8cb315060e446a5821f043231921d4c117071a08cc03c8cb315060e446a58c0d1cfe355a1c8c067022e0e341198ba10722045c1c682331aad0e4603c838d0466045c6598a83072230340369305087631921c8c391024215f46964391872248820d4d1db1cc9045e033838d04660ea40d483c900f201b41f58117156a0fdc35886cd108e204c6d2821f1ac234821fbc233071a363208bd305107a476c1fb84630876045c6428a5d18f9118e5b883f90b290fde5548a970e1229521f5cccb19aa1ac43658847102633842e18f9b19450f260d483eb0afa01b4119838d07910fae2be81a900da0ea41f58233071a136c23143eb846601e41c68a6719962e0c62387450afa33020d4c0670352199c1d483eb092601e41c6823316c614cc1fb86cf10921f1c25343f796c60fdc3674595976e207c5e343f7959e20f442483f723b61f1c3768fbb0a6e25c408b453396c62aa45218a9714aa4764745896307e620f442482210f521f1c99293510835129e56892291b49124e2be83ea887720fc424879f0f661f1c5f343f790921f1c41f87b30f3e2d745f38be287d70e3411983a903520fdc5b1843b08ce1b3c41f879f0f6632446cf83ea88cf2b3c67143c9879235e2231c46716e110ee5ae84a717c50fde1d4838d04662d8c54b8a8d0a661b3441f87f91ffe29da0d4c079071a0ea41198ccb03520fdc623857d19aa476441e91db1e0a33821d4c0670aea0e34119843b092615dc1d485a30b4a118c2ca8d7888c701b4982883f10921e7c3d987c717ce118a2d2c06d178e1b4442487c717a6091c5b845a3801601b41c68233145e1b4442487c714aa2ad47298ecd262d1656036832e892710ec1198079071a15dc1d4800b092616545a98ebf1ade087c7458c708b2b2d742518e7317a5124e521849323ad14ce119838d14ee193c5584493907e21243d987c72772295221dc57507ef019c03c838d0466299c5c18ebf198108ce033843b0cc616541198a8687eb486c763423380f2198c65c86651aa2198c6358493046601b47bb821f135e26b436689e7108e212440987c70aea107469f83f707ea19dc2f785c126f510ee33285950926198c119806d00f24c1421d88490f8e14cc0369305107e1e7c42487c7107a476c3d985a317ce32c42ba8f331959168e61f8c63043e15d452e8c5e8a6714cc5bc45958afa) (ReplayFast.packedGroup 6 0x447a240d12703de021407c912509da110c06884c70fc21f2c3f5858509fe136424044c78886159c4bc44639f9e0e94891444381f244942318443225212f42194481a40a448a221c46301f244948f4911f0886418c07880e7224628c488b8f5d09021c9c3e48eec898706dc90092ce88c703e48928253224212c425b911f22520956078911700d203e489284eb01de42ac0738f5d010a09543938bb3223a1cc43e687c925c6014406884c309fa449c2319123117e161426485e323e5118e07891170cbe444c26384628a7705d481744fd81e2445c0738f5d00a203e489280ef2156095439392e309861cc43e684eb01a2179428144c7a5c6437a261c0f9224a136489184570cbe122c889863121be43b212ac05109021364891845704aa122429f8fce89030274231c2c921d9095624582550c6243b21d2c1af036641ec08483a481f303cc07c866b05b1026638e92c9013111667628eb288873acc8928253097e10ce8f4911e87fb375c37343ef80ce2eba1ebc06d10a10f2e1f6831b0626028c231438784d649f21bed2c70f3a487496b878f120237f21b9c32905ba17b21a1c3430a2e4f146d6437184d60e321acc6a514ad0d0e60b8b4a864b0edc501430b81b64eea17bc631090d0b9635e86b518750b1e2e193691e6501be22684dd0a9e40f404d4005800a01ba014c43500510aee2c285d8827b145c4a180fb076e04f2121c039133e429207dc37307e20edc03385811496090c07d8341128600bc00f8297115a16fc1e58079127e4e1c44f89db1df223ba07dc24314960dcc20586fd076e0d041be85bf0fae18244bd808101f63bdc9d88358853309ac14c42b185f6108214ad2430e250a0672a92fc84af047c87e41338d720e2c8689232823f1fe43cf84c6814b047c12b8c9d0266341c68686fb052a29cc1408341071a3c3413580a517fa3b643ce91db25ae130c628840725d61bc40c681910b6e340c4598540814b095c64e83410266341c37d8f0d052a0a041c6828d014a195430c8b0d076e3bec1748d0b00da3cfa14ac13306f6341a140c1330a2e341a12bcd0d18a2130c1a583f91c8a1bac135885510b61ecc3e3811321ba4c5c53982dd06520bb42f68b0c826734342618c510266095c1378e4484af2c346848d0d18a204cc0ed8d0b1df62ff41c98e6504d6215442d87b30f8e044c9dc83ed14e5076e1fc814b8c961eba099cc510696187c68684c31a1232740998d0b1482192c36690b90cca20fc1358b0d076e1ecc1f2905505ee4402099c665161a04ae1e88659130d047e0338b8e82271f1c3d387b917cd040e5cb92f518b5017636693050d5e348a02ac655006739342698e4d027e0b1c04986a50c3e015433e93bd24ce196c32f86dd0de618cc31a846900ba09ac081825705620aac157877700720dfc4e2899f00ce2434089875d0d562c040198343025606342194033858e015432d86350206095c72682ab05620abc319805d0d4a024c4e2875d1602243433e86f3027e0dec77b85a504ee0e1c0194103858e015432d86350c660174726867d0de6024c0a5837103b6147445981030502110c14a81330d8e15b49384103858e015433e86dd0de6196c0ed837b1c9a197c8fe814b06e218d4933813f121a22cc2db851d04d60b9408f82bb0dde215442d87c719c61e7c0819041170d040e3cf841d06164bd40818bca85770c941eb82bb1ebe3e347c484b70c82348a15dc0970cea4b641a588f505750f5e7c78c9b236a1394592432599ca29b46738f811952193c7c7411f823e244c0a1856b07fa1494327933f06620c9410f84fb1971076e163813f00aa499c726867d0de6196c319863504d64ef402e83710126052c1f784690dba243413f88d90eee04ac2d085b703b60f5c11486ef10aa1e7c18592f510562d7c519848f17950f5e1eb84590cce2d3c7518ade88b3199c56641db878a15ac0ed83fc87df18d4319805d0cfa1bcc36e84fd0886315c2d043718cb618cc0a58370870f01b41d143718c6a024c72685a50a750d0e352861f0b421a842db8a8921961aac1a181e1216e02a21a1cb0306e208a41a1437187de199c1b8414b870e0dec0a5443388660d0e2c983430aa20daa219c4330b2e11645c38bcb0cae28ca0a5c471029510ce240843306151166671845907f229845be459796d22dd47508b6a89031cb430d92d88867177c1bf82290cce10cc6318c5d0902317a2c9cacd0cce2e9a2a8c9cd068643fc97a8bbb0aa22f5a1a1c7a50f4e1ffc42486cf0686364a219cc9700da1cb463f8fa3190d0e1e16380550cfa1bcc352865b0c6a18cc2ce83870baa1b1a0edc9030cce076c5d343ef966a2d045968383169d0dc66988d5d1ab2353c2408d3c86172bc43338c6880ab0cdc02a8ed08347300c03b4103843e286a02ace1700aa165c09f827701261a942c986df0cb618cc1618103271a10cc1b184710a7e062a081c2c3061645fc7b0827f05a2040c9d381a3021e0fbc067837101ea062a2c9c0550b2e1a9481944418b8638ca1a1d2090882331202ac6150c6a185472680930b261b7c37280550685177e5748ae707062bb204bc0971599164e33893271f290f5e51e8d5c8687168429588d880ab019c163865b0c66166c2c98e171e6a115c04988a10616015446c834107ae0fba09fc2c701261be433e865b0c6618d48f5805d027e)) (q (ReplayFast.packedGroup 6 0x131c0758007222e448c0458bb2813b043c88f80c51316445c06487691eba03bc75980030d321a7c22180f9224a37cc762871b25c6027426c912308ae39e483d838f105a06d47e7810b00b600e4512826521da437c889409d88863b1438e92c90006242c04e82eb04b5043e06487691eba03bc75980c51316445c0018255021d096e17790ed2226096c174410f81f24494271810e81af161406b438f8006095634c869f1be60bac177825481af0a848914013871e004c2af91208027004c88f80e71eba012407c912509c6150c19987d10fc64b2406b438f8a86004c88f80f9224a3acc2af91210086152a009c0f9224a004c2758557224109561339112846b3acc0fbc443266d004e2a1800301f244940fb855f0ac6448481780131d660b8400490ab23f212a483d823519d5004e8908003088603e406880c901e203bc88b90ab03d6004c18e911304aa0994174838f0821051e0d78067028d07de88e80c5076a42ac4c5911706420eb47ae80ef1d6600f4042844301a2158c0fb902e876b44742a1844301a207b41da8eb301e2445c190855f0ac64484009902e876b03e41709124875b03e489280e701d23acc85582e18abe0b8489043a581f2139489241f3874a3f3a06bc0e71eba03bc855877f1f9e0344064809b08c606bc0d98585001b146483d40038006003489084331eba035c1d6911f00d203e489284eb09c60ed488e844301a207cc26491b30bc6150c27f860706650ed607790ab01e2445c042844301f24494068832103da1cca0f9c0f9224a138c2218585076a41ec2cd912303e6150c28043b581f2449427180ef21560ed408084fc875b035c07790ab01e2445c2198f5d010a03e4892800d224213ac034800301a201441d684d92246115c8f58e790912161483d853f03d23f3c218929f0b2e1ce21d6c0d701e2445c2198f5d01f24494006912109d6110c06883ad21da261404e43ad81ae10cc7ae800d2242000c2218df3075a140607790ab01f24494275844301a22a242f184ff0fda4b243bf84fd82fe3f3a1d6c0510ac2158c2ac83ad0d4218bc7f285731481035e2198f5d01f24494006912109d63acc06b800308663d7407c912509b2448c2cc800d2242131c85588391be6158432d86a0898f3d74759803d01f24494275844301a20104170872b0ede1f943f78481223e131c27f8e9509b2133e83d93072245131e07c91250bc609f42c284e508c70344064877f013622fc231448189d6138c28044338886039c0748eb321564cdc07c91250006003489080e71d6603a485582e101d6445c275844301a21c8c39287990f9a14142f1882f016a4472170c5430ac61d44817426187e210645d9843d128d09660738eb32242110c068804300ee1c6c39292dd0f9a03e489287cf0666150c07490ab01d6445c2758069088603441ec85052246178c0e3907b03d209a42c942498eba0f64891400da1ae000e07c91250192449c27680030bca42ac07787691d663d7400680d7888603e489280d1221a3b12006c003001a448406480f9224a449c2f290ab0ed23d7426c90632245003606480f9224a449c2f290ab0ed23d74006912301ae003489180c901f244942f290ab0ed23d7407a911704920bbc2c94249819203e489285e521561da47ae80ef1d66043e221890a801b03e489285e5215603243b48f5d01de3acc276844f01f2449426c8443099e15443f24003a24e003489080031eba096485580ef021e1204891410f81de3acc01e80f9224a13b4221886901af03d488b80ef1d6603e489284ed0886138c32f911f2226035c2a8878a81af0bbc18e806905c2437c12490ed140a154406b81f503f241ec087902e84b3021403480f9224a110c13080f9224a13b4221856b1d6603c488b831d222613f43f787ed257e1f8c32f9123089e13644b6854f099a153483d8585035a40ba020c4430aa1000e0069121224e000c89180e71d6603e4892912708860964020911e84b313b402190a28083448c04580e9215603ac88b806901f24494221804122260c74130404180ae03ac07380f9224a10cc020830727220962020ceb3008243b2219c7250f9a10ca001c0f9224a13b422180d100061412219c44301f2449427684c6800703a485580e71d6603e4892844301a21674001400da24e003421991230b4a3d742cec0eb0b391696893800d0866448c2b58eb301e2167688b8597863a164e32f91128ad703e489284ed088613f43f78551a5ba3b1222cc1b320f510ce07c912509da110c2a887ef0fda4b743f192c90866445c07580f108b23d72219c0f9224a0c8488e856b1eba10cc150885d0b0a161c0d78dcd20f515ae073856b1d6515b618391548ad703e489291e927a2447a2a8c44301f2449406884ff09b23d740758eb5222d003607c9125224e13b40068f5d01ce03a427e8eb3215603e4892844301a2000e03187ef0fd64b74016800300ed13f622180f9224a131e0688504801b03e4892912709da110c0688085001a40bc03281f90fc21cf43f587bd09fe138c26c911f224648142c285cf054b150c9d4400d81f2449489384ed08860344062800d215603bc7888eb3222e00f4152807689033acc01e80f9224a13b422193ce801b021407c9125224e13b42408543098e1f24016800d0eba448c26c84ce898f110c07c912501a21fac27f84e32752) (q (ReplayFast.packedGroup 6 0x16c75c853f1eba05ac2bb8581205e153405284bb2522481c7f3912900620e9c17b80790356116454d4029804e181485585f5224e05fc75980db224212d402180770e36177401440418026009c2f1804127a24d1c41d40139be6009c0098f5d0002014c0e880a88027009c0d785e30026447c0bf8eb3009242ac04a912500c2094c068c4550a7e4a42030c0d31d8a018439091270ee215c204ac09520f6072c0138df30fbd025602490ab02fe3acc009911f012a009c2d885e3031a3a540f0876f0dbe4b749588ec501a2009c29f85f52522449c0b58455205e4484083841e81a34a4c2ab8252809305fc009911f00b606bc01381c1045e08fc83d804902ca40ba024c605020e07c475980d300c602148928049254e011c0a784eb09d2150c04e91208093449475980d30e4e1c6c88a8ec52246094c22b909d0eb9011e0f892a70eaa1f843c4819708060dfc206911c8027004c06980468027009c0b5902f02fe01240d785e31d6613dc8928605215607ac39d84370ede4b7497891290cf2004c88b409f9d8a034c24e406181c63b1438e872125921dc488a8e95099d016607185e50bba1dac39d40418002138c9528f5c804f027c000850900c2009c2bc800102fe3acc020911f224a0164952911f224a4f4439287cd01b63d742408249224101860bf8eb3004e010488f81af005a449403084f71eb901860eb81d920e9009e013817f1d6605f485585830082447c03084c100b20326894866b2249018602180db000201dc39287cd018a0b8441b9126808305fc7598027019205f4855816b205e160c0209121090e00b489287510a9a449c32980608193010489080010a8605fc759817d02d642ac8178751018b1424892409f82fa42aa020c02700b64f02013c02d224a010401691250a7e447c02c852d0aea05fc759804327a21c743ca802708fe4484226809d8eba448a02cc4bf008f05fc75940418a7e138488f402d80021422014c16b205d004e17582ef05f2444c8aa90ec801b3acc0438df3084e0d8c88e911706423d1a003c0d9130a026a001c171205d000600084331eb900060039127000642ac07c91250bca13b422180d1010a0e9427f87ed0fd61fc49648771001a089c04d8001008e00f401690ed1d660b0c88b832b013d00360148fcf000642ac00980c9035e06cc006402981f244940039127000642ac2f284ed0886034402281b7013a447c0149043013500a600980f9224a13640204003800603243b480f51eba445c12a80290e5603243b48f5d01de3acc00980f9224a0e04380911f008347ac891402981921da47ae80ef00823aca009c585002600a483d80c51eba06cc0da90ab1f9e03bc07a80d700b20b4a06bc0030b0a004c014907b018a3d740da8fcf0216001c4598146818b001c001869f0b0a00a445985a720f6004c0d780c501d242ac0d88fcf0216014c4cd84d1134500a600981af000603241d7401380263d7401490ab01ea445c0778eb308860e3c416409d89c6410c42e4029800e449c0f780f9224a17940688225000e449c07c9125088607fc3ba401381f24494003912709da000c22180d101ce03ac0748eb3222e42ac03185e5002600a488e8419044e09843b5402983de0e7c2a185cf0f7a1dd4112401381f24494003912701d242ac2f280e701a240bc39d876f25ba08d2003c003088603e489280d1002602748558163000e447c0788eb30bae010c38d871d0e421d54964877101ae41ec014885d25be08947ae85e301d609f488b85850832066488e8107022100a600991b3021e3d7404e90ab01ae41ec0d88fcf00a6000c0858007223e03c412c844301f23acc2eb871b0f9200a489280c50b0a0a84891845d13463bf44cd40d7800e447c22180f9013a03c475985d70e361f240148003224a032408a81a71042035a087c007223e110c07c809d01e23acc2eb871b0f9200a48558003224a03240d9810f20f6448c08a81a70b0a0a82078c029013a42ac00180c901ce3d740e48007223e03e489280e71eba00a40018013013a42ac0b1885d0e4e1d54078839f19d646cc81788eb20f503c60788029013a110c0f64029800e447c04e90ab01f244940d7802903e641ec0d78007223e000c009809d2156058c22180f9224a034475985d7008613dc38d872125be3d743aa877101d6089488b85e3083209f488e8585073e0664083902e83e706bc003911f0006004c04e90ab02c61a6434f844301f244940688df303e63acc03185d709ee4b747ae80eb04b2028488b8267263e444c89184e904d107ce0d78007223e027485580f9224a00a606880f101ce445c7ae885d071e1cbc3cc8029223a10649cc4007800e020475941eda22e42ac88e843d26b507260d983af20f5058e0f681eb223a04461cf902e821f06dc0f9400f93a641ea003c09d2156043c81781eb00e6018c00180f9224a03442ab912109d6131c075911703ee4b74134911304ca003c0458087224641ec08a8006801f000c039809d2156155c89084c701d6445c031810f205e07ac07c912509d603440fb92dd04d2444c13280130d3e0324088911d0b1204540e4800e822301cc04e90ab0aae448426380eb222e03e489284eb00c62ecc38d8234821f01cc031809d2156004c001844301f2449406880c9073e04440b1911d06b605ac7e7803f0aae01dc890871b09d6) (ReplayFast.packedGroup 6 0x82c046c08d016b0004067409f811a00040288013031a1d6c05482c1026e2e34903858313ea2d42003c0131f9e06dc003409b800226e2049c0010126026c28440938006448c024911f0136024c3f6912501c60f6204dd11f0006448c86b912109de004c7e785e30bea449407184d5004e13fc75987ed0fe24b243b8877f1eba0f340d781750e7640ba049c0032246000406280618fc60aec1504049a1ae4484001912300263f3c2a1856312da0184817400994e21762001c00301260122001c0091eba000c85580131f9e06dc06880068127000c85581ef00123d740098fcf036e001c06a80010eba150c2b3902f0ee6130a01ec063205e05d47594009813e449400190ab0012447c0098fcf013600f42a1855f0ac6448481784eb096243dc030d1fb259d00f6030809b1be600f475983cd227a0fb404985f70be21b9a049c03d1d6644f41e681af013e449427580690136000c85580e300263f3c0e3907b058204042d685db042244740b68592807b027c89284eb0012447c2258069016a026c2db80032156038c0098fcf009a132c9e8870f0e361f3c3aa83330d7600f42f181c720f6021c08081e9036220cc0cc81730dfe472c289834b0c26485a01ec09f224a002488f93d10e421dc404d80032156038c0498001007a033a04dc0032156027c89280e30012447c89381ef0bca026c11281af079a3acc25f820c81371dac04d80610012447c3b792dd27a23acc95f9127013a0cca05ac009223e12c4030409f800642ac00080d10eba15dc28440039086449404f8061000602d4004911f030a3acc9e8871b254e000420f8223224d02d60098fcf01fe000a04fc009223e026c38d93d10081026e2a18009223e1f3c95383332242157c037912680c31d748904055883e15343a987d921ed00260098fcf00aa3d74004875d22420184892800701b206dc0da90ab20f60614759825303461c6c0b8902f0bba0cb4893406180aa3d74004875d00c1015602b8001014e0dec3ed400f80263f3c1008207001e42aa003d12501b2004c7e78045013e01542a180b52242001c88f8185001242ac0ba9123205e136496787490135001e2758006816b004c7e780450abe159c893902f00de03fc3a592c9250e2174093911f0a5a01449e04055813e449406c80131f9e011402a91210eba448c26c84e901361cc43e68503224a435c89385e500b306148554055a24a004c7e7804509d6015488f800789c612c40034055a24a13ac04f80131f9e01140c290ab02ea40bc07f81eb00aa448c26c800703ba126425b85e30a5a307c8944055813e05d4817818521560144892845700aa12dc73b912880ab115c8928059224e122c24480550afa02d204fd12500263f3c0228eb301de139404f40efa24a3acc27b911f01b2094c83185572246449c88a872b25624ea4037c0131f9e150c2b38897205d00268318009224a01860688017908642aa004c0091d6615d4037400981b203bc89084eb00263f3c02284570a8601dc38d87cf094a005c004902f0ac6449c03080f1215501860098fcf036e179403040f18a86115c89080ef01b2004c7e7804500ee13ac38d87cf094a005c0018009801247e4254841f20f639e4893406f88ae01ba077c45709ea094c0288575091103ae2f1802c81d3004c7e792cf0e964b2426f877e81a74b3c81740d1a24200046f980d101d23acc4a88509224e034c7ae804f015207441e640e981a244840098fcf00e6036c06b871b0e421dc407381af036e3d744958eb90b363de489385dd08e240ba073c0010a12178c2fa822503de449a06bc01306223f3a068d121042a004c7e7907b020206c40f480d11d6600fc06d80e70ede1db496e929900ee066406b8f7881cf085489080d11d66036c0098fcf20f607a40d880010ee60892068d07b002600044a88509224e17fc0688f5d009e077c05340d78b0a47aa069c5e301a6181485540d380263f3c00081ef01aa06dc112876f14424ac4103902f0a9a46fa068c0131f9e011404284f300d2178c08081f5036a181485580d51d2a10dc9dd876d05d64a640cc81730b0a0b7c2698aaf2225025681780ff083d00a68928095059e0b240149121014a027489385e309d643b488b80e5000214143f987f10f321dc4382803d1302444a04ec54d0a750256037845b0df2121c02dd0150cf900a6014845500b601be028848880b7449401484550eba448c0298eb301be004c7e7803f0bc647cc9a587ee80a7136424480571eb900f60098fcf041e0814105902f215641ec0d8873a8053447c2f19125005217e489384ed007a01060c28eb2807b12fc9e880df08a500a688f85e3224a42ac0148eb3004e0272014c75d0a76447c892912309aa13a407185e300263f3c0f581dd1eba0f340d782e30e75009e9e893470c21004e014801301a2447a009c02702fe3acc0298f5d007a034c02091250c0a17d4855912700b6448c278844d09ba01bc83d8013012a1f92009c1092246004c26685850355025696e90ee80df06cc037405b804e00a42bb875c808300a40bf8eb3008213b42749127276a448a029c00100264a92024d3b5224d00a60bf8eb3224200a4892825309d6010488f853f0082447c06f8013004e178c000875b25223d7422b8ec522461c9426c81e680534484013801302fe3acc30285ff0bea42ac8938029223e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a9437390d3005a1be44a1867d0a0e033c30a8633027e26948f5897b04120d4a016c655006a00b430a86a50c6604fc4d285af084900d632a802d0c2a385c319813f134a16bc1cc83050712147416b403183220df2016c6150cda385c8bf86608053185c61a4025844207f42f74017806e009414b400f801e35bc00b85171651004e6b88013197e31bc6b9802787f216d2009cc6f1ae201b46b99305107e004c3d9879f002e2ca41a592f504d6440416e83db07e20de200bc6671a55004e0338bac801f198c695400d87fe3ea2003c5b100f1000e35782e48003003c7598007223e000426084bf0191000600691270006004c7e7800f1d6600fc00088a700dd0036001855f0001000e00680032246001c88f800f1d6612fc9e880270e361c742f187c900c20a842379126800f47a4000c001215605c4007902f2242000c89180131f9e3acc01f8029000e005c4b6400780263f3c003902f01fe000c8919121089e13bc129809b224e107c728874a805340bc89080012156150c2a68839224d005e3ea87d923f21c9405891be801f000402c4007a05e001c006d1250002005a003c0032246000485584d909aa3d7488f80571d4a070c0d781d520f6001c06f8040800f07c40098fcf01fe000485580032246001c3a592990332161c89382050ed1001e0f884f500263f3c07f8003224644842778069000242ac045841f224e08140c28eb304a600fc03b800d008e1c6a000c0131f9e000401481ef001e449400380e30bca3d74016911f0eb606bc112876f256200c4890803d012900c601481ef001e44942f280e3000e3d74016911f000200c43ad81af044a1dbc9588057015216dc10a80032246004c7e7845500a616cc76082c1035a40bc15292ce806300b488f8031205e00d4077803d801e448401e817504a500f60019123089e4b7495f800f224a038c0098fcf120a023c8b68eb2806b003c01491250bca038c00191230fde47ca018c0131f9e03fc016911f001e00a489285e501c6000c89184f10a061fbc95880c4805b003c0038f5d005244942f280e30006448c27881ef09aa009c759802d09624484257806f0ea61f348f9402d81c613fc3f88771044a06bc1e6400f801e023488f802903de000c89180131f9e00b40188f5d01aa13743bf81390e561c9c2dc92b104e64b3c01e4031801e023401481ef0006448c0098fcf006a448402a85c900624ac404e8f78806b003c0019123011a447c22680131f9e013401484f103de022c0008df3006a150c2b3806f205e47e403280ff0e721c2c3a380db222e01247594031801e004c7e7808d223e013401481ef0006448c02a85c9257e4b74053402d805a003c0019123011a447c22680131f9e013401484f103de013c7ae809f224201542e48031257e4b743f184cd08ea029e03b896d011e3aca04fc003224613c40098fcf000237cc01a85430ace40bc3b98288809f113426e877f207a133201ac4ab004a14240538707220d00c60078003224600a427881ef011601a402a932a805b004c7e7808d223e01340148003224600b483d81010362161c0188126805b023488f802903de000c89180131f9e37cc01685e302723d7401a80db01c23acc88b804f0fbd00d60168035205e05d42ff85e3001e004c7e7808d223e01340019123005213c40f785b701163acc031830b0e6e06bc96e8e3b00ee0e542cf8f790a5212aa01ac02d0bfe178c00780131f9e023488f804d0006448c01484f103de022c07f8fc321d206bc2a1854d224212ac01a845f0bf502760ba809d01a50156046911f0006448c01484f100263f3c06d80e11d66445c0ba82cf205e44a407f84b300a9013e19b81cd25c900c63a18430801f003c759804f0002150c0479121095600c406780b320f6082488e8321013d02ce01480b30006448c0098fcf0362161c21887550ed6039a047c09d0051003e039804f0a86023400784af1ef1003e0468073009e150c009911f00520854000808f224212ac01880cf001e062a047c0131f9e013405980770e361774817808f013f19cc88b400f8006448c1038fc1001d013e05980131f9e023488f804d0006448c027902f013e3acc05a91211ef2151205ac567095d027e027853a811f0004190831d223a444c0489344809f02ec0019123011a447c22680131f9e013401481ef011603fc967933d011e3acc0748f5d0092445c18e91130cd615b416a4049809e0b0c876824d0091023e8fc872101ad0236047902f00263f3c01480b5259e4ac43b7808d013e02cc075873a813f00a4047902f016a004c7e780ff0006448c27881ef011643a43a380d5013d02d62a1854d01a1023e0ba80d920f6081c04780b481df159c9d440d99d66004c7e7800322462d5c01440d1a7524482062c41f259e0a94890409f9eba445c19b9134811b004c7e781af036e3ae47ae4029a24e000c89190d7224201a42778029011a44940038253096e3d7489482cf222e027c21a911c813f000c891808b012720bc5d98792811b026c8934029a24e00044dc80131f9e449c0148eb3007e036c03b871b0eaa4a9c001912321ae448427780690116001c7ae8093205e03fc0f5814d0fc20234105821120f6447420181728127449c0038f5d041e0232024d1ab222500a604980490136027c2be8028813f026c0038f5d0126012410a809f20f6) (ReplayFast.packedGroup 6 0xb44fb401580460f9423089bd00aa1edc49e83e50056008c37e8087010a022430183df07c223b41f883510d52244415483b103360054312843f26160c0479d40558056227401186fd010e022c0428765101e3a0c3c788ed0cf62762015c0750046019c476802b07e216c411f83e7010624f40838055023228a40674075918a008c1ac810a805701d4011c023014e03e449e808b010e008c05380f913b200ac4de878f10221ee4059c603017d00ae053802301f22764045802b239a15d44e8402b8046029c07c802b11da20443dc80b2821719944fb40f980ce03e2084c92f020f3fb430140f98af215fc07c88e3138625fc4d9892f0c061ed43fd8fff133903e62bf8579015620443dc80f90c06041a07cc0ab101a201447088db01f2237a083c0ab101a2014493892d124203e62dc9393078d02ae043808b0f1e47344d840a7804627a44ea8579138e144c043808b00ce164403088110f72180c0264023814e1bdc351938d0256008c1dd83d101560f1c1b680f90197032c05640f982f60d041b740cb878e021404480f90196197c7ad40f9878e02b4042808901e3197c7b640cb8c82197c10e40ad8116021495e8f62804704ac37b86a30dae1b4c9c68087010a008c05580ad04ce3cf429592f31dca19b421e40ad810a02247b240ab8bc2235407880aa80474e3404380850112008c7b280cb20fd008e9c6877d0046102c87982668047021c042826705d214ac01181a5015a3cf2053c0a701bf27dc33189a8814f029c1a2889c814f029c05fc06711d9029e05f80a7118902fe05f8539137902fe04380851d061d7c96b80b38c0624f2053c6671351028e33388dc80e3198c3328391022e06bc0388b0915aa2c7450086b30d9a20fc41e87b30f521acc45a8af715ca258c99285d31d16098c1288bf7064607a4110878d109a144427c8ff280e3187c3648a41022e03d41f68fc90b6601c40518141139e0792038c11701ea0e4430f857507da3f2401c80b7014e4ecc3c089cb00e2198416e80b314c20cfc65c8c6712c6303a059ccad18be258c60340398a42147428f80df016600e2053c39101ea187c2ba8d371962353405380be81eb042c07a866301f2354207ac6630c3e155408484790e521a1432886d1107e2094315826b021621243e387b301ea045c1c88665020e0fb408793b918d619441ff87ae821f080c6094107820e2c62084c10b022e19943318ce9180a19448eb883f10921f1c087826b256e0422087c7b3162e0fb460293b918b9042e1c88665178a045c1c8866315ee252c5f58c9907da1acc328872907ee03d436786850a1e32b441f8caf104a1ecc4db8cb90c560cf461f826b177a0c4a053cec7107a1ea48ed883f0c9618343578117035e19940538c0b0e12304a053c7b307e647442e993250f2e06545fb85132622029a084c0671731041e5928a0115aa4c141ff883f24d61ecc2db85bd163616b444c936d15c903e660583ff0296353207bce0d0c5503d6328832681e349e421e40ef9bca21ba075ca85196e087c6a740e98cc6366a06fc0370c3a03a2048c09101bd03a617380de81cf002c033831681c71bec0c7406b858a01aa06fc4d30cc1036e8ad917d0832431a06ccdd10dcd03562a188e90b86035206bc6631a6503562dc8aa681a71bcc32c8ea681a34bd402640c9a71606c497e40c589b6406205dc06d0da102d6359921110823b641c386cc81670fb40f1404586ba364201fc03f008902c607b842a8153195493440a783e24d3204fc3ed1791027635b850d07f21c2450b88550c42269a04dcf61091502561fc867e80bb023c002802d0caa3bec1bd8e17027a09ac1438339014a0254036805d107e1e7c97a8928812b34646928c5914f2277c653408f800a195470b828715a6199c5fd4005800a315202bc06d260900160478057090a001402b86a31312025465183e70cb20d041e884451ee9025602b809b1a420dfc002885510b61e7c3d987c716b6474498b826b0bd6025204dcd210b023454782809a800b015c6908a77000a328c089885b1a4216042bc8d150e120292002c057000a0d2c2bf8a7719fa0da404dc5790149001637983611a4209ac77d812b1622196445b834107a219f491789750d8213d40bf92e5014a0b1c0028d150afa10e202bcd211a3e290403690b904d601e452089890136015c651408d8df6440416e916907e2023204dcd211a3e1ab4520806d0d9a21243e3883f0f6642e413583f91ca64c5c14a809585ba0ca42f68b10811f019c5ca408d876e4fb203bc191009901be73a804c80c301845cf86630a2e2f1a030cac70cce2e7a02bc6fb00ad0166203881680af0edc1a081be80ab37542c68119031a395a026c04d00aa32240078c53190e193c0338b6f0d5e1b2c41f87f900ae38d4344853100aa003c629847518c50136643805700ce3bec5b78be11db21e7477d8be100ce2dbc05f86530de601542bc90050d2a013202bc26b071a02fa02ac57f191202fc629806716de01545f086b3190e193c365883f0f3e3aec1c640558afe322403680bf18a6321c32a857518f6060c24d83bd2329014e2bf800e809f0f548c1404d98f6003c2868f310c1a3214024c9591da1011e71384b51c450116022804d1c7d01061e78be4805300a456e403d8d8605ea01ac475120500b632a802d0df219f42ff86f91c2e)) (q (ReplayFast.packedGroup 6 0x16e31a802d05860f4c02d409398ba0cbc52640118022024a083c0112679040e0088a0c81f3004439a40f180221cca077c0110e15006e008801a81bf004437f40cb80221cf2061c0110e6d02fe008870c8173004495d40b3957a040c85c8ae2815f46345dc9194815b36c45598da30bfa323a053c50d0b86285a051c47b013311dc2d14023804645a2045c4790b1e3072044c873272d021e3318cae810b019c83340839db20c6203ac6cd107e1e7c97a8a511d7e31b202bc665177d015602b80551679015e3338d4880ab145c6ce86631a91014e04c831080571ab410b85c71f2500561bd8a3480230054029883f0176015c4a08055011200ac03a91d10f6a484400a8fb700a620fc35987ab264a02bc00880b901063b1c76d92028107022400a802b00ea47443da80b513f901d6029883f002a1b4403388cd0112021c4f2826b24fa242433188fc80af00544f8805380a61ecc3018361124a199c45886630a2e01d2029c0670f6600ac043808911a21fa4478402b810600ac00a80a3010a00540298057010627f2042c01500a602ca041c0a70056005432a80a90a2e0e34041806d11f647ac8f49135078e05ec0564083805602a428b838d0caa022c0428089273e020a059cec7078d029e00a80530166015c03388f100561bec04380890682250430189e50f6a09ac1e49211071a228c96380a7138209bc29c88ca816700ac05980bf00a6426400a40bf8152145c32a927d11f605ec8f4913501960f1a059c0150056028e1c88053000a242435980a30c9e0f1a053c01500a6015c4fe40a38d9a0052041c0f11f31014e015883f00a6019c3d980750f66198c46e8603124901d630788e680a71a9441f880b0ec2021c045808500a61bec016804d00ce234403a83e512823f2c497938d264e3a7a03ac8b10cce2492029c0670d4a00b441f87b30c06018437d880b0ec2021c0458085011223c47e588e3271a21bc0dd83df042a0fc482980a3115100ae015806706e2257400a83c707ea02ca015c053107e019c46b80151d4600aa029c7b300ce02ca015c6d100da23da00ac06700a6005403a802b00ce22a2015c02b002a01d405f88bb1bca1d8c9088083014e22ac9cb857f117101d605f8067010601d4061806101de1d842bc88f120162382061c08307aa02fc01580df018615fc92383490cca003c34a884f1d6e278206fc0831df600ac6f280df0ebe4b5c30188f281bf00ac6f287650f8a1d8c908821f05623b62061cefb120d03063d8931681571994002402b80ea00ac43880a79df6020a015c07500ce21bc00a886b010e022401582fb13ca21d2015c075002a21ac033886f0692020c0428089018609ac1378ee111290056041857f017e019c0158075002a021c04580850156238c46b886f00c2029c287821f147102ae06080bf010600ac00a85790156048474c8108815726cc007894d015620246f240c1805601d4043808b111a22143c788110f72180c43a40b391ae180c48d402b8056250404180750166019c43786030f6a4844060888501be21c476c80f90af2222207cc26b0ff6143435f92090c16188c23486371129037e30187b50ff6020c03a8087011215e41e089e5111248243148961112903062bf80828167020c2bf802b010e02144e080b30f6e1d947418054816700ac3018054814f019c46f405580ce23c2015c01500ea015443c802b0166020c04380850de64c9c4a689491236198c4ae8ee105223a6c46b40558056020c053857900a9029e03a802b10ea029c3dc885b0e1222242bc8082816701d41f4800b00a6015443a80a711121ee42a94055810e02246f2875f0ece4b5c41187e9130624b2029c08300ea0054043808510f2235c48d86030f6e1d94741857f129900ae0418075002a021c042802b10f2256c37a85a90182246c46b86030f6e1d94741857b129900ae029804d005a00ac4994053810e02243f487b70eca014c02a806700c101563db8765053a0154059405380ea014c448802d112a198c4404053810e0214741808300a602fe2c08082816701d400a88d701de239c0168060814f01d400a8087011221d43f48878810701d444e801512d2020c4f48de50ebe4b5c059893c810700b406f407580ea26a4331837b13ed01d600a8581010601d41df8087011602147bf80f92119020e03a8087011602142078083017e250447983ff014d02fe03a8083081e1a8c043808b010a02fc48a83f321263e2c0e681cf20c102fe03a8083081e021c045808507f2029e84980f91f15020e043808b123625bc4ad88f7080e4bac3db87b9101e216c7e592331e0a25542db90cd12a501d604380750b6e02fc77d8083123623dc97593151e01020e03a85b7017e3bec2078277010e029c47983ff0105029e0438089014e44ca05fc07504ee3bec4a0896f081e24541f9808701070f548444075817e03e405f865f020e0214044808300ea3d9a041c10f0106042a087c3ff080e246a085c8f707f223ca083c0f9020d01d6042808900ea103a083c94112de021404493191ece0fcc03a891481f3073c0e69074817f197c0438089210a1bcc75e86a3010e02240e9906b017e179484180ed0a1102fe043808912b627bc02688c3014f1ad41e34083810a022403ac3c11ec9015633188dc8057198c49240238f720bca00ac0230b02005446280230cca) (q (ReplayFast.packedGroup 6 0x1a8c353800d0cd60014709848706ea3822006c0030dc21b6c0068e0b21ae0614304400d800a383c35286a7096202aa001c0110006370c002800d1b8212c40398dc680230044001d0d70005004600280030b6e1a9435186a7090e056c00884bf096a01f471285f522160f0a008c0050d4a1a9c24380470cd6023a001c6a70d4a121c0148065030e030c002803700061304008803b0d4e1a94351800500fa178c26080430cd605dc6f085f3035e01e415780188023001401b802900ca030c00184c1030e004401dc66b1bdd00460328181000a00dc01480c30006130437086e30db6004433583fc8023030c0f786a30d4e160c2a1806502ee001401b802900061304188871b254e46fc3358de08007061c6f480030a1206040768dd300a6373a001c0dd000613c48318e1c8007061c6f480dd0a0e000c6ff80630cd6388c01d80111c2a033c1048de31d0238742c386010302374a06ec0050cd6011a061c0370052030c3358e308187001435286a70982121c71040658052001401b8065098219ac70940658d4a1a9c0554037805200dc25780dc806f26ac6e4830f0a8636dc6df81f900ca000c6de8187030236e46da80e1237e4ac40018dbd23fa418c01b8dc5077a0aac2788dbb063e030a06ec6a50d4e0014243807382b619ac6e5402980e636fc039802902ee36da039c02901ba03c42b3817700e503c66ef830f000a47a425f8dda81bb00a436d86e10d461a9c25780dd1b6e160c0b8860881bb001437086db0d461a9c2c1860902e2377c25c8ddc8053001401484af01ea03c437086db0d461a9c06e40f580521b8436d86a30d4e36fc06ec583030e1822047ce1b1c3e12e46e0402982920c3c83180f5011e00a40fc8e2d1b9215a4715408f8006380c6de85691c0100a6001814502920c3c83186a501ea47f42248543000a01940478dc71b92371406e84d501f20c7c0148dba81f313b405c80cb01f21f9c26686650b7a355a047c4bf1c5a38a4278808f020637da07ac003028a052418791e90a86387c6e08dff1c4213b40fc81031bea0af470440dd80064f5c0728dbc811f0af4707407381e20012014c2bd1b7d00660018e051bf603741de83cf1cd6103c70c400381ea00643398029003219cc0018005096e023c6e340198032000e00184af00e60b347058073059a001425c8e0f0cf201ce00286a50d4e121c023c073008e056e0ad846b1b85056e25984bb1b8103d600184ae811f0b2c7074029800a1a943538e25097a121c70d40198032372c1658e1280330b341678dbe80071a3c9e480191dfe000a00cc003059e000c04782cb01ea00a47f0800102b6150c6ec8e130d4a00141bb864f248200648ef41078ca20012014c08f00060b2c07a82c306821a8c1a183370d4a1a8c6f880011c26190470580290ace37641c2840f1c0d03d6346869302c102ae2438e0880070d043398002801b1a943538486800719b405583290d4603d41a18003001a0014326816a801b1a943518cdf186a00346d840f58d4a1a9c2bb80f5000a041c0b5d3d91b9638bc8f484bf1c45041e00283770c9e338c61983ff19b903c670784b91c1502ae04786931ff9023e15b82b5057200146df8e13098212ec70491e91c1501062de8106800b023c00280410cc633ca020c041011e1b62020c041007a001407880ab025621f2055c16b008200f40028efb0cc625cc0558bfa82d7010401e800500ce1712083c50f142d03c6020803d032502ae1ff83490d6a18348cd839310aa215c42d827104da189c3cf88310f5a20543e386472442041480f841d08a21524052c1eb020d023e01e804080bb086410a805c808301045208041000a023c3318a6f008205ac05580a501760014331884900ce2e2c64c811318990296020816b011e29ec00280bb107e019c5cb811f1a0215d40558ca910921f1c423881300da198c2be80a50d62265468d821f245248f44f385ef03f6170419080e501e102d640f85c307e21c7c33b40ab815602ce44383b919da1d041208a64815705ac0208005015603ec04780bb107e01b40338abd162a2c3c508811f161615d47d180a4811f0104002866319ee151c0b58a8119e6076c64c405d87f20ea2020c61f00ce01041bf808f00ba1d32047c16b008202ec41f879f00da019c28b838d04d602ca020c04100ce187c047837102d6145c57a404182d6019c1bd804080b7150405440418c2a02d432a866719321bec02d8341008102d6016861f011e0bac42982eb016a1f0c333879b19ee3dbc677416d86760d7a0b5c3a30a2e259a0b2c28d071902fe3bd80be82c7019c1fd414f92c617ac1869324829b3a8c14f414b8b6247920a3c32904d60f2a0a0c26b00f1026e04d88c0807b00f47708efb0682050201ec6f30ca600b433e83d30ca60f5437982d9007a0b6a06ac0d511d208cc54e41418922194c09fc40f006645da09cc6bb0741045605d909882231ad472240d181a20182087ca911b12145c59986671a75042e24f810b178a0a1c660410b8216003c66381110b8632ec2de8cbd0b6e043c662894f00f20f2c4db833c8223043c6628229198d043e6618cc70d6a042c0078111021e38f4069410f80ce3bec5f6810f04d62dec57c826f1dc23302088ccc70216003c2e185791975043e085800f198e15e465d8b7b10c6402a085c02d178a3302084c16f0735) (ReplayFast.packedGroup 6 0x1f1c5ad8e970096015461b8ab917c50156359814f085e3242023c3ed15a2010c41f883d10921e7c3d991db0f8e2d6c20d826b06520c4c16e916917c639946484043a4822f6201bc0c500ed00d6540807904d60e4401a814d006d00d601b8005006a2a0403c826b0722010c03c826b0722490441f879f008e285476c8c2b181a306427d853914d20032023c07904d63a8c52140439d4630da01ac001214e000437e83e5006e0e4400284610dce0aa4003800d04d600d43568043151a3fec541404380021bf41f286e7000e09ac2308037072228547518c18806b2ad46bc80351aad00de0bc839107f605e41c8800507ca2f3c930883f108e1fe4409803700c22e846b08215208900de00083e50df604ec006839108c22e848e78bae801b003401e804700ae00dc02140519ac2001201bc085082e0034021805500a20dfc1ff80370cca103c1ea92470b0215e48fb8b371f5a2cba01bc043001a015402880690c1a198c03283ff0d720d2401b805b0b6634a405385791a6901a602186631a89019601b8d4100b7003472f803680a3003477d8043001a01540288c250afe15e40028c2901163052021c0430afe0032021c00d007a0154021800d1ad201446ca8579000a3c2c6c140518b020032021c04300ca0032021cefb001b0154021803700a20dec02d800d2609018e135837280a3000402880430c3e00dc03881d102a50146021804700a2018c57e802715d5018e02180bb006e0dec332805b907e1e7c0238ccf00ce32045df8053a5ea0d2c039405180a2145c4b28c8080a3145c021802700ae011e54080368087351c02380e8806f00dc021805100c600dc13c40438b02014201dc479000900de03a804300d200dc05d8055010610ec029803b0176016c41f408380a62a843318a7e806f01b40348075006e298c197810a80870144016804280d30144033808500d101d62be805080e721243e3883f0f66462c98b89b521b901a60168bbe80cb00f46134063805a366a02dc11f18d9014e0168051800a0144033806300a62d6402a805b00c228ac0328bab141215cc5da406580a2019c031805316b20154030805b1e1615e45da406380b6014401e80631542365477d8c2700aa37e424781210a6e15d46b4406380a23bec031879f0f821e748ed805500b6399402a805b184a28fc1238bde80c7014402a8063147e020c3138bdf258e0192031c05100aa3b643138063272e01962bf86590af20f5429e8d5f2341018e02886590af20f5429e80d52341016e028857f006e042c01b805317de00dc531806716fe04840288e370af23322029cefb00a300dc0288cd100a6015e0438cce80a700dc0338b7f00aa0e34135872d1885014602a80511b2e0a8c367806700a2018454f843b009901460288c8300a2014c02b80430176211c4098a51043e3afc636857518f240a402a405780a6014430a805514a2087c75f8c6d071a09ac9208ea3107e211c5ef879f10260d9481483470a3631e2029c05100ce2db2028c06700a228ac5e1821f00ce1a02028c05104d64bd43cf87c100a62a94123805480a71cb402a405180f22a9402a821f1cda245c6c281210aea35aa021c0370052045c613403780a6010c07d80368087019c030803700a2010c02a806d009a050485c405380a6016c02a80570b86145c6c186631a69015e01b805100860154036833080a7014c02d80510086015401b806700ae018c8138b2f07ae19dc1f882152075018e02d803700a2010c05d8847102620fc3d9805500da19946408aa11b060d2c72790b9205206c417a83e080af015c562405b80b600dc028804300aa1ab40368575028201d202dc05300ce00dc5df866501662b12029c13d006d014677d8036808700dc02183e502da010c01b806717862a946418d9700aa0cec1f283b919da1d041f8821500a235ac2ba8d8500460b741d9405182420432021c03720fa04f46cd403b9d7e35a201bc043007600dc08b8c2700a200360068d9880a3015495b930500a609ac41f91010f660b7402840539672015495b9305107e0bd43d98051a73a320201bc043006e366c01b82788087010c01b80478a2e1022021c03b00f209ac28b8ea315ad00ee033803716b22f0c08b8bbf0a2e016c033803b0aea2ed201dc067005a018402a85c310ca2db201bc581000a019c2bf8579006e00ec5da8bab007a2efc5e084790b1e015201dc03d0076010c2bc8d83184e022455040438afe00f46b4403b8afe00ec332812b164d00ee01b80550af2001423c803b109e02f41a48bde80772a4c2c78aa2806f15fc2bc806700c22a7c612800f01123602014c37f022e01e4135801100ce3a8c5c1401180ce004441f91d6802300441bf811717a62ad4359879f0f662b44648837701923aaa00cc06717a500460088141072500461bf81170022019c5e7401187fe001432787ae801b193c00240039d2227742f74001800206240014001801a000c35286a7000a0044709866b1c1e000470591e9095e38242af81851c220f0c2f28de68003383c351800500061a9c034858302ea150c6ec800109623822000c0030dc21a9437186db0d4e0144246844902fe0b2415f818501b237c40008de70096092c07f80a48023001435286a70022382c25980aa8023003400280030022382425e8e0f01e61422008c0030d4a1a9c998400d8d4a)))) (q (q (ReplayFast.packedGroup 6 0x1f1c423881310161fe43cf803f07da0344012806f004e4bd41b28687103a248c1a7834d08fa11cc08c801b01de1f3494f800316ee085400685ad045637540674027804e2d9a009c00704d6198c05d883f0f3e2e6497a8c5c800f01f405d883f0ff21b240028087001a408408580070026198c699831518b9001e03e80bb107e1fe40028087001a40840858067007e01e41f687b30f3e01b40038663173234cc02e8c5c810f1b2401f807907da021c48e8337063602844df858280fb001405d883f0ff21e7c412806d00ce01f413580990c563834044409981324bd45c940898d0e3d4a037c47901ed00fe03386650ade00fc1c880bb107e1e7c03788fe80fb2a0403c406fa5ea2a040a0406b8b3e003201fc665050604d403580bb007e0f8c3cf861f06964bd4039816680d7187c01a403f8c3e20fc05d8034805f20f48ed8fa6803f01bc00f802f219200d4033857500da01e40a88ee502ba0ef41bf849700d60ab4159904d1fe23b9c84885e91086121c01f874f259500be00f90c905fe00d200fc01f0462105200fc0e700ce01bc03e802f003e0a5c03c407f9e3a2f4a03ec575006a0574362806d00de01e47b883bd0042005c121807f000a01f4044855b0a6a0acc0574089806a47f4828407d800a0554058862c80df00d40448691047201840268575001e01bc05d883f0ff21ecc3cf806d046e01f433180a506063504658805d1aa102963cf862901a101f611c8089042a08dc03e4089842a15d411b8089017621243e38847102620fc3fc806d0a8617bc45784ed014a029c4fd8ce108421074072832103f6032c3de85d1060613846ab40a7842a02ec423881300da22bc2db8e6f014e0032052c06d042a22bc2db80a5014f16b494b40a5817620fc3fc800d20420012044c06d0216022406b8e750cc63172044c10b1af2306c523406f846e08e410a86e500160714052866501122d0c0378afe811301b404440a580da01f4044c8af0b6e226400685bd02cd01f666a806f1b4901c601e8da080b311d4002404580b2011466f8a4b037101660dc807d001a368c6d880711b16170c647804519be022461a80591e0a02b40c68859046e04dc4098d7704be3552044c04519be01c403e800d1b4636c46c58c8f011235dc071822d156502260228cdf0772323c0528db106ae2acc11b874080fb01c46c580a5191e011466f8089156606e429c87451aed01c60028c8f014a01c42ba8db1001a368c0528c8f008a337c6bb835715022aca038c089156615d46bb807d018d01160528071082e36c4647812d069601146c58bff0d6e38cc376832910aa216c3cf87b302264bd486e8ab304d60b7417685ed168d01166478071001a105c6d88577008a2acc0ac8a58808b01c42bb8da3191e0d2c20b812d001a36c40228b4706860c2442a879f0f664bd417a90dc80e3105c6d88089191e04b40388d8b014e368c0ac8e6c814f1adc0448ab300ce2f44089885b0dda16dc054828b031a029a054c08915662f44089885b0696142c33f868a814f02ac2be8d7680e336c420b8c8f025a029420b808900e2395c48b818d228a0562044c1b9014e022466f8db1008e0112053cdb11b16323c35b808919be019c5e883f9069602a4376885510b61ecc3e383dd083a085405340a980ce2f441a5808919be0fe40d785850b9a02a43cf87b306ce0d9486e83dd0202012c12681990eb21de413a82eb037102a60448cdf07f21adc42a86ea811316b40444071956604846bb80710afa368a038cab3024235dc7b9821f191e39b46d84045991e02a46d189f90aea35dc6aa80b3042a1a445e881af00f61b1405e85ad0a4626dc04f826b00e22aac4cc90bb031a0b7402282d0817b00348038004816735542ba8d77191e02a44f18da323161f043e2880b102602cc006819d0a1e162c26b91f081671ecc0d7807b13f226dc19e869117a20d2c3d0932122d102a661a8c8f00ce278c6d181af17a202a42de846526b2408c42a885b04d60bec3d98b4700f62d82054cbd10a86278c00687150b5a148c2db85a1031a02a496c8147037102261f380888157048472b40a981823c62053cc8f0f3e4bf42d68119031a0b040dc40a580ce2f42047ccad0cc6199c665851715f50006000814a81170004223408980023dd2043c001123d021600080cc81070004445407780023e9203ac001206501c6000825c80d30004373406589ce14ca02dc0350a2e00d432a805b027e0e3202dc03500ab0f3c01686550df602a41a0913124f22a5201ac043006a015402bc001022e07440384055854e10bc67d40478002074201ac001006a010c038811703a204d2021c035008e010c02a85751995015601a804317e61acc002805719aa1b3c41e8803008e01540068c4712e2338202ac5b90a26492c66e404380ce01542338bd30d66010c75189bb107e20f4424804b0f661ea43e3814f1921015e2be804680ab019c02a8c3715b62d742098be280ab00d403380550052290c5ae8c3717c610ec9204055800200d40238575008620f48ed8055186e308402b81d11855015e56892f680ab01541bb842900850156023857511260fb42d980670d9a20fc02a8eab042a1ebc5e983eb1921015601a8ad0808f00d4033804700522dca023c04719c22b446714047808e2d742178bd2808f011c021883f107a21243cf87b30f52) (ReplayFast.packedGroup 6 0xc44f4057800634c2029c003182101460018b22809b000c5d2404b800634f2024c003196d010e0018d4e807f000c542403980062ab201bc003170d00d60018b748067000c5a0402f80062c12015c003169d00a60018d5c804b000c6bf4021800631a200ec00317ad006e0018a6a8033000c55d401780062cd200ac003159500460018a32800f19340024003800e01e400c8011006a004405d8003002d004632a92ad00062294008805b0c5e09ac05d883f0f3e00841b283470caa01b41de851b2752001c0018ef71f0a006c8a8834f06d60014241837f04fe3f8c00a852d12ee23640ab805f209a00948678a53003a02045804025836e0bc43814021802218bc00d800700063bdc02d80bb108e204c32a848300da0dfc13f8fe30a5a019c0308943133e236404580fd00420ef40ab91511f0a413409480970e7e0e7495387032051008603683bd1fe1006e0088655090609fc4a1812e800700440038079050e0a1413d80030aca122c08440038032004402d80bb0006001c03c8287001a211c409883f0f3e00142ba826b00ce14dc0688f9b0036355a00fc51d0019001e0088575002216cc0038077000e0fb41bd81670022016c00283ed0dbe02ec41e8803108a1f740368025005200ac24d911b001a05bc0108469003e13d426240218dbe004428e816f0042007a015c05b002a019c0018cdd00722f3a014c01500ce000c5db802b16610096008805b000a000c36f80bb107a200c42287dd00da24d463e8c8d2236003428e801f09ea47242348021918217d40e5828a803f016c05d883d23b60054364823d1925001e02d80bb000e0fb41bd8016800f004402d80bb107a476c03680050b66005400186c906f601a400b8397000e047405b8781139619a43378009217a14dc64991c71aae13ec6d240178006005400b803702ce00cc24a401b80b602ec001802f1a71005e0018162802b2a0400f800d004a019c02d83410036006400a801100f2005c0108f610f46026c31c8064803f00542498029002a000c012801f143100a600c805b017620fc40580150022000c00f802515de2cfc9cd8404803f007c012c13d00b5007e02d83b70682161400c8011000615d429b85d922c20bf47c1401b802a229200cc57d0021005602d8a810282292c28b80bb107e1e7c008857500ce000c068801525ea2edc05a8018802b145c0088575000631f405a8c908023009428b801f003600d40148005007e09ac00a80bb107a01b4001804308ea00443568d568087009436484ad004e160a008c00308ea00446324027804e0032008c0110246046c01282eb000611b423a852f13424ca412780be807f02ec41f87f90f3e0044001836525ea1a24298847518c900a600d80470049006e00f8029006a004475f806d0006019c012807f00362952014c01f0022000c01f80290176010c533803314a9010e036832f002100a6014801100062d9201fc01100062c1a00fc0250a2e000c6bc8043003e306c2da401f804a0f9452583ab003e4112012c05b017620fc3cf803f004a0044364861512860594024826b04fe0d941a380830b0501261c68024807f00b4012c025042500e605d883f0f3e4bd442487c700da4c5c72989b50431009601a80250022012401f8a81007101260018784807f02ec01980368073000c24a40378006257a019c83f0f3e014a015c0031996104c63e40258022019c0018423002a048414940159c72004601b800302c600cc9208003006e019c0088b83108e204c01a86fb00ce000c19280fb042a2e84028806080230bac0338003006e005420b801116ba2e8400280bb107e1fe4036801500ce000c01b83ef006600947ff8577176d0096001806717064c1442487c7108e204c51788e50d5a01842518025005619749698e69080202e201bc51700b602ec41e91db00661ab400a80790caa004a019c0030032185432a8048802b2a040338003002a0dec5b8401580ce06bc0018033002a0062019c067000609141bd8b82804f26dc04f401ba60a20fc3d9800300ce28bc85c826b0119004e8bb803307e21baa003c51d0a3e1a6c04880388007198c0038003007e004c1f6857501c632e4656839914c232c2009c11700f209ac05d883f108e204c4058003007e15d400380130a720034033801b16ce29346358c5f103a172c2308037244d006e0068117017620fc40580030aea006c5d38b9b094e289a009c07904d601b465c8c3f21722de41f4829a800f004c0038c6a8027001c08380030aea14b4009834b003606bc4d68d3f0d6204546ad9259107a1834322804b0e2209b428a810501be1cfc093401b822e01e431d80ba8027001c0338ba6800f041c0018575260a20f48ed8007002615f403380610e122e6a009d305069601cc85c4007800615f40268107000615d47d18c5e800700fc02b80670026001c3318003004e2e9a001c0bb107e01f4003826b00da20940018663003620f48ed802716ce0254051862a804f01b405d883f04d600ec343401b807e2de408f804714bd000e05d883f000e09ac03e879f0cc6000c5bc92f5187d000e003826b017620fc331879f00062e9c97a8c6a8007001c009861f0036231c001401b800e09ac33180bb10921f1c41f879f01a2006c5b38247144d006e05d883f0f3e01b497a809280071ab403680bb107e209413586631092)) (q (ReplayFast.packedGroup 6 0x48243fe87f70cca1f740d48ad9185a16ec004800709ea0012008c6631a6d003e005800d00760004008802300260e0c08780070669003600580010046006400b8013001a30846198c2b0106170c90a936f100e216402992f6801b002c00080230032005c033800d00c22f3c5db80830b863e7c97f936e801b00041ff80110016008c00b8059001a361c00e8083095e01248be400d8b7a170c69c816900522cc454b806300a9002e011801700260004007804b002200cc00583ef001a358a005c04b00ce0ffc005802f09ea0024560400b8022012c02c85bd0b860084005400d8b860162000c00100ae014477840018026000461b8663182500060128037006a005c71b8121069200b4041854300ae1a5c04489ff156a009c03184af000200ac00681c500e2012451180da804f150c15d8027095e464a01bc0671a0a2f4a016c01700ce30e46d78bd51416004c0118d7d021e143401d853110021e9c01680111db63b645a6826b0012345c90680ce806b00d4026805100ad00d60338039006a010401b83490c1a004c025803b0b2901661a483ff20464d6414c8132804f16e42e5802680a7014c01d8014800306f40004057a48e000202ace5f0001005600a8ad080a700541e240518d820002027c01519ad013600a808e809700540854049802a103a023c01519a9011600a8b84808700545c14041802a2e2201fc01519b900f600a8bf0807300545fc4037802a338201ac01519c9002e00086650cc61bcc58b8d2714fa018c0054033800200f460c8663180900c61ea8000805f149c5d4402d8de60002015d075000100a602c807d205648ac7254027800200f46d28027000e36a2013c01500023bec32c8143081e013a012cd790002150c32c84af1afa020c00391948017002c03440238af20002010c0210cc6000477d8c0480430054085821f1f7606a43df401f86921af401d860d1271006e77d800080331ad435b810e802b00042c086f70682005432c8ca4802f1604000401580023bec0008659010d004e2bf800080231964000400981a60002001c03d0003000428b80028003019c00c8001009200640008667005d0006001802d0056005400085750022002400b82c700650046004809100a1002600480010aea199c0258043007e260c40d88190f3e476c0018655071a09ac1b28683002500261bd8003804a000c004866300520fe4010400980da019c00a80270012009400180010aea198c02580290042010c01188171cda063410a8136801301b400d8001003e009c2ba80b70f024ecc02683971396002400840278df2006c000818f00d9006e0338003002a006c011c00300f60094001802301250096001801900fd008e00085750226216c331804b0e1215f4021401b8cc6008200cc05500f201b2008c01f00d50006000926f00d9000600d8019035e00041758011004a0e34001866300ae00a41fc8067002a025408f8023122e0a043e0826d04364d3c98b402580220064000826b050e000c33180570052022c011c3f9035e01e41a58365023e01cc3ce8855006e01dc33f800b010201ba008c0790021006603c800100460064008c0110091008e032805b0aba018c03a40198046000400c838d0006198c02b802900a600fc0238043004e012c2e1809d069600d200cc02300ca09ac012803f0032011400a811100dd00960008063008e0094018802900a6010c02583f90e12420442a821507d600d63488014804b0094018c663012d0096135802900a601bc35a80251c8a0052012c6c5006a0d5414780850262017c0af402380ce0fcc1bf80790002005428b80030cc600a401f8063008e008c2a180350e2a16dc006818d00e24b64135809e800301e4000801b804200463318517000500060008029004a198c0228003002a195401892ad1c2e019400c846904d6004485b8a4905ba0c1c08c8e6113c9000600d850f00020dfc20786b9080e1bac35c840706a2215442b87b30f2e1eb49ce860b07160b74330806f085a183431e8643000619548d7401b80ae017433180450006005432a802d1c2e003c037826b23020c22000c01b00ce00540008663000600c4016808d00710006024804307f21be40008125007d006e00d801500820116331800305220e32020c04900a608ec348803e80370d2c00d80030cc601241fc804080370d5c02283f906f6006a022c50f0caa01140374097850e000a04ac057024200fa049c663007d024603e8032802302342d885b300c606bc01080570092010c01483f900ce00441a5837b0006010603786b50c1a0102046c66306f6000a045c0670029022601d894480d70134035402b8052199c0154055827a0152043c3d112e9001626280048107126c002400d8b420032038c19f0019018e2d6800c809b16ac00640378b52003201ac52300190076038806e802b007403c80150cce013200ec037003a01343318003005a018403786b50022195c01a401180c60dec008406380c6000a040c139009501fe331804880fb13ec0024073809201cc12b803e80f7198c01440798df612841188241110e033a031c6630099017e0d0800c8047017c014804d00860124010804b00a6170c811844100c6008a022c6b5061223e442a400380060112039c00301d501be001834280db000c0dc4065800601ea02fc0030a490176001916a80b7) (q (ReplayFast.packedGroup 1 0x11c00f803c8013170c1c1803b007e020c9b7880710b2005497b400780ce018402280430b86020c01d9214800b002c006803b0002008c00b800f0022) (ReplayFast.packedGroup 0 0x62006c001800b0002008c00c8017000a01340038009009e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35150 : (runProg 6 (evenMask 217) (s35150,get4 s35150 0) p35150).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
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
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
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
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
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
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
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
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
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
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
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
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h64 h76 h84 h93 h100 h102 h108 h117 h119 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u55 := (R u119 Z2825 119)
  have u115 := (R u120 (R u119 (R u117 Z2852 117) 119) 120)
  have u127 := (R u120 (R u119 (R u117 Z2853 117) 119) 120)
  have u103 := (R u120 (R u119 (R u117 Z2854 117) 119) 120)
  have u87 := (R u120 (R u119 (R u117 Z2855 117) 119) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s35150 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3715,Z7152,(R u1 Z3 1)⟩,⟨(R u71 Z736 71),(R Z4702 u115 115),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1562,(R Z5448 u100 100),Z1562,Z1562⟩,⟨Z2495,Z6510,Z2495,Z2495⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),(R Z4079 u102 102),Z7337,(R u84 (R u76 Z184 76) 84)⟩,⟨Z899,(R Z5005 u102 102),Z899,Z899⟩,⟨Z1735,(R Z5560 u93 93),Z1735,Z1735⟩,⟨(R u57 Z2940 57),Z6772,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4334,(R Z7529 u28 28),(R u1 Z392 1)⟩,⟨Z1103,Z5241,Z1103,Z1103⟩,⟨(R Z2053 u56 56),(R (R Z5671 u100 100) u127 127),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3318,Z6864,Z3318,Z3318⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z4486 u100 100),(R Z7738 u28 28),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1352,Z5345,Z1352,Z1352⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5789,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3501,(R Z6996 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3763,Z7197,(R u65 Z21 65)⟩,⟨Z778,(R Z4938 u93 93),Z778,Z778⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5475,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u54 Z2566 54),Z6618,(R u54 Z2566 54),(R u54 Z2566 54)⟩⟩,⟨⟨Z287,(R Z4118 u127 127),(R Z7401 u28 28),Z287⟩,⟨(R Z940 u20 20),Z5030,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1779,(R Z5591 u100 100),Z1779,Z1779⟩,⟨(R (R u121 Z2964 121) u125 125),Z6794,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z459,(R (R Z4375 u93 93) u100 100),(R Z7590 u28 28),Z459⟩,⟨(R u7 Z1137 7),(R (R Z5263 u102 102) u115 115),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2119 121),(R (R Z5697 u100 100) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3355,(R Z6891 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z632,(R Z4529 u102 102),(R Z7766 u28 28),Z632⟩,⟨Z1384,(R Z5367 u102 102),Z1384,Z1384⟩,⟨(R Z2344 u125 125),(R Z5838 u115 115),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3566,Z7045,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3860,Z7243,(R u1 Z38 1)⟩,⟨(R u76 Z801 76),Z4959,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1655,(R Z5511 u93 93),Z1655,Z1655⟩,⟨Z2623,Z6724,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z316 7),(R Z4235 u115 115),Z7439,(R u7 Z316 7)⟩,⟨(R u84 Z1007 84),Z5198,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1834,Z5611,Z1834,Z1834⟩,⟨(R u121 Z3047 121),Z6816,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z484,(R (R Z4419 u93 93) u127 127),(R Z7645 u28 28),Z484⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5296,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨Z2187,(R Z5725 u102 102),Z2187,Z2187⟩,⟨Z3413,Z6924,Z3413,Z3413⟩⟩,⟨⟨Z679,(R Z4587 u127 127),Z7825,Z679⟩,⟨(R u76 Z1430 76),(R Z5392 u115 115),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2406,Z5998,Z2406,Z2406⟩,⟨Z3615,Z7076,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z88,(R Z3927 u100 100),Z7278,Z88⟩,⟨(R u65 Z851 65),Z4981,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1701 65),(R (R Z5534 u93 93) u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6749,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z342 7),Z4279,Z7469,(R u7 Z342 7)⟩,⟨(R Z1046 u53 53),(R Z5222 u93 93),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u54 Z1936 54),(R Z5642 u127 127),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u126 Z3205 126),(R Z6842 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z538,(R Z4451 u115 115),(R Z7694 u28 28),Z538⟩,⟨Z1288,(R Z5326 u127 127),Z1288,Z1288⟩,⟨(R u108 Z2221 108),Z5754,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3452,Z6963,Z3452,Z3452⟩⟩,⟨⟨Z702,Z4651,Z702,Z702⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5424 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2453 u103 103) u127 127),Z6226,(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,⟨Z3661,Z7120,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3733,Z7165,(R u1 Z7 1)⟩,⟨(R u71 Z745 71),(R (R Z4707 u115 115) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1574,(R Z5456 u102 102),Z1574,Z1574⟩,⟨Z2504,(R Z6538 u28 28),Z2504,Z2504⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4087,(R Z7353 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z904 84),Z5013,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5570 u93 93),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u57 Z2947 57),Z6779,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4347,Z7546,(R u65 Z418 65)⟩,⟨Z1110,(R (R Z5247 u100 100) u102 102),Z1110,Z1110⟩,⟨(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R Z5675 u100 100) u115 115),(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103)⟩,⟨Z3322,Z6871,Z3322,Z3322⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z4492 u100 100),(R Z7743 u28 28),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1361,(R Z5351 u127 127),Z1361,Z1361⟩,⟨Z2313,(R Z5802 u115 115),Z2313,Z2313⟩,⟨Z3519,Z7002,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3789,Z7209,(R u65 Z26 65)⟩,⟨(R Z783 u12 12),Z4942,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1637,(R Z5483 u115 115),Z1637,Z1637⟩,⟨(R u54 Z2579 54),Z6654,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R Z296 u102 102),Z4191,Z7406,(R Z296 u102 102)⟩,⟨(R u84 Z945 84),Z5036,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1791,(R (R Z5597 u100 100) u127 127),Z1791,Z1791⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6799,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4384 u93 93),(R Z7595 u28 28),(R Z464 u12 12)⟩,⟨Z1182,Z5270,Z1182,Z1182⟩,⟨(R u121 Z2126 121),(R Z5709 u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3373,Z6895,Z3373,Z3373⟩⟩,⟨⟨(R Z649 u93 93),(R Z4547 u102 102),Z7774,(R Z649 u93 93)⟩,⟨Z1389,Z5373,Z1389,Z1389⟩,⟨(R u126 Z2377 126),(R (R Z5846 u115 115) u127 127),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3572,Z7050,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3864,(R Z7252 u28 28),(R u1 Z42 1)⟩,⟨Z811,(R Z4966 u93 93),Z811,Z811⟩,⟨Z1659,(R (R Z5516 u93 93) u115 115),Z1659,Z1659⟩,⟨Z2666,Z6732,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z320 71),(R Z4250 u127 127),(R Z7447 u28 28),(R u71 Z320 71)⟩,⟨(R u84 Z1012 84),Z5202,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z1842 u44 44),Z5617,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z3071,Z6822,Z3071,Z3071⟩⟩,⟨⟨Z493,(R Z4427 u102 102),Z7658,Z493⟩,⟨(R u57 Z1239 57),(R Z5302 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2204,(R (R Z5731 u102 102) u127 127),Z2204,Z2204⟩,⟨Z3422,(R Z6936 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z683,Z4598,Z683,Z683⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z5398 u115 115),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2412,Z6018,Z2412,Z2412⟩,⟨Z3620,Z7088,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3947,Z7294,(R u7 (R u1 Z101 1) 7)⟩,⟨Z859,(R Z4986 u115 115),Z859,Z859⟩,⟨Z1712,(R (R Z5540 u93 93) u102 102),Z1712,Z1712⟩,⟨(R u120 (R u119 Z2909 119) 120),(R Z6754 u28 28),(R u120 (R u119 Z2909 119) 120),(R u120 (R u119 Z2909 119) 120)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4295 u115 115),Z7477,(R u71 Z362 71)⟩,⟨(R (R Z1070 u87 87) u93 93),(R Z5226 u93 93),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R u7 Z1981 7),(R (R Z5653 u100 100) u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3232 u55 55) u61 61) u64 64),Z6848,(R (R (R Z3232 u55 55) u61 61) u64 64),(R (R (R Z3232 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z575 76),Z4463,Z7706,(R u76 Z575 76)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5330 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2226,Z5762,Z2226,Z2226⟩,⟨Z3465,Z6975,Z3465,Z3465⟩⟩,⟨⟨(R u7 Z707 7),Z4667,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1544 126),(R Z5431 u100 100),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6318,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3672,(R Z7128 u28 28),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3741,Z7188,(R u1 Z13 1)⟩,⟨(R u71 Z751 71),(R Z4925 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R Z5462 u102 102),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R u57 Z2521 57),(R Z6558 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4095,(R Z7360 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z908,(R Z5020 u127 127),Z908,Z908⟩,⟨(R (R Z1764 u100 100) u102 102),(R (R Z5576 u93 93) u127 127),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R u121 Z2952 121),Z6784,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4363,Z7559,(R u65 Z427 65)⟩,⟨Z1119,(R Z5252 u100 100),Z1119,Z1119⟩,⟨(R u57 Z2091 57),(R Z5685 u100 100),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3327,Z6881,Z3327,Z3327⟩⟩,⟨⟨Z609,(R Z4506 u100 100),(R Z7749 u28 28),Z609⟩,⟨Z1369,(R Z5355 u100 100),Z1369,Z1369⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5810 u115 115) u127 127),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3531,Z7010,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3835,Z7220,(R u65 Z30 65)⟩,⟨(R u76 Z790 76),(R Z4947 u115 115),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1642,(R Z5493 u127 127),Z1642,Z1642⟩,⟨Z2602,Z6702,Z2602,Z2602⟩⟩,⟨⟨(R u7 Z304 7),(R Z4199 u93 93),Z7417,(R u7 Z304 7)⟩,⟨(R u84 Z999 84),(R Z5042 u115 115),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1819,(R Z5601 u102 102),Z1819,Z1819⟩,⟨(R u57 Z3021 57),Z6807,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z472,(R Z4392 u93 93),Z7609,Z472⟩,⟨(R Z1206 u56 56),Z5279,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5715 u102 102),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3380,Z6902,Z3380,Z3380⟩⟩,⟨⟨Z653,Z4555,Z7782,Z653⟩,⟨Z1421,Z5380,Z1421,Z1421⟩,⟨(R u126 Z2390 126),(R Z5862 u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3589,Z7060,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3880,Z7259,(R u65 Z65 65)⟩,⟨(R u1 Z823 1),(R Z4971 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1674 1),(R (R Z5523 u93 93) u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2680,(R Z6738 u28 28),Z2680,Z2680⟩⟩,⟨⟨Z334,(R Z4259 u93 93),Z7454,Z334⟩,⟨(R u84 Z1016 84),Z5209,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u117 Z1914 117),Z5630,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6830,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z517 u12 12),Z4434,Z7673,(R Z517 u12 12)⟩,⟨(R u57 Z1248 57),(R Z5313 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2209,(R (R Z5737 u102 102) u127 127),Z2209,Z2209⟩,⟨Z3428,Z6940,Z3428,Z3428⟩⟩,⟨⟨Z689,Z4615,Z689,Z689⟩,⟨(R u84 Z1438 84),Z5406,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2427,(R Z6130 u28 28),Z2427,Z2427⟩,⟨Z3644,Z7099,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4063,Z7299,(R u71 (R u65 Z127 65) 71)⟩,⟨Z884,(R Z4992 u100 100),Z884,Z884⟩,⟨Z1717,(R Z5545 u93 93),Z1717,Z1717⟩,⟨(R u120 (R u119 Z2913 119) 120),Z6759,(R u120 (R u119 Z2913 119) 120),(R u120 (R u119 Z2913 119) 120)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4311 u127 127),Z7503,(R u71 Z366 71)⟩,⟨(R u54 Z1080 54),(R Z5233 u93 93),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u7 Z1992 7),(R (R Z5657 u100 100) u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3237 u55 55) u61 61),Z6853,(R (R Z3237 u55 55) u61 61),(R (R Z3237 u55 55) u61 61)⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z4468 u127 127),Z7713,(R u108 (R u76 Z579 76) 108)⟩,⟨Z1325,(R Z5334 u93 93),Z1325,Z1325⟩,⟨(R u108 Z2269 108),Z5772,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3472,Z6983,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z716 7),(R Z4675 u115 115),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1553,Z5436,Z1553,Z1553⟩,⟨(R u108 Z2481 108),(R Z6362 u28 28),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3692,(R Z7135 u28 28),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3758,Z7193,(R u1 Z17 1)⟩,⟨Z768,Z4931,Z768,Z768⟩,⟨Z1614,Z5467,Z1614,Z1614⟩,⟨(R u121 Z2542 121),Z6594,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z268,(R Z4103 u115 115),Z7383,Z268⟩,⟨Z917,(R Z5024 u115 115),Z917,Z917⟩,⟨Z1771,(R (R Z5587 u100 100) u102 102),Z1771,Z1771⟩,⟨(R u121 Z2957 121),Z6788,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z440,(R Z4370 u93 93),Z7582,Z440⟩,⟨(R Z1127 u118 118),(R Z5259 u102 102),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u57 Z2100 57),(R Z5691 u100 100),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3341,Z6887,Z3341,Z3341⟩⟩,⟨⟨Z621,(R Z4514 u102 102),(R Z7756 u28 28),Z621⟩,⟨Z1375,(R Z5363 u102 102),Z1375,Z1375⟩,⟨Z2332,(R Z5823 u115 115),Z2332,Z2332⟩,⟨Z3550,Z7025,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3841,Z7225,(R u65 Z34 65)⟩,⟨(R u76 Z797 76),Z4953,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1650,(R (R Z5502 u115 115) u127 127),Z1650,Z1650⟩,⟨(R Z2612 u118 118),Z6716,(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R u7 Z309 7),Z4215,(R Z7434 u28 28),(R u7 Z309 7)⟩,⟨(R u84 Z1003 84),(R (R Z5050 u115 115) u127 127),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1825,(R (R Z5607 u102 102) u127 127),Z1825,Z1825⟩,⟨(R u57 Z3031 57),Z6811,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z480 76),(R (R Z4403 u93 93) u115 115),Z7620,(R u76 Z480 76)⟩,⟨Z1222,Z5286,Z1222,Z1222⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5719 u102 102),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3386,Z6919,Z3386,Z3386⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4570 u115 115),Z7798,(R (R Z675 u30 30) u46 46)⟩,⟨(R u76 Z1426 76),(R Z5385 u115 115),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2402,Z5970,Z2402,Z2402⟩,⟨Z3596,(R Z7072 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3885,Z7272,(R u65 Z69 65)⟩,⟨(R u65 Z843 65),(R Z4977 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1694 65),(R (R Z5530 u93 93) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 (R u84 Z2710 84) 120),Z6742,(R u120 (R u84 Z2710 84) 120),(R u120 (R u84 Z2710 84) 120)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4266 u100 100),Z7463,(R u7 Z338 7)⟩,⟨(R u84 Z1021 84),Z5215,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1928,Z5636,Z1928,Z1928⟩,⟨Z3119,Z6834,Z3119,Z3119⟩⟩,⟨⟨(R u76 Z525 76),Z4442,(R Z7689 u28 28),(R u76 Z525 76)⟩,⟨(R u121 Z1271 121),Z5319,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2216 108),(R (R Z5745 u102 102) u115 115),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3445,Z6954,Z3445,Z3445⟩⟩,⟨⟨Z696,Z4643,Z696,Z696⟩,⟨Z1464,(R (R Z5419 u93 93) u100 100),Z1464,Z1464⟩,⟨(R (R Z2448 u103 103) u127 127),(R Z6194 u28 28),(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3651,Z7107,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4071,Z7314,(R Z164 u20 20)⟩,⟨(R Z890 u20 20),(R Z5000 u100 100),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1726,(R Z5551 u93 93),Z1726,Z1726⟩,⟨(R u120 Z2923 120),Z6766,(R u120 Z2923 120),(R u120 Z2923 120)⟩⟩,⟨⟨(R u71 Z370 71),Z4320,Z7517,(R u71 Z370 71)⟩,⟨Z1088,Z5237,Z1088,Z1088⟩,⟨Z2035,(R Z5664 u100 100),Z2035,Z2035⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6858,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4477 u100 100),Z7725,(R u76 Z583 76)⟩,⟨Z1338,(R Z5341 u102 102),Z1338,Z1338⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z5778 u127 127),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3491,(R Z6992 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z723 7),Z4688,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1557,(R Z5442 u127 127),Z1557,Z1557⟩,⟨(R u108 Z2487 108),Z6438,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3708,Z7145,Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3716,Z7153,(R u1 Z4 1)⟩,⟨(R u71 Z739 71),(R Z4703 u115 115),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1564,(R (R Z5453 u100 100) u127 127),Z1564,Z1564⟩,⟨(R u108 Z2497 108),Z6514,(R u108 Z2497 108),(R u108 Z2497 108)⟩⟩,⟨⟨Z194,Z4082,Z7338,Z194⟩,⟨(R u84 Z901 84),(R Z5006 u102 102),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1746,(R Z5564 u93 93),Z1746,Z1746⟩,⟨(R u57 Z2941 57),Z6773,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z395 1),Z4340,Z7533,(R u1 Z395 1)⟩,⟨Z1105,(R Z5242 u115 115),Z1105,Z1105⟩,⟨(R Z2054 u56 56),(R Z5672 u100 100),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3319,Z6866,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z589 76),(R Z4489 u100 100),(R Z7739 u28 28),(R u76 Z589 76)⟩,⟨Z1355,Z5346,Z1355,Z1355⟩,⟨(R u108 (R Z2289 u100 100) 108),Z5790,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3503,(R Z6998 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3764,Z7199,(R u65 Z22 65)⟩,⟨(R Z779 u12 12),Z4939,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1633,(R Z5480 u127 127),Z1633,Z1633⟩,⟨(R u54 Z2567 54),Z6622,(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨Z290,(R Z4119 u127 127),Z7403,Z290⟩,⟨(R Z941 u20 20),(R Z5031 u115 115),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1782,(R Z5592 u100 100),Z1782,Z1782⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6795,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z460,(R (R Z4377 u93 93) u102 102),(R Z7591 u28 28),Z460⟩,⟨(R u7 Z1141 7),(R Z5266 u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2121 121),(R (R (R Z5701 u100 100) u115 115) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3357,Z6892,Z3357,Z3357⟩⟩,⟨⟨Z638,(R Z4530 u102 102),Z7769,Z638⟩,⟨Z1385,(R (R Z5368 u102 102) u115 115),Z1385,Z1385⟩,⟨(R Z2345 u125 125),Z5841,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3568,Z7046,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,(R Z7249 u28 28),(R u1 Z39 1)⟩,⟨(R u76 Z803 76),Z4960,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1656,(R Z5513 u93 93),Z1656,Z1656⟩,⟨Z2629,Z6725,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z317 7),Z4246,(R Z7444 u28 28),(R u7 Z317 7)⟩,⟨(R u84 Z1008 84),Z5199,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1837,(R Z5612 u115 115),Z1837,Z1837⟩,⟨(R u121 Z3048 121),Z6818,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z485,(R (R Z4420 u93 93) u127 127),(R Z7646 u28 28),Z485⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z5297 u127 127),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨Z2189,(R Z5726 u102 102),Z2189,Z2189⟩,⟨Z3415,Z6925,Z3415,Z3415⟩⟩,⟨⟨Z680,Z4591,Z7830,Z680⟩,⟨(R u84 Z1431 84),Z5395,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2407,Z6002,Z2407,Z2407⟩,⟨Z3616,Z7077,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3931 u102 102),Z7280,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z853 65),Z4983,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1703 65),(R (R Z5535 u93 93) u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6750,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u7 Z343 7),Z4283,Z7471,(R u7 Z343 7)⟩,⟨(R Z1047 u53 53),(R (R Z5223 u93 93) u100 100),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1937,(R Z5645 u115 115),Z1937,Z1937⟩,⟨(R u126 Z3206 126),(R Z6843 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z545,(R Z4452 u115 115),(R Z7695 u28 28),Z545⟩,⟨Z1296,(R Z5327 u93 93),Z1296,Z1296⟩,⟨(R u108 Z2222 108),Z5755,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3454,Z6965,Z3454,Z3454⟩⟩,⟨⟨Z703,(R Z4654 u115 115),Z703,Z703⟩,⟨(R u126 Z1539 126),(R Z5425 u93 93),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2454,Z6262,Z2454,Z2454⟩,⟨Z3663,Z7121,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3735,Z7170,(R u1 Z10 1)⟩,⟨(R u71 Z746 71),(R (R Z4708 u115 115) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1585,(R Z5457 u102 102),Z1585,Z1585⟩,⟨Z2507,(R Z6542 u28 28),Z2507,Z2507⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4089,(R Z7355 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z905 84),Z5014,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5571 u93 93) u127 127),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6780,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z421 65),Z4348,Z7549,(R u65 Z421 65)⟩,⟨Z1113,(R Z5248 u100 100),Z1113,Z1113⟩,⟨Z2083,(R Z5678 u100 100),Z2083,Z2083⟩,⟨Z3323,Z6872,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4494 u100 100) u115 115),(R Z7745 u28 28),(R u76 Z593 76)⟩,⟨(R Z1363 u28 28),(R (R Z5352 u100 100) u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5805,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3521,Z7003,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3823,Z7210,(R u65 Z27 65)⟩,⟨(R u76 Z785 76),Z4944,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1638,Z5488,Z1638,Z1638⟩,⟨(R Z2584 u58 58),Z6662,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R Z297 u102 102),Z4195,(R Z7413 u28 28),(R Z297 u102 102)⟩,⟨(R (R Z969 u87 87) u115 115),(R Z5037 u115 115),(R (R Z969 u87 87) u115 115),(R (R Z969 u87 87) u115 115)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5598 u102 102),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z3018,Z6800,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z467 76),(R Z4386 u93 93),Z7599,(R u76 Z467 76)⟩,⟨Z1184,Z5271,Z1184,Z1184⟩,⟨(R u121 Z2128 121),(R Z5710 u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3375,Z6896,Z3375,Z3375⟩⟩,⟨⟨(R Z650 u93 93),(R Z4548 u102 102),Z7776,(R Z650 u93 93)⟩,⟨Z1390,Z5374,Z1390,Z1390⟩,⟨(R u126 Z2380 126),(R Z5852 u127 127),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3574,Z7055,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,(R Z7254 u28 28),(R u1 Z43 1)⟩,⟨(R u1 Z814 1),(R (R Z4967 u93 93) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),(R Z5519 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2668,Z6733,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z324 71),(R Z4251 u127 127),(R Z7448 u28 28),(R u71 Z324 71)⟩,⟨(R u84 Z1013 84),Z5206,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1871,Z5619,Z1871,Z1871⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6823,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z512,(R Z4428 u102 102),Z7661,Z512⟩,⟨(R u57 Z1242 57),(R Z5305 u115 115),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2206,(R Z5732 u102 102),Z2206,Z2206⟩,⟨Z3424,Z6937,Z3424,Z3424⟩⟩,⟨⟨Z684,(R Z4602 u115 115),Z684,Z684⟩,⟨(R u84 Z1435 84),Z5401,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2413,Z6022,Z2413,Z2413⟩,⟨Z3627,Z7089,Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4055,Z7295,(R u71 (R u65 Z115 65) 71)⟩,⟨Z864,Z4989,Z864,Z864⟩,⟨Z1713,(R (R (R Z5541 u93 93) u102 102) u127 127),Z1713,Z1713⟩,⟨(R u120 (R u119 Z2910 119) 120),Z6756,(R u120 (R u119 Z2910 119) 120),(R u120 (R u119 Z2910 119) 120)⟩⟩,⟨⟨(R u71 Z363 71),Z4306,Z7481,(R u71 Z363 71)⟩,⟨Z1076,(R Z5227 u93 93),Z1076,Z1076⟩,⟨(R u7 Z1984 7),(R (R Z5654 u100 100) u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z3233 u55 55) u61 61) u64 64),Z6849,(R (R (R Z3233 u55 55) u61 61) u64 64),(R (R (R Z3233 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z4464,Z7707,(R u108 (R u76 Z576 76) 108)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5331 u93 93),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2232,Z5766,Z2232,Z2232⟩,⟨Z3469,Z6976,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z710 7),Z4668,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1545 126),(R Z5432 u102 102),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6322,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3689,(R Z7130 u28 28),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3754,Z7189,(R u1 Z14 1)⟩,⟨Z754,(R Z4926 u102 102),Z754,Z754⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R Z5463 u102 102) u127 127),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u57 Z2522 57),(R Z6562 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4096,Z7364,(R u71 (R u65 Z233 65) 71)⟩,⟨Z909,Z5021,Z909,Z909⟩,⟨Z1767,(R (R Z5579 u93 93) u115 115),Z1767,Z1767⟩,⟨(R u121 Z2953 121),Z6785,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4364,(R Z7568 u28 28),(R u65 Z428 65)⟩,⟨(R Z1124 u118 118),(R Z5256 u100 100),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u57 Z2095 57),(R (R Z5686 u100 100) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3333,Z6884,Z3333,Z3333⟩⟩,⟨⟨Z611,(R Z4508 u100 100),(R Z7751 u28 28),Z611⟩,⟨Z1372,(R Z5356 u100 100),Z1372,Z1372⟩,⟨Z2323,(R Z5816 u127 127),Z2323,Z2323⟩,⟨Z3545,Z7014,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3837,Z7221,(R u65 Z31 65)⟩,⟨Z794,Z4950,Z794,Z794⟩,⟨Z1643,(R Z5494 u115 115),Z1643,Z1643⟩,⟨(R Z2607 u118 118),Z6713,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4206 u100 100),Z7418,(R u7 Z305 7)⟩,⟨(R u84 Z1000 84),Z5045,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1821,(R Z5602 u102 102),Z1821,Z1821⟩,⟨(R u57 Z3022 57),(R Z6808 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z476,(R Z4399 u93 93),Z7613,Z476⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5280 u115 115),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z5716 u102 102) u127 127),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3382,Z6909,Z3382,Z3382⟩⟩,⟨⟨Z654,Z4559,Z7785,Z654⟩,⟨(R u84 Z1422 84),(R Z5381 u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u126 Z2393 126),(R (R Z5868 u115 115) u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3591,Z7061,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,Z7262,(R u65 Z66 65)⟩,⟨(R u1 Z825 1),(R Z4972 u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1680,(R (R Z5525 u93 93) u100 100),Z1680,Z1680⟩,⟨(R u120 Z2703 120),Z6739,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4260 u93 93),Z7455,(R u7 Z335 7)⟩,⟨(R u84 Z1017 84),(R Z5210 u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z5631 u127 127),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u108 Z3105 108),Z6831,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R Z518 u12 12),Z4435,Z7675,(R Z518 u12 12)⟩,⟨(R u57 Z1250 57),Z5314,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2210 u44 44),(R (R Z5738 u102 102) u115 115),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3430,Z6941,Z3430,Z3430⟩⟩,⟨⟨Z692,(R Z4618 u127 127),Z692,Z692⟩,⟨(R u76 Z1439 76),(R Z5407 u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2428,Z6138,Z2428,Z2428⟩,⟨Z3645,Z7100,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z141,Z4064,Z7300,Z141⟩,⟨(R Z885 u20 20),(R Z4993 u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1720,(R (R Z5546 u93 93) u115 115),Z1720,Z1720⟩,⟨(R u120 (R u119 Z2914 119) 120),Z6761,(R u120 (R u119 Z2914 119) 120),(R u120 (R u119 Z2914 119) 120)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4315 u93 93),Z7506,(R u71 Z367 71)⟩,⟨Z1082,(R (R Z5234 u93 93) u127 127),Z1082,Z1082⟩,⟨(R u7 Z1995 7),(R (R (R Z5658 u100 100) u102 102) u115 115),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6854,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4469 u100 100) u102 102),Z7715,(R u76 Z580 76)⟩,⟨Z1331,(R (R Z5335 u93 93) u115 115),Z1331,Z1331⟩,⟨(R u108 Z2271 108),(R Z5773 u127 127),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3473,Z6984,Z3473,Z3473⟩⟩,⟨⟨(R u7 Z719 7),(R Z4676 u115 115),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1554,Z5437,Z1554,Z1554⟩,⟨Z2482,(R Z6410 u28 28),Z2482,Z2482⟩,⟨Z3694,Z7138,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3759,Z7194,(R u1 Z18 1)⟩,⟨Z772,Z4935,Z772,Z772⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5472 u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6602,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z269,Z4114,Z7385,Z269⟩,⟨Z928,Z5027,Z928,Z928⟩,⟨Z1773,(R Z5588 u100 100),Z1773,Z1773⟩,⟨(R u121 Z2961 121),Z6790,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z450,(R Z4371 u93 93),Z7583,Z450⟩,⟨(R Z1128 u118 118),(R Z5260 u102 102),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 Z2112 121),(R (R Z5692 u100 100) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3351,Z6888,Z3351,Z3351⟩⟩,⟨⟨Z623,(R Z4518 u102 102),(R Z7757 u28 28),Z623⟩,⟨Z1376,(R Z5364 u102 102),Z1376,Z1376⟩,⟨Z2336,Z5826,Z2336,Z2336⟩,⟨Z3551,Z7028,Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z35,Z3854,Z7232,Z35⟩,⟨Z798,(R Z4955 u102 102),Z798,Z798⟩,⟨Z1652,(R Z5508 u127 127),Z1652,Z1652⟩,⟨Z2616,Z6719,Z2616,Z2616⟩⟩,⟨⟨(R u7 Z312 7),Z4227,Z7436,(R u7 Z312 7)⟩,⟨(R u84 Z1004 84),(R Z5056 u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1828,Z5608,Z1828,Z1828⟩,⟨(R u57 Z3032 57),Z6812,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4404 u93 93) u115 115),Z7625,(R u76 Z481 76)⟩,⟨(R u120 Z1223 120),Z5290,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u108 Z2164 108),(R (R Z5720 u102 102) u115 115),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3388,Z6920,Z3388,Z3388⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4571 u115 115),Z7801,(R (R Z676 u30 30) u46 46)⟩,⟨Z1427,(R Z5389 u127 127),Z1427,Z1427⟩,⟨Z2403,Z5978,Z2403,Z2403⟩,⟨Z3611,Z7073,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3886,Z7273,(R u65 Z70 65)⟩,⟨(R u65 Z845 65),(R (R Z4978 u93 93) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1695 65),(R (R (R Z5531 u93 93) u100 100) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u119 (R u117 Z2757 117) 119),Z6743,(R u119 (R u117 Z2757 117) 119),(R u119 (R u117 Z2757 117) 119)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4267 u100 100),Z7465,(R u7 Z339 7)⟩,⟨(R u84 Z1022 84),Z5216,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u54 Z1930 54),(R Z5637 u127 127),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u126 Z3200 126),Z6837,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u76 Z526 76),Z4443,(R Z7690 u28 28),(R u76 Z526 76)⟩,⟨(R u121 Z1276 121),Z5320,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2217 108),(R (R (R Z5746 u102 102) u115 115) u127 127),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3446,Z6959,Z3446,Z3446⟩⟩,⟨⟨Z699,Z4644,Z699,Z699⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5420 u93 93) u102 102),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2449 u103 103),Z6202,(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3654,Z7111,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4072,(R Z7322 u28 28),(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z891 84),(R (R Z5001 u100 100) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1729,(R Z5552 u93 93),Z1729,Z1729⟩,⟨(R u120 Z2924 120),(R Z6769 u28 28),(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨Z386,(R Z4322 u100 100),(R Z7524 u28 28),Z386⟩,⟨(R u54 Z1089 54),Z5238,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z2041,(R Z5665 u100 100),Z2041,Z2041⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6860,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4478 u100 100),(R Z7733 u28 28),(R u76 Z584 76)⟩,⟨Z1339,Z5342,Z1339,Z1339⟩,⟨(R u108 Z2280 108),(R Z5781 u115 115),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3495,(R Z6993 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u7 Z725 7),(R Z4689 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1558,(R (R Z5443 u100 100) u102 102),Z1558,Z1558⟩,⟨Z2488,Z6442,Z2488,Z2488⟩,⟨Z3710,Z7147,Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3719,Z7155,(R u1 Z5 1)⟩,⟨(R u71 Z740 71),(R Z4704 u115 115),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1565,(R Z5454 u102 102),Z1565,Z1565⟩,⟨(R u108 Z2498 108),Z6526,(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4083,Z7340,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z902 84),(R Z5010 u102 102),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1758,(R Z5566 u93 93),Z1758,Z1758⟩,⟨(R u57 Z2945 57),Z6774,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4342,Z7540,(R u1 Z396 1)⟩,⟨Z1107,Z5245,Z1107,Z1107⟩,⟨(R Z2055 u56 56),(R Z5673 u100 100),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3320,Z6867,Z3320,Z3320⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z4490 u100 100),(R Z7741 u28 28),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1358,(R Z5347 u115 115),Z1358,Z1358⟩,⟨Z2295,Z5794,Z2295,Z2295⟩,⟨Z3505,(R Z6999 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3776,Z7200,(R u65 Z23 65)⟩,⟨(R Z780 u12 12),(R Z4940 u100 100),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1634,Z5481,Z1634,Z1634⟩,⟨(R u54 Z2572 54),Z6634,(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨Z294,(R Z4120 u127 127),Z7404,Z294⟩,⟨(R Z942 u20 20),Z5034,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1787,(R (R Z5593 u100 100) u115 115),Z1787,Z1787⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6796 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4379 u93 93) u102 102),(R Z7592 u28 28),(R Z461 u12 12)⟩,⟨(R u7 Z1143 7),(R (R Z5267 u102 102) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2123 121),(R (R Z5707 u100 100) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3359,Z6893,Z3359,Z3359⟩⟩,⟨⟨(R Z646 u93 93),(R Z4532 u102 102),Z7770,(R Z646 u93 93)⟩,⟨Z1386,(R Z5371 u102 102),Z1386,Z1386⟩,⟨(R Z2346 u125 125),(R Z5842 u127 127),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3569,Z7047,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3862,(R Z7250 u28 28),(R u1 Z40 1)⟩,⟨Z804,Z4964,Z804,Z804⟩,⟨Z1657,(R Z5514 u93 93),Z1657,Z1657⟩,⟨Z2633,Z6726,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z318 71),Z4247,(R Z7445 u28 28),(R u71 Z318 71)⟩,⟨(R u84 Z1010 84),Z5200,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1839 u44 44),Z5615,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u121 Z3060 121),Z6820,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z486,(R Z4422 u100 100),(R Z7650 u28 28),Z486⟩,⟨(R u120 Z1228 120),(R Z5298 u115 115),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2200,(R (R Z5727 u102 102) u115 115),Z2200,Z2200⟩,⟨Z3417,Z6926,Z3417,Z3417⟩⟩,⟨⟨Z681,Z4594,Z7835,Z681⟩,⟨(R u76 Z1432 76),(R Z5396 u127 127),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2409,Z6006,Z2409,Z2409⟩,⟨Z3618,Z7083,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3935,Z7285,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z854 65),Z4984,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1704 65),(R (R Z5536 u93 93) u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6751,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u7 Z344 7),Z4289,Z7472,(R u7 Z344 7)⟩,⟨(R Z1049 u53 53),(R (R Z5224 u93 93) u102 102),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u54 Z1940 54),(R (R Z5646 u115 115) u127 127),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u126 Z3209 126),(R Z6845 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z573 76),Z4461,Z7699,(R u76 Z573 76)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5328 u93 93) u100 100),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2223 108),Z5759,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3456,(R Z6972 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z704,(R Z4655 u115 115),Z704,Z704⟩,⟨(R u126 Z1541 126),(R (R Z5426 u93 93) u115 115),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2463,Z6270,Z2463,Z2463⟩,⟨Z3665,Z7122,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3737,(R Z7178 u28 28),(R u1 Z11 1)⟩,⟨(R u71 Z748 71),(R Z4730 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z5458 u102 102),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u57 Z2509 57),(R Z6546 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4091,(R Z7356 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z906 84),Z5015,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1762 u100 100),(R (R Z5572 u93 93) u115 115),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2949 121),Z6782,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4350 u115 115),Z7554,(R u65 Z422 65)⟩,⟨Z1114,(R Z5249 u100 100),Z1114,Z1114⟩,⟨(R u57 Z2086 57),(R (R Z5679 u100 100) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3325,Z6875,Z3325,Z3325⟩⟩,⟨⟨Z599,(R (R Z4495 u100 100) u115 115),(R Z7746 u28 28),Z599⟩,⟨(R Z1364 u28 28),(R Z5353 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5806 u127 127),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3522,Z7004,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3830,Z7212,(R u65 Z28 65)⟩,⟨Z787,Z4945,Z787,Z787⟩,⟨Z1640,(R Z5489 u115 115),Z1640,Z1640⟩,⟨Z2589,Z6678,Z2589,Z2589⟩⟩,⟨⟨(R Z298 u102 102),Z4196,Z7415,(R Z298 u102 102)⟩,⟨(R u84 Z997 84),Z5040,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R (R Z1814 u100 100) u103 103) u115 115),(R Z5599 u102 102),(R (R (R Z1814 u100 100) u103 103) u115 115),(R (R (R Z1814 u100 100) u103 103) u115 115)⟩,⟨(R u57 Z3019 57),Z6801,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u76 Z469 76),(R Z4387 u93 93),Z7602,(R u76 Z469 76)⟩,⟨(R Z1203 u20 20),Z5275,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2136,(R Z5711 u102 102),Z2136,Z2136⟩,⟨Z3376,Z6898,Z3376,Z3376⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4549 u102 102) u127 127),Z7777,(R Z651 u93 93)⟩,⟨Z1391,Z5375,Z1391,Z1391⟩,⟨(R u126 Z2384 126),(R Z5855 u115 115),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3575,(R Z7058 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R Z7255 u28 28),(R u1 Z44 1)⟩,⟨(R u1 Z817 1),(R (R Z4968 u93 93) u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1666 1),(R (R (R Z5521 u93 93) u100 100) u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2669,Z6735,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z327 71),Z4255,(R Z7450 u28 28),(R u71 Z327 71)⟩,⟨(R u84 Z1014 84),(R Z5207 u127 127),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1893,Z5625,Z1893,Z1893⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6824,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z514 u12 12),Z4431,Z7667,(R Z514 u12 12)⟩,⟨(R u57 Z1244 57),(R (R Z5306 u115 115) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2207,(R (R Z5733 u102 102) u115 115),Z2207,Z2207⟩,⟨Z3425,Z6938,Z3425,Z3425⟩⟩,⟨⟨Z686,(R Z4603 u115 115),Z686,Z686⟩,⟨(R u76 Z1436 76),(R Z5402 u127 127),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2420,Z6030,Z2420,Z2420⟩,⟨Z3633,Z7090,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4056,(R Z7297 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z873,(R Z4990 u127 127),Z873,Z873⟩,⟨Z1714,(R Z5543 u93 93),Z1714,Z1714⟩,⟨(R u120 (R u119 Z2911 119) 120),Z6757,(R u120 (R u119 Z2911 119) 120),(R u120 (R u119 Z2911 119) 120)⟩⟩,⟨⟨(R u71 Z364 71),Z4307,(R Z7491 u28 28),(R u71 Z364 71)⟩,⟨Z1077,(R Z5228 u93 93),Z1077,Z1077⟩,⟨(R u7 Z1986 7),(R (R Z5655 u100 100) u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6850,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4466 u127 127),Z7709,(R u76 Z577 76)⟩,⟨Z1319,(R Z5332 u93 93),Z1319,Z1319⟩,⟨Z2234,(R Z5767 u127 127),Z2234,Z2234⟩,⟨Z3470,Z6980,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z713 7),(R Z4670 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1546 126),Z5433,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6326,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3690,(R Z7131 u28 28),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3756,Z7191,(R u1 Z15 1)⟩,⟨Z758,Z4927,Z758,Z758⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),Z5465,(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6570,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z247,Z4099,Z7377,Z247⟩,⟨Z910,Z5022,Z910,Z910⟩,⟨Z1768,(R (R (R Z5580 u93 93) u115 115) u127 127),Z1768,Z1768⟩,⟨(R u121 Z2955 121),Z6786,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4367 u127 127),Z7572,(R u65 Z430 65)⟩,⟨(R Z1125 u118 118),(R (R Z5257 u100 100) u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u57 Z2097 57),(R Z5687 u100 100),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3337,Z6885,Z3337,Z3337⟩⟩,⟨⟨Z615,(R (R Z4509 u100 100) u127 127),(R Z7752 u28 28),Z615⟩,⟨Z1373,(R Z5357 u100 100),Z1373,Z1373⟩,⟨Z2325,Z5817,Z2325,Z2325⟩,⟨Z3546,Z7016,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3839,Z7222,(R u65 Z32 65)⟩,⟨(R u76 Z795 76),(R Z4951 u127 127),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1644,Z5497,Z1644,Z1644⟩,⟨(R Z2608 u118 118),Z6714,(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4209 u102 102),(R Z7424 u28 28),(R u7 Z306 7)⟩,⟨(R u84 Z1001 84),(R Z5046 u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1822,(R (R Z5603 u102 102) u115 115),Z1822,Z1822⟩,⟨(R u57 Z3029 57),Z6809,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 Z478 76),(R Z4400 u93 93),Z7615,(R u76 Z478 76)⟩,⟨(R u84 Z1219 84),Z5283,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5717 u102 102),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3384,Z6911,Z3384,Z3384⟩⟩,⟨⟨Z657,Z4562,Z7789,Z657⟩,⟨(R u76 Z1423 76),Z5382,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R Z2396 u102 102),Z5958,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3593,Z7062,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3882,Z7265,(R u65 Z67 65)⟩,⟨(R u1 Z827 1),(R Z4973 u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1689 65),(R (R Z5526 u93 93) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 (R u84 Z2705 84) 120),Z6740,(R u120 (R u84 Z2705 84) 120),(R u120 (R u84 Z2705 84) 120)⟩⟩,⟨⟨(R u7 Z336 7),Z4262,Z7461,(R u7 Z336 7)⟩,⟨(R u84 Z1018 84),(R Z5211 u102 102),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1925,Z5632,Z1925,Z1925⟩,⟨(R u108 Z3107 108),Z6832,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z519,Z4439,Z7676,Z519⟩,⟨(R u121 Z1265 121),(R Z5316 u102 102),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2212 u44 44),(R Z5741 u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3441,Z6950,Z3441,Z3441⟩⟩,⟨⟨Z693,Z4623,Z693,Z693⟩,⟨(R u84 (R u76 Z1440 76) 84),(R (R Z5411 u115 115) u127 127),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2431,Z6142,Z2431,Z2431⟩,⟨Z3647,Z7101,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4067 u93 93),Z7301,(R (R Z162 u12 12) u20 20)⟩,⟨(R Z887 u20 20),(R Z4995 u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1723,(R Z5549 u93 93),Z1723,Z1723⟩,⟨(R u120 Z2921 120),Z6762,(R u120 Z2921 120),(R u120 Z2921 120)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4316 u93 93),Z7513,(R u71 Z368 71)⟩,⟨(R u54 Z1083 54),(R Z5235 u100 100),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z2030,(R (R Z5661 u100 100) u102 102),Z2030,Z2030⟩,⟨(R u126 Z3302 126),Z6856,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R (R Z4470 u100 100) u102 102),Z7718,(R u108 (R u76 Z581 76) 108)⟩,⟨Z1336,(R Z5338 u93 93),Z1336,Z1336⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z5774 u115 115),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3475,Z6986,Z3475,Z3475⟩⟩,⟨⟨(R u7 Z720 7),Z4686,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1555,(R Z5438 u115 115),Z1555,Z1555⟩,⟨(R u108 Z2485 108),Z6418,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3696,Z7139,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3760,Z7195,(R u65 Z19 65)⟩,⟨Z773,(R Z4936 u127 127),Z773,Z773⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5473,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6606,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z270,Z4115,Z7386,Z270⟩,⟨Z935,(R Z5028 u127 127),Z935,Z935⟩,⟨Z1776,(R Z5589 u100 100),Z1776,Z1776⟩,⟨(R u121 Z2962 121),Z6791,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z457,(R Z4372 u93 93),(R Z7588 u28 28),Z457⟩,⟨(R u7 Z1132 7),(R Z5261 u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2115 121),(R (R Z5693 u100 100) u115 115),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3352,Z6889,Z3352,Z3352⟩⟩,⟨⟨Z625,(R Z4523 u102 102),(R Z7760 u28 28),Z625⟩,⟨Z1378,(R Z5365 u102 102),Z1378,Z1378⟩,⟨Z2339,(R Z5827 u127 127),Z2339,Z2339⟩,⟨Z3563,Z7029,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3858,Z7241,(R u1 Z36 1)⟩,⟨Z799,Z4956,Z799,Z799⟩,⟨Z1653,(R (R Z5509 u93 93) u100 100),Z1653,Z1653⟩,⟨Z2617,Z6722,Z2617,Z2617⟩⟩,⟨⟨(R u7 Z314 7),Z4232,Z7437,(R u7 Z314 7)⟩,⟨(R u84 Z1005 84),(R Z5196 u100 100),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1830,Z5609,Z1830,Z1830⟩,⟨(R u57 Z3033 57),Z6813,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z482 76),(R Z4415 u93 93),Z7634,(R u76 Z482 76)⟩,⟨(R u120 Z1224 120),(R Z5291 u127 127),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u108 Z2173 108),(R Z5723 u102 102),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3390,(R Z6922 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4583,Z7810,(R (R Z677 u30 30) u46 46)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5390,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2404,Z5986,Z2404,Z2404⟩,⟨Z3613,Z7074,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3915,Z7275,(R u65 Z71 65)⟩,⟨(R u65 Z847 65),(R Z4979 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1698 65),(R (R Z5532 u93 93) u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u119 (R u117 Z2758 117) 119),Z6745,(R u119 (R u117 Z2758 117) 119),(R u119 (R u117 Z2758 117) 119)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4271 u102 102),Z7466,(R u7 Z340 7)⟩,⟨Z1023,Z5220,Z1023,Z1023⟩,⟨Z1931,(R Z5638 u115 115),Z1931,Z1931⟩,⟨(R u126 Z3202 126),(R Z6840 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z529 76),Z4447,(R Z7691 u28 28),(R u76 Z529 76)⟩,⟨(R u121 Z1277 121),Z5321,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2219 108),(R (R Z5752 u102 102) u127 127),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3447,(R Z6961 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z700,(R Z4648 u127 127),Z700,Z700⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5421 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2451 u103 103) u127 127),Z6206,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3656,Z7112,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4074 u100 100),Z7326,(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z892 84),(R Z5002 u102 102),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1732,(R Z5553 u93 93),Z1732,Z1732⟩,⟨(R u120 (R Z2930 u118 118) 120),Z6770,(R u120 (R Z2930 u118 118) 120),(R u120 (R Z2930 u118 118) 120)⟩⟩,⟨⟨Z387,(R Z4327 u102 102),(R Z7525 u28 28),Z387⟩,⟨(R u54 Z1092 54),Z5239,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z2048,(R Z5666 u100 100),Z2048,Z2048⟩,⟨(R u126 Z3306 126),Z6861,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z4482 u100 100),(R Z7734 u28 28),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1340,Z5343,Z1340,Z1340⟩,⟨(R u108 (R u76 Z2281 76) 108),(R (R Z5782 u115 115) u127 127),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3498,(R Z6994 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z728,(R Z4691 u127 127),Z728,Z728⟩,⟨Z1559,(R Z5445 u100 100),Z1559,Z1559⟩,⟨Z2489,Z6470,Z2489,Z2489⟩,⟨Z3712,Z7149,Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3722,Z7156,(R u1 Z6 1)⟩,⟨(R u71 Z742 71),(R (R Z4706 u115 115) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1566,(R Z5455 u102 102),Z1566,Z1566⟩,⟨Z2500,(R Z6534 u28 28),Z2500,Z2500⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4084,Z7347,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z903 84),(R (R Z5011 u102 102) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5567 u93 93) u115 115),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u57 Z2946 57),Z6777,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4343,Z7541,(R u1 Z398 1)⟩,⟨Z1108,(R Z5246 u127 127),Z1108,Z1108⟩,⟨(R u120 Z2076 120),(R Z5674 u100 100),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3321,Z6869,Z3321,Z3321⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z4491 u100 100),(R Z7742 u28 28),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1359,Z5350,Z1359,Z1359⟩,⟨Z2310,Z5796,Z2310,Z2310⟩,⟨Z3517,Z7001,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3787,Z7208,(R u65 Z25 65)⟩,⟨Z782,(R Z4941 u102 102),Z782,Z782⟩,⟨Z1635,Z5482,Z1635,Z1635⟩,⟨(R u54 Z2573 54),Z6646,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R Z295 u102 102),Z4190,Z7405,(R Z295 u102 102)⟩,⟨Z943,(R Z5035 u127 127),Z943,Z943⟩,⟨Z1788,(R Z5596 u100 100),Z1788,Z1788⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6797,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4383 u93 93),(R Z7594 u28 28),(R Z462 u12 12)⟩,⟨(R u7 Z1146 7),Z5269,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2125 121),(R Z5708 u102 102),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3372,Z6894,Z3372,Z3372⟩⟩,⟨⟨Z647,(R (R Z4535 u102 102) u115 115),Z7771,Z647⟩,⟨Z1388,(R (R Z5372 u102 102) u127 127),Z1388,Z1388⟩,⟨(R Z2347 u125 125),(R Z5845 u115 115),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3570,Z7048,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3863,(R Z7251 u28 28),(R u1 Z41 1)⟩,⟨Z808,(R Z4965 u127 127),Z808,Z808⟩,⟨Z1658,(R Z5515 u93 93),Z1658,Z1658⟩,⟨(R Z2634 u55 55),Z6731,(R Z2634 u55 55),(R Z2634 u55 55)⟩⟩,⟨⟨(R u71 Z319 71),Z4248,(R Z7446 u28 28),(R u71 Z319 71)⟩,⟨(R u84 Z1011 84),Z5201,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R Z1840 u44 44),(R Z5616 u127 127),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R (R Z3069 u115 115) u127 127),Z6821,(R (R Z3069 u115 115) u127 127),(R (R Z3069 u115 115) u127 127)⟩⟩,⟨⟨Z491,(R Z4423 u100 100),Z7654,Z491⟩,⟨Z1235,Z5301,Z1235,Z1235⟩,⟨Z2202,(R Z5730 u102 102),Z2202,Z2202⟩,⟨Z3418,Z6933,Z3418,Z3418⟩⟩,⟨⟨Z682,Z4595,Z7846,Z682⟩,⟨Z1433,Z5397,Z1433,Z1433⟩,⟨Z2411,Z6010,Z2411,Z2411⟩,⟨Z3619,Z7084,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3939,Z7290,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z856 65),Z4985,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1706,(R (R (R Z5537 u93 93) u102 102) u115 115),Z1706,Z1706⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6753,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u71 Z361 71),Z4291,Z7474,(R u71 Z361 71)⟩,⟨(R u117 Z1056 117),(R Z5225 u93 93),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1946 u46 46),(R Z5652 u127 127),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z6846 u28 28),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R u76 Z574 76),Z4462,Z7703,(R u76 Z574 76)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5329 u93 93) u102 102),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2224 108),Z5761,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3458,Z6973,Z3458,Z3458⟩⟩,⟨⟨Z705,Z4666,Z705,Z705⟩,⟨(R u126 Z1542 126),(R Z5429 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6310 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3670,Z7123,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3739,Z7182,(R u1 Z12 1)⟩,⟨(R u71 Z749 71),(R Z4732 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R Z5459 u102 102) u115 115),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R u57 Z2515 57),(R Z6550 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4092,(R Z7357 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z907,Z5019,Z907,Z907⟩,⟨(R Z1763 u102 102),(R Z5575 u93 93),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u121 Z2951 121),(R Z6783 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4352 u115 115),Z7555,(R u65 Z424 65)⟩,⟨Z1116,(R Z5251 u100 100),Z1116,Z1116⟩,⟨(R u57 Z2089 57),(R Z5681 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3326,Z6876,Z3326,Z3326⟩⟩,⟨⟨Z602,(R (R Z4496 u100 100) u115 115),(R Z7748 u28 28),Z602⟩,⟨Z1368,(R Z5354 u100 100),Z1368,Z1368⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5809 u115 115),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3524,Z7007,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3833,(R Z7217 u28 28),(R u65 Z29 65)⟩,⟨Z788,Z4946,Z788,Z788⟩,⟨Z1641,Z5492,Z1641,Z1641⟩,⟨Z2596,Z6682,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z302 7),(R Z4198 u93 93),Z7416,(R u7 Z302 7)⟩,⟨(R u84 Z998 84),(R Z5041 u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u115 115),(R Z5600 u102 102),(R (R (R Z1816 u100 100) u103 103) u115 115),(R (R (R Z1816 u100 100) u103 103) u115 115)⟩,⟨(R u57 Z3020 57),Z6806,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4391 u93 93),Z7607,(R u76 Z470 76)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5277,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2145,(R (R Z5712 u102 102) u115 115),Z2145,Z2145⟩,⟨Z3378,Z6899,Z3378,Z3378⟩⟩,⟨⟨Z652,(R (R Z4551 u102 102) u127 127),Z7780,Z652⟩,⟨Z1392,Z5376,Z1392,Z1392⟩,⟨(R u126 Z2386 126),(R (R Z5856 u115 115) u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3579,Z7059,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,Z7258,(R u65 Z62 65)⟩,⟨(R u1 Z821 1),(R Z4969 u93 93),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u1 Z1672 1),(R (R Z5522 u93 93) u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2674,Z6737,Z2674,Z2674⟩⟩,⟨⟨(R (R (R u71 Z333 71) u87 87) u103 103),Z4256,(R Z7451 u28 28),(R (R (R u71 Z333 71) u87 87) u103 103)⟩,⟨(R u84 Z1015 84),(R Z5208 u93 93),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z1894 u53 53),Z5626,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6829 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z515 u12 12),Z4432,Z7668,(R Z515 u12 12)⟩,⟨(R u57 Z1245 57),(R Z5312 u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2208,(R Z5736 u102 102),Z2208,Z2208⟩,⟨Z3427,Z6939,Z3427,Z3427⟩⟩,⟨⟨Z687,Z4614,Z687,Z687⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z5403 u115 115),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2423,Z6070,Z2423,Z2423⟩,⟨Z3642,(R Z7097 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4059,Z7298,(R u71 (R u65 Z126 65) 71)⟩,⟨Z882,(R (R Z4991 u100 100) u102 102),Z882,Z882⟩,⟨Z1715,(R Z5544 u93 93),Z1715,Z1715⟩,⟨(R u120 (R u119 Z2912 119) 120),Z6758,(R u120 (R u119 Z2912 119) 120),(R u120 (R u119 Z2912 119) 120)⟩⟩,⟨⟨(R u71 Z365 71),Z4308,Z7495,(R u71 Z365 71)⟩,⟨Z1079,(R Z5229 u93 93),Z1079,Z1079⟩,⟨(R u7 Z1990 7),(R (R Z5656 u100 100) u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3235 u55 55) u61 61) u64 64),Z6851,(R (R (R Z3235 u55 55) u61 61) u64 64),(R (R (R Z3235 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4467 u127 127),Z7712,(R u76 Z578 76)⟩,⟨Z1320,(R Z5333 u93 93),Z1320,Z1320⟩,⟨Z2241,Z5768,Z2241,Z2241⟩,⟨Z3471,(R Z6982 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z714 7),(R Z4671 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1547 u93 93),Z5435,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6342,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3691,(R Z7132 u28 28),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3757,(R Z7192 u28 28),(R u1 Z16 1)⟩,⟨Z762,Z4930,Z762,Z762⟩,⟨Z1606,Z5466,Z1606,Z1606⟩,⟨(R u121 Z2541 121),Z6578,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z267,(R Z4102 u115 115),Z7378,Z267⟩,⟨Z915,Z5023,Z915,Z915⟩,⟨Z1770,(R (R Z5586 u93 93) u127 127),Z1770,Z1770⟩,⟨(R u121 Z2956 121),Z6787,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z436,(R Z4368 u127 127),(R Z7578 u28 28),Z436⟩,⟨(R Z1126 u118 118),(R Z5258 u102 102),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u57 Z2099 57),(R (R Z5688 u100 100) u115 115),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3339,Z6886,Z3339,Z3339⟩⟩,⟨⟨Z620,(R (R Z4510 u100 100) u127 127),(R Z7754 u28 28),Z620⟩,⟨Z1374,(R (R Z5362 u100 100) u127 127),Z1374,Z1374⟩,⟨Z2330,Z5821,Z2330,Z2330⟩,⟨Z3547,Z7019,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3840,Z7224,(R u65 Z33 65)⟩,⟨(R u76 Z796 76),(R Z4952 u93 93),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1646,(R Z5498 u127 127),Z1646,Z1646⟩,⟨(R Z2611 u118 118),Z6715,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4212 u102 102),Z7428,(R u7 Z308 7)⟩,⟨(R u84 Z1002 84),(R Z5049 u115 115),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1824,(R Z5606 u102 102),Z1824,Z1824⟩,⟨(R u57 Z3030 57),Z6810,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4402 u93 93) u115 115),Z7616,(R u76 Z479 76)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5285,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5718 u102 102),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3385,Z6912,Z3385,Z3385⟩⟩,⟨⟨Z663,Z4566,Z7794,Z663⟩,⟨(R u84 Z1425 84),Z5384,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2401,Z5962,Z2401,Z2401⟩,⟨Z3595,Z7069,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3883,Z7267,(R u65 Z68 65)⟩,⟨(R u65 Z840 65),(R (R Z4974 u93 93) u115 115),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1692 65),(R (R (R Z5527 u93 93) u100 100) u115 115),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u84 Z2707 84),Z6741,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u7 Z337 7),Z4263,Z7462,(R u7 Z337 7)⟩,⟨(R u84 Z1020 84),Z5214,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u54 Z1927 54),(R Z5633 u115 115),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u108 Z3117 108),Z6833,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u76 Z522 76),Z4440,Z7680,(R u76 Z522 76)⟩,⟨(R u121 Z1270 121),Z5317,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2213 u44 44),(R (R Z5742 u102 102) u127 127),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3443,Z6953,Z3443,Z3443⟩⟩,⟨⟨Z695,(R Z4631 u115 115),Z695,Z695⟩,⟨Z1461,(R Z5417 u127 127),Z1461,Z1461⟩,⟨Z2440,Z6162,Z2440,Z2440⟩,⟨Z3649,Z7102,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4068 u93 93),(R Z7310 u28 28),(R Z163 u12 12)⟩,⟨(R Z888 u20 20),(R Z4996 u100 100),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1724,(R (R Z5550 u93 93) u127 127),Z1724,Z1724⟩,⟨(R u120 Z2922 120),Z6764,(R u120 Z2922 120),(R u120 Z2922 120)⟩⟩,⟨⟨(R u71 Z369 71),Z4319,Z7516,(R u71 Z369 71)⟩,⟨(R u54 Z1086 54),(R Z5236 u102 102),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z2032,(R (R (R Z5662 u100 100) u102 102) u127 127),Z2032,Z2032⟩,⟨(R u126 Z3303 126),Z6857,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z4474 u100 100),Z7721,(R u108 (R u76 Z582 76) 108)⟩,⟨Z1337,(R (R Z5339 u93 93) u127 127),Z1337,Z1337⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5777,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3489,Z6987,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z722 7),Z4687,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1556,Z5441,Z1556,Z1556⟩,⟨(R u108 Z2486 108),Z6430,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3707,Z7140,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3762,Z7196,(R u65 Z20 65)⟩,⟨Z774,Z4937,Z774,Z774⟩,⟨(R (R Z1631 u28 28) u64 64),Z5474,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2560,Z6610,Z2560,Z2560⟩⟩,⟨⟨Z271,Z4116,Z7390,Z271⟩,⟨(R Z938 u20 20),Z5029,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1777,(R Z5590 u100 100),Z1777,Z1777⟩,⟨(R u121 Z2963 121),Z6793,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z458,(R (R Z4374 u93 93) u100 100),(R Z7589 u28 28),Z458⟩,⟨(R u7 Z1135 7),(R Z5262 u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),(R Z5696 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3353,Z6890,Z3353,Z3353⟩⟩,⟨⟨Z629,(R Z4526 u102 102),(R Z7761 u28 28),Z629⟩,⟨Z1379,(R Z5366 u102 102),Z1379,Z1379⟩,⟨(R Z2342 u125 125),(R (R Z5831 u115 115) u127 127),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3564,(R Z7043 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3859,Z7242,(R u1 Z37 1)⟩,⟨Z800,Z4958,Z800,Z800⟩,⟨Z1654,(R (R Z5510 u93 93) u102 102),Z1654,Z1654⟩,⟨Z2621,Z6723,Z2621,Z2621⟩⟩,⟨⟨(R u7 Z315 7),(R Z4234 u115 115),Z7438,(R u7 Z315 7)⟩,⟨(R u84 Z1006 84),(R Z5197 u102 102),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1831,Z5610,Z1831,Z1831⟩,⟨(R u57 Z3034 57),Z6815,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z483,(R Z4416 u93 93),Z7637,Z483⟩,⟨(R u84 Z1225 84),Z5292,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 Z2177 108),(R (R Z5724 u102 102) u127 127),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3412,Z6923,Z3412,Z3412⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4584,Z7815,(R (R Z678 u30 30) u46 46)⟩,⟨(R u84 Z1429 84),Z5391,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2405,(R Z5990 u28 28),Z2405,Z2405⟩,⟨Z3614,Z7075,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z87,Z3923,Z7276,Z87⟩,⟨(R u65 Z849 65),(R Z4980 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1700 65),(R (R Z5533 u93 93) u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u119 (R u117 Z2761 117) 119),Z6746,(R u119 (R u117 Z2761 117) 119),(R u119 (R u117 Z2761 117) 119)⟩⟩,⟨⟨(R u7 Z341 7),Z4275,Z7468,(R u7 Z341 7)⟩,⟨Z1025,(R Z5221 u127 127),Z1025,Z1025⟩,⟨(R u54 Z1934 54),Z5641,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u126 Z3203 126),(R Z6841 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z535,(R Z4450 u115 115),(R Z7692 u28 28),Z535⟩,⟨(R Z1282 u93 93),Z5325,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 Z2220 108),Z5753,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3451,Z6962,Z3451,Z3451⟩⟩,⟨⟨Z701,Z4650,Z701,Z701⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5423 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2452 u103 103) u127 127),Z6214,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3658,(R Z7118 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z4078 u102 102),(R Z7333 u28 28),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u84 Z894 84),(R Z5004 u102 102),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1734,(R (R Z5554 u93 93) u115 115),Z1734,Z1734⟩,⟨(R u57 Z2939 57),Z6771,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4330,(R Z7526 u28 28),(R u1 Z389 1)⟩,⟨(R Z1097 u30 30),Z5240,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2052,(R (R Z5667 u100 100) u115 115),Z2052,Z2052⟩,⟨Z3317,Z6863,Z3317,Z3317⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z4483 u100 100),(R Z7735 u28 28),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1341,Z5344,Z1341,Z1341⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z5788 u127 127),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3500,(R Z6995 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z733 71),(R Z4692 u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1560,(R Z5447 u100 100),Z1560,Z1560⟩,⟨(R u108 Z2491 108),Z6502,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3713,Z7150,Z3713,Z3713⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35150 ok35150)
