import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s37370 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195157) (lf 8191327230915257237530) (lf 90117)) (node (lf 4228112411) (lf 1035930175722176523) (lf 4228112411) (lf 4228112411)) (node (lf 15235326147) (lf 1008900880974168108) (lf 15235326147) (lf 15235326147)) (node (lf 6376087639) (lf 1103503968053215306) (lf 6376087639) (lf 6376087639))) (node (node (lf 352267) (lf 3342667) (lf 8781695105466144456742) (lf 352267)) (node (lf 127005875298467) (lf 1117019160754192486) (lf 127005875298467) (lf 127005875298467)) (node (lf 12175256455500754599946) (lf 7527109351664846848054) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 128108608413863) (lf 7453223270889304653832) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10805715081) (lf 3416479) (lf 10805715081) (lf 10805715081)) (node (lf 3154468903) (lf 1117004865827602456) (lf 3154468903) (lf 3154468903)) (node (lf 15101206735) (lf 8486466156383682871372) (lf 15101206735) (lf 15101206735)) (node (lf 16040911055) (lf 7453178237092054122508) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214797335) (lf 963856091493089308) (lf 2214797335) (lf 2214797335)) (node (lf 135802505322647) (lf 8486421093999130017820) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804116066455) (lf 1080990361923141732) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781975) (lf 6051225692985136201750) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1204359) (lf 3440925) (lf 8560289137286418513952) (lf 1204359)) (node (lf 53328528777241) (lf 116557561495636) (lf 53328528777241) (lf 53328528777241)) (node (lf 117111747289221) (lf 8264961099116549947444) (lf 117111747289221) (lf 117111747289221)) (node (lf 53332287299617) (lf 7453115184498247565320) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 112711552868493) (lf 3490135) (lf 8191291214212866113584) (lf 112711552868493)) (node (lf 401445) (lf 810742494416699416) (lf 401445) (lf 401445)) (node (lf 114912724082829) (lf 954863182601158710) (lf 114912724082829) (lf 114912724082829)) (node (lf 66527500755045) (lf 7969786148149640167432) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10403111059) (lf 85771235328024) (lf 10403111059) (lf 10403111059)) (node (lf 1450033) (lf 126450683035672) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 9150621000632472748108) (lf 6107603027) (lf 6107603027)) (node (lf 132507192074417) (lf 7674737324360576057356) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 32437539397651) (lf 837768496066019380) (lf 32437539397651) (lf 32437539397651)) (node (lf 8120606745) (lf 1008892085149630492) (lf 8120606745) (lf 8120606745)) (node (lf 66526426865689) (lf 1103492968507588616) (lf 66526426865689) (lf 66526426865689)) (node (lf 1711431637323710524) (lf 7453223278585886048278) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 2483134469) (lf 3375405) (lf 7969849213937586257956) (lf 2483134469)) (node (lf 2886000675) (lf 1035945571368353878) (lf 2886000675) (lf 2886000675)) (node (lf 127008023109831) (lf 918833286741590068) (lf 127008023109831) (lf 127008023109831)) (node (lf 9445746397716005126304) (lf 6124994647185017716744) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 647215) (lf 3375461) (lf 647215) (lf 647215)) (node (lf 11611234467) (lf 963869282075574296) (lf 11611234467) (lf 11611234467)) (node (lf 6376005711) (lf 1116992771199811638) (lf 6376005711) (lf 6376005711)) (node (lf 16040681643) (lf 8560262102494514708488) (lf 16040681643) (lf 16040681643))) (node (node (lf 117110136283283) (lf 112159514787864) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170915) (lf 7822194192156302082076) (lf 12148170915) (lf 12148170915)) (node (lf 102762974726246480931749908) (lf 1117009263874310228) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007267) (lf 7453205263087864905748) (lf 2007267) (lf 2007267))) (node (node (lf 18143888236565) (lf 1116991672963498036) (lf 18143888236565) (lf 18143888236565)) (node (lf 4094124077) (lf 8486313016404165951532) (lf 4094124077) (lf 4094124077)) (node (lf 52232909905995) (lf 1103469879702585366) (lf 52232909905995) (lf 52232909905995)) (node (lf 17248952545) (lf 7674728322658879438870) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1105927) (lf 3162431) (lf 7453340380972290916390) (lf 1105927)) (node (lf 6778298373) (lf 1117015861950873696) (lf 6778298373) (lf 6778298373)) (node (lf 14564237449) (lf 9150548929844295155764) (lf 14564237449) (lf 14564237449)) (node (lf 107598678058756990325784612) (lf 8191047997842755108872) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 7600842271574581133446) (lf 3506545) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 97318390292645) (lf 1116992771199516696) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714439) (lf 8265105217603160948794) (lf 16040714439) (lf 16040714439)) (node (lf 1941677) (lf 8559955859918876213260) (lf 1941677) (lf 1941677))) (node (node (lf 84023517438318590189256710) (lf 9328951320) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1098977826827436180) (lf 7527091322972686172188) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 52232641372183) (lf 9150621006130030886998) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007253) (lf 7453250299084138692628) (lf 2007253) (lf 2007253))) (node (node (lf 121506572230805) (lf 100062269456395) (lf 121506572230805) (lf 121506572230805)) (node (lf 12819243169) (lf 8486340038001930223660) (lf 12819243169) (lf 12819243169)) (node (lf 6241820701) (lf 1103492970520854566) (lf 6241820701) (lf 6241820701)) (node (lf 3227913) (lf 6272631660065350516762) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 155659) (lf 3227927) (lf 8191093047033168429088) (lf 155659)) (node (lf 6375858207) (lf 1116994970222805003) (lf 6375858207) (lf 6375858207)) (node (lf 8338874188302428700867) (lf 9150593961442522431532) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025162911) (lf 1103509466550960216) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 1400971) (lf 3211601) (lf 7453376411968333201450) (lf 1400971)) (node (lf 1035927981061849222) (lf 810733698323546136) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 927853687049044106) (lf 8486340043499488362550) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 135805726941383) (lf 6272640657369000624136) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 14027071633) (lf 3539325) (lf 14027071633) (lf 14027071633)) (node (lf 7449468967) (lf 116554944118808) (lf 7449468967) (lf 7449468967)) (node (lf 16174948557) (lf 112156897656908) (lf 16174948557) (lf 16174948557)) (node (lf 62129856946281) (lf 7453205258689818394636) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5972893719) (lf 810742499986800684) (lf 5972893719) (lf 5972893719)) (node (lf 1107989974220161174) (lf 954848889621086236) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9076770979996205891734) (lf 1103464381204840456) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2039929) (lf 7010483406417541988374) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1335435) (lf 3211553) (lf 7231871364596804927524) (lf 1335435)) (node (lf 10625756950164884652048) (lf 1117009264881107028) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12027664488512300269574) (lf 9150404814656219037748) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 12986944728738600452128) (lf 5534689829625983565832) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 112711552966797) (lf 3440987) (lf 7969903271426765963326) (lf 112711552966797)) (node (lf 860197) (lf 954857684640038936) (lf 860197) (lf 860197)) (node (lf 121510062301325) (lf 8855392018564662329398) (lf 121510062301325) (lf 121510062301325)) (node (lf 8121032807) (lf 7453367386077380771848) (lf 8121032807) (lf 8121032807))) (node (node (lf 14161240211) (lf 98965106622488) (lf 14161240211) (lf 14161240211)) (node (lf 11879702701) (lf 1080987063388209176) (lf 11879702701) (lf 11879702701)) (node (lf 14295916739) (lf 963886875201421396) (lf 14295916739) (lf 14295916739)) (node (lf 132506789224625) (lf 5903633724897170210836) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 85232590831888008332066826) (lf 963869285364187188) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638710399003) (lf 1080949679992897564) (lf 34638710399003) (lf 34638710399003)) (node (lf 123709622509781) (lf 1044909888193232904) (lf 123709622509781) (lf 123709622509781)) (node (lf 2007277) (lf 7453232285785140805654) (lf 2007277) (lf 2007277)))) (node (node (node (lf 4630814725) (lf 3309873) (lf 8781559996377811468324) (lf 4630814725)) (node (lf 12013838499) (lf 1117010363385823243) (lf 12013838499) (lf 12013838499)) (node (lf 15637995717) (lf 7896161325630509187124) (lf 15637995717) (lf 15637995717)) (node (lf 6913040483) (lf 7305586267904576503816) (lf 6913040483) (lf 6913040483))) (node (node (lf 1302673) (lf 3506533) (lf 1302673) (lf 1302673)) (node (lf 6862972516324592599178) (lf 1035926877187244056) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449731147) (lf 9150593966940080570422) (lf 7449731147) (lf 7449731147)) (node (lf 130857723052202) (lf 5903624713299868942348) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 117110136283269) (lf 117656804573208) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282388627) (lf 6715425576528734748700) (lf 12282388627) (lf 12282388627)) (node (lf 121510599237781) (lf 117654455795798) (lf 121510599237781) (lf 121510599237781)) (node (lf 2023635) (lf 6493992585651732906004) (lf 2023635) (lf 2023635))) (node (node (lf 33537051025429) (lf 954863185621057590) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094009373) (lf 7822239236948668891180) (lf 4094009373) (lf 4094009373)) (node (lf 12765570287955624935450) (lf 1103492969715548186) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3187075) (lf 7674755344256643710998) (lf 3187075) (lf 3187075)))) (node (node (node (lf 581639) (lf 3350935) (lf 8191246172719034187814) (lf 581639)) (node (lf 810742502000967812) (lf 126450683117579) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15638077577) (lf 1080962874132348980) (lf 15638077577) (lf 15638077577)) (node (lf 61029942616135) (lf 7231844327605877866504) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 3288473613) (lf 3473779) (lf 3288473613) (lf 3288473613)) (node (lf 130304007577765) (lf 1008908577555300376) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750412365) (lf 1008908577824047162) (lf 53331750412365) (lf 53331750412365)) (node (lf 1957999) (lf 6051207673089068548108) (lf 1957999) (lf 1957999))) (node (node (lf 100615985488019) (lf 131950455947288) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228309031) (lf 819740900799725596) (lf 4228309031) (lf 4228309031)) (node (lf 119311441748119) (lf 1117015860944044122) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147495) (lf 7969786154746709934100) (lf 8121147495) (lf 8121147495))) (node (node (lf 121506572181645) (lf 1035927979182309430) (lf 121506572181645) (lf 121506572181645)) (node (lf 12752126112) (lf 8265060173910305767468) (lf 12752126112) (lf 12752126112)) (node (lf 15101304989) (lf 1103490772168654896) (lf 15101304989) (lf 15101304989)) (node (lf 3195149) (lf 7453232287984164061210) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 548883) (lf 3162395) (lf 7453277327278972731424) (lf 548883)) (node (lf 14966595743) (lf 1035940073810214988) (lf 14966595743) (lf 14966595743)) (node (lf 11953868503918561476612) (lf 8855473077860397006892) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 123160269275294) (lf 5534653800828964536328) (lf 123160269275294) (lf 123160269275294))) (node (node (lf 24740957888517) (lf 3391829) (lf 8781559999676346351658) (lf 24740957888517)) (node (lf 319525) (lf 954848888546885656) (lf 319525) (lf 319525)) (node (lf 42336231399437) (lf 7896125297933001785398) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076870068535266394310) (lf 7674593206973476683784) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1543675923) (lf 3441023) (lf 1543675923) (lf 1543675923)) (node (lf 12819243183) (lf 117653784674328) (lf 12819243183) (lf 12819243183)) (node (lf 132505178579089) (lf 1008918473428697164) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129856716849) (lf 7453232280287582666764) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 48929945329673) (lf 963864887586111532) (lf 48929945329673) (lf 48929945329673)) (node (lf 450613) (lf 963856088204754972) (lf 450613) (lf 450613)) (node (lf 53332287348821) (lf 747672312786239496) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445854497302812360920) (lf 7969714098252183502870) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 1597603) (lf 3227943) (lf 8191102056431446442020) (lf 1597603)) (node (lf 15100813471) (lf 117657073041494) (lf 15100813471) (lf 15100813471)) (node (lf 98531217821735768159698950) (lf 837768492777685044) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 141302345490649) (lf 6124985639985762959368) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 7527046286980976582794) (lf 3277151) (lf 8191327255104513048646) (lf 7527046286980976582794)) (node (lf 7046832137) (lf 94564711235608) (lf 7046832137) (lf 7046832137)) (node (lf 8117504253868195217548) (lf 963870382527004726) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8121098345) (lf 8781541966586139164680) (lf 8121098345) (lf 8121098345))) (node (node (lf 29139004497941) (lf 100059182202891) (lf 29139004497941) (lf 29139004497941)) (node (lf 16174686353) (lf 136347495727128) (lf 16174686353) (lf 16174686353)) (node (lf 963886882651390098) (lf 1035944469373599828) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 9445818463007429755056) (lf 7674521155976508391444) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 102815008792731) (lf 1008905281906409524) (lf 102815008792731) (lf 102815008792731)) (node (lf 11584825526706189451290) (lf 9150666010240467468316) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 136904298930391) (lf 738667312554737676) (lf 136904298930391) (lf 136904298930391)) (node (lf 7449862207) (lf 8781397859094644441110) (lf 7449862207) (lf 7449862207)))) (node (node (node (lf 13221568645) (lf 3473717) (lf 8781623046772594769956) (lf 13221568645)) (node (lf 15235080355) (lf 136347495645195) (lf 15235080355) (lf 15235080355)) (node (lf 14027382921) (lf 8486457135990288580660) (lf 14027382921) (lf 14027382921)) (node (lf 1892579) (lf 8191029983444245594120) (lf 1892579) (lf 1892579))) (node (node (lf 1433739) (lf 3457383) (lf 1433739) (lf 1433739)) (node (lf 24741897609229) (lf 918834384642424856) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448523) (lf 8855473083357955145782) (lf 14027448523) (lf 14027448523)) (node (lf 7584194661) (lf 6493920523659648335884) (lf 7584194661) (lf 7584194661))) (node (node (lf 954862087049461892) (lf 6039994379) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4094074917) (lf 7896017197248293535772) (lf 4094074917) (lf 4094074917)) (node (lf 9003002018649834406036) (lf 1008923970986836054) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1728691) (lf 7969732111551181389844) (lf 1728691) (lf 1728691))) (node (node (lf 85837127663781805736280084) (lf 963870381587218443) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4228341791) (lf 819749696892747820) (lf 4228341791) (lf 4228341791)) (node (lf 6510321755) (lf 792723702222815268) (lf 6510321755) (lf 6510321755)) (node (lf 3252619) (lf 8191291199919214952470) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1630343) (lf 3227973) (lf 8560199068592405823526) (lf 1630343)) (node (lf 810742502000967812) (lf 136348502524004) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1044949476048404616) (lf 8855446060660679245876) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 108203214782563847118798918) (lf 8191075019440519381000) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5435957257) (lf 3424633) (lf 5435957257) (lf 5435957257)) (node (lf 1062946280693907596) (lf 1116994970222805016) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62128917192721) (lf 9150620990736868098106) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584210991) (lf 7674521151578461880332) (lf 7584210991) (lf 7584210991))) (node (node (lf 963857191810515078) (lf 136348770959384) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 34638307680295) (lf 8264979100320919928860) (lf 34638307680295) (lf 34638307680295)) (node (lf 119311441649815) (lf 1117019159478976602) (lf 119311441649815) (lf 119311441649815)) (node (lf 974935) (lf 7969876226739257507860) (lf 974935) (lf 974935))) (node (node (lf 990878240020267148) (lf 1116992771199516683) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 17181311136) (lf 954857685043019820) (lf 17181311136) (lf 17181311136)) (node (lf 1008927826794610844) (lf 1103509463866605616) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3326221) (lf 7453277323980437848090) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1138821) (lf 3293467) (lf 7674755349754201849888) (lf 1138821)) (node (lf 12819095703) (lf 963886877550231636) (lf 12819095703) (lf 12819095703)) (node (lf 117111747289283) (lf 7527091336166825705524) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332690051161) (lf 6124949611188743929864) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 81000834017446539126980612) (lf 3539285) (lf 7453376415266868084784) (lf 81000834017446539126980612)) (node (lf 7046832167) (lf 85768618082328) (lf 7046832167) (lf 7046832167)) (node (lf 100344827939109294114947084) (lf 8486421108292781178934) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9076870068535266164902) (lf 8781397851398063046664) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10134659219) (lf 100064886702087) (lf 10134659219) (lf 10134659219)) (node (lf 16040452267) (lf 1080981565829988376) (lf 16040452267) (lf 16040452267)) (node (lf 132506252353681) (lf 1035940071327170636) (lf 132506252353681) (lf 132506252353681)) (node (lf 13577312605488510992464) (lf 7453340366678639755276) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5972959257) (lf 1116987273641295883) (lf 5972959257) (lf 5972959257)) (node (lf 991287) (lf 1008892084881145884) (lf 991287) (lf 991287)) (node (lf 53332287348761) (lf 1103486371437723656) (lf 53332287348761) (lf 53332287348761)) (node (lf 1153058410180968664) (lf 6125057705276382412822) (lf 1153058410180968664) (lf 1153058410180968664)))) (node (node (node (lf 1409359877) (lf 3195179) (lf 7453277329477995986980) (lf 1409359877)) (node (lf 15100813457) (lf 117656804687958) (lf 15100813457) (lf 15100813457)) (node (lf 14430101703) (lf 8855274923874838855732) (lf 14430101703) (lf 14430101703)) (node (lf 141302345375905) (lf 7969660047360073564168) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 647185) (lf 3440993) (lf 8781650092559614853200) (lf 647185)) (node (lf 10994466657705893576714) (lf 819754091852234776) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8707854109071898083468) (lf 1008906378532306998) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16712081641) (lf 8560199052099731406856) (lf 16712081641) (lf 16712081641))) (node (node (lf 46732801187861) (lf 102258473893899) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959857203) (lf 6641602571436743295004) (lf 3959857203) (lf 3959857203)) (node (lf 48933972254741) (lf 8855446078252865290324) (lf 48933972254741) (lf 48933972254741)) (node (lf 811059) (lf 6125012668180596998164) (lf 811059) (lf 811059))) (node (node (lf 837756402579759242) (lf 1035926879402246196) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 104466155389082) (lf 7822230229749414133804) (lf 104466155389082) (lf 104466155389082)) (node (lf 16711885013) (lf 1103509461450686476) (lf 16711885013) (lf 16711885013)) (node (lf 210014103650366) (lf 7453340372176197894166) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 11074183301) (lf 3391803) (lf 7453277330577507614758) (lf 11074183301)) (node (lf 6778298403) (lf 1035951066443415563) (lf 6778298403) (lf 6778298403)) (node (lf 14564335813) (lf 8265105214304626065460) (lf 14564335813) (lf 14564335813)) (node (lf 1859747) (lf 6051225685288554807304) (lf 1859747) (lf 1859747))) (node (node (lf 1695879) (lf 3408241) (lf 1695879) (lf 1695879)) (node (lf 90673421238059478307651620) (lf 1008906378532012056) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13893198023) (lf 9150503897146556252218) (lf 13893198023) (lf 13893198023)) (node (lf 7315693613) (lf 7453151215494289850380) (lf 7315693613) (lf 7315693613))) (node (node (lf 47830836387863) (lf 123151744958475) (lf 47830836387863) (lf 47830836387863)) (node (lf 93091568025196665124454420) (lf 8486313007608072929308) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1761367) (lf 1035945568885309526) (lf 1761367) (lf 1761367)) (node (lf 958565) (lf 7969741118750436147220) (lf 958565) (lf 958565))) (node (node (lf 88521223397525) (lf 1008906381149601846) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819325087) (lf 7527109346167288709164) (lf 12819325087) (lf 12819325087)) (node (lf 6510321749) (lf 1103500666968145956) (lf 6510321749) (lf 6510321749)) (node (lf 3482023) (lf 6051252716781923729434) (lf 3482023) (lf 3482023)))) (node (node (node (lf 79174032212100) (lf 3260743) (lf 8191327237512327004198) (lf 79174032212100)) (node (lf 6912663591) (lf 1080990361923141643) (lf 6912663591) (lf 6912663591)) (node (lf 1663051) (lf 1116991671688265780) (lf 1663051) (lf 1663051)) (node (lf 135805726957799) (lf 6272631650169745866760) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 9731940489) (lf 3187075) (lf 9731940489) (lf 9731940489)) (node (lf 3288719403) (lf 1008918473160097816) (lf 3288719403) (lf 3288719403)) (node (lf 12396716473473078755344) (lf 954875277900152908) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16175194319) (lf 6272586616372495335436) (lf 16175194319) (lf 16175194319))) (node (node (lf 18143619768341) (lf 819740903416971292) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015642841239) (lf 9150422815860589019164) (lf 105015642841239) (lf 105015642841239)) (node (lf 118211661586583) (lf 1117015860944076896) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986667575) (lf 8191291198819703324692) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214846487) (lf 963872584167505978) (lf 2214846487) (lf 2214846487)) (node (lf 5033746499) (lf 8265105209906579554348) (lf 5033746499) (lf 5033746499)) (node (lf 6510338139) (lf 1103509465208782916) (lf 6510338139) (lf 6510338139)) (node (lf 3260687) (lf 8191246166121964421146) (lf 3260687) (lf 3260687)))))) (node (node (node (node (node (lf 155653) (lf 3227925) (lf 8560289133987883630618) (lf 155653)) (node (lf 6375596059) (lf 1035930178205564986) (lf 6375596059) (lf 6375596059)) (node (lf 13624729795) (lf 1008900881242652716) (lf 13624729795) (lf 13624729795)) (node (lf 6376087631) (lf 1103500669920936016) (lf 6376087631) (lf 6376087631))) (node (node (lf 614411) (lf 3457357) (lf 7453277332776530870314) (lf 614411)) (node (lf 127005875364007) (lf 1117024657037197323) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893214411) (lf 7822257256844736544822) (lf 13893214411) (lf 13893214411)) (node (lf 131407143526599) (lf 7674584199774221926408) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 11879456905) (lf 3441021) (lf 11879456905) (lf 11879456905)) (node (lf 4228243499) (lf 963886874261880856) (lf 4228243499) (lf 4228243499)) (node (lf 16174948559) (lf 8855401037858544992332) (lf 16174948559) (lf 16174948559)) (node (lf 16040911023) (lf 8191048000041778364428) (lf 16040911023) (lf 16040911023))) (node (node (lf 48930482233367) (lf 1035913683047514123) (lf 48930482233367) (lf 48930482233367)) (node (lf 135801968320663) (lf 9150503880653881835548) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571270) (lf 1117019159478976612) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781943) (lf 7453178242589612261398) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1335431) (lf 3490077) (lf 6272640672762163413028) (lf 1335431)) (node (lf 53328528777233) (lf 1035944471588290644) (lf 53328528777233) (lf 53328528777233)) (node (lf 954875284410613892) (lf 819754094939258932) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 12986944728738600517712) (lf 7674476113383164837896) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 95118293049477) (lf 3342681) (lf 8560262124484747264048) (lf 95118293049477)) (node (lf 3288637449) (lf 819749693805658136) (lf 3288637449) (lf 3288637449)) (node (lf 121509793849541) (lf 8265096208204882935862) (lf 121509793849541) (lf 121509793849541)) (node (lf 7047274597) (lf 8560081958509419560968) (lf 7047274597) (lf 7047274597))) (node (node (lf 12013723795) (lf 94567060045848) (lf 12013723795) (lf 12013723795)) (node (lf 62125695688749) (lf 136347495645208) (lf 62125695688749) (lf 62125695688749)) (node (lf 6107619411) (lf 9150666036628746534988) (lf 6107619411) (lf 6107619411)) (node (lf 132507191877809) (lf 7674755338759085572108) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 50031738724379) (lf 918833285130780683) (lf 50031738724379) (lf 50031738724379)) (node (lf 991257) (lf 8486511165991677591580) (lf 991257) (lf 991257)) (node (lf 66526963769369) (lf 1103496267042521096) (lf 66526963769369) (lf 66526963769369)) (node (lf 2105589) (lf 8560027923010472411158) (lf 2105589) (lf 2105589)))) (node (node (node (lf 4630618117) (lf 3440941) (lf 7674755351953225105444) (lf 4630618117)) (node (lf 3422871587) (lf 1080981567373705302) (lf 3422871587) (lf 3422871587)) (node (lf 8486466157489704943750) (lf 8486421107193269551156) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9445746397715736690848) (lf 6493929528659879837704) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 81605370723245044590002182) (lf 3391845) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550774955) (lf 98962086723608) (lf 12550774955) (lf 12550774955)) (node (lf 7449747535) (lf 1008906378800791606) (lf 7449747535) (lf 7449747535)) (node (lf 15235375275) (lf 8560289124092278980616) (lf 15235375275) (lf 15235375275))) (node (node (lf 99516339626117) (lf 116557292929048) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148170899) (lf 774704904525938716) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400518164) (lf 8855473099850629562452) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2007251) (lf 7969714097152671875092) (lf 2007251) (lf 2007251))) (node (node (lf 18143888236557) (lf 837769590141796363) (lf 18143888236557) (lf 18143888236557)) (node (lf 4094124061) (lf 9150395803058917769260) (lf 4094124061) (lf 4094124061)) (node (lf 52232909840411) (lf 1103473178237517846) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105585) (lf 7969876227838769135638) (lf 2105585) (lf 2105585)))) (node (node (node (lf 73735) (lf 3211583) (lf 8191210143922015158310) (lf 73735)) (node (lf 55528894341157) (lf 1117015860944044043) (lf 55528894341157) (lf 55528894341157)) (node (lf 15637979273) (lf 1008905279020679220) (lf 15637979273) (lf 15637979273)) (node (lf 107598678076771388835266596) (lf 6051252706886319079432) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1187857) (lf 3359091) (lf 1187857) (lf 1187857)) (node (lf 97318390292621) (lf 918836583665713176) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 8486466146488078221370) (lf 16040845519) (lf 16040845519)) (node (lf 16175177933) (lf 8781316788803793485836) (lf 16175177933) (lf 16175177933))) (node (node (lf 84023517546404981246148614) (lf 126452897726488) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 134152566636692) (lf 7822239228152575868956) (lf 134152566636692) (lf 134152566636692)) (node (lf 103367511432038939215151174) (lf 123152013983834) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007221) (lf 7674611227969055965204) (lf 2007221) (lf 2007221))) (node (node (lf 88521223348365) (lf 100064887078966) (lf 88521223348365) (lf 88521223348365)) (node (lf 17248542897) (lf 9150422824656682041388) (lf 17248542897) (lf 17248542897)) (node (lf 6241755165) (lf 1103509463195516966) (lf 6241755165) (lf 6241755165)) (node (lf 3260681) (lf 6493992588950267789338) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 286731) (lf 3277079) (lf 7453232291282698944544) (lf 286731)) (node (lf 10805829787) (lf 1116994971498381370) (lf 10805829787) (lf 10805829787)) (node (lf 1613893) (lf 1035922479141126188) (lf 1613893) (lf 1613893)) (node (lf 123160269340878) (lf 1103512765085892696) (lf 123160269340878) (lf 123160269340878))) (node (node (lf 1663115) (lf 3244369) (lf 7674755355251759988778) (lf 1663115)) (node (lf 1035927981531652230) (lf 819740897712504856) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1679437) (lf 8855274924974350483510) (lf 1679437) (lf 1679437)) (node (lf 135805726941351) (lf 6494001586253917896712) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14027202705) (lf 3359103) (lf 14027202705) (lf 14027202705)) (node (lf 7449600047) (lf 1035944469373550616) (lf 7449600047) (lf 7449600047)) (node (lf 14027432081) (lf 1035940071327088716) (lf 14027432081) (lf 14027432081)) (node (lf 62129856946257) (lf 8191075021639542636556) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 18143619751945) (lf 810742500255236140) (lf 18143619751945) (lf 18143619751945)) (node (lf 1107986125593821334) (lf 8486457122796149047324) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076798002144061472918) (lf 1103466580228128776) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147481) (lf 7231844335302459260950) (lf 8121147481) (lf 8121147481)))) (node (node (node (lf 1597579) (lf 3244321) (lf 7305658340891777351716) (lf 1597579)) (node (lf 10625756950164884619280) (lf 1117009263874179083) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12027736546106338197510) (lf 7527109350565335220276) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 12986944728738332016672) (lf 5682263782215928414216) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 6346382602072256233604) (lf 3473755) (lf 8560199081786545356862) (lf 6346382602072256233604)) (node (lf 7046733833) (lf 963864884028997656) (lf 7046733833) (lf 7046733833)) (node (lf 130306155323533) (lf 9150539923744552026166) (lf 130306155323533) (lf 130306155323533)) (node (lf 66528037642341) (lf 7674728314962298044424) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7748434236364146507923) (lf 98959536357387) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174686383) (lf 1117015860944044056) (lf 16174686383) (lf 16174686383)) (node (lf 14295916691) (lf 9150548947436481200212) (lf 14295916691) (lf 14295916691)) (node (lf 9445818464107210014928) (lf 6051207677487115059220) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 85232590957989897477251082) (lf 963869285632622644) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34638576050203) (lf 1116978477548732444) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564384981) (lf 1103509461182251016) (lf 14564384981) (lf 14564384981)) (node (lf 2007261) (lf 7969741119849947774998) (lf 2007261) (lf 2007261)))) (node (node (node (lf 9463472261) (lf 3375413) (lf 7969930278730879074340) (lf 9463472261)) (node (lf 15235063971) (lf 123154631229530) (lf 15235063971) (lf 15235063971)) (node (lf 13356277897) (lf 954862083089530932) (lf 13356277897) (lf 13356277897)) (node (lf 6778806339) (lf 7453160220494521352200) (lf 6778806339) (lf 6778806339))) (node (node (lf 1433745) (lf 3359079) (lf 1433745) (lf 1433745)) (node (lf 1417261) (lf 1080962874132037656) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 1035927976699265078) (lf 6375989319) (lf 6375989319)) (node (lf 129757540335786) (lf 6051198665889813790732) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 810733704834072708) (lf 117653515730955) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12550824099) (lf 6862999529118679597084) (lf 12550824099) (lf 12550824099)) (node (lf 119311307415701) (lf 1035945568885227606) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023603) (lf 7305649324896429572116) (lf 2023603) (lf 2023603))) (node (node (lf 18143888187405) (lf 954863182198259723) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564735) (lf 7896026213243641315372) (lf 1564735) (lf 1564735)) (node (lf 12765561280206010400794) (lf 999883787524096026) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3195139) (lf 7969903249436533407766) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1122439) (lf 3547567) (lf 7674755353052736733222) (lf 1122439)) (node (lf 98967590576290) (lf 131948912345095) (lf 98967590576290) (lf 98967590576290)) (node (lf 15638143113) (lf 1116991671688183860) (lf 15638143113) (lf 15638143113)) (node (lf 61029942616103) (lf 7453205256490795139080) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 5435957261) (lf 3252619) (lf 5435957261) (lf 5435957261)) (node (lf 130304007577741) (lf 102261292744728) (lf 130304007577741) (lf 130304007577741)) (node (lf 62128917192783) (lf 9150593969139103825978) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211047) (lf 6124994649384040972300) (lf 7584211047) (lf 7584211047))) (node (node (lf 118209782145171) (lf 136347495104519) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228309015) (lf 8486322014807327686684) (lf 4228309015) (lf 4228309015)) (node (lf 122610110881991) (lf 126450683117658) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121147479) (lf 7453340371076686266388) (lf 8121147479) (lf 8121147479))) (node (node (lf 720662262378037388) (lf 1080963975187660854) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 17181425840) (lf 918828888695078956) (lf 17181425840) (lf 17181425840)) (node (lf 14832804045) (lf 1103492971191943216) (lf 14832804045) (lf 14832804045)) (node (lf 3244301) (lf 8191102050933888303130) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 548899) (lf 3195163) (lf 7453340377673756033056) (lf 548899)) (node (lf 10671579287) (lf 1117004866834595916) (lf 10671579287) (lf 10671579287)) (node (lf 11953940561512599404548) (lf 9150620983040286703660) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1008928926440472734) (lf 5682227753418909384712) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 42334217805837) (lf 3424597) (lf 8560262121186212380714) (lf 42334217805837)) (node (lf 2617548809) (lf 963856087935844376) (lf 2617548809) (lf 2617548809)) (node (lf 59928820162629) (lf 918834385582129206) (lf 59928820162629) (lf 59928820162629)) (node (lf 9076870068535266394278) (lf 7969741112153366380552) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1812111379) (lf 3473791) (lf 1812111379) (lf 1812111379)) (node (lf 16040468655) (lf 1008923970718318616) (lf 16040468655) (lf 16040468655)) (node (lf 16175079633) (lf 8486511192379956658252) (lf 16175079633) (lf 16175079633)) (node (lf 62129722695761) (lf 8560036924712169029644) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5972893717) (lf 94567060504620) (lf 5972893717) (lf 5972893717)) (node (lf 3691421721) (lf 8265105201110486532124) (lf 3691421721) (lf 3691421721)) (node (lf 66526426882133) (lf 1103473177297993736) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153058410315284712) (lf 8191075027137100775446) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 7158066364012550996100) (lf 3260711) (lf 8560036937906308562980) (lf 7158066364012550996100)) (node (lf 10805813393) (lf 1008923973335646294) (lf 10805813393) (lf 10805813393)) (node (lf 13893165251) (lf 8264979113515059462196) (lf 13893165251) (lf 13893165251)) (node (lf 123710025179297) (lf 6493920521460625080328) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 7527046286980775231620) (lf 3318163) (lf 8560289158177139441734) (lf 7527046286980775231620)) (node (lf 860169) (lf 1035922479140667416) (lf 860169) (lf 860169)) (node (lf 8707800064226900869260) (lf 8486466144289054965814) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136905372803303) (lf 7674755336560062316552) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 46731190542357) (lf 100064886702104) (lf 46731190542357) (lf 46731190542357)) (node (lf 1080961229026328720) (lf 1080990361923141656) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1744981) (lf 1117009263874228308) (lf 1744981) (lf 1744981)) (node (lf 974947) (lf 7969669061156398088212) (lf 974947) (lf 974947))) (node (node (lf 102814874558611) (lf 98965107015732) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911211163) (lf 6715425585324827770924) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711885015) (lf 792710508083281932) (lf 16711885015) (lf 16711885015)) (node (lf 210014640652382) (lf 7453250300183650320406) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 10000375941) (lf 3506485) (lf 8560289139485441769508) (lf 10000375941)) (node (lf 12013887651) (lf 136348770959450) (lf 12013887651) (lf 12013887651)) (node (lf 15638143175) (lf 8855392017465150701620) (lf 15638143175) (lf 15638143175)) (node (lf 15504007363) (lf 8559964864919107715080) (lf 15504007363) (lf 15504007363))) (node (node (lf 1695883) (lf 3285391) (lf 1695883) (lf 1695883)) (node (lf 33538124898317) (lf 954863182198259736) (lf 33538124898317) (lf 33538124898317)) (node (lf 14027448519) (lf 9150620988537844842550) (lf 14027448519) (lf 14027448519)) (node (lf 7584194637) (lf 7010429357724455305228) (lf 7584194637) (lf 7584194637))) (node (node (lf 7822230220957683957892) (lf 9328869400) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4094074901) (lf 810733700873879580) (lf 4094074901) (lf 4094074901)) (node (lf 9002984002601856041108) (lf 8486511197877514797142) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1108019663920054450) (lf 8191093040436098662420) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 85837127663781805736280076) (lf 963870385144250422) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11732412989545260630046) (lf 8486322023603420708908) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6241869909) (lf 1103489671851704356) (lf 6241869909) (lf 6241869909)) (node (lf 3260675) (lf 8191327228716233981974) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1122313) (lf 3162439) (lf 8781559997477323096102) (lf 1122313)) (node (lf 98967590576260) (lf 136347495727115) (lf 98967590576260) (lf 98967590576260)) (node (lf 1044953874094915720) (lf 9150593965840568942644) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 108203214782563847118798886) (lf 8560009900915381501960) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 3288604689) (lf 3449251) (lf 3288604689) (lf 3288604689)) (node (lf 1062944631225090188) (lf 954875276826345496) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12396644407632502292496) (lf 9150666026733141884986) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7449927759) (lf 7969669056758351577100) (lf 7449927759) (lf 7449927759))) (node (node (lf 963870385950048390) (lf 810733703893778460) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 30239992635415) (lf 837755299309240348) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415255) (lf 1117024657037197402) (lf 135804250415255) (lf 135804250415255)) (node (lf 974903) (lf 8191237155624174780436) (lf 974903) (lf 974903))) (node (node (lf 990879889489035404) (lf 1116992772475125814) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1597507) (lf 8265096202707324796972) (lf 1597507) (lf 1597507)) (node (lf 1826911) (lf 1103512762401538096) (lf 1826911) (lf 1826911)) (node (lf 3162383) (lf 8191147086930162090010) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204357) (lf 3326235) (lf 8560199065293870940192) (lf 1204357)) (node (lf 14966579351) (lf 963886877818667092) (lf 14966579351) (lf 14966579351)) (node (lf 14295867589) (lf 7822239241346715402292) (lf 14295867589) (lf 14295867589)) (node (lf 53332690018385) (lf 6272523563778688778248) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 112709673787525) (lf 3359063) (lf 7674755358550294872112) (lf 112709673787525)) (node (lf 319497) (lf 1035913683047514136) (lf 319497) (lf 319497)) (node (lf 100344827939107644646129676) (lf 8855355989767643299894) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9076870067985174806694) (lf 6494019600652427411464) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10403094675) (lf 126452897726475) (lf 10403094675) (lf 10403094675)) (node (lf 12819226791) (lf 1117010363385823256) (lf 12819226791) (lf 12819226791)) (node (lf 8855446076609906966672) (lf 1080976068271964236) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 13577312605488510992432) (lf 7453367388276404027404) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5972893705) (lf 1116987274916986924) (lf 5972893705) (lf 5972893705)) (node (lf 8120623129) (lf 85768618590236) (lf 8120623129) (lf 8120623129)) (node (lf 66526426882073) (lf 1103489669972656136) (lf 66526426882073) (lf 66526426882073)) (node (lf 893021) (lf 6272631657866327261206) (lf 893021) (lf 893021)))) (node (node (node (lf 2483101701) (lf 3244331) (lf 7969786163542802956324) (lf 2483101701)) (node (lf 1008894837821505680) (lf 117657073123414) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15503843527) (lf 9150422829054728552500) (lf 15503843527) (lf 15503843527)) (node (lf 9445746397716005191888) (lf 8191020976244990836744) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 385035) (lf 3490145) (lf 8560289168072744091736) (lf 385035)) (node (lf 10994520702001000833034) (lf 837768490630152216) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1695823) (lf 100062269751350) (lf 1695823) (lf 1695823)) (node (lf 136355549880550) (lf 8781559980984648679432) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 83417800140907063963435012) (lf 102263909990424) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3959873587) (lf 6715389547731715719196) (lf 3959873587) (lf 3959873587)) (node (lf 51132995510293) (lf 9150593983432754987092) (lf 51132995510293) (lf 51132995510293)) (node (lf 679987) (lf 7453178241490100633620) (lf 679987) (lf 679987))) (node (node (lf 837755303000948874) (lf 1035926877187244043) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 102816283967642) (lf 810742496966901804) (lf 102816283967642) (lf 102816283967642)) (node (lf 16711950553) (lf 1103472078591655956) (lf 16711950553) (lf 16711950553)) (node (lf 17249018097) (lf 8191210135125922136086) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13221666949) (lf 3440955) (lf 7969786164642314584102) (lf 13221666949)) (node (lf 3557138469) (lf 1035951068926492768) (lf 3557138469) (lf 3557138469)) (node (lf 15638077637) (lf 963869283015376948) (lf 15638077637) (lf 15638077637)) (node (lf 59930162274341) (lf 6125012661583527231496) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1433759) (lf 3441009) (lf 1433759) (lf 1433759)) (node (lf 90673421184014633310388236) (lf 100062269456408) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14966972619) (lf 8265096210403906191418) (lf 14966972619) (lf 14966972619)) (node (lf 7315497005) (lf 7674512144379207122956) (lf 7315497005) (lf 7315497005))) (node (node (lf 47832447000599) (lf 123154631229464) (lf 47832447000599) (lf 47832447000599)) (node (lf 99517816152213) (lf 8855247889082935050268) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232775721031) (lf 1080981565830103126) (lf 52232775721031) (lf 52232775721031)) (node (lf 958549) (lf 8191102047635353419796) (lf 958549) (lf 958549))) (node (node (lf 88521223397517) (lf 1008906378532012043) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819292335) (lf 7822257251347178405932) (lf 12819292335) (lf 12819292335)) (node (lf 6510321741) (lf 1103503965503078436) (lf 6510321741) (lf 6510321741)) (node (lf 3383707) (lf 6125039693076896153626) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1138699) (lf 3293511) (lf 8560262118987189125158) (lf 1138699)) (node (lf 88859811120685952352403462) (lf 1080990363735162982) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 50032947060803) (lf 8855473082258443518004) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407277777095) (lf 6493992579054663139336) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10805715085) (lf 3219847) (lf 10805715085) (lf 10805715085)) (node (lf 3288719399) (lf 112156897542168) (lf 3288719399) (lf 3288719399)) (node (lf 14027448525) (lf 8486457149184428113996) (lf 14027448525) (lf 14027448525)) (node (lf 16175194287) (lf 6493947545257412608012) (lf 16175194287) (lf 16175194287))) (node (node (lf 1677910037) (lf 837755301926486044) (lf 1677910037) (lf 1677910037)) (node (lf 100617327796375) (lf 7822338307344378200092) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804653068487) (lf 8855473106447699329120) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712130791) (lf 8191327227616722354196) (lf 16712130791) (lf 16712130791))) (node (node (lf 4228128799) (lf 102263910252602) (lf 4228128799) (lf 4228128799)) (node (lf 13356277955) (lf 963864884968865836) (lf 13356277955) (lf 13356277955)) (node (lf 53332690001999) (lf 1103500669249847366) (lf 53332690001999) (lf 53332690001999)) (node (lf 3293455) (lf 7674755346455666966554) (lf 3293455) (lf 3293455)))))) (node (node (node (node (node (lf 286725) (lf 3162391) (lf 6125057710773940551712) (lf 286725)) (node (lf 4228112407) (lf 1080966174479351866) (lf 4228112407) (lf 4228112407)) (node (lf 14161633475) (lf 8486511174787770613804) (lf 14161633475) (lf 14161633475)) (node (lf 105784551419033653416149022) (lf 1103509466014089296) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1155211) (lf 3490125) (lf 7453340383171314171946) (lf 1155211)) (node (lf 819750800901554310) (lf 1117024658312331376) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13758980291) (lf 8264979114614571089974) (lf 13758980291) (lf 13758980291)) (node (lf 131407143526567) (lf 8191093033839028895752) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 14026940553) (lf 3473789) (lf 14026940553) (lf 14026940553)) (node (lf 7449468971) (lf 116554273030168) (lf 7449468971) (lf 7449468971)) (node (lf 132506252353743) (lf 9150548943038434689100) (lf 132506252353743) (lf 132506252353743)) (node (lf 1080995317645164718) (lf 6051252709085342334988) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1677910025) (lf 1116978477548142603) (lf 1677910025) (lf 1677910025)) (node (lf 855784546461073558) (lf 954848888949997596) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8191327264458147414166) (lf 1117024657037197412) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577650871) (lf 8191048005539336503318) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1597575) (lf 3522845) (lf 6494001601647080685604) (lf 1597575)) (node (lf 10625473221738958618640) (lf 1035944469373550603) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1630279) (lf 8486322028001467220020) (lf 1630279) (lf 1630279)) (node (lf 106389051217826615441096736) (lf 8190984947447971807240) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 112710479093893) (lf 3359067) (lf 8560289146082511536176) (lf 112710479093893)) (node (lf 7046832165) (lf 837764092583575576) (lf 7046832165) (lf 7046832165)) (node (lf 130305886871749) (lf 954863183272247350) (lf 130305886871749) (lf 130305886871749)) (node (lf 66528037642343) (lf 7453340364479616499720) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14161207443) (lf 94567328481304) (lf 14161207443) (lf 14161207443)) (node (lf 7583703085) (lf 123152013983768) (lf 7583703085) (lf 7583703085)) (node (lf 5839151123) (lf 963886874530332756) (lf 5839151123) (lf 5839151123)) (node (lf 132507057856689) (lf 8560199054298754662412) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 50031738740763) (lf 954862086109429812) (lf 50031738740763) (lf 50031738740763)) (node (lf 1531963) (lf 9150593952646429409308) (lf 1531963) (lf 1531963)) (node (lf 12691792317210438565912) (lf 1103500665089097736) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 2105581) (lf 6272640665065582018582) (lf 2105581) (lf 2105581)))) (node (node (node (lf 2483200005) (lf 3457325) (lf 8191264186018032074788) (lf 2483200005)) (node (lf 11208532131) (lf 1080981567642140758) (lf 11208532131) (lf 11208532131)) (node (lf 14027382981) (lf 8855355988668131672116) (lf 14027382981) (lf 14027382981)) (node (lf 9445746396616225063072) (lf 7010438362724686807048) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 1187979) (lf 3424613) (lf 1187979) (lf 1187979)) (node (lf 12550791339) (lf 1008905279020367896) (lf 12550791339) (lf 12550791339)) (node (lf 5302214727) (lf 8486511180285328752694) (lf 5302214727) (lf 5302214727)) (node (lf 130857723248842) (lf 5534689831825006821388) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 117108525670533) (lf 116553869885451) (lf 117108525670533) (lf 117108525670533)) (node (lf 12550856883) (lf 8486276978811053899804) (lf 12550856883) (lf 12550856883)) (node (lf 121510330785941) (lf 9150621005030519259220) (lf 121510330785941) (lf 121510330785941)) (node (lf 2007219) (lf 6125057704176870785044) (lf 2007219) (lf 2007219))) (node (node (lf 33537319477275) (lf 837769595577647158) (lf 33537319477275) (lf 33537319477275)) (node (lf 4094074925) (lf 6863008545114027376684) (lf 4094074925) (lf 4094074925)) (node (lf 12765570287955625001034) (lf 1103486372377247766) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 2105569) (lf 7453376400973216923670) (lf 2105569) (lf 2105569)))) (node (node (node (lf 188423) (lf 3277119) (lf 8560145025396877279270) (lf 188423)) (node (lf 99517413499043) (lf 1117015862219309152) (lf 99517413499043) (lf 99517413499043)) (node (lf 15638143185) (lf 98962758123572) (lf 15638143185) (lf 15638143185)) (node (lf 107598678076773038304034852) (lf 6125039683181291503624) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 1140957193) (lf 3391859) (lf 1140957193) (lf 1140957193)) (node (lf 95119232770189) (lf 954865381221548056) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092566125297862) (lf 9150548933142830039098) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175177901) (lf 5682272791614206427148) (lf 16175177901) (lf 16175177901))) (node (node (lf 84023517546408279848181766) (lf 126450682494987) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1499191) (lf 819740900128636956) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 1035951066443415642) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023543) (lf 8191120062033862934548) (lf 2023543) (lf 2023543))) (node (node (lf 121506840682645) (lf 1035927978913873974) (lf 121506840682645) (lf 121506840682645)) (node (lf 17248542881) (lf 7822338316140471222316) (lf 17248542881) (lf 17248542881)) (node (lf 15101305045) (lf 1103492970789290026) (lf 15101305045) (lf 15101305045)) (node (lf 3326217) (lf 7010501423015074758682) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 548875) (lf 3293463) (lf 8560036935707285307424) (lf 548875)) (node (lf 10805829783) (lf 112159514984524) (lf 10805829783) (lf 10805829783)) (node (lf 55531042086981) (lf 1080958476085919788) (lf 55531042086981) (lf 55531042086981)) (node (lf 1008928926440472734) (lf 1103509466953613406) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 1155085) (lf 3342673) (lf 7969903260431649685546) (lf 1155085)) (node (lf 8486322024707295297670) (lf 837755296490422296) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921925) (lf 9150422830154240180278) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407143297191) (lf 7010510420318724866056) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7674638256168252833928) (lf 3383707) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879702699) (lf 1080980466318344216) (lf 11879702699) (lf 11879702699)) (node (lf 132506252353741) (lf 1080976068271882316) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856913489) (lf 7453223273088327909388) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2214797333) (lf 819749699509993516) (lf 2214797333) (lf 2214797333)) (node (lf 1107989974220062870) (lf 8855392004271011168284) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9076798001593970114710) (lf 1103469878763061256) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872496543863466164312) (lf 7453205264187376533526) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1335443) (lf 3277089) (lf 7453232293481722200100) (lf 1335443)) (node (lf 10625756950164750401552) (lf 1117009265149542484) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12027736550504384708614) (lf 7822257255745224917044) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 12986944727638820388896) (lf 5903624711100845686792) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 7526974222789667537028) (lf 3490139) (lf 8191327254005001420868) (lf 7526974222789667537028)) (node (lf 401417) (lf 94564040146968) (lf 401417) (lf 401417)) (node (lf 121509793800333) (lf 963870381855916086) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584161893) (lf 7453376393276635529224) (lf 7584161893) (lf 7584161893))) (node (node (lf 1220629) (lf 98965375057944) (lf 1220629) (lf 1220629)) (node (lf 11879686289) (lf 126450683117592) (lf 11879686289) (lf 11879686289)) (node (lf 14430134467) (lf 1008922871206723668) (lf 14430134467) (lf 14430134467)) (node (lf 9445818464107210014896) (lf 6124994653782087483412) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 85232590957989897410068490) (lf 98965375369268) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11584834534455804051482) (lf 8855473069064303984668) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 136903762043093) (lf 1103512759717183496) (lf 136903762043093) (lf 136903762043093)) (node (lf 1941725) (lf 8191102048734865047574) (lf 1941725) (lf 1941725)))) (node (node (node (lf 10000343173) (lf 3391797) (lf 8191327236412815376420) (lf 10000343173)) (node (lf 11476983971) (lf 126450683035659) (lf 11476983971) (lf 11476983971)) (node (lf 14564335815) (lf 8265096207105371308084) (lf 14564335815) (lf 14564335815)) (node (lf 6913024067) (lf 7674521149379438624776) (lf 6913024067) (lf 6913024067))) (node (node (lf 1695889) (lf 3408231) (lf 1695889) (lf 1695889)) (node (lf 26941055131685) (lf 1116991671687872536) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 1080963973644058678) (lf 7449731143) (lf 7449731143)) (node (lf 130857051963562) (lf 6124985642184786214924) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 954848892909928580) (lf 117657073008664) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12550824083) (lf 7527082315773431414812) (lf 12550824083) (lf 12550824083)) (node (lf 121510330671253) (lf 1080981565830021206) (lf 121510330671253) (lf 121510330671253)) (node (lf 1859795) (lf 7453223277486374420500) (lf 1859795) (lf 1859795))) (node (node (lf 33537319477269) (lf 954863185889493046) (lf 33537319477269) (lf 33537319477269)) (node (lf 4228341815) (lf 819749696221659180) (lf 4228341815) (lf 4228341815)) (node (lf 12765570287405265141786) (lf 1103472079396962336) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3219847) (lf 8560199059796312801302) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1237127) (lf 3178821) (lf 7969903258232626429990) (lf 1237127)) (node (lf 94569074278532) (lf 131948912345099) (lf 94569074278532) (lf 94569074278532)) (node (lf 1044953874766020804) (lf 1008905279289163828) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 57731273252903) (lf 7674566185375712411656) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 2214731785) (lf 3375481) (lf 2214731785) (lf 2214731785)) (node (lf 792728653582860428) (lf 1035930175722176536) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62128917192781) (lf 1080966172667314234) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856897071) (lf 7231799293808627335180) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 118209782210711) (lf 136348502523928) (lf 118209782210711) (lf 118209782210711)) (node (lf 3691307031) (lf 8855256896282189807644) (lf 3691307031) (lf 3691307031)) (node (lf 122610110881943) (lf 131948912345178) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121147447) (lf 7453367392674450538516) (lf 8121147447) (lf 8121147447))) (node (node (lf 990879889489084564) (lf 1080963975456096310) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 17181425824) (lf 8855355984270085161004) (lf 17181425824) (lf 17181425824)) (node (lf 14832803997) (lf 1103496269726875696) (lf 14832803997) (lf 14832803997)) (node (lf 3260685) (lf 8560036932408750424090) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244315) (lf 7453367399271520305184) (lf 77978150488493595035746308)) (node (lf 12819095707) (lf 1117004865827602443) (lf 12819095707) (lf 12819095707)) (node (lf 13758931139) (lf 9150666019036560490540) (lf 13758931139) (lf 13758931139)) (node (lf 122609909481630) (lf 5903588682303826657288) (lf 122609909481630) (lf 122609909481630))) (node (node (lf 80999653353768227677749252) (lf 3473749) (lf 7453340386469849055280) (lf 80999653353768227677749252)) (node (lf 401447) (lf 85767946993688) (lf 401447) (lf 401447)) (node (lf 44535388872717) (lf 8265060179407863906358) (lf 44535388872717) (lf 44535388872717)) (node (lf 8781695141208057757862) (lf 8191102041038283653128) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1812127763) (lf 3506559) (lf 1812127763) (lf 1812127763)) (node (lf 11745452199) (lf 117654455762968) (lf 11745452199) (lf 11745452199)) (node (lf 15101206673) (lf 8855446073854818779212) (lf 15101206673) (lf 15101206673)) (node (lf 62129722695729) (lf 7453250294686092181516) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 2214797321) (lf 1035922479140667403) (lf 2214797321) (lf 2214797321)) (node (lf 8120623157) (lf 8486466129995403804700) (lf 8120623157) (lf 8120623157)) (node (lf 48934106603545) (lf 1103475376321282056) (lf 48934106603545) (lf 48934106603545)) (node (lf 1153058410315284696) (lf 8560009908611962896406) (lf 1153058410315284696) (lf 1153058410315284696)))) (node (node (node (lf 1089541) (lf 3309863) (lf 7010528450110397169700) (lf 1089541)) (node (lf 123705863938193) (lf 1008923970718318603) (lf 123705863938193) (lf 123705863938193)) (node (lf 14430036163) (lf 837768493448773684) (lf 14430036163) (lf 14430036163)) (node (lf 123709890961569) (lf 7453151213295266594824) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 253969) (lf 3375457) (lf 8781650087062056714310) (lf 253969)) (node (lf 1400875) (lf 1080958476085461016) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132620) (lf 8855401025763917086774) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175145191) (lf 7969903241739952013320) (lf 16175145191) (lf 16175145191))) (node (node (lf 46732801155093) (lf 102258473893895) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466419) (lf 1117019159478976536) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 1008922871475208276) (lf 46734814781461) (lf 46734814781461)) (node (lf 974931) (lf 5903651739295679725588) (lf 974931) (lf 974931))) (node (node (lf 6862900449933387776138) (lf 98962757812235) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 104466155454634) (lf 6862999537914772619308) (lf 104466155454634) (lf 104466155454634)) (node (lf 15101272277) (lf 1103500665357533196) (lf 15101272277) (lf 15101272277)) (node (lf 210014640652350) (lf 7453277321781414592534) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 11074117765) (lf 3522869) (lf 7453250308979743342630) (lf 11074117765)) (node (lf 15235113123) (lf 123154362826848) (lf 15235113123) (lf 15235113123)) (node (lf 14564253833) (lf 9150539922645040398388) (lf 14564253833) (lf 14564253833)) (node (lf 15504007331) (lf 8781325793804024987656) (lf 15504007331) (lf 15504007331))) (node (node (lf 1302663) (lf 3309935) (lf 1302663) (lf 1302663)) (node (lf 59926403964941) (lf 963870381587218456) (lf 59926403964941) (lf 59926403964941)) (node (lf 14966989007) (lf 9150666024534118629430) (lf 14966989007) (lf 14966989007)) (node (lf 7584194605) (lf 7231790286609372577804) (lf 7584194605) (lf 7584194605))) (node (node (lf 954862087519248516) (lf 123151744958471) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 3557072917) (lf 8264952078723155656732) (lf 3557072917) (lf 3557072917)) (node (lf 9003002017000365523092) (lf 8855446079352376918102) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007157) (lf 8560027921910960783380) (lf 2007157) (lf 2007157))) (node (node (lf 85837127663780156267462668) (lf 100061598367755) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819325111) (lf 8855256905078282829868) (lf 12819325111) (lf 12819325111)) (node (lf 6241869901) (lf 1103490771363348516) (lf 6241869901) (lf 6241869901)) (node (lf 3318163) (lf 8560262110191096102934) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1677860873) (lf 3211591) (lf 8191291208715307974694) (lf 1677860873)) (node (lf 1368103) (lf 136348770959460) (lf 1368103) (lf 1368103)) (node (lf 1044953874766020744) (lf 1035926877187637300) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 131407277777123) (lf 8781370829800298774536) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 5436088337) (lf 3473785) (lf 5436088337) (lf 5436088337)) (node (lf 1062946280693858444) (lf 963882476215304216) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12396716465226540220432) (lf 954875277229064268) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 13503521126143398363182) (lf 6051225687487578062860) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 963870386419851398) (lf 810733698323546123) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 34638307581975) (lf 8486340029205837201436) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976631495) (lf 1035951066443448416) (lf 122609976631495) (lf 122609976631495)) (node (lf 7986798679) (lf 8191246162823429537812) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302559) (lf 918836587893719098) (lf 1302559) (lf 1302559)) (node (lf 4765294659) (lf 8855392013067104190508) (lf 4765294659) (lf 4765294659)) (node (lf 53332690034775) (lf 1103509464806129726) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211535) (lf 7453367395972985421850) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1335429) (lf 3375389) (lf 8191327234213792120864) (lf 1335429)) (node (lf 14966841503) (lf 1008922873824018516) (lf 14966841503) (lf 14966841503)) (node (lf 13758931077) (lf 7896026217641687826484) (lf 13758931077) (lf 13758931077)) (node (lf 53332690018337) (lf 6493884492663606050824) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 95118293082253) (lf 3408215) (lf 7969903263730184568880) (lf 95118293082253)) (node (lf 860199) (lf 1080949679992307736) (lf 860199) (lf 860199)) (node (lf 100344827939109294114897932) (lf 9150503894947532996662) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1908841) (lf 7453250292487068925960) (lf 1908841) (lf 1908841))) (node (node (lf 12013707411) (lf 85770966892568) (lf 12013707411) (lf 12013707411)) (node (lf 16040452263) (lf 123151745499160) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 1117004865827799116) (lf 1728595) (lf 1728595)) (node (lf 13577312604388730732592) (lf 8560172032700990390284) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1269787) (lf 819754097288069172) (lf 1269787) (lf 1269787)) (node (lf 434201) (lf 1035913683048022044) (lf 434201) (lf 434201)) (node (lf 66526963769429) (lf 1103490769484300296) (lf 66526963769429) (lf 66526963769429)) (node (lf 892989) (lf 7010501420816051503126) (lf 892989) (lf 892989)))) (node (node (node (lf 4630585349) (lf 3260715) (lf 8191147092427720228900) (lf 4630585349)) (node (lf 1335331) (lf 1035945571099918422) (lf 1335331) (lf 1335331)) (node (lf 15503909063) (lf 7822338320538517733428) (lf 15503909063) (lf 15503909063)) (node (lf 8302034753247350751392) (lf 5903633718300100444168) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 385055) (lf 3514795) (lf 8781695136252470034526) (lf 385055)) (node (lf 10994520702000933650442) (lf 918833285130780696) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5436465227) (lf 1035927976699183158) (lf 5436465227) (lf 5436465227)) (node (lf 16040878283) (lf 8191291192222633558024) (lf 16040878283) (lf 16040878283))) (node (node (lf 99516339626131) (lf 112159246352408) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282405043) (lf 6862963500321660567580) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726248130400632900) (lf 1035944469373681748) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13651122103079349665842) (lf 6051252713483388846100) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 837756402512576650) (lf 1116991672695062580) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 855786745484361882) (lf 8264952087519248678956) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1117015867454570708) (lf 1103500665894404116) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 17249018081) (lf 8560145016600784257046) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13221798021) (lf 3506491) (lf 8560081975002093977638) (lf 13221798021)) (node (lf 6778363941) (lf 1080987064931844192) (lf 6778363941) (lf 6778363941)) (node (lf 14027366537) (lf 8486466143189543338036) (lf 14027366537) (lf 14027366537)) (node (lf 107598678076773038304280644) (lf 7305604282303086018568) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1695903) (lf 3457393) (lf 1695903) (lf 1695903)) (node (lf 90673421238057828838834188) (lf 1035927976698888216) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16040714443) (lf 8486457139288823463994) (lf 16040714443) (lf 16040714443)) (node (lf 1974509) (lf 7969660049559096819724) (lf 1974509) (lf 1974509))) (node (node (lf 47830836371475) (lf 9060515864) (lf 47830836371475) (lf 47830836371475)) (node (lf 134152566751396) (lf 9150395794262824747036) (lf 134152566751396) (lf 134152566751396)) (node (lf 52232775720983) (lf 1117010363385938006) (lf 52232775720983) (lf 52232775720983)) (node (lf 958517) (lf 8560036929110215540756) (lf 958517) (lf 958517))) (node (node (lf 121506840682651) (lf 1008906381418037302) (lf 121506840682651) (lf 121506840682651)) (node (lf 12819292319) (lf 8264979109117012951084) (lf 12819292319) (lf 12819292319)) (node (lf 6510321693) (lf 1103509463061299236) (lf 6510321693) (lf 6510321693)) (node (lf 3178761) (lf 7453205266386399789082) (lf 3178761) (lf 3178761)))) (node (node (node (lf 106507) (lf 3342663) (lf 8560289140584953397286) (lf 106507)) (node (lf 100617059360931) (lf 1117019160485757030) (lf 100617059360931) (lf 100617059360931)) (node (lf 12175202411205714526218) (lf 9150620987438333214772) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 131407277777063) (lf 7010501413119470108680) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 11879456909) (lf 3375485) (lf 11879456909) (lf 11879456909)) (node (lf 4228259887) (lf 1035940071326973976) (lf 4228259887) (lf 4228259887)) (node (lf 123709085573325) (lf 9150539935839179931724) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192058063) (lf 7010456379322219577356) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 48929945346069) (lf 954848891969896476) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015642742935) (lf 8265060165114212745244) (lf 105015642742935) (lf 105015642742935)) (node (lf 122609976533143) (lf 9150621011627589025888) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712130775) (lf 8560262109091584475156) (lf 16712130775) (lf 16712130775))) (node (node (lf 6375612447) (lf 1008908580441292858) (lf 6375612447) (lf 6375612447)) (node (lf 13624713411) (lf 8855401020266358947884) (lf 13624713411) (lf 13624713411)) (node (lf 6510338135) (lf 1103509465343000646) (lf 6510338135) (lf 6510338135)) (node (lf 3326223) (lf 7969903251635556663322) (lf 3326223) (lf 3326223)))))) (node (node (node (node (node (lf 548869) (lf 3211543) (lf 7453223284083444187168) (lf 548869)) (node (lf 6375596055) (lf 1116994971229945914) (lf 6375596055) (lf 6375596055)) (node (lf 15235375299) (lf 8855446056262632734764) (lf 15235375299) (lf 15235375299)) (node (lf 123710025162959) (lf 1103512764549021776) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 1269899) (lf 3178833) (lf 7453367404769078444074) (lf 1269899)) (node (lf 1035923583015338118) (lf 774704900767711256) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893198019) (lf 837769592960401462) (lf 13893198019) (lf 13893198019)) (node (lf 127008828350631) (lf 8560027915313891016712) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 11879587985) (lf 3506557) (lf 11879587985) (lf 11879587985)) (node (lf 4228243495) (lf 1008922871206674456) (lf 4228243495) (lf 4228243495)) (node (lf 15101206733) (lf 1008918473160212556) (lf 15101206733) (lf 15101206733)) (node (lf 1974385) (lf 6125039685380314759180) (lf 1974385) (lf 1974385))) (node (node (lf 48929945346057) (lf 1116978478823964700) (lf 48929945346057) (lf 48929945346057)) (node (lf 1107989974220161190) (lf 8265096193911231774748) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9076798002144061571222) (lf 9150666050922397696102) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1117028512710705334) (lf 6051252714582900473878) (lf 1117028512710705334) (lf 1117028512710705334)))) (node (node (node (lf 1204363) (lf 3178785) (lf 7010510435711887654948) (lf 1204363)) (node (lf 87046200935750735069642768) (lf 1080980468130512980) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 56630687883331) (lf 8855256909476329340980) (lf 56630687883331) (lf 56630687883331)) (node (lf 12986944728738600517664) (lf 8559919828922833928200) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 112711552835717) (lf 3391835) (lf 7674755366246876266558) (lf 112711552835717)) (node (lf 303113) (lf 918828887084204056) (lf 303113) (lf 303113)) (node (lf 112713566560397) (lf 8486457137089800208438) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584161895) (lf 8560145008904202862600) (lf 7584161895) (lf 7584161895))) (node (node (lf 12013756563) (lf 98959536357383) (lf 12013756563) (lf 12013756563)) (node (lf 11216124826914795126800) (lf 1035951066443415576) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14430150867) (lf 8265105231896812109908) (lf 14430150867) (lf 14430150867)) (node (lf 141303419314353) (lf 5682272796012252938260) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 85231410240267290920763402) (lf 954862086377865268) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638710399019) (lf 1035913683048103964) (lf 34638710399019) (lf 34638710399019)) (node (lf 12691900407449987498008) (lf 1103503963624030216) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 2105565) (lf 6494001593950499291158) (lf 2105565) (lf 2105565)))) (node (node (node (lf 4630683653) (lf 3522861) (lf 8560199067492894195748) (lf 4630683653)) (node (lf 11476967587) (lf 1117010364392734806) (lf 11476967587) (lf 11476967587)) (node (lf 14564253893) (lf 9150503893848021368884) (lf 14564253893) (lf 14564253893)) (node (lf 1859683) (lf 7231799291609604079624) (lf 1859683) (lf 1859683))) (node (node (lf 1187975) (lf 3457381) (lf 1187975) (lf 1187975)) (node (lf 12550758563) (lf 98962757812248) (lf 12550758563) (lf 12550758563)) (node (lf 6375989323) (lf 8855446061760190873654) (lf 6375989323) (lf 6375989323)) (node (lf 130857723248810) (lf 5682263784414951669772) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 117110136348821) (lf 116557561364504) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282388643) (lf 9150359765465805717532) (lf 12282388643) (lf 12282388643)) (node (lf 117112149942421) (lf 9150666041026793046100) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023651) (lf 6272631656766815633428) (lf 2023651) (lf 2023651))) (node (node (lf 15944730714125) (lf 918834388870463542) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094074909) (lf 7527091331768779194412) (lf 4094074909) (lf 4094074909)) (node (lf 12765570287955625000986) (lf 1103492969447112726) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3162371) (lf 8191246163922941165590) (lf 3162371) (lf 3162371)))) (node (node (node (lf 319495) (lf 3309887) (lf 7453376409769309945894) (lf 319495)) (node (lf 99517413499013) (lf 126452897726564) (lf 99517413499013) (lf 99517413499013)) (node (lf 14564335753) (lf 1035926877187555380) (lf 14564335753) (lf 14564335753)) (node (lf 1892455) (lf 7010483398720960593928) (lf 1892455) (lf 1892455))) (node (node (lf 2214731789) (lf 3424627) (lf 2214731789) (lf 2214731789)) (node (lf 97318390243469) (lf 963872580610506776) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 1035930175722438714) (lf 1712209) (lf 1712209)) (node (lf 15906480301) (lf 5903633720499123699724) (lf 15906480301) (lf 15906480301))) (node (node (lf 84023517546408279781031942) (lf 126453166161944) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3691405335) (lf 8264961085922410414108) (lf 3691405335) (lf 3691405335)) (node (lf 119311441748167) (lf 1080987063388209242) (lf 119311441748167) (lf 119311441748167)) (node (lf 991351) (lf 8781415872393642328084) (lf 991351) (lf 991351))) (node (node (lf 121506840682637) (lf 1035927976698888203) (lf 121506840682637) (lf 121506840682637)) (node (lf 17248428193) (lf 918828888023990316) (lf 17248428193) (lf 17248428193)) (node (lf 15101305037) (lf 1103489672657010736) (lf 15101305037) (lf 15101305037)) (node (lf 3178765) (lf 7453223280784909303834) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 286739) (lf 3326231) (lf 7453250305681208459296) (lf 286739)) (node (lf 12819112095) (lf 1035940071326973963) (lf 12819112095) (lf 12819112095)) (node (lf 55531042021381) (lf 1116987273641754668) (lf 55531042021381) (lf 55531042021381)) (node (lf 123160269340830) (lf 5460866824533992112136) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 42334217707533) (lf 3375445) (lf 8560199070791429079082) (lf 42334217707533)) (node (lf 3288653861) (lf 918820090991050776) (lf 3288653861) (lf 3288653861)) (node (lf 44535388921869) (lf 7822338321638029361206) (lf 44535388921869) (lf 44535388921869)) (node (lf 135805189808295) (lf 7453232278088559411208) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1204243) (lf 3408255) (lf 1204243) (lf 1204243)) (node (lf 11879702695) (lf 1117009263874179096) (lf 11879702695) (lf 11879702695)) (node (lf 123709085556881) (lf 1117004865827717196) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856913457) (lf 8560027917512914272268) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1677893641) (lf 837764098019508268) (lf 1677893641) (lf 1677893641)) (node (lf 9076653868811560468630) (lf 9150539909450900865052) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 1103472077786349576) (lf 1777753) (lf 1777753)) (node (lf 136905775456473) (lf 7674566193072293806102) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1597587) (lf 3211559) (lf 7674593222366639472676) (lf 1597587)) (node (lf 10805829789) (lf 117656804606038) (lf 10805829789) (lf 10805829789)) (node (lf 12027736550504854511622) (lf 7896044232040197341236) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 123710025179345) (lf 6051198663690790535176) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 7527046280383705464964) (lf 3539291) (lf 8191291226307494019142) (lf 7527046280383705464964)) (node (lf 860209) (lf 1008900880973791256) (lf 860209) (lf 860209)) (node (lf 8707854109071898132676) (lf 8265105215404137693238) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8121032805) (lf 8191246156226359771144) (lf 8121032805) (lf 8121032805))) (node (node (lf 46731190509587) (lf 100064618266648) (lf 46731190509587) (lf 46731190509587)) (node (lf 16174686381) (lf 131948912345112) (lf 16174686381) (lf 16174686381)) (node (lf 14430134419) (lf 116554944168020) (lf 14430134419) (lf 14430134419)) (node (lf 9445818464107209818288) (lf 7453160227091591118868) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 87421711769747) (lf 1008905281637974068) (lf 87421711769747) (lf 87421711769747)) (node (lf 11584834534455803985946) (lf 9150620974244193681436) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 15101272279) (lf 1103463281961631756) (lf 15101272279) (lf 15101272279)) (node (lf 140753864851676) (lf 8560036930209727168534) (lf 140753864851676) (lf 140753864851676)))) (node (node (node (lf 11074084997) (lf 3424565) (lf 8560262117887677497380) (lf 11074084997)) (node (lf 12013854883) (lf 136348502523994) (lf 12013854883) (lf 12013854883)) (node (lf 15638077639) (lf 954862083760619572) (lf 15638077639) (lf 15638077639)) (node (lf 6913024035) (lf 7969669054559328321544) (lf 6913024035) (lf 6913024035))) (node (node (lf 1302667) (lf 3424615) (lf 1302667) (lf 1302667)) (node (lf 26941055131661) (lf 837769590141796376) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 1116992771199893558) (lf 7449862223) (lf 7449862223)) (node (lf 1941613) (lf 6272559594774731063308) (lf 1941613) (lf 1941613))) (node (node (lf 954862087519248530) (lf 9060433944) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1482805) (lf 7822230220953321111580) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834406084) (lf 1117010363385856086) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1859763) (lf 7674584206371291693076) (lf 1859763) (lf 1859763))) (node (node (lf 85837127537679366701088780) (lf 963870384875814966) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4228341807) (lf 8264961094718503436332) (lf 4228341807) (lf 4228341807)) (node (lf 1810525) (lf 1103492970118201376) (lf 1810525) (lf 1810525)) (node (lf 3227907) (lf 7969930271034297679894) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1368199) (lf 3195205) (lf 8191264187117543702566) (lf 1368199)) (node (lf 98967120789636) (lf 131950724382820) (lf 98967120789636) (lf 98967120789636)) (node (lf 972891882010476680) (lf 8486511179185817124916) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 61029808136231) (lf 7969714090555602108424) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 3288473609) (lf 3408249) (lf 3288473609) (lf 3288473609)) (node (lf 1062946280693907620) (lf 1080966172666970136) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62127843418129) (lf 1116994970223149114) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584211023) (lf 7453160222693544607756) (lf 7584211023) (lf 7584211023))) (node (node (lf 819742003734659206) (lf 136347495104523) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 7986405399) (lf 9150404801462079504412) (lf 7986405399) (lf 7986405399)) (node (lf 135804250415303) (lf 136347495727194) (lf 135804250415303) (lf 135804250415303)) (node (lf 974951) (lf 7674728321559367811092) (lf 974951) (lf 974951))) (node (node (lf 990879889489084556) (lf 1116992772206690358) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 140750240481440) (lf 9150503889449974857772) (lf 140750240481440) (lf 140750240481440)) (node (lf 14832738461) (lf 1103500667773452336) (lf 14832738461) (lf 14832738461)) (node (lf 3293453) (lf 7453250302382673575962) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1106053) (lf 3277083) (lf 7453376406470775062560) (lf 1106053)) (node (lf 14966579355) (lf 1117004867103031372) (lf 14966579355) (lf 14966579355)) (node (lf 14295802051) (lf 6863008549512073887796) (lf 14295802051) (lf 14295802051)) (node (lf 1843297) (lf 6051162634893771505672) (lf 1843297) (lf 1843297))) (node (node (lf 81000833945388945089052676) (lf 3490133) (lf 8560145030894435418160) (lf 81000833945388945089052676)) (node (lf 3288653833) (lf 1008892084880637976) (lf 3288653833) (lf 3288653833)) (node (lf 51132727140365) (lf 918834386253217846) (lf 51132727140365) (lf 51132727140365)) (node (lf 9076843046387410583718) (lf 8560036922513145774088) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5570256915) (lf 9059893259) (lf 5570256915) (lf 5570256915)) (node (lf 12819226795) (lf 1035945568885194776) (lf 12819226795) (lf 12819226795)) (node (lf 16174948497) (lf 9150593979034708475980) (lf 16174948497) (lf 16174948497)) (node (lf 62129454063665) (lf 7453277316283856453644) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 48930482233353) (lf 1035922481624170540) (lf 48930482233353) (lf 48930482233353)) (node (lf 450585) (lf 9150548916650155622428) (lf 450585) (lf 450585)) (node (lf 66526963769431) (lf 1103478674856214536) (lf 66526963769431) (lf 66526963769431)) (node (lf 1121531563521933528) (lf 8781370837496880168982) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 872488965) (lf 3162411) (lf 7453250307880231714852) (lf 872488965)) (node (lf 15100813469) (lf 1008923973604081750) (lf 15100813469) (lf 15100813469)) (node (lf 15503777987) (lf 8486340042399976734772) (lf 15503777987) (lf 15503777987)) (node (lf 123709890896033) (lf 7674512142180183867400) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 385041) (lf 3408225) (lf 8560289163674697580624) (lf 385041)) (node (lf 32438613270563) (lf 1116987273641295896) (lf 32438613270563) (lf 32438613270563)) (node (lf 8707854107422429315212) (lf 9150548930943806783542) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16712016103) (lf 8191264170624869285896) (lf 16712016103) (lf 16712016103))) (node (node (lf 46731190509573) (lf 102263641554968) (lf 46731190509573) (lf 46731190509573)) (node (lf 3691421747) (lf 1117024657037197336) (lf 3691421747) (lf 3691421747)) (node (lf 51133264076821) (lf 8486511196778003169364) (lf 51133264076821) (lf 51133264076821)) (node (lf 811091) (lf 6051225691885624573972) (lf 811091) (lf 811091))) (node (node (lf 711654513434574986) (lf 98965375451188) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 104466155454618) (lf 7527082324569524437036) (lf 104466155454618) (lf 104466155454618)) (node (lf 136904298930389) (lf 1044912087216488460) (lf 136904298930389) (lf 136904298930389)) (node (lf 210014640521278) (lf 8560081966206000955414) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 13221601413) (lf 3359035) (lf 8560054953404329705510) (lf 13221601413)) (node (lf 1351717) (lf 1035951068658057312) (lf 1351717) (lf 1351717)) (node (lf 15637995657) (lf 963869282344288308) (lf 15637995657) (lf 15637995657)) (node (lf 1859779) (lf 5903651732698609958920) (lf 1859779) (lf 1859779))) (node (node (lf 1433735) (lf 3375473) (lf 1433735) (lf 1433735)) (node (lf 26941055082509) (lf 100061598367768) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040730831) (lf 8486421110491804434490) (lf 16040730831) (lf 16040730831)) (node (lf 7315693645) (lf 7305577262904345001996) (lf 7315693645) (lf 7315693645))) (node (node (lf 1237015) (lf 123154362794008) (lf 1237015) (lf 1237015)) (node (lf 33538661720085) (lf 810733701544968220) (lf 33538661720085) (lf 33538661720085)) (node (lf 9003002018649834291348) (lf 9150593984532266614870) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 991349) (lf 7453232284685629177876) (lf 991349) (lf 991349))) (node (node (lf 85837127663781805736230924) (lf 100064886997046) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12819325103) (lf 9150404810258172526636) (lf 12819325103) (lf 12819325103)) (node (lf 6241869853) (lf 1103496268921569316) (lf 6241869853) (lf 6241869853)) (node (lf 3350935) (lf 8560289131788860375062) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9739988966106397196292) (lf 3227975) (lf 8560226090190170095654) (lf 9739988966106397196292)) (node (lf 6912598055) (lf 1080990363466727526) (lf 6912598055) (lf 6912598055)) (node (lf 1044953874766004360) (lf 1080962874132430900) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 128108608643239) (lf 6125057697579801018376) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 5436219409) (lf 3506553) (lf 5436219409) (lf 5436219409)) (node (lf 1433647) (lf 112156226453528) (lf 1433647) (lf 1433647)) (node (lf 12396716473473078771728) (lf 8265096220299510841420) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16175194343) (lf 6125012663782550487052) (lf 16175194343) (lf 16175194343))) (node (node (lf 7896026205551422750854) (lf 810733704162213916) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015642841255) (lf 8855274910680699322396) (lf 105015642841255) (lf 105015642841255)) (node (lf 122609976631447) (lf 1080987063388242016) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986798647) (lf 7674755343157132083220) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214846491) (lf 954865384912748602) (lf 2214846491) (lf 2214846491)) (node (lf 5033730115) (lf 9150539918246993887276) (lf 5033730115) (lf 5033730115)) (node (lf 53332690034767) (lf 1103496271069052996) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244303) (lf 7453376403172240179226) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1597573) (lf 3391773) (lf 8560262115688654241824) (lf 1597573)) (node (lf 1318945) (lf 116557293060180) (lf 1318945) (lf 1318945)) (node (lf 14295801989) (lf 819754094268170292) (lf 14295801989) (lf 14295801989)) (node (lf 53332689952801) (lf 7231754255613330292744) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 112710479126669) (lf 3424599) (lf 8560199074089963962416) (lf 112710479126669)) (node (lf 7046750217) (lf 1116978477548142616) (lf 7046750217) (lf 7046750217)) (node (lf 114912724082885) (lf 7896161326730020814902) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129454243941) (lf 7453277314084833198088) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14161191059) (lf 85763786211339) (lf 14161191059) (lf 14161191059)) (node (lf 16040583343) (lf 6711623704) (lf 16040583343) (lf 16040583343)) (node (lf 5839167571) (lf 8855473095452583051340) (lf 5839167571) (lf 5839167571)) (node (lf 132507192107217) (lf 7453376395475658784780) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 32437673631771) (lf 819754097556504628) (lf 32437673631771) (lf 32437673631771)) (node (lf 991285) (lf 1116978477548650524) (lf 991285) (lf 991285)) (node (lf 53332287332377) (lf 909801899371872264) (lf 53332287332377) (lf 53332287332377)) (node (lf 761917) (lf 7231862349700968775702) (lf 761917) (lf 761917)))) (node (node (node (lf 1409392645) (lf 3309867) (lf 7453340379872779288612) (lf 1409392645)) (node (lf 2885984291) (lf 1035945568885194763) (lf 2885984291) (lf 2885984291)) (node (lf 127008023044291) (lf 8265060178308352278580) (lf 127008023044291) (lf 127008023044291)) (node (lf 9445746397716005191840) (lf 6051207670890045292552) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 647199) (lf 3539297) (lf 647199) (lf 647199)) (node (lf 11745468587) (lf 954862082686615576) (lf 11745468587) (lf 11745468587)) (node (lf 5436465223) (lf 1080963973643976758) (lf 5436465223) (lf 5436465223)) (node (lf 16040878251) (lf 8191327221019652587528) (lf 16040878251) (lf 16040878251))) (node (node (lf 117108525670547) (lf 112155286503435) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550840499) (lf 7527046286976412385308) (lf 12550840499) (lf 12550840499)) (node (lf 102762974726248130400632852) (lf 1080980466318475348) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023669) (lf 6125039689778361270292) (lf 2023669) (lf 2023669))) (node (node (lf 1286173) (lf 1116991671687872523) (lf 1286173) (lf 1286173)) (node (lf 4094124085) (lf 810742497637990444) (lf 4094124085) (lf 4094124085)) (node (lf 52233044189259) (lf 1103509461987557396) (lf 52233044189259) (lf 52233044189259)) (node (lf 2105593) (lf 7453367393773962166294) (lf 2105593) (lf 2105593)))) (node (node (node (lf 7231862348606289805445) (lf 3522875) (lf 8781442903887011250214) (lf 7231862348606289805445)) (node (lf 6778429477) (lf 1080987065200279648) (lf 6778429477) (lf 6778429477)) (node (lf 15638143173) (lf 8855401024664405458996) (lf 15638143173) (lf 15638143173)) (node (lf 107598678076773038304280612) (lf 7453178234893030866952) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1695919) (lf 3482023) (lf 1695919) (lf 1695919)) (node (lf 90673421238059478307602444) (lf 1080963973643681816) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14966972615) (lf 9150539925943575281722) (lf 14966972615) (lf 14966972615)) (node (lf 1941709) (lf 8191020978444014092300) (lf 1941709) (lf 1941709))) (node (node (lf 84022336846697872777953286) (lf 6711083019) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 134152566751380) (lf 6863008536317934354460) (lf 134152566751380) (lf 134152566751380)) (node (lf 48934106488855) (lf 8855473100950141190230) (lf 48934106488855) (lf 48934106488855)) (node (lf 2040053) (lf 6494019607249497178132) (lf 2040053) (lf 2040053))) (node (node (lf 86322065875085) (lf 100064618643510) (lf 86322065875085) (lf 86322065875085)) (node (lf 860289795624386718) (lf 837764095402262572) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6241820749) (lf 1103486373450989606) (lf 6241820749) (lf 6241820749)) (node (lf 3211529) (lf 6125057707475405668378) (lf 3211529) (lf 3211529)))) (node (node (node (lf 221195) (lf 3195211) (lf 8781650069469870669862) (lf 221195)) (node (lf 127005338427555) (lf 1117019159478976523) (lf 127005338427555) (lf 127005338427555)) (node (lf 12175256455500821782538) (lf 9150666023434607001652) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 135805324288167) (lf 7231862342004387381256) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 14026940557) (lf 3391869) (lf 14026940557) (lf 14026940557)) (node (lf 7449485359) (lf 1080976068271767576) (lf 7449485359) (lf 7449485359)) (node (lf 132505178595533) (lf 963882477154910284) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192058031) (lf 7231817308207136849932) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 18143619768329) (lf 954848892238331932) (lf 18143619768329) (lf 18143619768329)) (node (lf 135802505322663) (lf 918820092602056732) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804653068439) (lf 9150666047623862812768) (lf 135804653068439) (lf 135804653068439)) (node (lf 16712130743) (lf 5903651740395191353366) (lf 16712130743) (lf 16712130743))) (node (node (lf 2080595991) (lf 102263910334522) (lf 2080595991) (lf 2080595991)) (node (lf 14161584323) (lf 9150548925446248644652) (lf 14161584323) (lf 14161584323)) (node (lf 6510338127) (lf 1103500669518282826) (lf 6510338127) (lf 6510338127)) (node (lf 3178773) (lf 8560199061995336056858) (lf 3178773) (lf 3178773)))))))
set_option maxRecDepth 524288 in
private def p37370 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18c06180630fee23ac404924102bd490e38884f4a4830d94142523f810246e291ec7d10fb948ee03180830fae467291cd1eb045548de1fc8480a46b042c919487f91f621fa919c089061a038243bc36904f52126083823a8fe7030c424816080ef030c3f987f711f223ac3ee887700ee001c21452318b5e1912917c0fd245548b687384f6a45701bc18780e0a44b080403f9224a453185c27952278c2e13da912c11506ea46e2911c2bd001e069a910c50b01c1487e01b8098a33b12f4031919ca43b018c215521b81861fcc47c888709e94866031800700ed1ff63fe80c2a42f018c0bf8160a3ef187c8fb52158fc2222a909c561099648463eb842ea41f1fcc06148e59202239439e520d87560f4a905c06300ed4826031803d00ed481e30f84f690cb234c432520585ce1ca41995175818645d41155203822a07fc04083ab06ea069c8f79201a32620528ffc3f5097e461e00a80c3230e1f2a8fec8b3107d47ee036821b0ada05c2438c8eb10e147e612382f090fb21a443e51a5a34a030a3fac7f5018546261d580c32312069a872c0c321ca13ca8fbc0c309ee439687287f2a3eb0c4c39551f380c6039404a807723e31f843f551ef822a057a8f6c5d10a4617d42e3516b80de45aa42cc90110b147ae8c9882aa3d3234c41e51e7907e22cc3f751ad810a03f417391aca3cb087c1f651e3861e0a128f0c7a111de240447f51df819203548cc51dd887a16328b5c30f22d5476e48788a79202229a8ecd193107523c647988f08ff71fec06151d787960fb28eac8a1117a2452448c9011121474e1df8339075947463b885fd0f6d473e8b983f0a39b0cec1e683aca2e703ec8b9490b921a242c8ab4079820201e28e5c4d701c147262718610a38f03e48d151c58572470e0619187107120de47c8836a38303e403c51bf8c5e16228dec2410cde09ea418c8eb10611f8647587e0a37705fc11251b980ca030c424816690af243442b51b781ba0f7a3f4c8fb0fd1436e39e87a121b6238a8dad1b10f6d46ce3ab915723631e8486d890a8fb71f6c48587b6a35f432c46051798e7a45e446051ad80aa02aa8d5c8fb107146a611b83f0a34f07dc0e180c3012e46963f988f90fcd468e042804b01551f5e43e80c30fae1ff28d0c7f70185467e1fa80c308561fdc43dc8eb10ed20d641a88b310f546761fc842aa3370fe42b08430864f0c9c0615199809a01e28cbc4d101c1465642480c28fab1f54061519391d62022424c80911d61fda3eac7f9221e057a193c7fb064e1f544245173810a078c8b9480591f220123e6c0650f9946464698816a31f07fc0af518d87b603828c5c06b00f121ce47d88128fa323e443947c9897e01a410180c30fe61fdc3e487d1110e21dc27985f508514626409918791f61fd28c2c0f32301460e25d9181844a45fe0619175a2ea209a0dcc087037145f61ef831107e11f3608a80c30fe61fd43fb87c90f9a1f4441388131012089c0d485f502c120ce08c816e9017202c4698832a2f7201447c87dc9003089409d882911f620028bcc90d11c545de3ea883484e70c6c1c5426b84d6007413941bd810e04840de517591f21fca8b9c053015545c6064916f81960f7a8b6c06f063645ae1228284a2d301bc18d8245050d237638d87d98fb223728b3c7670f6a4336866878ca2cb021c0de51638ec2106c2f5854e8f2b1d842d68794a2c3093c1288752a25717bc895515f8ebe16e435b8790a2bb17741108626a2b7027c25c5159834607428abc7670f6d2136480884ca2ab1d8c19e835ea28b1e84314914511fd454e22b8588a2a31dfc8a051378ebe1eec89b514fa20600ca8a6c6270eb6147c45c88930a7d452e3b987b6a293188c8a3c891228b240445b51438efa16cc8a0c7bf227f1d7c3ca48e791ce1cf2410c821112723cc449513d8ebe1acc3bd8792a27722b445e885ca273223c452c90d114944de3598790a26b1d7c35c8790a26708dc32251318ac644be447889b921a226a427c8f3109d44b6198832b01c144ae119809f03dd44a63bc859902b61592893c317059144963d987192247242c48688d6a243188c88fc8f111e622e2124c249048e0eea88ec57d0aea04aa88dc06b020601e288cc7a70bca08ec10783ea86b70d6c08e814a8b17100c2c5435d8ec60d723ccc7bd0f31445e0a5802d04dd445626f821b0afa1832430c8f910c1444e06680dd0475444643c910f91a6202a886c33f06b9442e06980d90065442636891078eb21994882c7a1118a23cc48151038492092c3a951018efa182a87fc0710f221dec3be8442a1fb1cac398831321f7138c07050f98bce12d287bc2110c1943d63df8798a1e71dec3cb50f18bf218a2877c119029943b62f384b8a1d716ec3cc50e98ebe1e62873c87321cb23e4443463986261c122c5c08b09b212222c2c58b0e92161231bc6390c6e1eba307c4450b09127e04583fd093d182e30780dd0c15438e26a8610893f127c2688488a1c317bc3d750df8b8a43763d088a521b7243447e50d9849a0b2286bc8ef1187240446142d985b243563d0884511be2412869c5e70f5d180e30185cd09921eca868c5d10b8d433e280851501c1433647690cb921a242a864c129036d431e3a687490d2e1a4418e8284a18b14a42958032a187093418a828ca18317442fa90bf8a4617123c6c7570f19) (ReplayFast.packedGroup 6 0x1482a4015a21e00520f4c0ff03d212a4056528ba20609b28f5c61d0aba089c8f58160a51315840b35287863e1c12900c7a507e117ee4138224835317ec2fb8161240206a2942c3fb08854a0e2348f24a5030c7c1ef527f8ab2199c2214817834e205c15e527d897e405a93dc66d24df0fd4215526589a6110a255c4ab015d498e10c8832a4b3144c39850738a121cc2838c6d111793ed636f87ae81d30c7c07040059f6a03a48059263055e41c4234906b000a0664235906c800b03cc0fb82f9010241cc78881c3044a20a43f491ab059e025400282b8a0e7021407c907308d6115c83690670c4201a48ba47ed8fda49264168224a47722942fb85c4a42f1b8417851e7808208fc04a91e7057147a616591c7237b02bc2f781eca0e741cc10e906f098249ba074c2f9237a3c4416780e924c6040491b8f57038e00fc04a87e7106e0ae411f920f20591006084823a87ff10041ff8752a12b1eec87443e587ca1eba7dacfb506ca47a490b9094a46f0404912c04d2315487e0e3838ca43b240c45d8622a42f0a548f4520f809e462a903c17f231d47ce0b88785070d425684a8ff121060c0c1d582010482469e8d382bc871b044c89e4385870a1d2c1c64835906a10aa8f4cfb506ca3fa4830905520b20eac18191e91e220b3c15d883d10ca49b28f4d059237b470493151a7907a21941e947f780de1fda3e6c2030f991f2603f87c88fdf0c0c3f751a580fa46928cdc0e7234d4666262923aa27b0c0c8f451198982481a88bc083246d43fe1839224a1d701a48de490d898e466a484c07d23e5241e3e1913c920b1d7c87f49018bda446247fc059222d23ee0fc925891f301c492448f383f2485a475c4bf2439239e03e921e91bf1d7c87546618eb21982331c7590cc5069e03f81a6813301f404c42b981020ae20d4c07f035106b603f81ac885b01a4216442b80d210aa04ac07d012911f6041847c885301a4214443180d210c2217c069085d06ae03f81aa84f7019c13d416780ca059a0b0c06502c1058e032816282cb01940b2415f80ca057a23fc08308fd025e03e809686b31d741ac45438eb6150a2a0c75b0a8114fe3ad853e857b020415e44818106120229ec75b0a790aee04082ba8ccb1d64332465d8eb2197232fc7590cbd23563af926491a701b48cc48d191e6239a467c8f3119d227e479889e918b23cc46248bd920223fa40fc901103d1f3e47587ce900723ac401486b91f2483a3e3c8f90f8d217e435885e90ab21ac42a484790d6211a412c86b104922ee45e88ba915b22f445648a1917a228244bc8bd112d221645e8884904722f441148cb91be2342441c8df1105231e46f88c68fa724343e948a3921a232a434c86911452236434888c916722cc46a48b191a622c2416c8d310591f2e47d87ca90df23ec43747a192121e82481c9070f4123fe47f87a091fb23f43d048e9920a1e82471c9030f411cf6474873c8fa7238c39e40158fa600523e7c7cf00291f2e3e580148f8f1f1c00a526d8756080418183d2a31f0454032918ea3c701bc8f1407980d601e28afc77b22bd1e563be8794a24f022489351358f7644d23ccc75f0f3143ce3af90f286b701641ad50f58ebe43d2244c08b091102ce04280b2815f021405743618ec60d82142c06f05090a36037828c851301bc144428780de0a1a145c06f05150b2604482c8a1b3022486c47918ebe1e422a8c7610aa105be036816e82eb01b40ba417780da05da056c085015902ae04280aa81630214058417380da05ca0b8c06d02e1155e3b085568aa71d842a9454f8ec2153a2aac7610aa90d7e3b1835e86c71d8c1b147938ebe1e4a3cbc75f0f2d432604390c8836f021c0db41b5810e06d20ddc087037544de3bd9136a21b1d8c88650c380de430a839c06b0976038418f907309861334936527980da012c03c527785960d3c13452759c6a071c7105223841a20ce03688329f6b3ed49118e9f20b149ce32b8032908b237c422527190260892911cfb51d3e3ed4931486380da08340b74839860e01fc12083ab057a20e447d8863040248327dad2231f6949962d9877d0f21488e40483e8907f20fc0e181c11db120fe78481c71e811fbe04083ab057a20fc45987ef23d2000c04a480980da083440451e9810208041d591e9034d204e040882d1052234c47d883d1026488a7dad2651f6a418414a90949f6b49c47f8905921063ed4925c07f04020eac183824106ea492a938d1c1052a0bf403590551fd23ea4788808104020eac08a82cf057620fc4598819034e070c0e3900b1eae04048cc526f899649b6835845120cd49ae37384aea347020407c882b1076089415c81bf0596468a8f7c20100ce0dd48f751c1809601ac8e0524b857a20e447d924aa4d30844319823a888701c42215267842218528f4c2bd102f47a440b52659d3e4164931c2ad1d1d219e45988669d3f0a5474f52618f4e0faa74fc29b1d3d497e1b4836b1f5122064348880a4bb013c88d525b8a1212ba408c8f910214966088817902bd495e0178422a4ab021c10b9246a4a708340705251848a09b2927c43d0b11470e8e182baa49b470c15e4877833208aa3fcc06710ed030e3fc80c2a41b0da4906524b90c64832901c0672405492608584d301c1491e085924589aa03828d2d1a5013149062898644901305bc00d80788fef)) (q (ReplayFast.packedGroup 6 0x12ec165927701c10b5618082410102019c7a08113007e0a7480d846308d2115c80a901923fe405a04ac3010102019c8038f4d053a00fc82387ed012a0b2c19987210e5241248218225098645fa113c08d11a620fa0d4c01b231502461f0806706020b54048808103523e3414e8fcd08c611a422b8fbf1f92466c7e241a9835220ac11241a9860202040339291053a443c80d80c308d2115c93e901881230c04120808100ce070c7c681152522201c14e91ab20360ae42318457012240549509016834f0c04120808100ce0f840d481a71e1207dc4698ed902260a74792846308d23c6c79180470951069e10c806b06220c04120808100ce021407084bb102e07dc0d380c3037e49220d4c3010102019c16a81a91dde4a4414e910f1e4a030c23484571e4612fc78f41a985aa17dc0d48dc7254a13a20d4c817010a01ac188830101021fbc10e8d9f0f9a04540d4822710574a4c4154d9f9c020a449529044902f373c95288138522401a3f7c3010102019c07084bb252646822fbc301048206fc92f91ad05960ae441d9193252213a61488fa085ab07dc0ff8f8c834f01ac0408085238e038416584bb2389045e09d8301048202040338005022e040c07e81070216397c7528e6b1c4249c475983ab0386204c40b82bd034e089c00191ab0fce1fd42748096822f04ec002811705a7397c92e81ab85223f9a08bc13b060209040408067000a17dc830927123463fc46cf8ea51cd60eac89e87ef034e204c15e8003022e0b4c16a87e7044e20f48d580970bb646443fa88fd247606aa7f8c30123ce3fc492e903e9fe30c048f3925d1fe2401a8d1c08d060209040e1883f1cd6404c1d582bd1076464c8f788d31f19418618082411072418475283ab243e4ad415e50618602479c83092a3207d4456189872106654186120921f24ba48dc7a64839811a0c0412081c710723a9493a8f6b87560af48fe883c907320e491b8f6a8bef04ec18082410102019c0029061256649c48d18ea51c4239ac1d59203010a204c15e8e4b044e20f48d5806d0c2e46443fa81ab097617dc75b821b222a03847568313099a3aea8d1d1a31e323fc478451a38276468c4699271256e404c0258301048247a4924883ca3d347a415c51a3a4e24adc809830104823ee48c991a2a56f090489e920302264adc4698ff11e814ade7f88f8ca567418409d830104824acc75283ab227a0af408992b5907a38d48fec86523f94ace830813b0482483478c913d2406044c77788d31db148360258078a0c3001409d8301048202040339061256649c49068ea51c420eac042925f057a0bac41d91ab23261fd48f784bb1c9601b4070821b1d6e13042678eb31d761c8c84c520d860209049068f19107e0eac15e883b232647bc4698eeea41b090418081bf238e0b2c15c883d10ca20ec8c99271241a404c0e08f6b11a63ee2906c30124194ace830813b06020904040806725663a9471083ab0402021415e883b2356464c3fa91ef0976392c929c06d24a54ace09d830104820204033806b23823c641d58201057a20ec8d591930fea47bc25d8eef041a03841dc893a9f734a447dc5061837e418409d5271840207dc809525f837e471c0558e6b00a6070471a5061800a0c04120832920c23c648d3c3ab04020da48d35061a35a471c401c2911d0104ee0028fe910063a3c09d8f1120c249c480581f724be039401b92ab844a20ac3f0920aa4e300141f09060a4bf070c1f0900aa0c3200c747813b1e22039401b90551fd2418492f81a70fba482a92fcfe920aa200c747813b1e22039401b920b0386402c0e38f5720c21f7443091fda4da0d94911925e8277200c7478de1000a03f409d8311054e40b48d6805524e11ffe37187ae82773fa482a813b2016418495588031d1e03b47f8413ba55600144018e8f20aa3fa495981e31eae00e440c8113034e44f43ff823d047e04ec816834f23f94aae00288031d1e06fc95552b390063a3c00292aba35a0a9c81648118bd61eba0d3c3ab0606204441b81a7001e0af28fec05505ce09a20d3c3ab0402069a401d0551fd200148e08f111006402c0fb81c323fa49748165277805209b28fec0e725553fc618183ab1fe1200e7889055246e3d5c401881987c24182401c1c7007e044c18183ab0402487c0d3823d047e205440c902d100647f4027813b24ee0aea958c3d901c14abe17486cb0e9e092c956c35f04dd4aae02082d125531fb404a52a78622087492352a580960c4408191ad24e30b9c19980af07c643ee37190e0a13f087487d509d87c61eba84dc14d02aa04741ae50998e0a420e32886caa0b316ac2939162a07318842795011a4be49b27f8c1f724e13c5e1fa84289d3f1be40704005800a416478b8e9f20b20a74148909f2072013c235918b213a04040cc90109e2f001482c8e9f000a416484182410602019c7f892a520220a7484f8469213603d40fb807f08ae11ac84c909d097e18843fa886b2356209c15c8227059606fc0e191c71e2d4a960029059052240e4951c04f00f14a861fa87caa53f071c8f3529d802610aa94dc4e3250d43ee18f90faa533025409d88030fd54a5e3288696a52b1b743655293a3264a461b6918e800b0a54002519b8086125425f919aa3cf0b448f3528f892a025a946c5eb0aa112a623184571e3647fc78f40059fd2) (q (ReplayFast.packedGroup 6 0x6ae188833307c61ffa09dc20506ea057a048c11b041607640da407584d609b41a0835e800b001403a905501220a6c74e4091a4ba1fc203ac091035601d40d5809103d204ec72f8fdd01ea12ac7fd413b83d206ac071813b0122001411282d309d239ac3f580e706221fbc71044e98356038c91242d390324704414422583d206ac04884e9044a1a0c1698e6a8d07038c46942d381ea3aca112c817238220620f4c1e9044a48dc72f42258d0607a609d800505a604ec048800503d20f8434487eb24ba470411288030fd91a261f084670fd507a600283e10356001409d81e901d61fac92e868905223c32344c13b23821faa274c1ab012213a407a81811f9113a60d584e91cd6470440b44e989d21a0e09d8683000913a604884e91f1a05ec7a044e9835604ec048800503d203ac1f087eb24ba13a48e0817b1db11a0e1f092370fd50e3632c927284531a0c3448752835706ac14d813a835704ec180824100ce0204048800503560e3472f8e6b03ee2064114810b0fd606640c083111d6a392c08c821923f605bc0b88eb706ca15c475684cb0fea1fec8d59177057243ac1658ebb0e460cca302c5ed0f5d08a60fb83010482019c0408eb310563a940cc81811d6a392c08c821923f605c475b85590982187c3fa886b018646ac41388b1057a18140d18228905707dc120806703ce130425f8eb71d5a492c7258119043615f40b848199cd6063471a44ab88ce06647fe438d800a040c09d8091244a0e3425548138bde02ba255cfdd031a3cea1c6d25d0602470441f838d23ce3d340c69006871b3b640c68f08835704ec1808241012200140d5838d0956397c1f087ea895712ac79d846703263ff2401c193215106ae002813b060209040d5838da46e0e3472f47eb86020904401438d87c23dac75241ab800a04ec1208067012207a40d58e5f1c6a064c75a87eb037e0f841c647eb820e49a475b83e1040613040f38ea48357001409d925d0356001409d84aba4ba47041f083010fda089478c929f207d08961208291044907a6759925d0522410a09dc09102763a3c0f48195201507a609d8e8f1bc2024400284ab01e203948358f11031e3d5c8b9805305d607a2255c09102763a3c0cd906d030a3ea4002818f1eae04648fd906f041a05c42b8906709963fa4101855900c62064040830303ce1ff4009887d0851089e04083032311079e04083030756493209dc005020648940488f5702760634805413b800a49748168f571fd208fc8e08f11243e2062048c0050276024407182270fd63a7407680f101ca403c8458f151bca0a4c81b91ad00aa079c25581168fe30a4481b47eb844e024409d91c11e2a03ac845829d08d2423a0f4c1e9022d089e1138091027600143f58e5f0fe2204c78080e7246e3f72409d20d1fba03d440947f18fe23c0407588139ff60a742348ffe8fe3038c90687f103551fae048813b000a204c3f544ab85d612aa409c8131056388407383e11cd520ae1f08829902e20a4073829d250520a614e84692035205e40b80e701ea3c8a40bcf0901d64062409c31101c647041f08e6b01ea3acc3f7c291053a3a049028eb88fd7204c3f5813b0482024405b8803102e404c07a87ee902f090405b80e307560af441e886511a64042409c7eb0276090404880b7246e200e8d38ea48fe3012c8d682e723791fae09d8241000a024405b87eb071a49743f68113227a0a4481f47efa14e0a743f7438d9d4a0e3471a47ef88d242aa3f5c1bf0fd620fc8d687ed0382204a3f6c2911e991fae0df824110721fac3f68e211e3201e4148804f04491fb68d6927910051fae12087ed0fd609048d691c705960ae441d91931f7247bc27447eb9e321fac77747ed84823a9472587eb875647bc8ec82bc8e5314842e24091844e02447f78de50276001474e8729053a0a44847903708c611a495290872116115c2358f1500861254844908d0fda025c25f83f50fd61fc443d8871111a10a4208859109e51fb60e381c31ec248dc80747cd867a0d72394c00501223a740818fef00fe04ec0339085060e080414e8291211e40dc2318469009e421c845845721120fd425f91a110f6464c21591ef0cde3ecc84888d306261c8495783328bf70ccc2fbc7c307d912a626f844285ab01b410c80e081230244113c29b02750896786921f1e99069e10d816e822f0f9c3d740958dbe1b2a048c13b000a045c0488dc91cbe040c04a8f83053a0a444698fff1fce3cec2318469009e4a947fa8ffb08d6115c03c8f01008612547fe8ff71fba072c04b853907ea1fac4388410812b02546e483010102019c1f08fdd053a0a447ff8fe708c611a49528ff51ff6115c2358f01092a3fdc7fe84bf0c42439204ac1f907c23f72048c091020603f40838e211cd6070c0fb810302163acc0838e6b019a0c04040806706620894413829d10d63ae426184bf1d763ab433d863881230c4418082410102019c04881a71c9601b410c83e11cd607dc148829d1d023ae41138e21038608940408829104e46ac04a886a844f02148d680e1037e460a0d3c31106020904040806703fe4a4414e8807221e3ae48d580c3012b0ae416583330e421ca475d84c31d6502461888301034e0f840488219044e479c469809503ee497480340958602479c035824100ce025402782d50bf6020441b886b0572) (ReplayFast.packedGroup 6 0xbe411f82cd05714046109812102ed402e0fc919502c9401e18783329fff0bac7fbc0fd015d3ea61ea834507693c6e2f780a903e53c0678086b10d5a31e2780cc7f0d5e31da75cc31107bd296652c83f09c03432c3d94dc78f3e17f445f8a4d14ff0f2c8f24a7989da4492534c6e10f5d29669538644949b1e7c2c8914c947f192432f4a258a3e164429f4a0f8ce6280645188c0917f147c45f49bb8f3e16444cac5fd130747444b2c627123722ec48a48bf8b22474429f8893122121c62f287ae8bef179441e44998bca153a0aac7bb0f25053e0aa801b029d073e0e78a7f0bee246c24c87bd132a296224cc5f7093226ec411807d10e2260c03f81d3043e22b445f899514b238044f3864514f2141c3698a0e917f26ec45f44998bee22b44428823137621c44c1807f010601f40e9821f12ca265452c8e010c8a139c2838499141d265603f89bb115a020c7804965937617dc45fc82300fa21c44c1807f03aa020c45688bf1e02296245fc8711306073c53f85b7117e28922fbc9bb132a28943ad85f71236240a2fbc995144a073c53f85f7140228fc3dd8964947f073c8748a7e9403073c53f86b912cb29a43688a788bef1e744dd88711306073c53f807f00fa163c2fb8a590b62259451f81330a3e0754410853e8bef1e744dd8871130601fc03e85f703aa22fe09989648bef21c44c185f7104a22fc2c789bb039e402c53f4995932a28042f58eb9141d28067ff8a68932b26ec48d8995120526ee43889830bae29324cac75914d1246e438898307920f1c1e18995137628046e3833f05860d7c1ec83bb1157046c0db487190e229642f481cf14fe1ef4808891b00f63fda438ca69149a1744041807f1d7622ac44188711e36289403e90070bde283c36b8fa890e31b3c36e86df14f221c45075007839e29fc7f8c75f200d3c6e041807f149a174475d88ab1106229480881cf14fe1d7c2f69013028e26ec3ae8a691ffe23f47f88f1b0f5d3ffe3688fff14f1404e041807d0aae102c20d8a69141e1b5c24d5011949a073c53f807f0106163c3df901114b217442fc8ebb115a229c48a88b70c4e087c8098a250b5a28fc8eb91d0a02717e42c785d1010601fc75d88a7116e189c454889f039e29fc2908eb5202616cc51f50138b1e1dc42b2817912c940460e78a7f149a1efc03f8083046e16c42db8a3f144a1dc4300883b115a24548eb87b6a01f0d141c4500b8c4e16cc2fe8a3ea00f1efc3d74fff839e29fc3af87bb1ffb1b743d74ffb81fe146a7fbc2370c8a18fc1f892a707d93fd63dd87ae9fe3073c3df8a7e9fdf23a43ec871c9fd303fc0574fe7912e240a7eec77d227d3f362fc85d10c4d3f1620d85549f730cfc1dd4fb39122230c32e87370a793ea6206849a9f4318042e64f8d867e0d827c1c33f06bd3dae3c2858c9ec31e141c44f578a4e154a7a0c7c50c75279e3e09240839f073c1cf8399137645544f34f3b8a4e15420e7c1cf14993c46357878c903b16d42a741cf839e175c2e98f10839f04b403f807d039e29645268f3b0f3a20740ea89830bd21b3c3e282370f5e1d845128a691d6a1b5c368858f141e29e42868644903b207479d807f149a020c452883b144a1d840e78a591c021b3c41e4f3b949a073c52c812d1e763d047ab8983078e26ec3b187c50f5e179c2f28e01141e28944548521112615042068a689eaf3cec52681cf14b204b403f80830bd21f1411b87af0ec22894534883b0a423ad4454858f112619142a08507081a283a7a0ca4d025a1d5c03f808300fa3d0279dca4d025a1d5c03f808300fa1b844ca8f3b1e8323f448188a5104620ec0ea8f119e22289279dc3c9078a260c4dd8a4d025a051c51289650b423ad2792c7c51e471d8c3d74f1f85860eea78dc08300fa1b7c3708a0f14d2265424d83c9078a10344c189bb028e289278cc7c10f5d3c563e28eb7846e0fb20e7c12d039e3adc5124f0d9046240a784c8b70c45073e0e78f0d130617de1108964839f17dc096807f00fa073c41288bf21e229322fbc5f70b46259275cc6d714d117de75c8a250ece17dc3c688ef11ee22ec78a8f091e213c5675c8a25103e04b403f807d0c3e073e0e78f119e1a260a2fbc5f714993c360a389bb07422592784d15d12c917de03f80830bf2172445688a7122a22dc2fb86269e03293475dc5f90b913ae60968eb78b3a293475ac07f010620ec29088a91d4b224c29f45f7843e1d9c3d987b70e1a0f2c2fb8a789d3b1f0c3d74e81828a1552735c73f0f5d20ee2e9883a9cbf04e40ea4e4b8b6a18ea700c07f0106173c2f28e009c6b0cbc1f84e01949a20ec5124de585861b1a6f0c8fd0672215c1d84dcfa3c21e326e4c2c30769371e1e483c7132a26ec1618d9f867e0ed2486c3390761234e2dc913490e3020c03e88709163051c1b1487189da126241fc4d50a32038241ec7c50f5d20ee29085ca9073021407d80e0905717bc89580e1010a07ba39ec67311961cf2414c057015920660dc8f84902f1fa443a423589be082c2ba90c9046a1832401c211021249123ffc0650ac2243488881668fe31d8c13747ef8ca21b123f6c2fd0fd71fec43383d28deb17a40f94689807a10ac341d23d2415190e02580ac8c7b084c09081b489d31b9c25b44ab80ba09b41358031028e108a169c70d0cd21bd2112c36b02bd07a632187a70c79)))) (q (q (ReplayFast.packedGroup 6 0xcec516875b0bb226044c88a1b150a1b5404580890dbe1b2c323865121b61ddc5404a1b825e16fc4c0899b026e468c06880cf0116021400c80890052021c3718509096a17bc5298987034629d413683df050a09747c08f9a93a7270409c8986932314845294981a34604bc09b85bf131a285c516899b005600640148a75084609b4206825d130116fe3df88190b7d26067cf836d2051246612e86648b7f04dc3df8ef10b7e24644c0875f132228dc50d83c11e6a3dfc4e9852114613dfe2cf894c9e6b1b3c870902293a717643ad8085010e2834481821f112e07ac096853e93031efc04280870bda1e540f88147129a0e4c4d549199de21efc48c8819130124662df8ef10f7e263409b91a31032034c0678087146218344e945bf9de23dfc2df891894771ae43c945bf947617bc3d687bf1de2263409b808b0112021c36486cb000a3dfc3c986751032264481185be94771efc7788f7f0f261d7c3d78f851e69170620691088b7f0cec4c88a31148228ec1e085c10b7e1ddc324875921b53e1606880cf0e4a0f7c1f54f7f8efa28c42fc8a369e6b1efc06880cf018a0f7c19983ea9de3292c79a4eed9efe3bc42468eec9eff123c2488fc09e6b04dc2ac898d2346034c06880cf07be184c77fc3cd1b973eec1b69062949718042fe8a4a93bb1efc1f649d782b63e4c0ca8e5093a7068c7c2836d1fd526360688029050925e6276921c92331efc3c980d1019e031435c823b08f70ccc1f84137825e27cc09b89d713ba26348f483c10f7e021404385d108f625e448c85ed0f2a07bc0f889d3043e051c2fa8933133e16643ae8a0da07e189a48cc47b12f227742e8898d23d20f043df8085010e27343ad914313a624640f8812d1fce289248cc9dd13a617d406980cf0c1a1eb448c808b01121d1c3654919931a0344062801900521e4c35c833304da278c4f6825d064a40f240cc5b31fb911ee4ee87bf019e03140138019010e06fc0d1847b0f2a2734499823b029a08840998f3488f727742e8898d23d20f0406980cf010e18344e991ed0bea22b46e58902826f04bc4f987bf2346034c067802b010e48f44bc89d7034607444e981370b6e44fc3bd84430c2a180440c90010abe3fe209bd23d12f2068c4c680850056006404389cd026e179c4e3809313c6108c77f41378f7e074491e8979026e263215bc5bb227d07462d88fdc826f068c06980cf010a021c4e986150c023c0c049924b138d04be8d191f103a23dfc1cc897913ba28344eb89cd0bc247a448c83c10eae021403d8089010e068c3d088fd104a229441d9277138e024c23d8ef91dca07540e982b7026e04bc00ac01511f549de2f3924a9df7179c77d4a0d93ae17943b087c5141a1eba93ac5070c8949ce86587b4a497022c04286df249549c639b926986c604b42a04eff881a3bfa7bfd23d1efe27728f7c8970a793dfe1cd895a83a347c40e88f7ea3c317bc25a4f7fa3460e647bf50238db6408a7bfc61707821d5c8f489791efe47844e685d91206225c45d89330bb202140439269043e47bc0f552698bb2022c042862d24d217bc4e389d70a4248ec29e8495091a05ec77752698bb2021404381f123df04b491d89d69eff021404385ed03e2051c8f741d1a3e20f043ab91a30bba0e648f487a1104a275c0d185dd037e185c06780c5010e24cc11d822103a205ec7bf525f8d961b3436e8704a49f1ba43da524d8ece1e3277dc6e31df5492e28384b490a3231c42851ff810a022419791fea47b0214043923ca4931e0492752418bca16a479d4fe59e7a070c7654f81a4820b447c08fe4a4833b9477b83751df93f7e12d825d136d3bee04580850a1a12d2506c1a305960344062801900521b7436f826d06663bec7ef825d14193bee0428089010e068c0498fdf1df60b3477c523d8bd240d611b81eea0471b645064f9ba06a3e6c1ba9022a477167c4d3c5210a7d25fe4bf89a7125a04e44a349a7826604c44d3497f924225dc09a897ea43f3c9c76281c31e51483628f85950a7d3f8e2f0877902b616540998565225e14fa7f0c85511313f7e0428089010e3bd47f082cf1fc53e067ef83751f01481633a8752a40723a43ec87188fe31fc417951ff8dca0bc246ec8dd11d147f647488c70cb946c68d887b4a3e30e644c651ef873e267a8f4c6d913c5479e84c86c8a3cb17e42e348e7806e482c8f888e6a3c327342ce89dca3b3234448851d781a2031419951c58fb223a2752cea511c546f67f3853ca34f282c1cc89c49b9f1d5c6e751a3819e009c0b7519b862a09341435195a41246268bd815ea3070c3c878514d80ae02ba129c25304aa1d4a89ec8a7222322dc31350f1848a0a1a872c6330c2542ae337842ea15304543f950a78ede1ed2848c107211f083c070508d820e0844070508b861a0b84844c247059141760179015218a0532751d0891d460a6c82e5089855e0a541568e96a10f1b4451f50858db2441a485c90b11d941be21a8032a09301b4824506d891e123476a506b8fb223d2341c6830851419e76e81871d8941868ed85c6a0ab1b3436f8488a09301c42c25047821203ec76d504580b20542821c68d051940fe45d8902a06f03c425e87f2862f022418b80e0a05b162c80dc6df0d8d406608881151d8d1fce03287f2a02f017401950158ca61e0c3a940a1865a1b9c05082f0a027) (q (ReplayFast.packedGroup 6 0x25f44974a4380e201b40358ebf1ca2157c757462b8c5601c4037806d00d642d42c28a431d7e394474a8eaf06da157c8a889ce948718ac8a0862b216a43d43bd806d00e2161406c80d700de1ae4382829b20f241a47d6907f0abe28f43758a42a16b036406a8610a15f42bc06c80d500da06140cd8fd30f7e3f7430950af81b20354036806b0f7e3f743098ebf0312394283ac1891c793ca64d98f29031a3f460c08e289e5301b44d9806b1d7b38f40bd8e2c936706540c781851e51253e13d880b02cd1c8e036806b1ca20604738471f8cda2792315d0af0f7618ac2dc80d501b216cc30990b31d7a163c3af807123e2253c3c9874b13663f4483a87230e3e0fc406a80c704761ebc0f2835f23d126ce06a80d90c2601b403589b2a15f18ac06a80d90b66184c75e85b90b1e01b403590af23e2253c4d9c9e514ae288c51e89d70a3e087c4d950b380de01b40358e95030a3eb2857c0d901ae01c403786670e0a41d483e90690cd241fa83ad075216619ac85a50758cda19bc85e4fd180e201bc85b90af0cda41d275ec06d00d611947e881851d7918ae06c80d701aa18ac90c86670d7216cc232870512d2184c37590b8a43318ac35b8962929f01c4037877b252d24de038806f00da3f1c1b690688c57163c06c80d512ae47c449787bf0b7e1d2c3be89490c2618ac1e5914b122a22ec31185d1129d18ae4ab806f00da372c1e68937076e0fb40ce821f0c5622dc4a788a723d947c63bf85be936718ac4c9d0db225125f613c896292e725cc4be49899366262412d825f132544be2b2912f0a7947a68f48397072224a28f4c92f073a26728d3c06f00da0cf41c5518180de460415682a720494606037806b1d160a8473b50db913622d2841d18b003a0a12831c7e310f2486421450298d821b0c34850278bda153a811c68121e140063808ff98ca21a427f5c4a71f830ff42444fbb83f646027cfd161050906b62e181ac9f3707fc08a8166844b0814088817b04493e1620387529f030c0413d4f7f80b6108c2a584749e6b08140b34f2f8b5e18ec82490ce9e4f08e428786409dff07bc37a811b22c93bf677e8eff153204d45c44eff826204e45844efd958e2d5c0998c4e92fb24744a18139125125ce77e8973026a25f277ec133026226924d9c25d04b626ca778c06d02e2009c0704ee580de0a1c01480e094f72a8c0498a8a94bf1da43c64a4b8a4e29163c28752946311cc9328476944f16e48b14a1b8bd21902502c20f062d14d639b85350cc522fe2ec88be940707bc0f68053015d27fe44288c8910723a4441849c93ef1e142c149f5868605041b049e38ba217e42e249c78dce02a417849c58036495a4cfc057016525ee045808921051cf6097897b131a27d439e87bf13ee27a44f189c50c921b440428089210e197412b825f05e6267c373835d138e1d2c206913f0b7227324e2c12f12f626344fa873d13ee278c36889c50f7e230c46c80d1019e0f7c4fec3eb13f70c8438d49f793ee0e5c4b349f7825e25ec4c689f50e7a09e43bb808b010a022437086cb05e61b2432382570dd219cc46688c3210e0e5c4b0473d8f7e47fc045808913da29ec19d82790eee29bc3ac86490dc22604364913f0dd216cc2dc873d148a147c51349f5825e47fc35d812f23fe27d44fb89fb073227a24fdc98d025e0e644fd86d113c527ee4e2808501121b844f182f105e60c8412b871b210e27e646288da938b022c04486e9138927de4c680d100520a144bd80cf0112021c54089f304f2415c7f683ab07be41924e2c6e10d91263609791ff0d3a26344e285bf13ee1ac43538a8093ef29ec3548a84938b263434e80d100520a144bd812f23fe468c06980cf13ee27b453d86a9150a1efc3be88df148a0f7c52f8613138927de358898d01a200a4142869d12f6468c06980d1019e1a9c54089e90f7e235446f8a4107be184c52d89c58bfa3bfa4c6c12f23fe27143bd89f50d6226324e2c69d025e47fc2df89c513eb2a141cc89ec938b1ac434e85bf131b1ab453a497b938a0e5c49d46258ef616fe3df8792825f04bc8d3812f138a1efc4c685bf0c4a25ec3c986b90d6e280c4ff8a05131e0344062801900520ccc136832504ba09e4812499b86d6409a4bdc9c523460344067877d220227e41ef8a4b06d6372a312c7bf133604bc3df8625103227e2312c58f025e16fc4fe89c523461de44bd89f50c4a16e44fb49f58bea27ea312c51f0bb2286c10f8085010e159444e889f1122229c45c853f0a7a18944fd812d0816139c86081f11dda17bc4fa4a1b810a021c0f581ef025a173c2f689f713f6147c51285f5142f223c4c8c89b0ac925ee2dc812f0b7e468c4fb897b019e031404280270032021c49d823b029a04cc90f45bf8f7e27148d1808b004e0064043923d03a225ec4fc85bf0b6e27dc0a6893b0a3e04cc0ad8fe31e4e3cbc2e189fa8b7f1efc4cd412f8b7e2644097499b930244fa4c8c7c5056e260606980d1011602243a3877b24bd04de2f08133241904be2df923d026e04bc4cd898724ee468c06880cf010a021c50b80931436294a2dfc12f0b7e04dc4c0899114a6266c04280871462261c2f681f1028e28de4b88393138128c650b91a301a2033c04280870126286e0d18ee506d60f7c77e4991811602142f586df083612da4c0c12f0b7e266c1e08a65026e) (ReplayFast.packedGroup 6 0x107425c4de1877e3782969cc3507862d5a91dc59d0b3e2b3277fc5e91dfd47ae0fe91ea844f080411341e78402079a507c69f141d1f5e26587d68fe31ea43f8497d8ede25f2831c0f120c51ffe10387fe85a71334169519981e246628acc3c322b13f1e1058fc69e531b8479449a780ce269a841c30f2105080e2e9923a835b080c0d64a4b8ec2292a855c4cd21554a3e075928ea1230c448484fe38a3e3f8a872c21121c93e862918fa09d77174475d52598f824962839c6e320e5446607a9118a5a3131488b50eb860a43aa484c037121120762f2881ca43f017490f50af861e42ba967c21721514b3610b81b68c5717bc3154e358f8638d2965c20d02e1401e0819006a10f1a7c8435043863a410a512c5d914493ad62e98eb491f7019447d48df8f7a237a962c3bf25894b2610b90b29d6719dc75941918b5a06420e8c7bd03a1436618a90d8a58f0ff42aa52c580fe020448652c389da188a960c23714354afe86a82dca57b0d141c352bb826a483295cc23709ce191295bc5ab0a9d4ad6351825d0db228fa959c30f05154abe016801b04dd01de03b8001001a1a0a954c24505114a96368865ca0ab415436352a18ea20e2a94fc33f076d10b61fa842ca52f03fc058529389c608743084f8184823e02948c3c707922f0a941c5e50aa149f658285d7152138a60c98e28a4f3042c08381e8a4cb27e438d52578c4213da321c0f90c85487e1709219848e09b28d2c0eb098646928acc5d722b1450632a8032a19b1d9c86687b2a25f17642ce8dcea17b1f0c39750b987760f7a859c12922c942be33e828aa153136c308503f8dbe195c24286c4a05740ac59c825f168540ae12d825d16ad3f1e0ee81b6926f17a43e08936880f022c036838306f645843a9840700653cce34a869107061e040bb4f2985860bba507c649210e1bac5074eb38e8e1d043a691611caf0c3c1434e3180ae02aa716ce39030a3cca715c5950b32166c69d47d780fe01a42ad82030fae3c5a50ec6d70cb928667158a1d0b2e2862715c59d0b2628ca711c95700e201b42c8859d129225b42c285f30071204e0638017102602aa709c5eb0aa928f62e985210a79288e81f862c93d718bc30649e583f203cc3f949df8396272607392a8937715840b049a7810209043e5438f8f0a0e3a4d2c5eb0a4e15524bec6eb0ce124f63a8874b0b1924de37287ae9247060c0fc822a92333acc2488e22922f174c4d3481790f221ec88791a1001205823efc74d0e8e162234cc6490cb91a5634c87470d291c7e3b387b28c571b9c05484b8830f07fc854417d82fa38b470781c31c5505f60be8e15038e395a0bec1cb0382384a030c2630db2199201cc17d0b72061c3df803923e21e4c3bd9141125e24dc030806f05360acc83e406180de01ac38f8e948073061c3df817d0c56018401c46ed807a482c209886f0fbd13ae36c891880c304b434e858f0ebe008400b85b30d721adc4a489571286258c0a6896912ba147c2ec84ed0a7e24f444a90e1118e1b9c843825d124500e634e818702fa163c037806b007216cc35c86b71292255c4a1896312d2257428f85d90c921b4429f8895118e421c32e804900c2205c718403992fa00e4030c1870536250c4ab817d0c56176448b80f10d3a163c03085b30d721adc905894912d225744b187dd0a3e0a9c27586490eea421c46088c91136228c45d85650ce6189c37681f910d525f60be80d901aa01bc03585b30d6e205c3098e94902f061c06c80d500d6005c011897d052228e430989ea830f05f42d981868e4701b40358f28830f061c51c881700da05f403783850b1e036406a861313761c8c4c1c39d13511c8e010801702a21c8c10f83cb134a1e6c4c1472380da26cc39149a5879626924ddc39d135d26961ce89a50eb617644dd8a0c902f16e40be418782fa16e4511881702fa1a742c785b30d721adc90c89c913be147c0c386d1072e27943ba82950522421c46088c3113623642b1866f0e35205e0be85b31479025e40b80969e5b1b445064a3da166036406a860c94471efc0be862b09ce01c403591f10b6616e4238840b02fa163c03687930eca1dec8a08f2d21661c7c511866d030a3f5a511c9e51446295c51e85d90a3e056c897471f80da01ac7288ec306da1c7a796c07100da01ac75781851f8d29de3be85be82fb42d40be4a678a3e14f20bec17d00de01ac52acebf053641e20bec07100de05f451c87bf227e3f7485790b50ef625244be8a43217a157c8344a398efe469a4f5c26f1d0905f68a8817d0efa1dec51c90af12f905f68a887bf0f2205f490f86b72172064490c49df93d609e453b468987ea1a220c8c77d2495061e4ef827914cd05f634e807100da008400b8a390b12492c28e815102fa44d435b8a5482fb01bc036806b02fa39040c88f2c82fb01bc035818702fa38c252ac92f125225a44ae89630eba0cdc368825f0c9228fc3bb9178947301c4037806d002e008c1378a3914aa24a44ae825f1f32157c8154a55802e008c137806f00da16644ec89af14aa056c12f8f989473005c011826f00de01b40358949135228e412f8e77030e3e62925c07100da149c2c4521f8d6e25f483f859f1393288c13c89c8a433273c13c8a3ca283036406a877d0c2542f6037806d1f5a42e414f86b71fad42e64be859920ff276413c8a5692fb))) (q (ReplayFast.packedGroup 6 0x50e60969438a8771484988c8ef11da229c86593110b8d486e07a921a9323264447654398816155a588c5970b462c42a1bc5ab1e75198e3718662a86b14b480a51db8bb217e48f291db229550ce2fc8b22a8631f0c87d542f8b42164c589542d913e15929d3c523274e171a939d27311ad50ae3b885230c0241843db54298f7e1e5246ac6b711a925964b287b6a84f1a74312542591864ad27fac5ef1fe9508e2e88599227a4302a10c77d0b6644d251dc7bb0efe28ea6a6c5f90bfa3532a0fc5d121ba47b2a0ec5d917e1506e2fc85fd16213fd63718ff4a83317642e88d2ea82f17642e88c4aa82b27e438e541384f219ca9d3d3a70ac9488626d860c89f713ec9104531806214c29f2d3ef27c950462068a3d281f4c74332540d8b0e162426f8610a8170c747cf54098a3e285aa03c8e10c45264e4c98622a80b4e9c860540391b61c6aa00c52d086a10229ffc1790c4d4d9645b890f26c93c262e88f08a7fb0c9438d53fb8a5a1d4a9fcc479095d4fde0ce929ea7eb17e429085d9067e16749fa88a9122247948ab819d07964a7a9fac89327e214fa9f9c8a50b8d4fc6096835ea7df22a44498a3ca6cb1dc42fe9364a7db17f498648e1917623829f5c5230bea44a29f4c2450d2d4f9e2ed85d918794d3645e890f0f6521b609a82028f8f1f1c43684129a0f10f49a64cf59a0e33d2784cf0913c54f9629090d0a7c715dc3a94cf5a7c6176c2e88cf4a7c733dc2ea8d2ca3cb14848f253e18ee61ed2307d2230c1d4f7e2ec85d31ad14f761a683b49a67174469953d98ba24f629edc17107094f668f685f51e1117262e8862325f6172262bc5fd0bf2315a9ead3d5158a166c62c53d787462b2a9eac5a30b2e2b029e9c399184d4f4619083e8a79f0c3407e8332a79b0edc1dc808906992ffe55b859917fd4f2e043808907714f2659185991a9d0d361a5834d00654f1e043808503e140de0419036a78b176c2e88af69927176c2e88c9292f3176c4bc4393872625b295bc5270bda4ada9e1c527256d4f062fa8f0921814efe2fe859726721c7a95ec3d525794ef619282dea7771bac3528718a7730c7434b53b78bfa165c86653b59972175464a45cb833a172a9d9c6b70c494ec635b90f2a75f163c87951c7a38e11c2987c479261d4eb61319106a2bb17f48ae53ab87aa0fb29d4c8fd1c031dbc37585fd1c014e9e44f88a88157014c05553a58d7211b299bc5f9266d4e8e1c98ab2a743213c9cfc73906b14e761e28b46a7371e0c32a8752a73318042fc8d56973f2e7c6b485d717492e7e2e885dd173d4e5e9cb8b550bae318a9cbc5d10bba2d4a9cac3c7078a2d0a9c9c76127231b8c2f58e9ca71f18046a8538d8e9e0ed29c5c7810ea54e2663985dd16b94e1e9c38b830bb62e929c3c5e30bba345a9c2d3850bb617745bf53859a22178c5d05383a70630fc2f18b54a707176c2ee8b4ca6234c448ab41558d7205529c0c3d90769328665085d119452fc65f885d117e54bae37292ea970f4e042e885d7170d4e0669685dd17094486890924c877b0d141de537f8db222f289cc5d3227147be8f788c8973317845cc515b8bde456a89cc40d227134262e985df1a114df60a881f2a6cb1ecc9b28622a6f71b5c20691bc9733174c2ec8b98a6f30f841db53778a4246f29bac40d1f654dce2e985d918c5341e2e985df0bb2341a9b8c09303ad27fe2f389fea6df1a7451f50838206420a2a1c54311914db62fe87b2a6d71dfc1c351f5a3ea1cc29b4c783071546f63ad91bca6cf1d6c4818897257514362868640a5ab44b41f849ff8a1a18ea331c5090d6a1caa04dc09b25a9126e24d89ff0cc54d9627386e90e554d8e2dd9134a6c30154059535f8f861caa7c2c4051f094d76289872aa6b70d141ea83b696fb024c481888509352dee5be935b16f6176c5c3535b8bba178c67b4b7d8bbe17642f08b7ca6b301540565357971e178c67e535590a20d622a1c8970a854d4e26884dd0e5d4d463599308a69f1eec35c90e89fcf3f9c2a1534d8f021a429a5c5fd14194d26236805108e93526290851f1a914d1e1da8215036d4d16882865ea6874b640db53418f021a6a99fd0c1163d4cf62fa8a0ca6771dc430091b4a673246c31152c7811600cc0a592c6a23f189c88f878ca66f17f46a453358bd6108474053338eae1d6463c4f09914e3c22998c02f003e0542997c6b70d294cb600f826ea65700b48b253298ebe1ef43d753278a5a00ca992c45f0c754c8e61883c316a54c861488672a63f150498ec89711914c6e1e592daa6331bac3529166a62f0e2498ac213024206da989c6ab0e354c461e5819d076d4c3e86e9306a61b1dbc37587b2a617421c38d828f0ce54c263bd86909eb73d6c14d8e3a9a4b17e42fe8d24a60f14844f1530580660d34981c52f0ea544e6290913910754c061cc8c20a27344e429e52ff8c02354a97ec11907154bee45288b49feb1d7c7fa49d78c02275a97cc7c10c814b6e3e192daa5ef30ec1cc8c16921b0efc48652f587462b12979c32d05e941ce35c9072a5e3225c47b924c82af055c2b252ef8a0e16ec31d52ed8dd6429a975c32f21792dc61df83c716e1402e032900aa5d319b486652e785c20fa2972c58f0f2d4b8e5ad83c318714b861cc8ab8a5bf23bc3c652dd843e0fa296dc32f07d54b6610583eca5af165c58152d58a16) (q (ReplayFast.packedGroup 6 0x260c53eca7d2496293e5278956a4970e744de4a7d92ae25b4509ca130071290e5178039148626a452383a11291290e517803901b20354309895700da290c53e896d0b3206147e94a7d873e290c01c895700da26f42cb8a7d1fa542c61e58384a0f3176c45e4525822214942b2490d8d8e0ad4486506988f21b127d6c5db2585281e0d191ec87270e4c1cf8a0694e3147c2b1439392ae0e4c4d480d901aa184c2fe906912ae0e4c4d485fd01b203543098a070b2e01bc036806b14e23a5453e8fac933b0f2c9258385133929f60c2892894e329c44dc8783073529c633792e8940f0e4c4ab8a07137a26a4527c5fd0071286607692aa940f255c5038a4f072650ec06c80d50c2628a42ec8a47143201c4037806d14e241e47e990b114fa243c44892bb12d929f63b287b70f660dd433789ef0f0629f2538ca07149e0e4c2de4a4f872600e4517c9570bfa17e45174a138bfa2522503c3930eba1d943a4895700de01b49978039148e0e444f7838507960f548e88a07122224541df889f117629c450991630b1e25b452785230ba215940c0862694e31d942ed91b50dae29c2997d43b0efe0e44997543b8bfa291a834c07100de01ac757829b20d14cbe2fe89cea49701bc036910586d60da47d65049a20a28721c9c7850efa41244de839313dd41263c2904907370e6c4ce507f8bf250ea1cdc39b125141263c28395074224ba530c5ab2495295e2f9890a947701bc03689d98e9e1d1c1c549af8b6641224abc9af13b20e5c4ab49af94ae298451d89ae9d631b943e1832f0e5928ce4488a66935f28cc4d7839d12ad28ce7588a330c4a29841cc89d91f631e0c8d34a3394663ac433c91a713b20e6435b8a609d6328cc06c80d70e09297619083ea946729745198a6114af0e8c4ab4a33a65e01bc036806b14ae1bac5198e991f6206144ab4a33807217cc038806f00da01ac83f829b0efe0e2c72a8eb10ea215847b58a32a6171924368890f1222244c46188cf0fb24c2a997c07100de4cbaa61cde505864e326f2c6e11bc928662ac8a191452164453053338d1a353a977d15504dd4b062f392ee941f1dbc50745b18efa16c292dc6dd298513a605484e8a0e717ac92d4b998f8a4b025c3cb99170d418e3dd9072a0bb1d749994f2d82324b2a479c03120b9205e3ac8f2c8fab01943ea47ed83f61fb2259c065102d12c625987ad09611a0e0bf9063221e23cc00880030d05061e03f8186a6ff1d649bf54ed8c46246c3db54eb8eb222f2a74c32d065203822d8c5b10f21539e2da863ea9cb0d0c1af54e38212472a410c5d70a4204cc29f882122b14236189908c9217242c92654e187460e7c55f54df8bf2452a979c09d25e5537627293410c15536e36390d90d355366042808b096d535e0b587dea9ab05ac1c554d3a9125242a68c7490e9604aa07cc0f9015d4dde2e99376a99f1d3c3a38388a8cb1d9ca32468b8d161d4a828c2370de941363c18696a08341048269050a99b14ac8b254cb841645929ccc05b02a135a61a491649a5b4e646968d68a99300cc0d993cca98f459406a8032a7f71e149fd54c58bfa48729f7d3ef260d405619e901499ef168c67b4bff97fe30229e0c5d12781530e37b86c6a6071e0498154c1810e02241dd54bfa97e34ec2ed8cfca97f17642ef8d16a97b4cac16454a9811652a2826c7b1209952ee26a8612a973176431654b7861a0c4c36354b5861a0b22a59c21302e14a3e021928ea9630e5ca57c39d185138b6716818f02f6393aa56c213024205baa55c21522c952a61fe803297bb0f141df8bdca94f0584004886aa94b0cbc17a54a38b3a2b92a50c7671b9d527e3a8835ea93b0e2c1c3821902e1515e0649456a8cb1dc4a32549b86360a1aa4cc561030d291619e8a44a3e747cc1c254978f0652243a954958716524e0928752a9231e14981548f827a00caa46c341068600caa44c347291115ce2b9948b8ad21d4aa44c3490065353e18e82869a5b17f46a74d259a4a34b2a43c9f506c20d0401954858f0a14bc1a48752a90717b48628033027e154278cc5e91e310e3e94986110c16086c1c74d718f72429c6b885f91af9478605491e0a90327dc3c28751070d51fe3ae8de0a8fb2b0c3008ac09a5b349c3008d2ca837506c58e8601162501de0348076a8f705b47b54ea39d460acc157829d1d1551e63bf9478a65317a4994411d823a047c3a9545b8ece516aa3cc349070d13a62f784e89e1317e478441e78482079a53cc6d314f14ac634e90cc87af0f5c95854778dc251d62f4883ca8e7027419682f0a8e3005c012806b00e2108c23753ad878a4eb2a37c4df08e951b629085d327e551ae44684f4a8d316240d38582a8cf1d248b154658ede35824ebcc6118522b344eb8c6aa8c71d2c89f54618a2611d2a2fc7c5046e4eaaa2ec43d0b5e11ca93ac5af24e948c63e282370bd248c29f9d3f311f947563b891d50f65516e3b88773196d51663bd87bd0b761adc3c850618ee2180429190610f65515e0668614856f1ef415b5455921e1ed2a29d179210d143e28784fd01c151462e98d62a89f17b42a84d51964a166c6a8544d8b2e168c58a544b8ba632e296ac7c325a951261cc8c1aa88f1e043a991418ca6450292dc6e30836496aa22c88f0a7d510e9cd8032a8830e641d18ad8a87f10642aa51d5a3aa1592a1ec73b0b8d) (ReplayFast.packedGroup 6 0x1d7c5668b3104be25b42c78761114642145fb48a38e821e8c3d4832f1c6a0faca7c95b504664632442c7630ebe2b34598825f22122cda24ec75f16621d8c56686d1221219941e288c9156e221411b90511e364ae4046849d160103aead086ff0b1e04b43d5875f0ec21d8c1cf8abf247624a45608ac50a7203ac30486071146279c28987a30f5244b485e82391e5e0faa451c76301d618242f98767158e1cfc3a287a30e862b2c1cc8ab911462b2421e85892aae4d6c1ea8eb72629555e3b18ac715961b445618761157e1d5455d81bd2b762a24ab99556ab771eac11b81ec81d71eac39f87a30e86160c075863aa5731eac3d192b8ab7308dc31f5179a2f21972adbc7ab0f4656cc0704f2f8f561e8c84f831f1e5d03ae222844f1bf1025e07589b9091e025a451c649114543f63d187a90e5647d450f873f0e8643f407084e10b0556d639f8743042208342c355b38c0e3cbaad8cd370b462c2aad7cacd04c62cc2ad6c75f0ec21d8c62a8b0f02622e3aad5c59d0b422c9aad3cb8f026a2d72ad0c12d0f561d843b195a09a5316742d08b2894432a7c5c7859f1749274e09687ab0ebe1d843b193c713a628b250fc73f0e8601b403885888dff1bfc50f875f0ec234a46954a1f8ebe1d8c50f8c61026a2c6a50fc6af0b422c5237fc58f143e1a743af876314421a8c35786ad2a561bfc78095a3826a2cda37fc73f0e8210f434887430b06138c2c4821b0f461ea437f95a32b4954ae3af8763166a04d463e54e38872138c2c153b98dfe538a510c58f143e1d7c3b18a2118f204d45984a218b1e287c2ce86a90d621684510858f143e1684354843d165928863a1873f0b1e160c2c4821b0d3a1d0451095a709aa56949dc875f0ec254acad4c5131b0d569e28b85151aed5696036812d0f561d843b180e12b434f1c4bf4a218f561e8c23a934900f219145924a1f8d3a1d0439f87a30ebe1d843d487432b4e28846a08a1f0d521ac469e95a12b4a34faad3c69d0e821cfc3d1875f0ec21ea43a186a30d5e1ab46a28a29145a351c21e95a58b121a442c1821b09c61bfc07095a38a2e1cc40818474ab431d8421e8d3c9a531d843578d28ab3f1b84acec6510d8d566e16182c704d9504e3bb9412aa3b5474959872cab33082c42446058ec21812acbc31b22da5656142824f06b9564e08e8032ab231d841c3838b043252545258170ab1f3ecc96f558b8ea61a6c8b0958aab1b1e948af53b9a7721a42ac5c31b06ee0a12ac4c0530165561e1a0835cab0b040411d54d3a9a600ca846c4e32119560e36882a7055a5056a0a8664ab03138c26d87eeaaff16d4211557d80c655f282fc30506020be482f557d80ca01a4724557b8f5a07baabcc5f90e3d53f62f481b681f317b4a7e404b809603e2abbd2410bca16a4abac05b0a9d44c6533851f226155ce1e48aa107862aec1cc8ab92ae30b0c7d4556f876a049c0db556d8eb61d7455f556b8ca2496aab4c5ed0aa9559e205840d27862c3aab2c69f0dd61dbc89255638dee1fbaab0c7ab03d93bde0e581c11ded557e122837d2abb0c6c142555b8bd6155aaa9c75b0bc222f279fc7bd0b6e1e4279ccecd1e72070c79f4d87aaa6361aaacc25b04ba31e2aabc1a328d95556aaa8c2304b62f42aaac25f04ba2ecaaa9c6a90d5e1ac46c04d879b0e36143538d829b0f1a8c3568d86aaa300ec9054e4f830206540cc8e4eaa9f094c1644ead9d5e170c756554d89b63f02aa5c1f902fe2862a73c5e529cd552633e8286aa8f094c89352dd87964b72aa2c5b52505550e19d83acaa83086c0ba4fd1831a087c4d98fd0923b1c8c48e4f2189861334790553d83f254f2a9fc1f9030254f691c815ea6ab4d54030553b86d23e62a9cc3691dd554de027826eaa6b2b142fe8ac0a1c7086c8715533849a0c5414255318232477c0b7552fa512013c065918aa9670484a59552d809a0542a95cd751a7a16746c1552989b2100c221552784d64944a92c33d00b20d7aa91c4cf0986188aa90c6e505dd17fe37785ff0f65547e08c8172aa3b0c74145551b843205d2a8cc6472a2f1e0421e869aaa2b1be4074551387422edaa88c4bd09e9543e02e82708b631ef42d8550d87462a9a978c51f0b264bc429f550b8eb2373c3999344a3b3051c8aa4c09a3b21eda5f9cbf3155e16745544bf797ee30242cf8ab697e7168c2d08bf2a02b1d8c80a55098dbe3fc2a83c6eb147e53bc46189fd879623644fe4ce999d20f3466155058e960d72a81c3db07d529761e58a5caa0317ac25c54ff8ca21a4aa7ed0c50a9d53ee3749166a9f34d4c37c86c4a9ef0f741f448a38da21bac32e88c12196228c976867329eb0f2c13a8386a9e7232c48954f18a5e1622a77d2ed235e421aa1dc3c311793fee19787c307dd12862508ffaa65f22dc48786230e1a1eca89dd13b0b8d4ba611083c314454b363728e9ca32f082c0438109232d4b0e10581b4a48703dc92152aba2c20a22944c2450509492e25f855f1e2d4916082806b043a4912521c089062a03824dcc4c507f210a212ac2c904aa1b124d4c12125992676103928881ff03fc26884a1015a007c24449838fc6482a1cdc9a91306290c2c780d901aa184c1c98957073e17f44ce89b914760e6a4cec06f00da26724dcc5fd00e201bc485869d0d2e1aa44dc49a993060e7c4d44a7d8ca237924c1ca7d1292))))) (q (q (q (ReplayFast.packedGroup 6 0x12ba191c0970f460fc2074c0970f46063c0c68d8d01d20d546e681dba4ba0fc2074c12d0ebe1d843b18c55026612745ae409781d61d7c3b08763012e14dc4e987150dfe1fa4431841118aa2b340bd818f02662d740748e0308d6368a074c7a30ebe1d8c11b8c7309e213b40ed95b51b4a040407483ea83b71d7c3b18c470f561ea4229846b08be365c6c48d9d1b3618ac25c856d07ea2f0c0ed8da70646362c3e48c6a882303ac29b87150fd2364c1a98863043e1d7c3b08755046e1044701846b08be368c6fb818f161e2cc4595853b0da2288a208c5371b2608bc1198237012e1e8c1f587f101d61c5437f87e910c6274c3a0875f0f5203a4229846b08be10441ce874309060384502831f0d8d287e26e92868fe31d7c3b0896d026a28a2208c5370fd2218c3d5875f0f5212bc3a1818f1b3636842088d9c8e872cac2768b0081d31cfc3a18def143e03a438887f101c1364e3af95ad026a04e454f40e981be036c7018def0e2203a23f4c6ff0e2a14dc04b87e90ec21d7c3b18c550f461ea439789d3159a063c0998b5d0ec61d7c4de873f0f461d0c1f58237046608bc18f8c73213e0384270858318d617e42358da68fd314dc3af87610fd222161ce8b0e8fd304e409a87a3012e1ea4397853713a61d7c4b68a9f0f460fac119822f2a291bfe3af85370ec61bfc63047158a6e1d7c3b087630e2a34ac6c98c608e2b1e8c04b87a90e621fa44428537012e087c07588630e2a0acc6cb47158ebe1d843b187170e2a380c6d185af031e2b345878b2b0bb23662442c53713a6025c10f80eb0f561e8c3af87610f521d8c0358101110a380c6f685af08c2218c6fb870f0e2a0fac703820f063e038426e84af297e366463c8225844a31526ccc75f0ec21d541a98a23165604d469d48858a6e025c07588630e2e1c346f98def020201ac29b89d3012e1eac3d187a908aa11841f5820f1bd20c7c07084dd095e37ac6f38411897e1d7c3b1804707ea10a443a886f091a311c58081350821218e3af87610ec631fcad18d468fd3025c07587a31c1238142d78863020211542308dfd1bf20fac1fa84bf041e10a411d8875037e1fa494791c11b71218e6f882ad1b551fc6a718e0a81d3287c0748e0a8b1b47fc0974537873e14da2b8d0d7210d14de1d195a1012e1e8c1f5820f01d61d8c4948ac1210a2ae41ed8537047256da29bc7a307d60f2c3b1839f158a1d8c56386af2572242a04bc537073e14dc1ce875f01d6025c442858d06aa15c48428ae08ae30f843af85af16561cfc3a28763070e0e242b685710fe24974122847100ba09ba3f8c75f2866376a2c6c3551bb2497470482b31b4914de442809701d6041c2c689d31b321d843af876318aa31e4083821f025a1cfc3a287a30f522b341f0818f02660e5c5ae8c290a6e08bc7b0838718e60c3cad287f10e560cbc37e826b178654acaac86a31bb91fc6083875f0ec63c0463f83331c0a36ac27684610c56311a2c6c10706421d143af87632b420f846cc858d1e0237d49eb87f10da20e8c1cc8ab91ec215b470687b1249a41ac98947f18ec636b22c6c76307c21d84a70873f0e8a1e8c3d4874323ea1cac4318211041a08bc1c4858d087a0a2c3f88ab902662d22431c763065e09ac1f095a1020e1cfc3a287431b6a37741538dab00d6462c896908d0872007400d86fd0b1a218c14391f29b6b1d8c3578dad87462b1a6ccc75f0ec63824ada90fd1e01364e09a8d928dff1bfc1cf8d938ebe2c6a04bc097110924264848db4910b1d7c3b186ff15820e7c58d46ff8dfe1d7c3b18135074631823f8cdc31bbe0db46e24225881a311a04bc0eb0e7e1d143af83e1012e1c8435d867d070e1fc439f87450ebe1c8435d867d070e19ec333810706261d8c3a191e9211a160c2c6846b08be08340b780e1255e12ec11282a70522364a112d2f71bae37546e9818f22a5025e1f08107043e03ac39f8745044a3d840b683872b420c3c9158885012e4bdc92e8d98812f01b4ad080eb008a3664083873f0e8611ac8e084571c06160c6fd95b71b6a136c11d8dff037e025a6cccda51b5a46346cc52f79b1e11ac6ec4885ab4248ac187806d0ec6063cad0869d0ec256dc44294e1249a23dc45d839f158a176431392b98bf22b0a442c18f0d3a1eac3a0875f0ec21ea43b18b0f159a2cc459583530bb21b1c362919b09061ad45809567110908960758225031e36540c79084a2a703c434450858ebe1d8c1c883991599370e1b583691b8536563af876315720e7c570422587c242142358d99044a36546c9836908a6364c6d687410e7e1d7c3b18d9d0d3619bc669839f1849365610583e10e8a54cc1878285076a4caa112cd990e8a1d7c3b183b71b160894a99916b1b2a363c1d5835525ed08966d68d9322a620341128d89231b15b43d88da6a2a70da4433926d052236548458d8ea10b1cfc3a18da51012454a797c39f26011fc63a280290112006404294c10fe204ba75bcc6d04ba2ef2451c25f04b6300a41fc2e704d51bfe3af87610ec634ac1cf8c488327136c36240eb832603aa24ec7ab093a07ca29bc23720a212768e08d8c81d7568437f858f025a1eac3d1875f0ec21d8c0758b0f159a2cc44b68b1b04be14e429b8139153e0e441a98ae111462cac24e82372b762cdc322863f07da0fc410b8311107d228e44286170ec6) (ReplayFast.packedGroup 6 0x3b826f7c4cb1bde3b7a2bbc57714870a54766457783523b8c18e867d21e20a3e1508eca83531ba40d48ec50aee0a3c768457788c63b542668e0d08d63b7478b8879221e4974765857721060d941f08ed3031208140b2457785223b32147c101231604042318ed51c1a1334035804f1d960a3c766846b1dba11a478b8edb10ea21ec38880f72356222c27a84f70922186c76f821109b6290c8098ece835337c477181a91b5e37e4768925d10123b2c3c283e11da60a44766837b1d661d4c2bb8e198f623b7a6fccee3099a38342318ed507ea10a443d888b09ce08346fc871101ee490c76e84f70922185c30d90a91dbd38362ac8e0d1d8a06a610681a89c1b157c70441a9820206a40b84e0b8ab638262358edc9c0f0aa47654e05a2d609149774e0387c23b4a6ffc0f70e2e13da6fec0e1063a37ee14c8ecc9bf30abc6fbc46b1dc137d60c0918e9be70d941ee83e107aa3b2485981f9030240640af4df188d23b6a6f7c4c5097e3b6476d808b248937b6764810d03f6427c769467b8d1a19ec7668deb85323b826f4c2ad1c1d379e8cd8ece9bbf0a8c765422d845a20d614e8ee0845b118c76a845708d23b5c790866f07ea20d404083090cde43ac266836510123b242318ed507ea019c1cb846908d63b6c76e842b0c4203d443c887b105a468411681fd03ee06fc76f89a91d8d19e633c9204813b02740f94dd986ba45546ebc059029935c63da87671ae137065588d8d8db62bea6c4c6d7154d15ee2bd8d8d030a37022bdc195030236222b7c59d1791159e2b785670ea515d62ba857b22c137566ea8e6f030a3e426eac19b20e92fde07691ba97e72fcc5fb4dd38b021d4a6e5c4b900be17bc0a74dc5a9123d826e1c16d1b6b1e142c34dad9b5a36d45a08135167136d60988133177136b65548a8702722a826d3c5ef095d368e0ca81851f1536868368f6e892336847bb84911db5368624a848d1db136760bf81649b3313846cc4d9b8ec609141374d99a6661a3401884429b2f07e42af81649b2b12fc92b4d9382221f52529c4c314a5362e02e842291cf03944734889891a2e2423ec47d111133ee1b290ea82a7016c0a94b89891a5442537c86305e5296e226869094a703c427b92152415290639f8745071528de8cd918305e5284637b94fe94171fcc25980110851274e4e99033056639da4e9c2a705523a5a4d9d1051b95265e54d8b8b026a2d624c5c9b31fa23af24c0c5e10bc633ea08ac5272715023e04786af0229216e0a3885a822b04544c089b692cf259c4d083c11315216e2f693c6822b0064014885b022a263a316c4ed0c59263e13687cc88fb21fc23e498d8b6a279a4c3c6cf12f526061cf808e92cf0efc1e2898e90c70064014826e822b0454047485b8f56263208ad1ff022a1ac453741158d5e023e08a808f01a600ac34e942714ee110a41fc08501121e9417942cf85a20b3c7a447f18dc225ea3ccc6e721c11d563a5874f0d2116367f28f36877b3c147ec81c71e790b5e0428019011200a413782ec811f0acc04741a18a46171a0cfc19f0342461a166c1c71e0d04be3d5812e844f0b5c1138e17059a3872113c2cf05a239ea047c08f018a00648c5411594ea022435186ad150255ac542408f811e0ef434e811523e22a0208ac08f0d3a1a8c8f88a74811f0ef43aa869d0f32023c33685bf1501023e06880d3019e0224043808f0e0a1e4c3a790b90b19023e0688029051a022c74784c5010a38640438e5b01123a2403480cf1d3219a436486cd0dc21b7c3a78997142242e408a8093011e089c7464115810e396c0678027022a05bc72047998e8e1e4e06980d10116022492f43bd81a2033c0448087077a1e4c3a5878321711e4e34e8ff90f261944044925a8f27034c068808b01121a7484c87a50f261e621ded42707791fa643d842a8b1b4f2c2c643bd81a200a404383bd13824a7c50587e913e6468c1e68e4506da0a1474647e9877a270453a8783067a0e1c3568a8500321f348ff9250877b29d400c80890052021c1a787e9077a282c137825f1cfa39641d58e788fd30d3c53a8019005227cc9e58a0b04de0f3412f8e7c8f331e6453a47ab8112021c7dc47998d5a2a1216bce1b1cf20b5c74d47558eaa1e640438e5d0f561fc43f48a528fe3021c04483bb068a0cfc51b89f28fd3282c0d1923d130d1e6634e877b0f261e944bd47558eaa1e643518a748f9355fc23847ab81a6033c30880871cba022c7568a528f33022404580d301a21a744c087930f4a1eec8f3475581a6033c34e8a810eaa1e5c3cc877d14b6184c52085fd1d5d1d5634e80cf004e16cc4b38171148239240ad91f113d11c565c785d917491bfe2ee85d9171114de1618f2905e603f4056449da21a3e0c02c959a8823466c75986c681d70f242ee88bc81d31b44989409781d20e8c074809701d61eac3d1876308222b1c1f686af0796242c2f9864125722b12208c39f01d10c8e30f81fd045503a604b812d0f561d7c3b180e9159a0d546c981f306464704208812d0f561d8c3af8acd1b2607cc41f8d8e8823025c07487630ebe2b341aa8761161e04b43d58d9303e60c8c07e9561033a25b459895a101d61e8c1c88d9505660fb41ea83dd07960c4457880e123a6216c46288930822198433287370f3614f2208c75f16621d8458787ab0f52102c2068b010906)) (q (ReplayFast.packedGroup 6 0x43fa4ddc8351db607d407a8621030648e44dd4835849e3b3492188349377060c1278ecd1b2e26ec8fb5243a44e11a47075235889e3b5a913c24f1d31481614f8ecca3ef0dd476951a381e603bc805cec900f2383a4ddc1f50432085410e8ec5203226ec76f4e1d8d020a1a3e5c1851c1d159e0c08ec8855300ec765424f849e3b1410c821b1da63b7c15487cb240a2022154c24f1d8a083476480c90ace383c8c5804f1d9606641548df71db9159e8d1824f8ace093c70781850f95159e06480db050a00742b3918b23a6383a2b3c0db050a0a2c064856701b60a141228ecb051647dc76b80db050a1f2ca998ecf0102091476581f51dc613341828e1d00f23b2423584691dba3b6c2af80f51415093e127866700f23b2490a867d0d023b8c76b900b03063822805c4631daa0d9403c8ec91be213341fa80f5201610ac7698879042a08748879019133a3b7a90acee11c0e4212127c0c901b6093c1435105899a3b8a3e5c0db1c1e1f2c87890ae8f97461c770867d1dc61f2c7628219043644123e5d1871dc219f477186811dae133491392151dbe087410887caa44f383c06d8285048a42ba3e5c7cb1d91485676b85610cce07d41b281652423203c43e918ea40b032406d918b003a013c1438ecb23ef19f470e51f5841a066476451e79dba419c0cb820d1d91474e0ca8ec9041a46ee0c28ec4a3473b1410681951d91463e2b0842ea31b0dac76947cb9c1e1f2c857500b83ea0c2c266900b0ac23b7c10b8ec7203201fc3ea500b8966402c040800d1d9e10c4333919a8f97461c7708e0f01da036c12287cb204643c476b86670cfa3b8c26686891daa017497751878566383a8a9c2b11c1d441670c8ed2a1070b8419947cb843e45ac1f445678d02093c7708e0f048a0aac765424f803a462a0aec24d1d9e02041228ec5049e0c6c2b08edf043a156433394571d963b142af8edd0ac23b7c11e80290046038426a84db1db63b640ae90831c1d05761fc8069007646748cc887502ba1f2a127c24d1d9e09147658559006200a401183051dc6093c84f8edf0ac23b5c34682f989c2110a127c3051dc60be47688567049d43f626d8ede9c0f040c8c58e071dc1435e8c190af854e3b2a854c10724a50c8e0788195064540b6374870d0e223b8476886811d66466c81647cf88ae3b82024c04907ea03d425f80691116223443d924b1e2e10ac76285590ab6199c76f919b04363b3c040823f060a1f3c3fe810f124605da6ffcee10c3e37fa6f9ceb306fe36bc1bb875308c63b541fa831b1bde10ac43c910f1be5420e1548df69e430fe42154e0586d63b1203cc1a900f23b8415482af1d963b440278e0490131ec477145778f623b4a216c4551dad06a6766883500f3115c76b81a921523b8c76985771da2118c189846b1daa3b748578ecd06d201e44048ec50abe0814841880f10fa10b478b84bb1e4101e60358385041a01e400c801b211a52040b850af8e4219f485791510d7542e62318ed4a1530f842bb8ed09c0f013c7035085855e3b42841c55f0312059283ac4551db9405e18e8ee301be036c3d886151dbd253e102806506ea002c8d091b91062003c13d400b8012002c4a740f7a02e03dc04082f720d71564333843d1dae01a4908503985ee0c3c1888ecd1da609041ba8f9b84f6202c7cd50179dc6133421e8ed6924707e40fd8ec506fa3b4a2b3c67d1dc2033406480cb018a159c7078df50549159e33e82ab1dc109460919492849f040c707810b1db6032c14d8ecd049e405c143424f8206383c14d8ecd0196094476b824f050d09460838ec90206383c0bf81f90102018c0858edb01c6033406486830ac255442ac8edf0fba1f943f0886b111a3abc1828ed31dc64a6c38392270c25093e07181031c1e042c76d81071d920a6c766824f04a200c40bf80cd1b5e110c2b38edd2aa218843f1882d1245405e6d784bd097e130476c8ed71dbe15d4a945013863636bc016812720261d4ca4887810519404e016831b0d0a0a1a808c4c123ed3fe676d81051fcb113c7ecce0f1fa30ac47704fb9843a18527c8c1031da2115c7c5c2af1dc13dde44588872326529a7b7c08b011e3b6477084691db63ca622b8e0b1dad3c86333866d0e0a1c847704df580d6040c07049a986ca0df46fa8ec48deb1bd44d44f07874a06fc0da4f0583f60bf44354ebd8d823b3a432c1fb01020c0c0618fbb10ca06fc93683d31d8e0e940da4eaf81020c0c8d04ead855a3b4274dc2b31dc119ee25f84bd0982130c76b8ed91dbe3b8c0459529211a19ec7684e9985363b32747c29f1dc13a2617d83011da248d47674e7d89ae27aa73cc31d06263b34737c2951da139661ff90169c1703d410f8069097a020c7058ed11cb6396444591a103f607f40fc81f71da63b7c7628ec7024239bc6ca91fb1db939be3888ee3262a1bd49494e0b9c163b7c231906d1daa040c07a84bd08d6462c76e801b2072222c43d89b9249615647628e5d843605c2705c46320da03d425e861f09e6222c43d8e0b1371396643d89b90ab239640fd81f903ee3b4c7628ec720220df45214e599cb601a404184bd01ea21ac443846b01ea12f476e8e592071396e17b82f905f60bfc7678ecd1dc60934aa44e5988c641b2724c2451d9638761548ee09c37130c7714e0d9d960a961528ed09bf3040c7688457054a) (q (ReplayFast.packedGroup 6 0x16161028065110e000400380030076057c765880f2326460c43e866711d63b5c3468ee304ef130c18591a080933b5c13b86670cd219bc7708ecd08d6460c76e8ecb00921bac88c42778c3e087c2f98ed707ea12fc44384e7001e10ac43d888b22321c34770846b1dba07a42ad86f10f6209dc3eb8ed3010228d47638ecf0b0a0ecc0de467f9daa3b5c1fa84bf00d2022c443800f09b619fc77187cf1d9220b403581031bea48ac91983111d9a3b3c769866f03f61fa4757482d8116136c33f8ee30f9e3b2476b8ed509ce383c238882d0cce19bc766830f1d66466c143803120a920b625f8887032a1a223e7c00f00f2041c3e78e0e8cff136c76b8ed509ce003c1898df51c1e11c4237867f1d92041c3e7d22b1d3119fe390800f09b60c4c6fa8e0f097e221c6d7867f0cce1a240bf8ec500da15b48fd9541003600bc0928675292d19fe01e83f5097e01a444386c125363b3c769808103f60c0c8d087f50fc248240bf8ec521ae47ec766810f134d169e43e8ed50c42221c27c8ed700d212fc6ca83f51e2e1c1c388842b0ab63b8c3338edf0d824a6c7678ed3010207ec782882710ed13e6310888709f23b7c26091d289f33b5431084f908ae169c7078ee3007a065c3888a5289f318844438ee10e2e404427c45a78c42087c44384e700e20c8422b84491c1e3b540cb92090fc61f94416888d0b4a022c6f6822a8b4b221c2738ed9092212f427944b389c2003c1898df5011e1f3a1e8c31323950c8e076819724150aee2668069060a020415d8209047a3b4a15dc4cd060a020415d83230cde12ca191c081060a133415d8069110e1fec8bb87fd10fa003c8c7842f1d8a156486b8ecd19f605d215dc069110e1ff443e800f0cce463c2178ec50ab205c40ba82a71d9645549574277910e01a403c84631d923b540fe919e847b221c1f08ec903fa45fc19141a5861e0ccc16586e91d6610946d784db04ee3b648ce8875235621fc11e867f09ee3b3c18292d123320aec1d283d1034a3b4c76392c92b1513de17090ae847b466c1438ecf047a10b618282b884ef199c13b8e0f085a12ce86b8ecc885b365c13bc00f00f23b247b78e0b1db2136c9158df51d9a0c4c3378ee2849f12cc214421b8986086a0c3c00f05ee0bfc0c3421b83f2019444386210e1a3ddc27b41879bea3b4205dd1771f01003e41a8edb110e061c76b824f1d9a003c2608edf0436087410b82111d8a3b4c7638ec906ea02ec707817f240e0a7c8878ee10fc63af20d4d2091da902ee0c38ed720ea093c76688351db6003c2608edf043a3b4c10d8ec506ea084476482172032221c31081832a79003e41a8edb110e093c76681f504ee06a476492271c1e02ec0078ed30432085410e8ec51d8e406476f861f030210b476e855d23d61fcc0b081c50612203c4468869223213cc2d385a50da6554c3b39454885b489c70781870859003e41a8edb110e09dc9138e0f017606a476481871dae093c766806703ea0c1c061882d001e3b1410d8edf0c3e08ac22a91f51db9003e1278ecd00ce20d476d8887017607d418391a11062061c76b837504f6003c22a87d523cf060c76e40bb906a3b6c44381871dae093c766807f01763b1c1098215042e3b147698edf129e157483a4ebda412112476a41a9849e3b340d48d978536383a443c0f101ea402a13bc1871dae20d476d824f1d9a09dc70780791d92115c22584551dc23b5476e866b0c423b8c4dd81871dae20d476d824f1d9a019c0fa8d971d7a21ac44391d389e64046245858a9d7b093c76683011d79365e41a8edb1db212441fb847d09e509de6cb824f04ee3b326cbc1871dae093c7668d97202242ae76a84491d1d40468f3824f1d9a019c0fa92090fba09e4402886b00fe0024763815f04263b126cbc1871dae093c76684531d1d26ee04080831d9e1b0476c4187906a3b6c1278ecd00ce07d406e80db097e061c76282190426086c1068ed31d8e3b7c764830700fe03d48d0887b1b2e383c80887071376156c76e90ab1dc6474c3338704a3a710ac14f83f51dc2117c76a50ab906a3b6c6cb8e0f049e3b3403381871d8a083476480f5097e084c763807f03ea0864769830723421f8443d91d30cde482c003842a9377093c76681871d8a0864769830703ea084c763807f106a3b6c1068ec901ea086c76f806720221c1c25f91a110f6037406d89ba9b2f20d476d84bf030e3b141098ec700fe07d41278ecd00ce083476480f504323b4c18391a110f6086c76f80dd01b640443838df71dba156c4ddc42f2156199c3828ee2830f20d476d84bf049e3b3403381f513763b746cb8ec901ea061c2b08edf043a085c7698ec720320c1c1ba807f23421f5443d817f1c1e37de23584611dc249ec76a4187906a3b6c6cb8ec901ea12fc6fb8ed3042a3b1c8fb8181030d47de8fb88351db6365c7648df71da6087476f861f097e03d43418e0f13763b741278ecd06120c047718ecf08c210bc76a887b111613cc3608490a3ef37dc76982151d8e01fc10e8edf106a3b6c6cb8ec9097e03d41278ecd030209dca4c4df7906a3b6c6cb8ec9097e03d43418e0f13763b741278ecd060e253c3368df69b2f20d476d84bf049e3b340d4820b0422083c7078ec71dbe3b4c078856121fd26ee41a8edb097e093c766855f13763b240d4820b041e383c7638ed301e2) (ReplayFast.packedGroup 6 0x3e02090c299105e004c11e8ed1061e3b341888ed3061a3b3c0908ed706d243aa090c013047a3b4409083111da6048c06f802f0886447470c429982423b1c009823d1da20c44769830d1d9e0eac1878ecd0482001c8d582bc847b37a400982951d9a0c6c03c93d084470a5c7664013804e003c00983071d9a0a5476881ad9bea365a009c1ad00263b4c183812102ea088c70780ef01da3b44114c3e11d91088e76388871db6134476c84d51dbe170c2698ee300f207ac11184690d29088e03c8ec91d9a221c76d84d31dae19bc5ce82230a0235920d6c3071d9a048476381ad03ee080676480791b2d06b625d80131da60c1c766806702423b1c03f80070ff646843fe88b310f622040928ee3035a136426d84d11dae3b7c76d866f04020fd476a82951da20b4c7708463047a383a100c4bb085506b60908ec700fe001c25d83071d9a019c3fe8881024a3b6477184bb00fe001c03387fd1102468443d81ad0b863b7c26f8ed70cde3c820d6c4bb09020fe41fb8ed71daa112c2248e8f1c1d049625d84e109c6137476b8edf035a3b62009c3071d9a019c0908ec700fe001c100801302ea049425d84e109c613743fe8ed71dbe3b6444081ad8b86445a092c013060e3b340928123004e36bc0d686791dc2079e0078299053e3b446fa8e0e835b00bc00981ad02ea048476383071d9a048c09280270042003c070830900ce003c6d782290ea61afc0f342298afe18520d6c01302ea0484763807f000e08041838ecd00ce00bc0918125004e008400780e106121ff444082292322043c6d78edf098e3b642e181ad07563b3c35f875309020fe476b858105f1131e76380670d82079e0f38ece861336bc1848edf0996131c76b8ed905f21af46e94309801e36bc1848ed7097e3b6c26784c51db1133e38285190d7a1d4c2bf8612861315f417c4229802605d40908ec704020c1c766806700fe049409180070042009c0078daf018612ec07083091dbe133c25f84bd1dae3b642be82292a51133e00981211d8e080403f8007060e3b3403381750186009c010800f097603841848edf1db6491c082847f9da20e0e14b8e0e861313042658edb1dae042c7fc8ed082eb0084013800f01c6221c07084d71db5004e0108027001e3b8c00980e3110e038476d84d51c31004e77181211d8e08041838ecd00ce01fc003817506121fec8d0917710f60e0c2ac847f1dae19bc21880130ff111fe2be8e18870738641838ecd00ce0484763807f000e080418491a110f61fec8bb802f09523b5c337836907034a7413d43098246048426784cd09923b7c76b8ed9223a54a20bac00f06121e043c18174861304940918daf0ca21d4a183c125024636bc18383830ea6194405e42f78ff6219c93640b78d0e1a3c3a9400785ee00b400380b705090c0e007899d02be059c76f85590abe184c76e86330acd09c676d810b020a454c76840b7816e3b8c1388ed7000e0304087800f1b5e0d941a483030cce1a1438082fb2922049476286151dbe48444ce4303800e0bdc05ec02d050d02de00382f7005a1ba418583051da63b3c05b8285050e1fbc37083d5059102de00382f7005a0a141828ecf0d860bfc768830b1da61ba41388ed7000e030405e80b705ee043c016836506fa0dfc76282870cce1a441818df31c1d0c0e0c2868902be3b54887921f0fc655447654271800e36bc1388ed905523b8c18583031da50aa6017802d20861a3435e834905510c0e17b8007005a0a1401382f7001e0bfc76888f91db609c476c84d9004242440c38007018202f405b810f06ca0df4762898b02be162c407902d091651aa138c00705ee00b423c830906920c0c769837d04e20e0477183051d9e449c37087ef050d0e06017868d05f214bc809812a86070d24003802f1b5e0c2c1818ee31d9e1a3435f82a9a9220be2138c3a506120d9400380bd021e0df476282711c1e01e4764818102be201c43982a909c2137c7718edf060a06b476783b31d8d0aa617b8021004e003c7c880e084e30bdc0108027001e09c476d88f909a63b447fc80e084e302f4184800706fa3b141b2810f030a057c88787e31f0600b413893331dc509c600d802d060a3b3c16187b104e20aa2184c00705ee0c1e0168284860319f474d42fb8d0a1a2a003cecd06023b3c1838ed3105a0ecc01780270042006c1a6838106123b8c0168daf0d7e001c76f8fb90a5e4c142bf812a800f3b341808ecf06123b8c3608ed9060e3b4c41683b31d8e0e9417d8ed1001e009c17b83811bea383c01090911d921f5c76d80c1021e170c0d6881510361f84440848108fe001c1fc906d1dae111c1918edc905b3b3417d8ed1001e009c17b8381060e3b4c01080e106023b3c016832d224d0e060108ecd0fae3b6c1808ecf05f63b441838ed306123b8c05b82f7021e003c6d784e31dbe20b41ef83e106ca0d2476486bf0c3e52541c0953f1d8920b61848ee309ba3b642708ed707f2138c76f83011d9e0c1c76980c1021e0e941d98ec70b8606b440d888109011f5e1848ee3001e135c74447d19daa11247e8447d8986139c76c84910b4a0fdc23e47cf861215843378f9a8b0b130c26684c91db63b5c76c808b11f100461028065110e05fc2c287b10fba1f843e888051b3a057c2ac8009002209dc7718d991dae12fc4758eaf0cce379a3d8c8872415)))) (q (q (ReplayFast.packedGroup 6 0x1ff476c8edf10fa0fe42b08428821b004c76280c31d9a0db4768816101863b3405b8ed7024a3b4c086821b9bde0e0a086ced1024a3b4c8d181a91dc6004c76281ff00fe02dc76b8007021e0084013800f237215642b0855f1dbe3b74271909f253639f436e861321ca0434318846b0e6104960b091a303523b8c0618ecd00263b140ff807f016e3b5c03280070042009c007821b0fea43fc43f85590ac23b7c0928223a8ae038210dc0b71dae0084013800f097612fc0708edb020a0e0a0b0d1a303523b8c0618ecd00260674a688ec5016e3b5c00780df063e0c647698ecf06ea058426584bf1dbe3b6c30a91c90a5e46fa0d4c0c31d9a39bc11180df016e3b5c0618ecd0cde004c762800f061a0c447678ed3048240e41ba87cf0ab2157c0d48edf1dba221c10d4223816e3b5c0618ecd0cde004c762822306da04ea111c0131d8a030c766836d035302dc76b84cd00263b140ff800700fe01943fe887d0ff645dc0618ecd0cde0e0209dc0b71dae004c762810f0042009c00780e3110e038476d84d509a23b7c3ff8ed8818700b4061813b2346395c768413b833a030c09d80131d8a06a418a831b1d9e3b4c1b581608353030c05e413b816e3b5c0098021004e00b400784bb099a132c7718edf063a0a340708349025704ac29794568187067405b8ed700260084013802d001e04ec18d81a901863b441428365069204ac29781210976132c07094571dbd04860098ec503fe01fc003810f0faa0ab40c0900a818700b48f1807f00263b140ff800702760c6c0d48065016e3b5c0908edb097e030c88789a9045104860ce813b063606a403f80b71dae004c76280070042009c007810b254e0f440708edf024212eca4c846907c2262a0d4c667016e3b5c0098ec5021e0084013802d001e038c44391a301c23b6c76884d509a2478c76f8ed906ca1ffa09dc013033a5344016813b234606a209dc013033a5344016813b03533b448f18349071104ee0098ec51da604ec770867d1dc608f405b8ed7099a07fc003807f021e46e42ac90170abe3b742b08edf005a058476781a9074a0b2416586e12b0202dc76b84cd00263b140ff807f00ca001c00783270e22086e309862f1db506a60098ec500fe07fc00380650fd505860098ec500fe07fc003806505ed04ee769819d016e3b5c0098021004e003c34e8121063a04ec25d84bf04e2038209dc013016e067434e8121063a05d476281ff00fe3b5c0328007021e030c887823d133a3b7c2718302824353443aa86910e9a04aa05cc01306da3b1205bc0b700263b14090813b1c1e02e405b8365005a1a048f182bd1dc104ee05b80131d8a463405c8021004e003c21d84571f223b840708311063637ec76840bf80263b140108027001e0a6205cc0131d8a043c01782230886156409d8edb089a11447079067043602fc05c816122f606a210dc22302763b6c2288e0f0026113c7708ec50042009c007821b1dbe081c11a80e301de0384768830f2409086e09d8edb044602dc0098ec50042009c007821b1da20a66953810b1da648ac1ba8ecc843704ec76d84511fc904ee01782230886004c7628021004e139c443829f1dbe15ac09d8e0f20ce086c05f81f9040a3b2476990911da23f642248ed524121f94446829909ea122c2c5849085331c1c388929b1dc5086e017822308860a7c76f856b002604ec7079067110e15647628007021e058411a9037221e3b643f18299241242ac766413b805e088c221829f1dbe15ac76e855900263b14003810f00f2115c225813b1d923b8476a81f90c42086c0b08ee3101e12cc4468ed109f2169214fc88709ce00bc11184430a5e15640098ec500ca001c08785f3040e130411a8e0f00f2115c22a813b1d923b8476e858703d21fcc7bb91190c3a1df40e786a514c508d60178223088615640098ec5000e043c14f8161046a1fca14fc0132375088e05b836500263b1401680df051a04861b68ecc816f004c7628065000e043c05b84bb09be136426984e11dbe3b6476d8ee3040e020c44387fd237222342ae8edd088e114c76a8ee10e1a2e2205bc013016e443c3f1829f1c1e088c76681211da20aa483384531fa10aa68d192090fa106a6226844503510a666d784c305523b8a090c02d001e048418785850531088e14f8e0f016e443c3f1829704463b4405c8120853f02dc407888d00f2114422584551d923b6c76a8edd0c4216942d38ed1024212cc70d422380260a7c7708453089206a683381a8816f004c76282f91da60c1c05f81f902423b2476880791c1e088c18d80b6860f004c762810f02be04ec3e542f980263b140878021040a3cd40af85590276383c833817f089a114c7648edb1dc219ec09082bd85623b4209dc07908aa479c764412180263b140328007021e00bc15e8313061e0c441868ee31d9a3b4c7678205010204848d088871db611342278ee10cd63e048bb8451101a383c833813a85a7202c7c042bd80263b14003810f0042009c00780e11bea038c0838e0f1d9205fc0fc815f0faa08d68878001130502de0138021001e03840098ec5005a36bc10381f903fe3b7c7648ec7046a049c05b828685333b8c3468286847b004c7024121a32620c40b3927f1f01004e00981211cf23b8a090c013047a3b44188830d061e3b4c7678ecd053220bc090866706d2) (q (ReplayFast.packedGroup 6 0xc447668081048208b476980671d8a07ec22883751db609ec443883104ed003608781291da2396c07b8ec508d23b6c03c8ec9110e382425f81f90306157c086800d141504360c1810c825301e47648f6f025604a4771412b88d23b6c03c8ec9001e12cc0938ed71c163b62094c4631daa11a476d80791d92115c76b80491c163b7c33f8ed881ef37c409280f71da2118c09581291dbe15f433f412b80f23b247948ed8825303dc76880791d923dbc00781271dc6115c07b8ed108c63b5403c80491d91049e26e83131be90496003800f02e10486764800f03fa07dc76f8ec709b61bd430640f781ee043e22b8ed681ef42e42358a431cb601e47648edd1c163b641fa84bf110e06640868ec501ee0a3a086c1f90abe093a07bc00700d6022c02782450066101403c8ec9001e36bcaaf84071da64aa4944953302ee07ec33e80f71d9d030e25f926e817f01e476484bf09ba138c76c8edf1c1637fa05ed0d7017a137c6d78ed1017e110c2ac857d0aea3b1483382a90fba2014144828706ca0c6c0b282051da502fe443803107e60fec2018ed51db212f46a78ee30e22222205ec4531dc2435c15e40b9832a03b41b28063000e003c05c8ed1061e21942c280bb9dc60acc1538ee11d9619f48c140b986424b7205bc923045502d601d83231d920a8c0838ed080ef0c7433e8ee480cb0c3c142837d1d8a06140328ed7050e199c00783011dc6161434480ed045101961878e1d1dc2381c8c3401382160f42005ce0f00260194007800b0626491a032c08b011e3b6477084c52469004e0378e98801737a47684007805e02dc76b80c31d8e001c25d84cb098a12fc76f8ed91db6122428392ce800f030c76380131d8a001c0878021004e003c0058edf017a02d405d8ee31376138c07080651db6411c92a81051d923b44707817f13c9019605d8ee300ee3b340058edf0042009c0328ec900f2423423f4065816a02ec77189bb00163b7c05c80bd00ee3b3405b8ed700263b140328007021e07e434187f32342383c0c1887b021902ee0058edf016a02e405e80c31d8e02dc76b80131d8a006c01080bb1da2495476d80bf1d921a0c88d8e0e817f02d40058edf01763b4405e80131d8a01dc76680b9000e02dc76b866f129e380a05dc077148502d605e80771d9a02dc76b80131d8a001c05a81211dc619bc4a78ed3062239ba05ac0df017a01dc766800b1dbe02dc76b80131d8a043c05a888723463b6c76880bf06260c340b38ee31d9e203433780ba824302f403b8ecd00263b14003810f063e0c647698ecf040a0dd491f40bd80163b7c05b8ed700263b1400785590abe3b7405e888701723b6c06f89ea817b004c76280771d9a02f40fc8200817b004c76280771d9a0db405b8ed700263b142af8edd0ab2002c76f8007021e02f477189bb0276159c3ea40bd817a01dc76680b71dae004c7628065000e19bc09091a110f620c41c0412180163b7c0108027001e020c76c84db044502f60058edf001e037c30a407780ee02f418a8ecf0102001c1878ed12346004c762831b1da608148359016817b002c76f8077062a3b3c0408007061e3b448d180131d8a0c6c769820501be043c00780bd1d9204842ac8614817b01dc0098ec501be002c76f80b71dae02f42ac8160817b01dc1878ed12346004c762831b1da6081418a8ecf0102001c087802d23720d94144407780ee02dc76b80131d8a043c01681291c1e02f4333842f10f2443c1428365030a058a03bc07700163b7c05b8ed700263b14003802d0ab2157c76e812702b204a4707817f1d9218cc0958ed9024a4662093c1271c1e04a60618ec7025200bc00d8021004e00b46d78285050e525c33b9214824f02dc76b80131d8a157c76e855900ee002c76f80b9000e043c01681270fee07e476486330c1505862af90e51db904ee27190e48257136c87b412780163b7c017800f0106000476c920b09b612243f2860d09162234914407780163b7c05c80b71dae004c7628021004e003c76d880309aa3b2407081f9020a383c0bf80770ab2157c4f58edc80ef02dc76b800700ed02e60108027001e038c44380e109aa3b6a005c02d00163b3405c831b024e0d94142412780163b3405c831b00263b1410380b71dae15840618ec70252049c003810f005a36bc4ce880f10fa04ac8dc8081010600347678ed90862199c14686c306fe1d4a095c02d025502e60058ecd005a3b4c11e80b923463b44187812b82760496333828681733b4c05b8ed7021e004c762823d040e158400391b913762022005c0b9052a3b4405b8ed7024a3b8c337812b00263b141038561000e043c09d800b237104ae05b8ed700263b14087830d06223b3c769837505a62672092c2951da2004c7628207016e3b5c2b08007021e0c4c0ba89bb237204941ba8e031d91049614a8ed1062605d40098ec5040e02dc76b8561000e043c090c1810fe504366fb8edc818702dc76b80131d8a0194003807f03fe06a4768810d2346199c06192131dbd030e0928ed303523b440b080c31d9a02dc76b821b024a3b4c01381a91da20584010800f234608d40708013033a00bc00d812106ca0f7c1a6812a824306a476891a3024104960d481251da106a60d48ee301863b34013800f062605d40d6823583523b8c0098ec503fe01fc05b8ed700ca001c25d84dd09c6) (ReplayFast.packedGroup 6 0x13042618edf1dc61a3405e400b801a12fc26684cb1db63b8c0058ede8013091402880cb001a383c14380091da20ac477090230cfa441476b400980a2032c007810b0b0a3b6c77184bf0d1a3b5a003c051019609141438783018e03140068e0f000e36bc1bb8e59055a3b540328ed08003014406380c5001a383c0038daf000201a4766800306ee0dfc15682a71da23b2c12280b700ca3b52001c0791d8a014407180cb001a383c142828b22da3b2c15182ab1da23b8408581070d023b6c7648ed702ba1a0a000c0791d8a0144071800d1c1e018c769820500123b440838ec902fe000476683750526000c765400180123b440008ed3001a383c8b58ecb0076014403c8ec5020e3b240bf810b1db6081407180632a663b3c75787e10f610026000800d1c1e0a8c14b80091d960914766400980a2032c0068e0f052e0a1476640019da602d47668011001200041b280791d8a081402880e3001a383c0338ed1020e3b240bf9189241500461b280791d8a081402880e3001a383c031886b2342209c8c9801100f23b14102805101c600347078063000e003c76d904702163b2476892070fda3b1c7838bf68023003470780111d5902de1228e58802301440068e0f00f23b141b2810700223b22001c0b710d61f543ee8003241502de02880791d8a038c0068e0f01020024767815f243e443c76a87e3241102d603c8275070901e603c8125016e0d9405a886100a202fc0838ec9021600347078daf21ae0df41bd89231da602e41d283d306163b8c34682fb0cfa15a423a40b9801a383c02880bf020e3b2405b837d1da602e476790d705020cb4a5a40b7801e001c0b740b5817e04940068e0f1b5e01a476690d70f0202d476e856922c2478c02880bf02163b6c0838ec9024a02d476e856d1dbe187c0348ecd104e038c0068e0f032a02da05ac12500a2003470780bf00d23b3486b87810fba041c76480e3018e03140038daf032e02d49048ecb1daa45ac122837b1cb102fe0338ed080a30144033c00d1bd101460068e0f1da20144770806700d23b3434090d680ef1b9c41e406780ce003c03b8ecf011202fa03bc00d1c1e3a6415a80c300ce0144770800f1d6601dc36640f7861a420a061c067001e022c05fd22b00f1019e76b80c300f203dc19787ad00a2019c25d80df01b2034c770800f146e19f4771810d1db6491c76f80bf1d920f842bb40bf801a383c07681950d1202fa086c0f700a23b840068e0f034a3b7c15d84f71d9d03de0068e0f00d23b34857952722d5030e02880df1dc2003470780c306661c9c3928f23054e09ac76540c3801a383c06182e9215d030e0068e0f1b5e045c3d78ec907c60a9c14d8ed31d963b34170916b01723b3a05fc45b1da9019e03380799d9a01a60068d9680cf199c00690d71c1d0146006918680934584143400d80d2199c03c800d00a23b42006c07900923b8c0068ee1011e01ac00780671db6135c6fe406780f201a433380671dae0124771800d1dc2023c035800f097e03dc18e80e109ba02fc76c888b07f21fa203cc00d1dc2040c8424069801a3b8404780691d9a01e406580cd03cd01e60338ed7001a3b840348ecd0cda0124771808f00f23b24035800f018603dc76880130626049c76d80e11db212fc27183f91dbe10ac873911881ef3b340068dea8187019c76b800d1dc201a4766866d00923b8c047807900d6003c0288ed10e2e3b6c26b80e1063e0fa2028c0671dae0124771800d1dc2023c03c8ec900d6003c0098313024e3b6c0708ed9110e12fc27183f91dbe10ac30f887b111613cc8368051231501a60248ee3001a39246a74067801a012477184b31f163b42024c00d1dc2023c0358007009219ac3348ecd1dae114476d888709861c340338ecb009e091401983f307f6100c76a88891db1019e0068ee1009219a476b8df9001a3b8402486691dae114476d866b1d9a023c03c8ec9001e112c22a8ed51dba188423e84d924560a92024c00d1dc2012414e8ecc809303dc0e780671dae13340248edb08ba3b541fa842b10fa01a403c8ec923363b3c182810d12461ff48d18ed12306030a086c00d1dc24acc9548e0c81ef019c76b84cd001a3b840248edb08ba3b541fa842b10f601a4374808f00f23b240358007001e1a5407b804f048a00cc32986911e661e0c762916b2a6645b40fc8ed11d9e3b4c8d18eae81ef00347708ecb1c0e0a92061c00d1dc2012476d845d1d96019c76b84cd1daa0fd4215887523560414047800f1d9e383411f922b061e140c19982cb085901260868edd00ce3b5c0068ee1055e3b44386888700f23b242308ed50186012443d8edf111619fc07b410d821a073c0338ed7001a3b843868887099a01a404780791d923654445888d10f610ac21783f90ab2156c2af8ed91dbe3b1409084db030e1ff2086c0671dae003477082af1da2040c3868887099a1ba404780791d92003c34a922b021a3b542308edd1b2a222c43d842b085e0fe42ad90fd1db104360338ed70dd2003434a8ee1011e003c1578ed1020648ac386888700f23b24061804910f63b7c44584db01ef2e2476c406780ce10ec033800d1dc2134c76d870d00f23b2426f8edf0c3e03dc6bd845503d103de033800d09a61b74374935e80cf00347709085001a3b84047818700f23b24035800f020648cc6fa922b1d9e))) (q (ReplayFast.packedGroup 6 0x1eec3ca429987863c348ac429381f6014c056428f8f823ff2146c69b0d2e1ba495842858c4e4bec2e2427b8ba217e489e85c684ef0a744e9427593a60a6c1488e8680ef1cfc03b427180620b2418c903e849f00b400d826c84831ab436a86eb24ca4ad211ec6e105860bca11ac4ed0e3108b637187c121a508ae3e088708353050c0d442298dba558cab5858b2051088e37b8a7c84371f0c372832f0e61085e37d8e9e840f103450e42018842384a0fbc7a70971079ea9287cc835f0cf41ae8f6104ce05ac01941a984ce3e320cbc5e102663a920bfc17f026604d45ad417f971a04c4629417782ee2e140988c4a82ef04cc09a8b52801b38ac00685a10b46349a0afd5ab2b6104ee2fa942282071e941f540a5873a3182006ce2b001a355a007c50721d90036715859f1a55002e1c280a5001e002c01d813b02be0c3c081918b003a0a1c3c18389068a05dc0dd820b0019057e09d838507d2082c0bb820122c904ee1c2834907121e0c09d8f1502bd04ee1a483890f06003c052800b00760e14a6781a9035e05fa005c197001e029409d91f102c2533c0f385bd0ec2081c0d4898b0016444c11d81b7020e49840fb4207832e003c0f3813b23e216f43b0808b070a01bc0b094cf2ad211841fe841f0016525c0bf41ff83fe3cc40c78e4c83ff05ec0c28e36835b06b485b870f214106b638687112149065e0078f61035a0d141a481770376082c006800a801f02940458161299e0e1408d81ff032e3c540ec81df07da04943d287a3259e003c3c28f61148a3dac8b083450b16100ca63814500b60164103400f832e076405281ff1e2a0fb409283e90f461e940ef81e1027647c42de8145001d06966a585fd1ac9065e08d8197070905d66a68d66814b029408d81a5014a046c1c28175032f06ec1a283890f06057a0bac0a503fe04ec1c281bf03b2077c1f483ed061e1e943e192cf032e007401a8059050e1e0c1c48177019207d419982cb05e640a421e941b02ea40841598e70840f11346e54197814a07641f687a30f4a0fa40ef81e10276003e1c2830f02c2533c103800f0192065a103c08b00de28dc3c18281292e4054201869104de1b0417941ff809a07fc0d481d922360fa20ffc11b034b1f1478a9342814b0e140528f1503fe05dc10081b8814b02940d281a9870a06a41f4810302be462c3c1801b201e06ea0d4c20b2b0906960528385299e0694006c3ed23820032052d4cf070a06a40cb800b83ce04ec8f8838500de0584a6780dd041645541f687a30f4e1f0c0fb800b03760d147d48f61049a16f4963841f0aa9002e3d3808b070a01bc0b0800d1fd615542de800b1ec210d42c580a5291107de0178349292212247e285bc83cf1f1496c8f15299e0e140db834907121e0c0bf41a9827606b40d481e71e2a07fc0fb81b683ff1f1496c41e782c206a42a981ad027647c41b281e7283607fc0fa820b040e061e0c38b2b161e164458d42079d7e3f4c8568f7b203a0444076919483ff0e140ff834504033ea41c48315049a1e0c14341ff835a45940fbc02f06920e243c18a3083cf085c91041a9835206b60b087851ec2161c1a28349042e45920d4c49f027606a42c584748353127c25184a5094e04ec0d481ad07121e0ca948474835b1d141a28349022e07cc0dd41a9a99e0e141f481a58416065e0bf8783071205de1a28d6882770e14a67813b07121e0c0bb820b02fd061e0c3942f160d061e2ce92d683072bcc57c859d160105fe8cd8fa922ca00b401782871a9e037c82a4177a99e0e141f4830f23360fb43d287c3000e104209dc69d01160e140378161299e1d1419e8347068a0d248b281bb01b6032406e81f5042e082c0df8f1507d20fb43d287a70f7e0a1c70e800f0cfa51ec165813b2912122401a80a509163c6c99a91df0b7a0494a0d81751e16239c738417593922864712413b87da1f0c3df87a70f4a3c5400f83fd231604ec81f851a827755f4165819d08f211bc315858f0b7a155436381df056a04ec0bb8195030238447238e451caa05d4726417782ee38547368e751cce39a40bac04302e905de6d1803d030a3b9c7c78f971f1205d624a830b234905960b28f93030a39c20b2c1950302394209dd41b20ba059409d8b3702cf0e7c5654165958a0e7c595413ba78a04ec3a184ed219a2af4571870b1bc104ee89085c90275058e889861282c31d243a8838882bf466c7d481bb037200b40aec0db050d05664428c54827731ac1ce8b2282571d7c3bf87bf23e245449b5838907d63acca4594b2825356641f541278da21a7c324871913f21972092ce4f1ba904861e486db16f9043e1e486db0126178c95f410d8836556a061c7c31e45030623c84e8817f1ba480d40bd8dc2567c17786e913f502ee1e08c328173147c20685df0a7902de10e8612816b1b8416186ca80f3099c0a4836080d31c542f085dd1a75019e9ef8d331a7501963ad946c80af1b9c8f040518e9e1d1c1c3403b9c5a06240cd8e2880230c7c847400f9d3a0cca006c7a703e5002e25084708013015ca5440078e0a137436540038dbe1fba000c00d1c1e3a64000800d1c1e000c76982fd061602ec7684003800203040068e0f0006001c857400180163b440068e0f052e3b340058ed10002003470780091bbd002e0008051001a383c0858edb1d32002c76b800d1c1e) (q (ReplayFast.packedGroup 6 0x414449b886a90df3ffcabd486b845a02ba434c751250516de79f85b70e924a0a433c5bd028e0e6a432c07100d651823d1c1470f45218605486e705e914f636b853c90b31b5c324904890a301c4037806d0ace3daa426c147293e55a241ac5b30b760e6a0c8c5b703220e6a418c021002e4ca40a6482f80d64604148882d852a39ea414c6e51e45209e1b583691f5d206e2f28e4a902b179431d47e18fc2419226dc64d09b52046324869f0cb9203e2f2898c901b4e545df83c916ad202e1e083c3168d1d563a7874b0ea21a5ca058754901311e486047a9978a0f245af47a38bda155a2a3c761023a151c1d9458d91463ada0e5c1cb0b190ef63d487a30e55072e1de81cb03823bd23f4cc570fd2318a403c3bf17b5200e6bc8d5d117e35023fdd45703d11f7e3c285890fbe1d440894413900e21bc20947dd8eb21d6c6a043838b6a17942ab4187a18a1552089d3fb29a500360068186813b0cf41c4403f807e044a027c09d2a5e0dec027918b019643c40628d9b048a01aca9b835f02320e0c3fd4405880a4052021ceed0086200c777409daa5e013c8c580cb21e21e0c06480c52546366c122806b0fba09bc19e835f0712046c019802b03c202747d491648fbb54bc027918b019643c48e0925d2546366c122806b04de0cf48aa87dd005607bc402c7a707e1200e24a8fc88fbb54bc027918b019643c43c180c51b36091432887dc8fff1b9c00747fd848a4ab23fdc11923be05c23fcc645042218ea3fbc0b509ba37923fac3c3077e2d723f9cd770bfa356a3f6c6e10cb20b0436347eb8586485a3f4c60118b11f963b088108fc70db44cd47e186da3ef23eec06b009a564a3ebc3bf16791f569ab85e10bbe2e0a3e8cc0f182a53bc60947cf82fe2a7409c8aca8e233d7c7b387111ec507260e495528f971f2c3e78ae10b262b523e7c5950b4232da3e5cad3193e166c65545fb859e00020e3c0db0192086410685fa8227044c0e3929883d706f40f547c7a95607aa2a1c5df081a150c10347b18e961d3c34944b5896a38c425747958f2a347436d8c0e8f2b1b6436b8bee8e7f13747e0473b8ede17e43db47278442167c41047198eb21b44a1d471790b2229c1d6873b21a11a3634688ee8e2b13b438e470f8dee198a386c59d122d1bee881826e82ef05dc5a946f5a91200cc32c8a4a8d8718246e142ed810a0bb235fc2b52ad51af638187ee8d4b06648ac46a1a276550a181c1a30bae0c0a139c0d129121e141398dc482ef05dc582813915851a3e29384988d1b224448b468b8d16569c099813118a91a2e5878a9f02722b32344c1cb11051a162ec8b548d07432c853467f8da2311233dc5a119ed19e66bf859f1a8d19be57d86d115fd0d667f083588cdb4b8c1df83c716ed19ae1e383c3185d19a65b88b5516e20f0c619464f8a4618042b14633879a452a251c6d70945118608484608c631dc49b641158ec20452317c6d12ac916162f08584897f179425f449f8f8a127a03bc5e700ed18b617193ce8c4317aca1f461d810a48ba30dc32f2a41183e37294a48adb179c2b6460d8f7a4b02149c1e30525181636e95628427149cabb41bd842606f2015c02b11e517261a49494871f138c1c7449b8dae126a079c0f30fd9171e36b94108b4f2c449e445a58b1e388a2c2c3c71cbd16063b18a448aff179c93a457d8c2e50722bbc5d323c915d61a3939a8adb1f14793456b81f620a21d9c059229d02761d980c9019652aca5e811b0139159e3a492a08ac317942db87bd0c75157e0a2813f228115763e089fe87e71efc1f9446988d2118c315428b86360a2a22ec6490d42164c22e453d8bb610342ce958e8a33188c2e2850d89ce11e46d344f98bb618b227bc32109ce1c7227ac5fd29d913ce372860489b7192432787c689a717f41e691b486471b9419783232949117622e8a66899f11dc942847482af14740ab816082c708440b142358da608d2266c77d0f2d131e3df88d4898b1a7c375930b261913063ad8ea4897f16dc2a844bd8f8a17a452c8f14896726443c644a78bae068c9f944a58bd244ca251c5df26e9065e3ad8196894310f43c085270b05127e2f495b889031bac23fc649282511f61e486d511c5118626b8010885710ac24c445da63a1972115c761045511563e085e70a19114611c86448897197c42883f8888f07f40fd890a888b0f2404985e321aa0b7a221c25b04ba31da120c325048110c636d80ea86331b2c36283190e0910be9398718824f1bac093442d8bd6153a215c63b0c1e18fa214c589023251a2203c6eb25da53cc33943f986720efc1ac43f787120e2c18d804887e7518c1ae43d38dd60c521e8c6df21c10eae07e81aa870750d40194381aa661b1a1bfc6d1181d0dde30d930c86eb1b6413188c3109a4e7c32f43278b2202e2191c26b04de1b948fc431f871a4a5213bc3a30d5e0e6456d427584ee09d218ac71b11ae432c3dc430d8a2a1912184c56d2a810c1e6da89f702d641ba181d157121e2164453943d07590c061e483c317c50bf63ad8fe685f73aac2478ea880873bb47df4041806e01040218e7e85f30074016814c85ef050c09e914085a7265c169813302722b22169cb0b0262314215ec0fb01610aee2c5846f09a21222158c1ef00a607b2155c05900aa07c2154c11f264d0a963708ff085470cf480a9442853f) (ReplayFast.packedGroup 6 0x24dc941498d8346175c47e8857239921462f38850897b08dc91e84bd093d172e2f785ca93131c0438180e093071c0480084d90fdd25ce02a826e92db1d648fe49698ec217b47fe4963881604b47ab495d8a4e24a233ac67d0cea564248cc1b111d5010e7e78fc3091a3f2a010c043030a008448c848d092a3882063c0c703e1255e76081851fa9253e2fa9144929313dc31549438ba24cf249ec05d00e924de0a3949e8a8f06dc455824f1f1902c607e80b0802f005c2a34187802e061a3efc0170fbd044e00b81128deb005c37a43b3802e0eca139c01704e5157e00b855e88c3005c23044bd802e12f218fc017063d06be00b81ae8553005c154492f802e4502494c017288d0bde00b82f6860f005c18342a3802e0a8a10bc017042d002600b80089247005c72c4013802e004a008c0170021247600b949681f3005c07c48f9802e4ee2479c01727b923ae00b94e891c3005ca6448d7802e52a21ebc01707ad22ce00b94829147005ca46450f802e143a446c017290d222e00b948889f7005c27d4889802e4b521a6c0170699221e00b93cc910b005c502402b802e00aa18bc017062d220600b90909073005c41c482b802e20aa43fc017213d21f600b92a690f7005c89640e1802e038243cc017219d00ce00b803290ef005c8624873802e431a434c7630459219ea59838890a31b9c791483584a23792418c7631ff920be324877528a520a600b80a91e3618ac274919703e11cd6355879f081a1f24399873523de4a923f1c6e71fe114f62ef840d0a7a1ccc39a91ef14391f2625192de866b0cd49f845cb815213a40f884790b951c9632894da8e4717bca844581918a1cdc32f4531825a51121cdc02d0a610e4e2f98b98871b0b0c9c680b485f71d4c128c01707190646103931d017103564708234818f532c0f9406d802e050ca47406b8f824d7201cc11902e10096128817080430bec70f4017804a005c01080390b760fca01cc5810049008601280390be626bc5174017804a005c8a88a391069005e00b80250f7e206401040238d3e541a010c9cf072e252200bc02501aa031c036806b002e008c3e4802103220e4c01d8125028e08ec2f282a504d90e4e3e485b9004906463e480250b72156401281911426255a0c8c02521ea1a743df913f0ef600843e482570bca3c8c36787250e4500863e48559004a1efc01080170736064489f83930e9208dc0a592828f9300943e48581906a16023e4c025149e00943df8021002e16ec89f83930e9608dc0a6835e8e4700943df896312ba541c4b44581a2a247a21c9c0250f7e44fc3a5915123d200943df835f10d21eb42f2883084d3394c0ca8f9481b31f8ca9d8f9c81af06140c08e72815b147c26040718dbe179c792406f8f8a46a2012c06f12da0094391406f905e0096038806f00da159c51d8581004a291c1d18948804b0354056807101b228ec036806f0ace1604309838507964554096802512ae031c035826912da035c2fe85ed04760592134c06d00e201bc1c283cb1f6202b44ab85970bfa0e8c48586a912c5035e4338a2880e302b41cd91e901b203543088850804b02b406b8025072629841cd4025804a01c4134802500e21c8e1cb887880e31f347d887250d75009606b8761015a0364063807100de01b40358025002e008c751827504da1c941748117213a0e143e4841b0a363dfc39147c980da01bc0358ea301ae1d8413a8017004609b4174909d070a045c05680d901aa4f0c3098a2f02ca09a2392c7c3002e008c440882904d9035e0568725018e035406b823a8e4b02b439280d70042005c1cd814d0b7a45543e44869802e008c434486b854e0a6c81848699e460fc4174826c8e4b035c01080170e4a053442891e906be01c4036893c8e4b02b485a45a58786129a06bc0d7043e02b44ab886910e6250c2d2887710d61c9243bc7670bb201bc036839912ca42c443c4873874621a2435c5f310a228ba434ca2912da02b44ab806f00da0e5c1ce89ef137a159c1c28a3b22aa0f2c2c0812d10cf22fc523482f873221e2391c72304d1035e06b887e90271b8c06147c980da01ac09282698e4a25b206bc0ad12ae01bc036806b01ae45548d3812d070a1e141e58867024a252445f894281af005c01081510e4621ea056c7c510e609a419780ad1052220441740ad8a261b94115832f01ae03540638021002e17a42f3814d015a51c4191863522aa3fec3f583de8e4b0e644974269804209a443985130bce1794a388635002e17a40a6881301aa53f400b802304da0d8c48e8989039509a6439826923d221cc3e2801700461d8c791822d04da1f24392882e90cb21a41b047c98a2601c40358025002e1f244324269802e008c4c7806f00d6005c011826910d621dc13a80170042052c011826900de01ac392898910fa25cc441ce2f05363d1243ec761022e203a43bc017004609a4417486b8042005c11b880f02a2220c435487390fe21cc06b80c7002e008c43e833310ed21f64418021002e1b8441e85e50bd2053443e91551101220e037806d14812206011801704dd21fe439887890fb20bc037806d00d6008400b8879070a1f341f0814b131621ee4b6839f125121e64f783a3125d21de136882f905e0a6c8c048758a3e1592439c399072e25b2438c5bb22a1075e46480931046075a435c0c7002e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x164e2c98c490b2e3132432c3bb270222aa1c1c3831bd609944324c0198022a2270ac5dd0bc22c1a709c5d71639384654b85971525383e55f859d158934d6451835c99f333e42768d34833f067c1d84e0da2da54cc6cf493d8c56235c02b484d9162051c49e884c9293252443047cf8f9e05fc5864e0b8e9630d421a88a2969717845a54c018bae2b0a0d4c7ab035114f62ce853c8c9f1dc43274375878a0dd22d4c76f098910ae2d4842a894b1f142524811878230023eec6d1102118863ab87dc8a5314a431045198ba214620cfc07f033d38263ac88e29c0f177497442858ba20a12090c5e302410a8e3b182a29bb30cf46ec4e058566560a701c6ad261514de370853691e74f2c4794dffaa3e53940b94dfd87862cea21fc7810e9e10fc4514dfb87fe37e602d84229bef1e0421e85270b5651a26f9cdeb103924a63b185272482084c0a08928887f10fc34d4b9b8ba217745cd4df18b1e19140064ca199421764a254d99a83234d242dc85b1b3137be2d18ad49bd7107c20b89eb10ee55122abc54f1bd6155a6f6c43d0f02149c2148f569bd714a44f54c3987820f1461c4de988e611b4082918a9bcf4a8c0ed4de1a9563c526efc2370bd2414408d81ee900f201c5dc83c11859201e1e288069bab139c02b4dd38f3e41fa5efcdd316e60f245ef4dd387820f0c5a14dcb95620f045754d51a89a3542522c5ed1489371659285dd153124de2da89369b87087475c4db585ce3fda697c39907462b7a295c1732a3e14ac94144a78a46180425344a18b5612823aac763011e1a743aa843711452ed621c846c9697177c5474b39976a2ce41e08b4a9a2334442ce85a315a5316662c8d2f194531662ce8597193d30f661e8b4f0bbe2d3261ec5e10bc630f22c9c59d0b2631626d7c39f27a526361e1898c9b4f16ac7ab47b18ea21d2c7cf87b09b47107c02c8556948f4cdc5234d2f8b2632ba684c7450ea90b3679c8ef7059a3f6a2eacd0919f21754697476d8ed21db2688cad90b42328a0d2c1a50bf24bfa522c147286d26ee4dd8a451a212f86371850920b217ac20d9073097254a48e34b7596ea2d141e18be096eb0f241e08b749b3b33142ce8ca69b33051c4268d9786be107c20b88a29b2b4f9c62685df187d35a6017852d28d130d63a8834328d12fc61ae83630286228a5dfcbf1186a0f045df4d27914601b41af4c959a4e17742f18c949acf0e644cd4d578732353e1d18ad294f729ec5684d3386ba0d7c1278dd699c333842cd8ae890e74fa44394d298e5a09da5dac3c907862ed2693cb610bb62d9a68ec3cb249d266e4cd8c8f0bc62d8a4cdc5e10bbe2d8237fc6ff133634d24cfd297133d1db63b5876d196533ee2ea85db1ac92e165c282ee8fcb03ec17846098dce1f92215c609085525763b0895c99ef27ac1af4c6397aa0f245b64b718bc22dc251eca3d18d10d661e3835898030f241e28b4a97e30efc1e28bde8afb15f45f885d31801315e08e814c9867015402c81f28d0b1a145a785dd189930be3a783f68e1317743844c138b6a12f25fbcd291a72168c586487d87da18fc43e8644978b2f141c24bef81b62f6e0648332978b3cb41f641678746059a361c513043516a629385a90d852e368cd8d4f0d8d2e26143805094a70f745294b85a6b20bc25c1ce35011e1a74230ceb10436118496d44ff8a2213fc070499f933e012c23b4b7d881a0bf25bbc04f08e52dc61e3813909812d7e2d18597162d22ce20b88b296af1b5c83c4b478062007c1364b3da9660e12579d3150709298600d80ae94b335646ba8a251a791cb639686af07461aa63548b2c947746d451d8a47a71e358a522c5df1a6928ee99b91b4933b0e7c63648f9873e316a12ac2550d911cb651d8783133a1a7452283d526b6291c57988f914b206c439648f9811e1a747588ffb14c223e2579c7c30e55291e4ce9393148d2b8e19e87cd2a4e0e1a530c3dd25b529660a782f90f9a079c1364a53845e0fb2522ca451339293e066918a8e5b1f0c047869d0dba260c37b887b0e59291e3c1869d0451291634e87832ad61bdc5088eb121b1290ea0d83a10fd1290606480cd0c211cae36e86f70e5505a63c1838707120a0c0b48ef0947745543578a3987460e7c5634a37850221da51ac76110ee2472519c5030a2e0382517ca33121d00ae00f802a94530d7c97e8dd8943b11d49a4918a804b00941c44a13867a05c408c835e93d705244f54a0b8bda1d342af855090cf0d14433497385de25cc1784a05aaea15424ffc9ff157e166c62449ff8b26168456046858bc21a124fdc21d01c1114643c845101c127e61a283d510cf219c9ad41bb823606ea4cec6af133927de2f687511116107c74049ef8b5e12f2222c6db088927ae0a0803293cb147c0cb49cf850241324dec39f18ed1c262fe87570e1126ee2ed85d919f126be3c189a9868a0f5498b935a8e134cbc38488bc933b1ac44ce49a78b925272389c5fd12c91c263898709277d26761d18b2e86b3147c09c83590a7d266e37f85e11741265e2968928906b046c0a648298bde20a20d4c33f03523c7c0d988348e2f0f0c1e694df0bf2068c38b890e9323083c8b7823a8857149c2f2842a8d1f16a4347442ba48216a4215445587924dfa158c5e9046e01bc78a8e351d72087410a8b9908aa07bc1588fe8931f0f049bf4937828e) (ReplayFast.packedGroup 6 0x250429e89609d073a0c742861f1cc512ce3b584b29edf13ec25c4f6d8dc2144232cc33d149619644f5447589f611d27b3c04d06193d8e30f8fee9ebf1d8c9454bff95562ffa79cc8651f05014e0298f8c9e6b120c0704547867e0eec9c085469e67248c23743fdaa5204141fe8f269b6b01546da4c8187323202798c5a3294527d612789f49e5316845744d419a822eaa67ecd1719fa167c5804f279bf2362c1b04d419af235bc6a0872716613c861cb8b349bfb347c36b8d808f531ea41e08dfc9e2f3bbc666442d8a3a163c2164f0d97aa1b6c64d4f0b872e2cda670c3a3151532561cc8c9497272e4c67048dd8eae2372783c25d1d5d3c1665b8b6f026e2b8277bc2892552561a708c39907462b3a2cdce110b46166a1c1c5b507063b0c018834100f11f4e267881a8a63095c3e9853106c53bd6667839716612166206885896c31f2c7778dcf1dea0f0c5b04ef58f92373c1e18b629ddf1b5c3688c9a80f301e41ae826519ed345631e8fec9727168c2cb8ae68b37166c5c94d0d94664baa3bbc777196e1dd466947778eee1de46b04c8187462b6a62cc39919012fe61cc8c5883b748dc0ed4b9b9aa20974555cb9b0b46165c5554b9b955e166c5fc430da46e0c348c5410588da11cc268810491572e6c45540d581aa13e2681cd151a1a43046814eed829225726bbc9f51bed301e6038d769dcf0b0c43242998bae0a624f3c58f13cd133ea3784ce9dcb1dc43b78d589b2f16ac2938d970aa53b8e6ae8d41144a35e2770c5211d9d3b7e24486ca8b0f1b1c3648657091108f601982a90232161a0efc33f1f1a3c7c0ef823c80a714dc029823c8a3711dc21c851a8bf717ec7a34b3d967a0eda76ec2170d8d3b6ea7794f5141d3b663b587691ab135de6bb86d518053b5e556891715513a4655785dd150d39f673e8e909dab1bdc683c6511a0d2fa636b86d917d13b4e371850908365402768ca9f0bba2caa767c40d263e081a766c5df26f530d63a5843d18693b2e3c085ab087a30d408a4e8f8ca2406c86c8692982b105c4f5437f9d1e0dfc60a4ec98bd63ed2603c6d90da2301a763c45b0c893b162d792489d8705247544e7d9cfa1b445584ec18ca21af484486ca9ccf399c0c481991f29348e3758b3497cf3f5c0c090208a6b19243388a010cbd10ce3a4874708110416082851a85fb23a417e91bd118e14d2201c40308660c625ecc6d10dae348a2f8c5f11ff92cfe36c86d7167e2f645e38be90e2e2f9a5bdc5cf1f6a2dea75ecb37166a53bc5984ab395662ad4a778ab09b1b1b646c64eb78eb21d6c5844eb395522abc45f8aaa9d6317645484ea990ee37ca337c66f0da61b5c5974271867e228c1388ea89d5f1d649a24eada95a498c1db4ea98e9e3a544514e37a11638da164c2c9000d3a96871846e9d431bac8d844d989b21b3274fd45b23693a6e0708879087611d254ad27d0bc2174c54a4e998b5e382a74ac485012935b66bc8b310b3e35025bbc43707fe2ddc34b4d3f966a35142cf8d7c8cf319e459b4d1b9a7e245c6b64c0d962e22fc5854bed83623a525f5cbed0daa1b4c3688bea97db2fb460686db1a352fb636b86d917d93a561ec929e9d272c6458688bf16513a4673e8ab49d1f1b5436c8d849d13263c5724e8187920f045464e7d8daa1b645974e7b86ba0d8c3e68e0b0b56426a73cd07b052a428a73ac6df000d25ee5f8826504ce349a405c397160d14464bd8da08963144407d84b08603202c1808b788d0f0cf43b18c5719f61a1a166ce75054e0a6c81741c7838e05ba0bec17d05360b3273ace8305223a42739c23b240139c63c0892f0d3539be1db81e1106139b606f80cd0665368632889968e631b743984997a606265c01944e59f820c62248c4911b423db208ac6510229110622084e487bf1f3488683de92af3b040ca89571e5a407a734c25d0889399e80f81811fa9397e4ab819b0312394a230c4611c69396e1f082689cb345a48c183ea9caf2c6c3008b229cab46b48e74e518f561cf2726ce1b07d133de4518cf69c973a4c0c48e409c93066c0c28faa85a33e647d282d11dd5391e761829b20f939161488e94800f001c3634e379c6218e40038657221538c636386c901160942716c7bf07e138ae13c82cc8c6f54142df43efa3c655741f744018c6e1002714c74b1a6511868ff846081cf039c8ba4e259c4a0a5414d8ea09c4b3a4c156905a84d3035c134476d8eda373a253c3c3094d388e8b5916d07d53886017801f0299387e84d83629c37032c06d823a954b0f0c5524d5585364202553cbd917ce2cfc5f28821154d353615682a705364092439c74d0e9221ca23dc0df019a444c23d41759a9a05d2329c74f0ca6195467b46358c6a3c920bacd550c0205d270cc0df236d02de10e80b701be0f7a689d4070e39342e10c83ec99f70d741af805921dd1a1e343838a8b0317f42d4447d8a3e371c26041978da21d6c1e4825d08fa16040cb4bdb87e20fb475c831117b5150e3248542989733ec68585d11a252d4e6258b530ba62d3a625c5e10bae312a5d4cba9034635b26ccc76b0b2e373a649cb670bae32e2643cc93276932066418c85190e14f4640465d8cba1cdc2a04d638b3a52e217fc4ed0da608d427c8fad0e3a548c17f81fd23090bce044808505e529be044808514dd2e866cc941928a122ae6b185d71741)) (q (ReplayFast.packedGroup 6 0x1cb4139876c86ef243c46c8377277509ce3b394a10b460e7c1398abc8edb3e3c3ab839f18e231bc3b386eb11c61bc632488c5119e4c8451f46ef873e084a26ec61b09ba183a240c0c9192a08f43c48f9f09de0ca46c3864b0ece1d5c4718dcf1b32233c2d1910d0e7a0e64240876d15a9192e3688f1689df0324a20423d81921d5c7d287cd0e5a3e3c6e094a111c6231427785a3047913be2c68a3f073e31ba13bc3a10cdd09ce5658ac909da1bac95c912484c3098ca85425987420e32109c67f18ed067e61e87570f1a23bc77a84a3123103261cf82770f9a03244ff8a390e5a19fc0cf83a315962af407f8a3929c22d2c39a8272833f09dc3e68a39019219fc4ff821329c230f41d18acb157a2a240cf8a8d068a0f549ad93151ec1067e20687cd124e1cb43ab885911fa238c47491071592215c46287d904c20a8412c92a511ba3fbcab880bd0e72192c37886ef09de2aec15a819e93ff0e7c51c875707462b2c5508abd151225f61928e6888574c342ad897c84e727fc61e94a0819309dc215872d0f9a1f1451c8dc1019209cc3b085e51ff909ce5a582731f252d2e1cf89fe81931cb410980c8885747fc149ce3525b608c411c83db01c2141410b92ea819328e46e080c904e70e8c69440c98eae53847c985a10b1e2d2c47188c50a2608f435a843d143a031406480cd0472222211ec39f15924ad455042138b6a17943e287850d1e10ac1098f3b082e052c0168027023208f4139860708a109de13b8e1f05263e7c640835d221a18847088e5d01fe1e243b38d6707322d82243c48725a5387e70f8f9e9e2f0e6478b4e1f86ba1d44886873d068237cc3c483631dee0a4c35d8e1f009b013413a4fb181263c3a63bcc770da63102149cfa50c1e38d414983631f3d3eae00c80e09f4b3e7c310c789025e44343104f9f873e0e8c9704bdd86720d6205dcbdd017511fe351847e8eab0cf43aa4a138432284a76ac6b51da93b263b08ec88ab31564a2d4e958cae3a52384c7710e1105a61a4816892f31b4c4bc46758f0619d27cec75922f1134e3b884d280471b4401149e58b2a2792417c759105d284e509951a86b317841ac44f58ee213d2181c3c3060537066c486d70db2544a615cdad0db23bf25a6c7ad16992e2637087f12b0223aa5a6c2eb169a07ba505d4dd0d2a1d342af8a0b08be55a25a6c1f3023652aa546ca8907862aea48ccb4d287630aa33fc6d70cfd235e19284448a6f0b0c29b801b003e17dc3a793471e3d17de05a87f70911137671a92db222603ec4424487878e0efc5b9438d878e0efc54643298c1e0d8c1498e3481ff1d842fb40098c861d2c3a783430d8a162c00480ff0d360b8e35d8470830f194451a802f0fde235c243818701c20a4ca7b400b8ec217b4370909d071a045c19487ed00160b8c363959f1711002e2f681ef03e6046c0a282510d8a06f4005438d85860e341dc94c309ba2462601c6e1058637949c08989000d17de37085f685ff24ac4938acb05fe2b125fdc5e50ec237025bfcafb16fe29ec67f4b4398062ac45a18a7b17f525a63e189689557144c5554e5d8b5e30d26e0cbeb1b1b1f0c7fe448182be2fdc2408d109b1337046c68d888a5f1e140b5852f281918fe7968e5d0c7d09f6126827c9f371ba48344f99873e4f52530ca61140530e691e887924612ff661c8bfc9f2f0e8c55d4c2f8e9a30ba7cac23129ed2ce62f6801b028a031a530d4ab14c23e32501c2370bd2280a408c3a3073e2a823ebcb3910220f1c3eb4f93a9c252841d18b4a9f230d1c1434f8f873e4e0a7c6c2371dfd3e2e2488aa69f131d5c3b391b09b2b0e7c6ca4e0fa9c216841cf8e0e95e73ea49ad919b15e509f613e80069f0308bca7b4f7f8f0a4f8c7b04f118f8a20f49ad93ab046253f2763c45f1d8d3c362ed8fee96a32d447864f0588b64c9251eca3d18a52ede5db83c1185502ee05d8bbc978f0e7c60d4b518daa1b4c5e3466b8cd62d4277acb4f287630b2774c7c5217a19143fc8e7b8472085a5a0cd290b4239ec1e383c5168139ee5dc83c9169d34a669483c7078a2a1a694caa107922a2266cc2532a8e52d41f44b9b89ae138c7a0449f893e11945cc46218c423dfc1ae876d07320e8c4cd8c810d5e2cfca50858f15a21d5c6a78c3510b22b7259fc6d70db22f1a3b6c363029239ea310c76d167e18843ea87950602240c44b8b9b0c421e543ea8903112e516c66c83cd072e395c8da4cd99e0a32aa5cdc7d519de337c6728cd9081a147c9344b3f8eda0d741a183410ea237cc0b993870f2a0c041b195891dd22cfc3ac8ef4967f516c48188bb167e0f345afcd2d23692cfe65b8b6f15c2332453dc59922b917c63e185f080d71b7437b86b500d51db63b68a7a95571ad43954a7b8ece32047bf8a7b1ace1d5c45e88ef07321f2c7884a7b8dae1b64a86476d8ece1d5c1ae83410ea237cc3b68c81288232547bf8363167e22f43d089eb029223bc42384370eaa1e346848d9915562e6c2d186b516320e641928a7b05bd1db61ae8751068237cc6409441167e32547bf8d290eae238c3b688c5173628fc5af4b3f8ea20d046f98b3e9eff0e643d44ee9991a2de45788cef19ca2f8c66c815b04ba024c7744f778dee55ac30295330b161a522a2cffd0a8a0bea491c13d067a1d8c132806d124610142744947850252724a0c95b128e) (q (ReplayFast.packedGroup 6 0x2560028f9f10b6025429e848d1aae1d9c35782710f9217a411b89e68a7b02543e18f9f000a1d8c1e840959f3e001442d8763012a1f142f484bd0b1e34bc6ab87670d561f247da848c812b02543558d2e812b0254138cf9f000a216c24694410a7a355a04acf9f000a216c04a83991a2102567cf80050ece34bc36886ab288217bc3c688ef11ea23b446188a70fb2432c36f827104ae199432f840b0c8e1cdca6c86830a16025470888cb058b1b7c2f794d909d212144bd409597da12741628547012a287c6cf48cb9f3e001442d8399179a32844c7483f8c161aec0d290ba84e31d8c2f78fb506ba0d8c0a18271129220fc20a8bf084e304bc13848658f8a21423b6c485082a195ca0047258a8e142e285915a8cf71ba4892460391c64e8475745f7a49a23d446588ef11861d9c3248a3f0dd64c822f8d17d07d9100e21b8402889f1b7c392844f1d1d167608d93988b271b9c05485ef138e218416082bf04de10747b7457188be1194315456f92123692163d03f20360b1c019454793120b1221fc39f0b250b1636f901b0d8a0b1479a43cf8bde02a411b81ef1bbe1c346f043ad80624cb21cad47307ad060e3c4867b03050e067988f2919b508263b688e083932fd42768be4800b1abc00240c38ae2297a002c209000a07242f587670dbe3e7c061905910ae384469786d1073251042f88ce10786373c6cc8dee841300140e481d58ec217ac3e28fb483930e644328d110391039e48188ad0f42217c41288bd121e068c2d28299075a180c0ea8209079e039a0e4c39910ca0e040e48d2f0da2353c3b38b871b9e51041d18a8b15ae0f0c9fa8ace8393493447783951e5e36bc3688399114e22441cf8c1f1692245c0e485768703219400287c3087e17dc38783990b3a2e1c6ce85470c920e0436c8f06870315bc1c0459d872a1674797443f90ca493447788f711763e7c2fb8399114e22445c3854726fe10fa48cc1a30aed237614a8a0e91471f144288d32872b2f1c1ca944890cb00140388f9e907b1d6436c826305b11db616388f28e1b1b9c2f39277107a1d143a0864a8d1b0cfc3254683aaf23e6c4f1464b858637243fb80a107ad17c664985dd0ba22d920e0cb8716b631a46298c710b3a1c342fc85770382189a21fcb3b179e2f245e6859d0e1a15dc0e08fcc847b1ba4079c2b52035001624686af000a3e7c11e843f0012510464a86d704ae17dc69785f1073213b436b83a301e62a2c56e83c30ca206dc70845f1a8820e642f845f7a5b638d4197820f0e6910fe11e8005192a1b5c00482570bee10fc69745f7a8821b5c1cc85f107461a0a2f8c7671b9e441ca758d990b1e168c1bb840b15aa37b456e443f9f3e1d9c0029441192a002412b864b0732151c6e78eaf0b46192456e438187322f3a11ecf9f0bee219411e8f9f000a17dc004826504ce17c43468c9504ae0e041e18c58870314f43b386d70eae23a46e78eaf0fb22fe4323864907321b843b189cd1a5e329c11a8f6d0dd20e0421f423d9f3e00142fb8009192a095c3b6823d10cb0cfc1618f388edb1b5c883840d0732328a11ec39904791cd64c88e1b222620e43f545f78d1a001464a800904ae1d5c2fb87350a7a0e643b688dc8e6b325400482570eae0e6446e83c9179d1a3600283990d1917de7cf80050be31d8c2f845a18bfa2e42002c005091b0e8c1cc8ad0845708c473d40058d5e0e6400241b7867e0b0c78f85f7270200bc0db407597160f0c66e400584563e7c00480050a8e099c07f826504ae1f143b187891a5e353c01187350b421f2c4998add1d323682002c0750dae002412b800501fe441c2068d4e80eb178c670400580123e7c5a3824f025e1f14711822b0dae095c3ab950b0b1e23742f28d2f1b4601d490c825111460c34883840b057621943668bdb25861ba4002848d2405237636b9107081a32a45e488d716c5215e7c1849d067e21923b6cbc907922d8a115cf9f0012095c115468395160f24551428f947e1a0c460422b8a261d8c36e828f00d608ac2e787a90a8e1db23d4d1ff25d64b6c71a86f9047200422a3c5470f511db636b8eaf220e19242068ca68a8f12742a3471584d60022346cb630a7a2d9a32cc47913c5192e35a8f768c5311e415a86ca8c431a349264541881a15022ffc65924810326328891c8013002406487cd14710326640800981921f3400483a31a5255c406480090f9a0e7c29bc3a3151903ce3b393bb0dd603ca26ecb4f078630b2094c3d526b604a49d540c98012032488683a3073238441e18a8a847b2d9c1e18c8481e71bc446d40c980120e7c1cc8b4907860f2460b85371765002600487cd073e0e8c55e80c900121f347c784dd0c4208f439683650c96366429e8757117a243c46c88b707460e7ca708acb151224ac4938ac109da1c5425082a10be63abc56191b30c521d9c2ff87370b4a03ca325c0c900121f341cf92f48c430e8c1cf80090f9a2af4004872d01921f347c7839f047a13743108d9907463b545604621873e00243e680c9047a1d5c5aa82730b1a2ef4277c6bf021d137600487cd0dae0e7c240c3a315790ca61cf8c3e80131abc7cf86210652192c27783a307321e240648621065232543ab88bd11b234bc568835d068208d438a86e906421b8417a82ef2a660022139c6b508c108f6064823d09021f3426e86ef1f1e) (ReplayFast.packedGroup 6 0x11062968032887f222c76d40bd81462ce2022c72d0f12011405e8763067a1f3412b826704ca10fc3c285af097a11041c7868f1d52128420589870be619943b388c121961edc1e583870cee3dfa220c5af097a1f3413282670d7647fc7548306887f02f4022878905e61e0c4fc841d01fe0e3a20ec5e900de3c5411b8b4d1e490e3e3c19155067a1d8c25943798dc210143f74259867a17a409e8e6b293902f602287c5017a0de412c86e523fe0cbc71a823104720c5c28286070dfa4d4c2204259817a01143e285af04b21b9c2f385070afe3d043fc82390c0e29bc18bc0e111d6540a12cc0bd008a16bc1bc843d01fe27bc3e28009075a218c6c58de708de0aec28a85010dc2194435e86cb01c203dc7ca40bd808a0de405e91ff1c6a4b6c118823907b6038428286fd25d502f602283790f0627e43e2872d02ce1b4407f8b4b249a23d43ec86e104b2067c2f38507051a3ed43a2838f017a0c5c1f583ed070e0cb4316823121f2120c3f8922a862f1cb492688ed21961d9c1e583dd0f6a242c37485f30fde15b42418316871f1d149578d9b293909660378f15093e0f745c4419f8da21d9c0cf82591f250de63c482f38d76144c3d4428d814e10743ff4045808a1b941468763067a45541ae826505e647fc71a92db0d6a0c0c183832983ca0f92183c785067a0d7413291551c4233ec0d7916907150c0e2d58527067a0d7402c876319ee3054183843514821f7c8c58ea485e71e24022872d23fe0bcc00692db07b60f741e58a3329f64baa179c28d23b21d8c022872d1c6a4b6c1ea83db07ba444c41c83cb14661ad476992eb1b1a1ba42e791670f12166c5c98d7107460f0c487941b29d60c0c36b8af685831384237428d808a1cb48ff8e3525b60f6c1ee821f07961d9c16082f329c2383c3e4924d22ce23dc37488bb25d6139c27f828c85e70f741ed87c3065e1b94293878520b216ac519940d0e5e0df41bc838f0b06112495b8da711fe0022160d2db07963e64521890a851b358c1944205842e34320e0c3a3128101163c486bb008a07043e6826504ce0cf43b18f6c83831e2435d87f1040a383c0e081670da21e2402286bb0e5a493447a87d9030e55c43b680bd058205dc2b88949083a14f4019822f0a5d05de3b38e0f0d0a05dc6e783510a6d061e7078186840b07043c486bb008a10f43c190590b56149c25080090b1205b410280d30c21081695b8417083e1e0c2d5843d0a4e16240b586f48383059c3688789008a1aec3968257255e1d9c0e094e1208a383c92687c911de230c4489571051a05dc2f780a9018d05de707924d11de230c32f87370ca21b8447690cb114e2244a7086852a1614fc33483530d0605da0e0c863075a4abc35d843d0f0641642d58527094216240b6816911fe016495b826f08b6553414086112392282a0b4cda7083e222c4ae4045840a1f3410287890d761cb40b3800b087e1b9c179872d1f321e2435d924d11ea059c3c189f9040a002c21f86e70da21f6405e82c1008a21844a492f3083a105422d853d0066015c1f0848302d101167cc924d02ce10fc476889b0ece538436886850382528402283510cd6290c357817b10e910fe7cc8187a49a23bc44888c329c2059c3b387c90da2365414686ab0901002e3688f990e5a493447a87d900161b9c2f5841b05e6194405e8a4305824334374903f146a029c25c84f705e9002e7cc8a430fe200242f6872d219a1ba4370959f0fda002c97982bf05ea028c0c342058f121aec3c182050ec60cf4133826522aa10fc26e813d293a0a0c70e8677009e1d4c28e85550bde24f449186e708b653622aac7890b7a04b419e87630f061cb46fd846f09ce1e24006924d11de224467a853f1a4a0e8c8908b0689bb0cf43b18783096733ec6ec9369023e19dc3a9443f840a455419e87890d761e0c0a0949d0cee1d8c19e826704ca45548ec843e88d30cf43b1802b13d510fe01587f11469081612b87890d761e0c165872d255e218c3b38f99249a23bc4618891040a16f4a70904509460a3437389f9038206fc2f780a908d23c6c0f8822f296600ec2b781170b250a36a7086ef1b2a0ca4897865f0e6e14fc1a98480840b1e2435d878310c60eb49578205051a23fc02c89f7128e09ba146c41b0bd61b9c7cc810d0aaa114c2328a430e9a1d4414684b9014e1ff2102c7610f121aec3c188630e5a3e6492688ef11860eb495782570dde197c323820513ee17b4a4e8281148609bc4858c330ea60f2c9658160840b1e2435d87830e5a3e6437787670eb23e3c521890b219a0f2c37488670cc2087c973959e808b1a1421f87590cb6528435783510cd219b4335804509ba1fa4890876b0a3e12cc330890b09e2044410281cd839a200232dc43f0da2196c3b3878d11de22441cf8a3c8d5f1a1421f94a106a219ac97884dc8d570d44a5041c1887e1b9c32886ab0da21d9c3c688ef11ee224445388bb073e0702355cb87087e542c334924d11de23b446188a72196197c39b8683073e4c8a294c14b0a510146028869a85cb17ac74a8419090a0b9425b442b919a243c21546858d0a0e8470a8eb1152d19fe54a83a116a509de13b867e85db022417640f9916603e2330c78d11e2447c33488e28b3b198433286490da237f229ec0a90bde3c6c2ce81ee858f09441639287041109c69b994171899)))) (q (q (ReplayFast.packedGroup 6 0x1843e6800b03ce09b412592191f52549c127825722aa04b43968767249a23bc07583a304ae1cb4461865f0e6e22440c7853f1d122aa20c7c72d031e067e58385d31639063e3cf912f0ba22c12075c72d118619942058a3f067a002c3ac884d031e0e8c075418f8e5a542c5ba87832b2103ae2e78e91278652743c18b2701d62a6a061c78917fe2fcc82c8d8880c3002c03086d9102101860cf8e0f00c24bd40cf806104e2002c39680c3249a528447788f7112222ec10183c1057e0d140c78dd329c1080e5dc820317750afe6168c310407080c0c68fcc81871cb455f8ac3051a493429085f901850a365508abb0782528213bcabf0bb22b12030c19f00161cb41d0806100562aa455694a106a61882030c57d19ea098c92688ef11da230c453837521961b7c030865f0a76191c39b8b050d062c1a130c263008a50e408241ad835a384c54b419f8016067c130839f27aa416438a426f92c60412130c19f00161cb41cf93970746080669494a0833f067c1cf858f0bda4f542938f3b0a9e281409f84170de906b63c485d1278a41642d3419f80161cb4408924d11de00941cf818f25ea17444c78f96831f0e8c56140258ec20d141ea8fa926b606c40d991f323361e0c08a86510049061ea9a8ac51f5a2af20bbc263020905a61cf939682cf042c0708505066504163ac860281870d149884097a6d20464a4e40458db24eb2015c6d9078a0982005c00b00560114013923d01fe3762022c02b0016219404b802b00161f348aa833d0ec601143e28de701861e142d78dfb097a517418340c38f9a1f146f3915500b20cf43b180070f0627e46fd841d19f61a1c9b4838908e20a0c1ee8878800f1f343e28e591bce11848aa833d0ec61b84a3b8dd919f638844e289d9070a28c41ed8635000e0b841f840a78f0624bc5bb40978056002c045c7cd04ca455402c8ea88057002c3e6915500b21d8c396802b010e022401380cf01a2034c045814d0382271c41583e70f31022e022800b0f9a455402c802b01a603440458027011211848ec8169035a025a015c00b008a00ac05384610f9a09948aa80590186349c074c4150589030e3c487cd04ae455402c87630e5a3764710811f01920c1c00685bd0c1620fc85d80c302e9029e01586e700161f348aa8059014500ae005804508c21f34132915500b200ac3b380a7027a349c3c487cd04ca455402c833d0ec61cb4370825127f6100c00685bd0f1a23bc46180e90f062dda074c33d0ec64fec3e68257171a0ff42ce89a7081610ca053c00b0f1200ac022846122aa376408f89c51c420cf467d87cd00b21d8c37080c9060e0fdc2de874707fa28c452783188057002c02284610f9a099412b915500b20cf43b191d919ee050443b8303182a1b84396957104a20bec01584030eca06ec2048479020a163c3c688ef1186229c0748a3f1896029a074c6d10dae340a053c60b2a16197c51f8737034a1714801890b0752339a051c26505ca33da04bd0991c61002e02284610016059c04b806f097a48f478a858f07960f74475931909021b843c18982812f0114230816700161f1439680a3012e1b9c0d683f107d60b5c118823907aa0f6c05380e0812f025c19680a3029e0114230816700161f14396957101d2122c2f38a691b7e05dc6ee82a71b560a348c54177859649741738dab1b72063c47340e98f8a00240cf8257075a49745a580231b165174240409781465384022846102ce1b4400587c50e5a0fc41f582d7046208e41ea83db01c2029c2f380770a1e19fc0a7848314d2260c9358dbf05a6102c22e8096814f00240cf83ad0b1e2d2c6c588791769028e07f800b808a1184396800b01461b9c0c340a394de029c0058e0f01d2011423081670da20c8405187830e5a061c92685ef015223d44c187d911d61c7411784e70a7a12e2005c6e114de03a4005804504ee028a074c0a7035a03a4022846102ce1b44051872d02ed06b637382e9001103a602280a70146002c0749059001103a629387610f060eb447f82e10aea09bc100845a8017011423080a702ce0c84051872d1f32493447a87d901d21ba4acf82e10015029e02284610e5a029c16b81ad030e21844e392af075a091c8228033057e017441441ad814e0b5c02280a3035a09de2f68783286e10f42d581450abe1a5c14080f8814f028c02284610e5a029c0b386d102ef55c40bb4169818a033c73984a0814f1b8405182d7035a05a400482f5014e19442938761290a14a448e4169a55e0eb447f8168835b0114051846102ce1e0c3968f990ca21d9c3c688ed2196290c30590bb0e3e1ba452d81ac81470114230872d01460c840b384810ed209dc707878d11ea1f6437580e884ef028c2408649008a11840b3832109661cb437580e911b2236c46188f1254a4934129c40b256e3e62051c6e10e5a10fc2598861008a118417681870ec212040b3827705de0bd4051849f0f0a149c2fb82530b1e03e2259c04508c21cb40b384810da212cc70785f6896701142308167087e0024240872d20b2127e3758f991486433221fc04508c2127c12b872d02ce0eb443184810186163c7cc8e0f0f0a149c2f68a05087d127e0228461093d1286044808505e1127e12b872d02ce23fc24080c30b1e3e643c28e0f0ec23d5c293805d0df512061d1839f1591116e32889831dbd) (q (ReplayFast.packedGroup 6 0x1065db839d15e900769d9801c806b19444c480e109b21a6a00ed15123e2010439184650f7e294c0df812b04d61dfc3af88190b7211ac22f80991cda18e4309801d0382080caa383cb07b60f8419980fd02ea27642e481b50f8e054401a81cb0392072c1668ab303d639fc7418e17092a2be20f5d54b05360b420e5d0050536398a0e4c181032a38fa0dac26b0b1a017c0b28291054e0b3430f8e6482eb00e40f5401d861e18749158411050e08cc3d6801d005a4df204cd15123e211ac135809901c7038c6a6882d1ced038e1508291054e3a2a04cc7bf07d60f6c8a885b910321dfc3af82870736458202fc25d00bd01069d9804080bf097c5504041a2a247c42dc814f08be11ac3df8819025609ac020801d0036017c04c8e6d17de18e4a5a80b10c3a05c44ec901a81331dfc167949d0e9e038c36f82bd240101068a891f10b72053c22f846b0f7e2064095877f01322fbc4248175036a05c44c583ed07960f6c19980fd03920d1c02087cf1b5a0b4c12e8eda808309ac0008eb3008209747178f3d0396552c79541c9829e05c44c581b5293602cca0d87cf0b520b4a0bacbef109245448f885b9029e11ac3df881902561dfc3af8759005a0d245bd83ed07960f6ca4d8333134e276407e863d016630ac0ba40b384d605f48158882813345442dc87bf10321d7c3ac809904a2038c367810316f60f2c05981758f9e0b4c3b78ea081671efc8f8881901320944071810324024544965821f07961b7c059875f0b722dec367814f08d61194095826b0b1e1dfc0ba834705f6527428e824d05ae07fc0e482279e920ab471741c98b1a097426081c882eb0f2c059814f04d6449c16b81ff02ea38bc0c28f2a82eb163412e81c916fa2a9a071c77f01c60d1c13e949c81c704ac16782c901b60a3204cd1f122a2117c23584650b721efc40c812b04d6163c3bf875f005a00bc1a482cf28f20f6c1ee912708f60fc4070821f1072038c04c87cf1b5a0b4c11382a71db502660a7826b01323d2471782971e890266135814f00020104309825d05da1eb43828255091602643f38837047e3d943888174847f08fc82f82b885db3ed42448f8a85af09ac759825d0bf50b3e143949b1c990b1694880e707aa3c549ce8b5c857f2b345ae89e518c10a361ed820284230d24a6a416182da08440b08f6a82570d141ea812b26b509c60ca818d1c7509563828255091200c432b82c884b31b74070821726a60952129d4650f6d080ea3c93da84031b7c066848309fa12d20eac60b1a5a42ea0e0c77f0ebe1d343a889a6835b1d642ef8858833f1d6436893a8831f2cac2ec8b0e82bf006c5028751293904363ac910711c60d5446288930cb903ae3fa8c3b078e2de2073c0e717860f0461d40e7878a0efc5f140c38eea1c4a044ca2f0c61021e3ac8859188d0216375920280c311e49e0402ba35e1f72007cd1728ca2592005c00b001e00a40448019004e021406280d104da018401587cd1fbe0544043923d001225fc77d80011e8e0ccc16740878e5a00ac00781c10016018436c8019004e021c7ef81511c1e4d6c06189670d0a542a015c00b001e0064014826d0f9a00aa030c3a3124900ae015800f0016006401380870eb220449ad923d0db2052c92080e68057002c0078019005209b43e6800f00160064014826d004e021c396881100564d6c36c8fdf12ce03ac0a5800900c2542a075c00f010e4d6c005896710223f7c36c872d00565284129910681cf039c1d08977134226b425389aa81cf25344a9893b094e2482061c085010e17bc0f840618b1e0432015c02b0742254c2e8895a805726c42e889ac801f002c03087c500561b3c36c8811067a45543e69527018634cc72a8bfb0836003a061d1550f8a12f42d78258805701843e2800b0e5a00ac19e91550f9a095c12795270186163c3c584bd1a661794073949d0c7e1d241c2849907960f6c1ee840b10f2199440d88c10be61f6a073c7cd168e17fa061c00b0056079c3e692191f520cf43b18061018634cc0378f150bd20f747c683ab1b69030e005806100561f340f3826d0496549c12787c522aa0cf439685e50b6a292c31f838507960f6c1ee887914ae206a015c0610f8a002c39687590056030c2c7878b097a2d041358811169600242f385070afe097431d87f9047217cc30380e10cfe3abc9a686470c921ba424082832a2d030e1d1800b00c2030c015872d0cfe0802015c061001600ac2c784bd04d60754004402b874600aa061c72d00de3c541e583db07ba059c1c9890a80570184005872d1022030ca50802b1a52517c14640c398260e7c600406180161e2407386d900c22fcc5ff80c320b2168c5f440618016018407386d922aa04b4396924d11de224407583a31dad03ae1d18d89272639f2073c0610f9a002c0f392191f52549c12782570e5a1e2407580e71bb22fcc00683810f0a0f0457183cb07b60f74a55818f1d5e3e2432486e902be10f4738418f8f1200343c5858f19ea13ec89583a32316038421c846f081613ac46090cb0f6e18640cf40e7801601840f387cd04ae48647d4826d049603ac3c59155025a0cf4426818f07461cb43ac82031d5e06b439b8739152e25544ac8ae901ce2c72101ce81154a2a1a0d6c72d0eb23abc39b8a4b0b362c445c9941b0b49063e030800b109a03ac1d181ac81d7) (ReplayFast.packedGroup 6 0x941268114804b0114005801d18fe2f0c1928f0104ba02f401280e70bda03141038c7d0f0609ac56680a90eb231840c685990bfa09344bc904b209e19d42278c46817b2f0c192825d04d60314368875927122d741e484451fde311c82c818c808b02a400e800b019e0e7412f86d10d5a011425e8a9f078e02f407f80c0817b0e7400e800b0152011425e8a9f078e033c35686d104be02f4060cb0f0d16178408240bd803a0e740058ab7008a033c05485e5073a007400584bd153e0f1c35686d104c2175c59140458016007406786ad0da2097c1ce80bd161e0adc0c78045156e55c457883bf04a9011635686d104be0f140b88044817b002c00e80cf018a1ab412f839d01520304ab88af1077e02f429381970da209bc88440bd801600741ce80cf018a02a40608207166a1e0cab88af10ec21b4458d8651039217b4126875301f202f451b41c98eb22a7c2538b22832f173c2ed854f08362c02060c01d073a002c55b83250d5a0e7400e800b018205fe2e88b2281830f14368875904c23fbc2f587428153007400580c1019e1b44356817f032e07242d78c550b1e0344630877118761f143ac8c6b0c02129c5ae8f1514a63e341e580a90f6e311c251890e839303042d7801d032e002c5e1825d04d60304162817f18aa2b3406786d10f8a163c63082bf0a3e01bc11b8f1514a63b3473683db188e37d441594b30391065e0bf800b003a03042c7839d04be2c3c0cb957105a216bc58d42d195e20ce41df87c50a3e0d647668a9f160208dc52980a91dfd065e005801d019e0e741628b0f0da21f142c785af1636147c5b88ecd153e2c0403785e9046e294c2838e6d0c2a19020bfc5b50183163c00e800b02fe16f406280cf056e065cab8801d00162b3462a8197187631ac2ec86ad0da2163c2fc872716ba030462384ed0b8e0a8468940c18a42163c02b84e708b2030478440578c56015c205847927dd065e005801d17860c9412e826b18aa176456686ad0b1e081c0cb8c7d16ba194405f80e7068a4d6c1ea81b31ec231ac8fd85730bf2376a05fcc550da21d6417e94eb05b2089446c80be856f002c00e80c5019e1ab43688759073a097c0c78b0f056e2adcab88af1077e0bf475781051206102c2068737025a1a2c4568b010b962c8a15bc25f0d5a1b443ac8325078a0bf4a75840d11b22c0438d86df0dd2348c591930f0fdd05fe2c7801d00161d642d580c5019e1b440bf80d1056e080c2d58c611876163c63582c98ee217f429184a716ba17b41648061188e13b49ec83a929d9018620d862b09d2139c03042c992f2487486f8c4709ce11e420d926a856f1b443ac839d12de25ac58d8af10bfa1dc41df8b230ba2148c86f933b094e48749a5934d09920c2c2788fba82ff002c00e826b0d5a1b4406285ab0b1e05fc5e18c610bfa0974192818d1a26080e2e88c6a831b31842fe8acd0ec2139c2768c470bd6106c36f84b90c16470481e8117040505fe35686d10b56163c3ac839d04be2adc58d83c50bfa25e458085eb08361b7c3058b2320a6174429190df08ca4fe2068c34513f23ea41ea878323362cf2067cc7f073a2cda062cc73073a2caa00ec7bf1032007406280d301a2033c3bf875f1de24ecc6178792803b1dfc15b801c82bb0cf40ae9155007209943e640bf856a02fc38d415f831a455200ec17f003a173c15240f982be527401680f885731f6c447410d881a0432103c6d1040d0a3612c835308f905fe00e817f22aa1f34132818d867a1dfc3df91f110321adc01c417b82f606340c08a17144905ee28f8627149a22e40bd942c84fb4d2c0c680ac840f1ab43b786eb0de2236c38d82a111b905fe3bf815503d600743df91f127661a7413e817f18e20a5c637417f8efe055413e91510f7e20649d991f1051a163c15c817f18f63174368851f0ee217f423e818d02f6189c86d856482ff1a74324829718be05fc2b88c45040e4c74193417f82fe2d6c512914714f50a5e3b786d10dd60a5c01142b998a631442c08c48851b2b2c56495350b5109f63df93b30efe055413e828d04be0e740118b2684fb45448f887bf103204ac9d9877f02aa097c1ce82b90b1e1a7416485710cde09f45768afd16660efc2e0427d8c92008c13e8eae85930e3416486d100460b4c08242c996322bbc5ee8a9c85732c345728b0b16060efc0cf405d89fe4bac37c821710720284191860f0d82017425842978de20a84a01428d96520e74638427d877e2bba12cc5fd0ee24d2c53f91b484ab441c0b8c5390209057619e825102ba0d8412780dba93a45a4878838901b605c2128c33d0f9a45540a1813d24a25272126c751068e0d24502855101f2052a0aec2f9007300e4a4d92fd293900e61c4838702ba00e211fc72317d500763df877f003a0cf43e6824f2a4e2064a4e41c98392398c0c28f8681771efc529823307c202ea101d009032a3a120ffc77f1c36444c42483e121522fbc1c48385120e3e420f5c5b922a100768f886b90039070652983f107d608cc1ed8258836b0f740b6838482a30a841538e32808321ac742401d825645448f8801d0fae1c8c02040bb8f7e0fac1018e6d2455010623287d7037e02ec3cf858f0d3a1efc40c85b908d6117c40380410a3e17f46e3877106a62edc251889d116e23642b2817b05fd01065fe8041013310342768e051d55))) (q (ReplayFast.packedGroup 6 0x948aa81e70ec601a46c380a31bb20326710811f0191028e6c387830d3a45540f3833d0282028ca4e828110ee0a8a051c65322aa0c0c21e89ce80d300948aa81e7003a002c051883526b603cc03486d1166e35fc6798bb11a8e1c9c6b940f3804a45540f380a3106a4d6c6ec811f1c420cf4699801d0ec6002c07980c9060d03ce00680eb07862e9454f8b8f01822e5a075c00d19d62bc466f80c119c901a619e915505f201a409687cd04ae079c3b194eb1d5e22dc3238737022601a400684c1161e34ec5c78a7b1a55028e00e802522aa079c3e6800b028203ac132830310ee034407c80a3173e03ca051c6cf01462f6207cc01d004a079c19e8763001603ec1e18bb1040e03e45d740fb803a00940f3833d0ec6002c679820719e203e63c182fa81e7079c3e6826510ee45540a08257067a3abc32380e70dc20a8c5c640eb804a45540a0801d0f9a095c0f3833d001609b4928921906fe092c7d48301173e039ea758eaf116e1924525949d0f062cd46be8baf14f63582012c01d00160094067c9c1073a25c205fc5d9051902f63ac8b5681530ce43b885dd0346148c8308a070dd222a445788d110be191c48640878c8e03ca02bc25f020901461ea89af15e5009602b80250f8601441978e351f2a08e4043831680a3015c005801d00a200943e1875917860b1436c825d0152315405e8fa907aa0ad478a83eb16ba0c842f082d8817b002c00e8bc304ba09ac56687c30dba02f411b8a5328ea3e346e691c1032a363a05ec01d001630ec62a8bc304d62b343e18b5d029e1a2c555825d18fa4ad44648823112e04dc05285af1ea21a9463540a9817e015a02ec6dd0bca1d8405440578016007402880250f86015c34e86a318fa1e0c387822880af0074028800b004a015c71a92db07aa0f6c1ee80bd18aa01741198204810f085c28192ea80bb31cc2ec83dd07b60f5411d80eb02124bac02e86f7010e31f205ece35065e1f0c2798c7318d617e461d8b5d222608ec0dc81a30c2204047f982ad1cc1015e00e8051001631cc56680250f862f0c36c825d00ae315491d80bd01ce4d6c9d5819d18d6087c290827a817b17643e1875904b23abc05286491daa31f202bc051004a1d8405e87c3025200740058b5d25224e243b08bc304ba1b646398acd26fe3abc45b864914f631f405287832ad6149c66c8e1b2a9d0146012801d0016014402b839d0d4601ac59a40c58f0655ac86c8a1080af0144012829300a2007401287c3001609ac1ce825f156e1b6436e80c500ae01bc2f4823714a651d4195833110f61d040b3821703264be202bc6dd0f86053c3458dbb00ae2bc49ad83d51e224eac10590c9003600bc0648af2818b014405fc5e50ec2009436e80a98a2616d440781171dd1015e225864915562cd2028c025003a002c02b805117060e7435182af156e063c59a83c50d7e20f2028c057004a007400580511c6a4b6c1ea83db07ba0e74587818f15e20efc02e8b010dae043202bc01d004a002c3ac876100ae2e0c1ce825f055e2adc36c83c5015202f62f68d8c81533b4454f87a1088a211c58082df011a3b4a02bc761003a00943e1800b0eb201441978e3525b6087c1ea83dd073a097c0628b2315e217e42e883bf14d23b24279890116022a7c0dc8a4101f61b5c0d18f03228a12548834051804a0074005839d04be031455b817f078a1b643ac89031d5e22b439b8649166a2c8c32c8604808b0f1436c8176804b007400580a9008a3c045668c7f0da200943e284bd00ae053c3458051040e31f43c180bf1efa36f405e8f51255e379c71c803b055a0a6c0ca8f691eb23d0c17482810d020dec11884011e6502f625e868b029e0a9c05e40bf8f06007400584bd16ba1d640cc8c6b13520a6461d40bd9efa38e48e084630ffe08947b840518016007463f8f0104d62f0c12e83251eaa3d447a486bb033606643c18e2f1e7a0404803845707c244540284057804a03fc01280450152002c00e8c7f17860c9412e82c5097a2d747808759088a311c02b85d718d5015e192825d0bca1f1436887591fde4424273840b04023d04322868f24cd0096005801d008a31fc3688f010152031401280bd18aa48ec05f80cf01f20c8402b40f98016007462a8f8118d6171c2c98c46819f031462a923b159a2d740a7868b04423d0c7a88e1b22264a8c71c803b055a42a47b440bf808a002c00e8c7f018a02f462a8f012476009436882a1017e015e63585d90bf2344c27384ed00ae311a060c5d90a3e1dc42fe817a817f002c00e804505220a8406280bd18aa176491d8c7f004a081c63e86d1159a3c040548b5d029e1a2c1108f431efa3da47ac911307ce2204475868108fa058405240bd801600740228c7f018a00941038c7d0f061b4478080a90eb202f415080c127122d7405f86d10eb23abc39b957118d630ec2fc85a4817b002c00e804518fe0314012820718fa1b4478080a90eb202f4060c5ed040609346358115159a03446308c3b0b320b2205ec00b003a03141038c7d0f061b44566875927122d7405e80bf935203aa05ec8bd1fde22dc2768a7b188e41640524025801600740228c7f018a3c04054826b178609741928025040e315463e923b0bb21e0c827903b17de39b432880bf01ce4af41ea867d0c224102012c00b003a011463f8f010152081c63e80bd0bda) (q (ReplayFast.packedGroup 6 0x5a61ce8b1e81e303c40059429017728e405d40f1801603c44de88f9001626742fe872d02d20144243816d9b324edc2cb870b224103c6078905d001635e463c800b1aba17f45d580511ade05b467786cf015103c600591f122a2163c22f846b08ca16e422986ff029e3bf405980d101e200920e0c213073a19ba0cbcc5b073a2c52078c4870c16291c6a48f731ef238ec7ba853f0982124c07883f511221bb445b82710c4d064e0c98fcc832b088458f4193a28e245a0c7c785042106363b78406811713b4045417f9af235745d58b311b0a360c53d891b27d900760058a39003905ee2f9856c82eb141c2f385b510361fe4100861482e3448c3d9401d803a002c43880ba8167313c1ce8b08803b02cc00e416d801635bc02885230b4a33ba00ec01d001602ea052c0a5163505ae76c816b0daa1b6c3f98a6d14d6356c6c085971216433488f912106161bcc223921a82d73b643ab8dcf117a36646ad83771ab105462909377243a437c205850c82871dbc4b240f9873a311a05dcc79073a2cc2059c00b1471027636a91c527f9022e2fe80498c46246c986401da76609ac3bf815503d604ac3df808b14a645442c791f10d3a1dfc3af800b047e00945df85b308ca11ac00e83211cda02ec30983ed07960f6c19980fd02ea0274059882b21660124166861f03960a441538e648167003c4dd80f901650076005800f0f7e0fac1e58ba1003902ce00789bb117a283451188b70fe613e467c8afb19fe4d9c620408ba2a2163c8f887bf001620342dc85b308d604ac012847b029e3bf400786ff02860f6c1ee80e1011607fc07e80b313162c5473e825881670df431e80b282871efc1f681ff07d503e67b187f2813b059459783d316590106020886b1c89022e0a88226804b31b41ce8b24803b3b9451d400f8eb61d74627400b804a003c01480190f9a09b43f8800f005200740058a81004a00643e6826d040e47fc542400f801e009419e876301f202740458143286a25ea0a1d15502861f343c1833d24a24da41c3816d07b630e2045c09d01f2003c012833d02d645543e6826704ca0aa4045817082ef1f34133915504ca0aa419e817199f63b120b5c09d01f2003c012833d1a660cf4494409d81f21e0c0078025013a09440b0c0d10839027607c8783001e009419e87cd03ce45543e281db00420a0c14095271d520e3c67d809d07ba21e4710878310a21a1c6c5847081f3003c01280f902af1e1419e87cd0f8a39642d781b507160e1c25e8cfb07b61794ad98450825352dc71b40f9801e00943b1801d0f9a45543e281db1cb22f141ea83db07ba21e407c8129046e1074a3a8a1b168e12a403886dd09560b8a094c025067a0074003cd3311460bcc00340f98f8a1f3472c9155178a284c4ec856707ba0f6c43c81db03ce16d4754881b103a458c12384cf2a9a4a5435d409785363afa034c1411dd900863c18096801f00943e68069023e039c01287cd00d2047c3e1915503ce0cf400e800b001e2f1434e8b8307960f541ee826d0496008407c9369209a3cb421d888881f31d6407c4021804a1f0c3e6811f003a002c8ec8de7004103e6a328b83060203e45cf8b5e823f1f0ca9382731cb1039e3c29155067a1d8c1c380e7023e38d43728328823f06d43c292bd0f9a079c13692190496044e3e186dd03820cc476e40f38ec650c2073c33d0f0a0e2c0b587c322aa079c3b1854519f5003e034802522aa079c3e6833d003a002c00786b504e603ac92880f901cd003e03487c3004a1f346f3801d0016396400791d9004316f4006860b1a5a2952007c7c30f9a39646f39155067a0084367879b0dae03e471a832f25b6087c70d9113041e20e417883cb14664bac3608d2d001e41cc079400f801e345c6828599160103e63e18d331caa3b4c3ca40218f861f3472c8de704ae455419e80e71c6a0cbc96d86e504ca386c889820f10723cb4178803914664bac37486c1004203ce2de800d1c4900863b28ed300f2305421984250a6a2cd40108d2081cf1f0c3e6825722aa079c19e826d2432093c6998e5504963ea47698301270e039a051cd8d252a15242a682ba80d300948aa81e7067a00743b1800b00d203a4051869d1b0e0bdc075843d209a0a046d040eba2aa0bdc3c191d90f9a0cf43b185bd04a22ddc4bd40e986fe2f64053c0e912f5028e0128069001600748ec81e70f9a0cf43b180a301e6029c07580f9014600940349155003a002c8ec80f3014e03ac17b8785027a1f340f3925124322d1c57181b5257a545c086c3db295600d4380823322561224760886f240103ae3c2802522aa04f43e681e7067a1d8c075826505520bea075c0250f9a095c0f3801d0016494457192bd07961f441e08cf3040e33c2053d155025a1f3412b81e7067a1d8c3ac8eaf11fa191c39987370c92432c05380eb01f309946d040eb8f0a079c3e6925115c63474a8b40a79a7e13046a240a3804a4554034813d23b200740f387cd067a1d8c00585bd001a03cc05180eb12f603e43c180a7293a03ee33e837881f3476400685bd0d760752075c02523b2007400685bd0f9a095c0f3800b04a248643c18fa90d7603ac84983c1074e1f42079d1d900cd028e8aa813d23b204b43e6825703ce1d6475788e311fa1ccc39b8649113e432c2608d3b1a8a34ac8e885fd05460f2c0ab4069803a) (ReplayFast.packedGroup 6 0x63c0a8406597ae1d6436c88e9118e4ad46698903115a238c427884504ba1d843a287411956065c66085ef00ca000c80d8479056a4c1c41d82dd19920674046903480cb27cc380806522560f5c1db4065998227cc0ce81b10aee01944c4817b1991065e3b08cab0ec630a464683f9026a2b820a8c6df28ea330466485f902a2167c570418f97ae27cc1e283c1185232343b18bed07a22b843d287c5048233246608cd30b3e17e432885472256142c0ce840b27c905fe5eb817f048233520bfc5ef0ec21b8c74e41778c92097436c86a31d5d00ae015930c82d71b541e4813f02c308f416c415f9e3e1d3c05a41578ba633020a2c32f00dd05060898cc0827f0f2404e413d8a3e1dbc2ec85fd0b2218c404491d5121e244448a8891113e22ec51285630c4e011c47d8427082504a62c885fd0bb2147c31891d5121e245444888bb27fe4832089c5d11992174c2eb8cab01ce2dba07dc41b0daa0f143ae8c8d01f62dbc2ee86df021b17ac25c84b709ce11e46608903115a17e44f1842d243903ee38385eb13e604fc0a286df097212dc242820909a233041a683cb058e17442fc81151d3d03e60738cc90bde1b541e2875d03da067420d89a5196e507c66040eb81ce33245eb86d5078a1d7410f80eb22e6106c4d2955b196e33042c7894281d72f5c64685ef045e03ac0f894cd1f8903ae0968ccf01ce33241df875d0db2098c1fc885501d61e82063c5ef028e27d406340eb8ba23302073c5070b6a129206dc43d0f0210a2068cd1115c1033e1cd910281931d8c1ff8f2680330064013814c81471ef4428406989ae1c12028c5b50fa500e64808804804356bc55b400f878e0722005c0cf07460e7c49640078016001c4b08029001e057c1d18a74801f002c0038961073a26da003c039001e0084003833d22aa01a421e93b303ce1f343b194350f0a09944bd81af132e00cc154817719f60f2c1ea91dd29ae17cc2c7800b00a21cb448540519a8233ba01cc00f0042001c19e915500d210f40f387cd0ec650d43c28f5f2a4e2b8c12792191a661d340da92bd021a4d02010c021000e003c3e6811f01cd00860038785001e0cf43b187cd03ce45548a186bb02ae00840da818f07160e1c95e83db0072376417d85790ad206f40288dfb1bd10146895918b08e900e63c287630a4e440c1814021a33645a472c9183048a549c1f487a5059e078c1784007800e003c19e915500420a0401c93b300da1f34a93816101f603aa01cc00f000e45540f38763007203240a64039867a4554010828108d1001e01c800f000e1f3419e9155027a036c3a387c31cb22f141ea87c314a645543e680591062079471a9219022500e601c800f000e1f3419e9155027a036c3b2872d23b21dfc068878d11da432c4778891025a002c028816101462962028c00b001e00e400391d90f9a0cf48aa813d01b61dfc068872d0eca016490c8fa900a22fac2ea80f880a3003c00387cd22aa016490c925100720cf409e80db0e5a47643bf874700a103e66e783a31b95014635d80d100e21b7c73a85bd296e39e201cc00f000e1f3419e9155027a036c3bf812d23b2002c028816100724c6c4014051800e003c8ec87cd067a455409e80db0efe04b402c8763001601443e18e5914a648648f98fa90796200c116806f06622982068c58f097a0032028c00f000e1f3419e9155027a036c3bf812d00b247640058b3124a200e46c386bb00a21f1411b8a1303b609a2051ca47261a346a01ccd791b063b8c6ae8d851c02223a003c00f067a00e44388007001e1f3401c87c51cb245545e28a1307b60f7443c85670ec603e40f385e51d5216d440e881b08a2091c5cd91632a9a1b3201cc00f22aa04b43e6800b014609940af8039001a16f4068811f1c6a0cbc91b8e2481a3361c37f817f01a24bc41d18b1481a30e8c5844039801e455419e87cd0146099401c87650016057c068812d025238d496d8b83043e0f2c5238253121e244440f88f102822eac67791591add05066a8878c8253002c00787cd03ce455405180d104ca057c19e803900f205ac9c281410e8e361c35d81c102fe291c0e58d511216065c1e586cf0251072e0bf8d510c1606ec5239003121640840e283a916e5070670d8f2d246e0a1c1c283e11d4505ae37382e481471f348aa81e7067a1d8c005826d1a66093c5a39219049607ac06d8fa90e922f7c0b581c10f86379c05141c1a70a2fac0cb416b97be17ac8b188130b1e361c0bf924d11ee22ec5a181c10f3605ac60341c1832e0e8c6e241979b0e05fc6a894a081f31d1c617400f801e002c43880ba8167053c012868b092101463e283ed046247ca012c0f9160100763a18b36801f003c00591430175003e028801d0016072c05d800b001e1dfc0aa91f122a21efc2c78571137600940cb80b303820a3412c80c1158d072e00581eb017504a609483e8839317e42d041698fca2e12028c00b003a01440e481cb004a38d410f80bb0016454477e80b302d2163c0c941cb80160a7c05d41c980a2007496d800b079638d410f88ab0176002c8a8858f004a26540cb40f18bf2452448b405180160094078800b115602ec0058051090e45443df8efd0166163c0b48521122e130444788a50aee07245d48cec82d305a463241c98bf2245c0c9888f1122087c86588b707da188c1e5870b0f71))))) (q (q (q (ReplayFast.packedGroup 6 0x5c2d88035011f001c7cf94b0809b1f141188d0b024900d600b85b10b5e1d8c3e28013000e0e8c1cb89f3006a023c1ae87510e960d0461a92ab1d860132047c0170b621f142d7800707460e5c4f980350026379c711835b011e034c72f408f800e04649118cfb034e539a01ac00706be0d8c1a18e0b186a379c95482670076071c7514017800e1f1446f8017074603246ff8397011e3e0c1af83630e961d3c6f38e230d26262c75182310472422c4f983130069023e00988df014a0e8c0038397196e023c6558137111e226c05d858f0f8a0be471080c7030a060406e804d1bce0164751883501c20f8406b829d1cc903862c78007110e32344108cc0809b013484d40dd800e478caae83ea818f001c655851f0ab2031a05dc08f000e03246ff83a30026237c05283970f9632ac09980bb08c2053c66786ad1efa397c91b8e668177004c46f80a50746001c1cb8cb7011e32ac09b8899104a04cc2f087cb019237fc03880a5000e2f5c1e4899f193a043404981811de5023e06480071bfe005c3e285e50b6a02ec0a4830d011e255c3aa835d1c46034e14e82b31c95023e05d85b5033206240cd8e3d1ca608c411c808f1d360a74761827f1c8103261cb83a311be001ca574017872e237c00380171f3e52ba00bc0c90176005c0c480c90bca16d446f87c502920c344ab95a900a1032646f8013072e029400383a3003232dc6558137112a231c06486c3029e081c66740c997ae4ad466740178746237c1cb80070f8a004c3c38e51002e1f2c0528777196e32ac28f8137111e226c063c5650c02330200bc0170177527caa240178bca16d40a48ec3061a00c45188d350496005a052c397000e0e8c5b7404b800e0e745d9401380263c54037831100962e6410e8c391f7100960038f9f004a2b32025cf1500de0c4491e8237097a1f1400985e9000e042c0d8846705aa0f5c07082b117b608540f782eb11be16bc00387af1e4615ec7cf89d7004b0e44570401381a6037c06e887911be001c78a806f1732370c5cc860709be08dc2f480dd01a61f1403780131e2a129406680070b6a00943b18f23067e0d74acb8de705d21a5423881ab0f0e0322012c06f173212942da8f150c0e17cc1e5858f000e3e7c05281590ab2012c1e780bb004a0ae405c404b9732137c11b85e901ba034c3e28013019a39b402583bd21f5012e25285b5046e17a450181b3009611c48a681af20a1012e02580c683c7202456141c9800e2ae437187c303b6241c5648ac703c60cbc02f826b0d4609e435c81c883c7418c0edc0071f3e2b32044d15f0ef61adca2c88d5157e1e445628277158210342c7808883ab1d6436c90de8397109c32686708383001c0e041c9aa3a40ca0e0c80b194506f69768a5d0e3505fe69c817f013e34ea0bfc7bf1a6e1a7c14b41699562096c563415d8f4a48041f683110665053e7858cd4825f053c0a68059221904065fb867881df001c7cf406799ea2e1c0038ca107321c8c03340b3867e3e0c88681db1d5a396c751401b8eb225f200cc0071e42334a008c77f22864ecc0f5815c8017001c6404009803600243e0863b0bd220542ae81e9001602cc1ae835f00b208e41f5814d003200444e282c081671f04005800903d20cfc19e823125020faa00dc1e9254607a4004923706c5002e93c872100121f0431d85e9102a07a411886c3143a138443d80271bb204ba004c1e90aba1f0440a863b0bd206f400587ad003603bc004925902d21ad422b919b01c500263e0863b0aba07a440a85e9037a002c00d858b0df20024390927908ee190c8c5801f120a02ca077c7c10c7615740f488150bd206f4005801b0b161be43d680ef0e420c4c23b927904623eac8c540ef857a002492c86b90165006e37c814f00121eb49d2846f08da1a2c080864323161c8400d801f05ea3f1c244817f1e6e12447a980ef1e99002e0de87c10c7617a440a855d03d215ac39f800b019a1384307856b029e002450e86b9138a1a2c0bf8fc700023d3c7a98f4d1e6e123c077c5c31a1d002e2ae87c10c761cfc0f485e90ad620540a781bd00121eb438386170016496417a86b908c61124345817f1e963d247a78f511ea638bc7a684cb01de156c91689b880171f040f48721062649e450e83fb120a08c400580e0837b07a4431822a836b17f499c8630836313544fd41af8a964e620cbc5950b222b120c7c8270fc1004e00984e30c8105fe0bf955904be2f0a0bfd559181d05ee36a93fc80ab1b74161832f0c361fac4b992af075a0154125834b063e1fdc325848882af1b6435693fc82a31f84089c29d05663a32086cb6f17ae4dc464e40d181a23444655859f199103ee1b5953881f3308460d8c1d02522ae2075c3cd15e1039e3d281f6818f07cc0f7811b2a59027e0038094811b1ad411487831eed01960468cab02ae027c66a87c317ae17bc6c6883100ca0f14614409f811a32ac0c78cc1022601940a8408d97ae097436c85ef0eb227cc3b080e71992330436f8d8d022633540bf80c719a60e940758c29078a23a4422808d021a03ec210841901f20f94104408d8ca2023404f82dd0a8e0ad40d883d9077103ae32886df17da106c39240c797ae097436c8759191a0f0447488e3108a213c0758c29018e02349de40eb991a2f5c1fc80eb025a03e20a8c15717ae1b643ac943119aa) (ReplayFast.packedGroup 6 0x32dc4f7951719921ba42fc8314810f0c9436c825d0eb2027488482d90dd2103415a901b193901760038397199e00245eb86d904ba1d64005869d014a0f2402e814f064a006c64e8141013a3abc16c86e9010d01761cb800700122f5c05283c9199e1b643ac800b0d6a006495a88c700ba33242ee88e880bb0e5c0038ccf0016023c35a80190c92029434e89f30ec6363402e80710b9e32ac66080f102663b82004c007072e27cc047809901661b9471a92db0182144c11c92eb10fe18d400440c19c6a4b6c107832f000e1cd2059c099014a001c1cb8ccf0eb2002c34e89f3011e053c35d86d1016633242ee8221018232ac32980c7193a416465b85fd0b32283434683c31919031e66486d10eb203d4276822101aa381c3748de51919030604c80a5000e0e5c0478ccf029e002c35d80b319920884099859f1992064c66040b380e202ca05dc3c311d102ce00389f3070632ac2f086d100161a74078840d016219441e181b719190266047876328ee001c1cb89f3011e25ec005885b01661aec21b814f199e03a465587591992034403380bf196e1e046b4857108ca117c235809901e102ce00580070d6a0cbc71a92db003201bc10f83cb1982332465080d10bf2050a049c00b0026024c1cb80ad800e5104595409380160e4400b800b0026012e1cb8ac4802f002c0098007002e18942df90f5228637fc77b8b270e96163c2dc8b1306be019c583812d0a3e14fc44a888f118e432c0258b290d4e209c976404b88c22abc95a8b24802f0e5c005c013000e002c02580171991012e0039440802f004c87a80170b72019a00bc013000e002c2df877d195e1d2c3df8625002e012c0498bcf078a0f241e08c2116ce321431b8dff06be3bdc6f38cb90c163a8c300816503b24de2049c0070c4a024c662404b8026001c0058625198a012c049c461198e081c661404b8026001c0058017179e012c1ce8c208097001c2df877d195e43d42c7874b06be16e409681c1015a1b64661400b8016024c00b80070c4a16fc3df90f50efa163c0608759009618dc2dc8257017602cc23080c7017e329c0118ca88167012c00587bf21ea16e42df877d0e960d7c31280930b1e1d7c69980b307a20372063c0071966081c65a40b3801643d402585b90b7e1d2c699835f025a005c04980c10b1e1df431280071fea02cc6598c91193e1a8c2a140b3802e024c00585bf0efa43d42c780c10eb2012c2dc80bb018e1d2c699835f0c4a001c77b87bf017e096465383c10d4602cc64140c7800e2f2c05f8bc88177012c00587bf0c6e379c87a85b90c4a001c77b8013002e024c06085bf0efa1d2c36c86d101a602ec2308b3f1fea34ca05dc6d1000e32d42fe86a30c16391a025c0170126002c06085bf0efa1efc00380bb0da2012c23080c71969012e36c804b002d031e368800708c23bbc6138609018e32a2069c00717a6118466840bb802e002c2df877d000e034c00b8093001603043ac90f50b1e001c05d80bf073a306a05dc0bb0015035e3918b6c818343d42df877d000e32c40608c23018e16e465240c1800e16fc3be8cb10c4a332c87a858f0e961efc1af85b9025a3294512812908fa224437586cf26ca3332005c0070016005c0478007199e030400c86490126005c77b82070d4633543e1846117ae1b6412e8eaf07920f040528c8d067e3e0c059c0b31cdd030606b8763000e333c0498017002603d4086945b01c217f408c821f12ca189c1e588b5219618c4374815919aa205c0608cab10b6029470d83c307921ec46468dc917ad056600387c30cc63dda08cc01701ae043407085fd000e37fc0098ccf023233543e1870f1eed0466356860b17cd043632880070f02341c21e87031a121a5c944835c81eb16640688ecb196d03c6003848d1939038600383a3196d03760038b51025a022c23e8c91196a13b4096800716a2022c23e80f11959035e047801681a70e7460e408b991e32a4653808b193d03263ad875d1835031e2cf85fd0ee24aec063889103024442063d409257502fe060827c8127004c0338035012602ee2dc90f481271744027c007198100d6003800b812a002a00bc007002e00d45704017802e16e40038017009e2b540098ad921d242543cb90f30f4e2b7c3a48add0a9e4fb4205890f11861f7456d404f8b5a133200bc0071262004c56c806715a6005c0278ae114ee2b540498adb0db21b44551846115bd024e3b885fd0a3e16443ad934b015a5314481934d236a07ec07a88a109860c2c6c98564809f001c01ac09515b5005e0038adb002e025457040178f3a001c569875b0026019c56c8a7715aa16442df87bf08fa1d2c05f812d06be2ae2009c0bb002e004c01a88df153d00d646f804f0176005c58080710069013e02788df0176005c2308b370da61f142f18013000e2cc40498b0f081a009435680b107862bc419f910d1f0638341338de71d4620d417083ba81631d64883890312da095c44b9270812725c41c18024809f02ec00b804f11be2ada027c04f04ba237c05d80171661013e049848b009e004c00380c7019202c46db8db1053a0acc8b5925d1b2103266d993611ba1031e15782ad1b6e190c6d4404f8126122c009844506420abc1568295018e013c32193611d0d013e787804f1c4d031e75191c11e2502ee0038013000a002a01ac025002f)) (q (ReplayFast.packedGroup 6 0x4662f28deb0aad044e578800707322b3a088c5db0bba2a3a087c3cd27c104362df84611c5103d63ba81ca80bb530402e40f18bbe1502077c5d30e5103a643e83f081cf165c38440e1867a382a06ec18319f903562ef8ece81a70cf461a40c79c92392a05ec5ab1bd902e632f80b38bc6075a056c1131d4e0a6c83240ab89da3c3204fd2a92186186a047c39700a1012e003804b1841022608786290241021e1e6942a80cb106c82c85070b6a05d407380ab22e61fea02fc00700bd0186003806500c233aa032c01100bd01861cc8c8480bf32141cb8ae8807b00dc01e8f1c800b50149f54003800a018402f80510b72000c0328a9f078e16d4768875d0b562c6c5958b230a4617d447e85a521be2294578802188f247b40ce815e800b01842dc800300ca017c00285ab163616d45958b310042021c8398479164643043e188a90e1e231400c936f17c1021e00280030b72017c0108b31156e01840288065153e0f1c2da8ed10eba16ac58d8b2b1602021c32484ef0031021e36e858f0f8622f4757869d26c901964b4800480bf00144b4805f00c316e400180050ec22cc436b93911601017e00185b90b6a3b4454f85ab16362cac2fe8771000a163c0308b310eb22c8c291805f094e2bc419f8065079625940e2942a80cb0edc7fd819d043e09ea030c5b900062a7c55b83c90b6a3b442d58b1b16562c8c044805f8bfa1dc447e91b5094e22941e58af127ee47b2002c0050b6a16e40018b2b166e16ac58d858f16461744043805f00c22adc36a8b310eb2240c1e2806480bf000c2dc8005011e2bc4591805f0b6a2cac59b85ab1636163c580801d1f5a4f049ec88b708f206740af8ab7166217b405e83c500a222c4155824904d9023e00185b9011e11e4591805f000a16d42dc8003165616ac58d858f0a4617449e0801d00c22adc1e081d51661023e00185b900be16d45958b370b562c6c2c78b230ba2021c48a808f160200747d693d9116e2cc43b887b7075202f2047c0050b72000c59b841b09d22adc36a83c1120602263ac8b30810f16e42d580031636148c02f80050b6a2cac59b858f115a22ec7d68b0108361b7c28c405f800616e42d58b1b0b6a17f45954005800616e459b8b310da21d6454f85b5165616ac58d89711646148c2fa85a515e200141e383c900a22adc19f85a90032194432581b6800b000c2dc85b516562cdc2d58b1b0a4617d459886d10eb2163c76890df243a11e4273801d0bd6106c36f84ae8007000c00280071a5d00164b4800527260232002c05f0e5a0014354405f813e16ac58a8969013e017c2da858f0ed61e3447787571b8a2a649c98afb0bfa4edc89084310dd2139c9758ab080cb216c028405f8b6a16e405640038b6a16e4056809f0b1e1d9c358878d11da432c47788a700be16ac57d8b15276e4fb43748b2d000611e499f405f8b6a16ac2c786b109da176ca0d912080a30094028942900bd014602f8051159601942738ac7010e2b14a9a84ed0b522af456485b90d6e106c8af84772382039a043c05115962b1c03284e700be15842f985a901110196563805115960194564947d0b51019635b805f2b1a014456586d10d5a2b043b8805f0ef63cfca9a91250dd2194434986c7000e54ca02fcac701de2b3455f805f157a10340288acb0da61ab4047945915921bac0328086811f2b1c0778acd157e017c55e840d00a22b2c56280c709da049c2638ac881135164564405f83b6017c0638ac10ee251643068ac90be62b1c02884c51595017e56381db03a22b140288acb0f7e235456492b90b5101460e48051157a076c5638089159202cc06386b90b76144c36184a500be09ac550899f15121a8c7d840518392076c0698abd0f761ae42dc915f158e023c289880f00a248dc2db408f81a602e404740d3a8420092063c0d3158e2b2ca9a80ef159a031c35b85a91591031e56580c7157e2b040cb87712a6a019cab68ac5158e03bc56685a91592035444e890f14e218c421286e90ca24c2206ac5a915921ab4368851f1122229c45e8fb3144a103c06a86e903c6000a06ac631036a475448a84f1022222ec31381f90399031e55f8ac1032e2b1455e80c7030d034e55f8ac1032e019c56287c303922af40778acd0d72034c273821b15421b743959365158e509456440d3957e2b040cb953500ce2b1431180c7916e22441938ac6811f2b0456280ef159a47444878891064e2afc2dc808f269e2b2a05cc0ef159a44d43bf8ab90e965084a9a8ac90d720f2c1e68abb076a466c35182790c1641f2047c0ef159a2b142769429011d02260778acd0ef602244698abe811303bc566877b157a4d8c5638ac5081a177c0778acd226e163c35987bb2842022456095350dd21dc405c91311122109445b93510d2a189c32a821f23e20fba059c0ef28422b3204cc40d0c921a7c3ee8191118610aa009c6b90025023e30b9535158e18bc56487bf22bd021e4388ab880cb11fc5008698804b023c012405f80be05a202ec3d7076900260038ae1000e023c3b183970016333c34e800917ae097402e884d1956019404387c3013243ec64e40a5878223a204cccab0ec61b7478c80d10b8e3302043c00b0d3a001c0a780870d75019600380650bbe03c2043c325000e333c36c8651010e0f04646833f221a383424e8d9f07760f2c0ce8cc12856) (q (ReplayFast.packedGroup 6 0x2e5428f8057078a2d1403b8b8106a2026202fc01527624544026c3911995012e2f085d31739010e1e38056802b1efc874869d2762010c0268015097a012c1f986b904ae017c6a18d3d17161b443ac80610cbe1cdc69888570c02169466e406180be4ec40258015011612f40218b8b13021efc8748d3d0eb21ae46a186d1118e23a442b807480bf012c1f982570f7e43a435c913f0e960d7c8a893b11ca2005425e869d0eca1d2424c85e5008e37cc1c18a2708163c141238beb2b1217cc042805f00c2332a02fc59d1182432c02f4085810a334202fcef70f6e0f2c1f58d9f06422dd4a0a910700be32642f18b6a80bf18cc07d849719ad012e00a84bd00861efc874913f0e924ec46288b5918ea1ae45138c7b1886006c07f8bc0808f1efc7ee91510a5500569d8801518ea4ec400a80471886012c02685fd008631448a88c250f7e43a434e913f0eca1d1c36b805f16b21ae463d801b09da013c5e09125186e1ba46f2405f809617f43af85ed00a2017c6c68c7a808f00549d8804318a21efca33913e802b010c3df913f0e924ec48a8804722c600546534047a762454405193b122a2011c6628397164d011e2ed87bf21d21ae41f993b122a23bdc026869d1fba17f40238cd119963bbc2768dff15ba379c2cc80c7052a344a023c04d00864ec400a87bf21d21ae49d891511dee3f746ff8047010b0e5c5994061872e2cb2023c4ed10b6176c2fe860b008e26cc02783cb02b2215c009404d8f7e4ec47ee915119660e5c58b40438f7e4ec47ee91510a66010c6598c5d009a34040458d530e46215c6a58b950e2e338a026c7bf1fba4ec487486b91abe356436883f304ae003c34e80990a42352a021c533001e1efc874869d2762147c04283f30d72095c04480431af636040458dfd0132347a021d3b100c21efc299913f001e0fcc12b80891aea022c68c875b097a2e9c46b8c0b22a2332c3a5835f00b23f743af86e11bfe379c0a68e21165a013409289c502b6165415d8401008501863df93b121d21a7400783f304ae454428f86d100c20264051cc99072e2bf204cc40d281e03c2030c6d10f7e4ec400780890a3e1d6c2998fdd01161c8c42b81a51aca2e8c2d2806081171efc89f874b097a028c6994089944a224445b85d90b2217f445f86270796087c4ee4085a2a24ec4612808516b230940288fe30c02319a042c51f001e12f402585fd144a223c44d912900a1011e5d18b81173a2eb454d84ed0a46011a024d2af008100ae14592b307d5003e00787bf227e1d2c096835f011e0e44007d151005602640078139026a2a2a007c02b001e02648a88b6302622b4a015c02b001e4d3c3df913f0e9604b41af93b11fba45443af84bd00ce012464f8ca903822b4c2cc8ca50116008c3cc95548093003c25e8067269e00ac04c87bf1fba454409a8ad500922b62015c00f01324ec48a88ca7026a2b72007c0990eba4d3c09687bf227e1d249d88fdd22a2513c25f928d0aa6321c205800f19662dac64c8cd1198a32f41e386d309da1a244a7400f8f7e44fc3a4812d0aa21eb48a8928d097e154ca278099269e1d943a3874b276243a47ee80e70816321c3ae800f196a2db44f68c9b197e139405480df019a322c6018bd506aa0222007c69d001e32442fe802b192d003e375875d0da613b4042800f224902669a787bf227e1d2c096835f21d21a743b2874927623f748a88c25184e1bac04c84bf251a012c60c87e914f102668a893b10f7e44fc3a5812d06be30949a78c270dd63f7460e90e90d3a1d940648c1b01f217846118e03027e02643188bb3183201dc0254049826a454456f85fd0b224c343758049121e13b4461813d210e0d5c0cf40f98f7e44fc3a5835f276243a47ee91511692309425e86b9184e1bac07c41598b3213d20a7c14f052a0a6c721414f9c820ab47d34143893a422a08dc6490a3e14c44174091823602440ec812e828319240c84121965a2a647158ada8227001c07ac3911931039e1ce8ad8809f03d402780e7116e29ec089404f809e1adc3bd86510bba04840d18a0720c222a4374889f0d221094972864e82431adc9d786b70bba17f43b891f1024232ec1e6819512c904861e185dd0bfa1d64368881709a6088456b4113965a1d6436884a71641039e07a83c30bba229c0a08a071ad5013e1e180e70bfa044c487863302421d6436884a7009d04860038cce82270f0c07385dd114e05045038d6e81eb0f0c2ee93ed033e243c48a88a71176281c53d8b1e81cf17742fe80e702d9017e02585db09da011c2918c66808f16644c94015872e2c2a009c1210026053c08980150ef61e3c3be877f15da2b3c02f8ae70bfa050c13c8ef720fa02dc184818e802b00549d98112802b044c576801502aa2bba00ac14f0026017c08980150bfa16cc57340158dd61dbc0a7858f0026017c0908113127224d4986890f1222244c48a8891113e233c3ec88bb046a000c2d98ae500ce2b9c3ad8a250c4e147c53380f50a4a011c8ea84db11ca19cc12183730029053e0899151159e049c0a1c39100a105063ac9070824f044c3df83f321ea4ecc35c825715da2bbc0118aea8027044ca2c85bb15da21c4567827900262bbc5758a0f04ae097c09340138026044a093c3f300a1048634e811315d61ab43518aef15da1eec3bd91372ad61814395844d2051) (ReplayFast.packedGroup 6 0xe5c4ac4047825600048a185b91f0604b40238049009602241cb89ca80970e5c4ed4049872e2742023c0010b72450c4a2894b01122562022c9c3072e24e2021c03912b100ee2dd800080730e5c003839d004a002c35b86b9184a309c1038c22805300a40138024805300e42d580070a4e1df440c87a7286e10a42248796804f001c01480270f5637dc39e40298052099401c841713d6365a014c039083e105c0038d771ca222340038d771ca200e420b89eb0052011201ccda700764adc47f93c30f5a010c25092b71b4e00ec1ad87a70b560fc403c8de7007210d4084846e808b16ac0a480e106b900ee01d8043a0b2001c05e8da70d1e16ac000832f065a1aec912851b08e500ee9e187ad256e416400380bd05de0bd4861864301c500c62c78001000e0344018800d004a0e5c5958773007610f43c080d306ba0d7c02c80db0e9a0aa44398d6d2866099412286b517e61a6c08086e902e2055a01dc58f00020064033803b1442010c0608bf3079205dc6b6403b8b1e000400c800701a200943b98397161e00ec07980dd164614846b686d7081a192435180d5066a3e7201dc01900760402021c58f00020094080800d008600ec00c40438ec61944069930306ba375c1af403b840e35b2018c971145a167c532402d887253c42208588805700ac35186a7165d00ae59686ad1665008e5928af902822c9a00ac6a3051d003e28b83310e6100063df90e90d7200548a893b11ca21efc89f874b06be003c25e803107e6379c02c874700e2000469988351b161b8478f82bb0d960c640a18e1907d500063df8001002a4ec48a890e907e6095c0158023005a003c375913f1ca21a743a483830bca126478285f3261a244c3ec839702f62ac2018c03102323882007c02d002a0fcc12b80010f7e00ac0118fdd001e0e5c58a400f802a0fcc12b80010f7e00ac01186eb227e1d943a59151001e18c43da83cb19d20fac0a183b4801f00b400a83f304ae00043df802b004643a489f800f0d3a1d247ee803b008602241cb8b0880771bac8b1885b0076010e1cb8b248077245445d89130fb208d45bf402d802a0fcc12b80010f7e00ac01186eb21d2003c34e913f0e923f748a88cb1005a330c9f68089122632943ec9163046a325a016c01507e6095c00087bf0056008c87491511fba32c4375913f2762394434e8765097a2da456d803b005a1eca01dc90f122622443ec813702f632941c18bd0802b00548a8803b184600ac103800080770054047402ba2a200ac6668397165d00ae01d8001001e1efc874869d227e1d249d88fdd22a2192401580431ca20fcc6ff82571bce01141cb8e4f198e12f40238ca90116147c06a8c9a808f2db41c1916317d62f5463180b91935011602183f304ae45449d88e5100560004324800f0f7e43a434e913f0e922ca425e8a9d008a2c342f2838322c603a473e8ab515fe087c32f83c9016501160158b2900860004324803b001e1efc874869d0a66147c06a808b15fd010e00a9151008500ae00a91510056010e0478c26805700ec8a893b1000217f430b800f0f7e43a434e913f0e963f7477b83f306be37fc04482571bce010c56f802b19520494063814702c6025a021c35f0c920e5c58681471d922a74088866f1d5e0f241e18ab51dce049a01dc7bf1fba454465a8397163100568a8934f002a0e441ce8ade805732d456f8599198d00561c89151002a00aa016c601197500563df800121d20054375840b0d3a1b443ee88c11186432c46c81bc802b0e4400087bf1fba454400a82071961005601691510f7e44fc3a4800f00020e443ae8043002a0f1c1a8802316d212f48138cc31b8e329200ac0010dd61efc874869d227e1d9401d85cf0029010e37587490da21b4c64b916300ee329409e8cc28077000437587bf21d21a7489f87650e9245442a787e31fe21b3c00a803b097a266a016d1510f7e00041c8834f2aaa008c015c39d15b500568d888bd13f900063df913f0e9200b4000803b002a003c9d890e922a200ac34e8045009900ee2e7854f00cd00ae0168015069e003c3df90e90d3a44fc3a3874b27623f748a8803b13d232cc6658cc517a6097c021802b1911010e3df83bf07f2212c42990cb112e474451283cb194e0a9496d86090b9e3bbc082403b87220052015c0550fee37949438dc880034d3c000802d002a003c3df90e90d3a4ec48a88057081600ac02586d5078a1d7419283911996011405580670836044a015ccc51aea301419b83c504c64d52000c02d002a0d3c3df93b121d23f748a8875f0056118c0218001266237e43cc860b034a01240a9400180861efc8748463002a4ec47ee9151000227140b9803b07222b72000c2cb005a003c3df93b11fba122c3f184ad0c1606940008f7b1c76066c47340438f7e43a48a893b1005a003c7ee87bf08c600ac30581a5054a15347ad402d808603fc00a834f0f7e44fc3a48043093243a425f84bd00b6052c016950f269e011c2f293b122a23d9c14480e31d8e0d3c1f0806500be3344608844301b1017e1c88ccb16d6326400d8bd28087010c00a87bf276243a48a886b900af0e446684043802a4ec48a880430da61b5407a801527621efc89f915100ee012e9d18bd28087010c00a93b122a20e446534043897a005400787bf21d21a7489f93b11fba017c02584bd0086)))) (q (q (ReplayFast.packedGroup 6 0x10745878a9f0faa10341e180b08023003457087cd04ca006c00c915503ce0cf45988029166e1ab40108b010dae1d8c4b88b2b003a1b843288da100222c6c36294330ee219ea006c029166e006c00c8021002a004c1b280eb005a1ba4acf86512a66545c58d8027165600cc00e804f09ea2a7c42d800c804f00845808b310dae1d6400a80130ec651dc0138a9e805b00540758773166200a459b86ad00422c0436b80130ec6043c217890f003a1f1453494770b9e1c6454f40298052006e59880150cce1a8c324802d0f9a2b840758279031a2cdc00d860f065e027c8e080e280372cc400a86a3002600845808ab700360f040d68b0e805b2cc4351802116021b5c3ac80150026095c51f88c7005a2c3c2ef8031014a2ada018cb310d46008458086d704ae28fc463802d161e230445290cb002a004c018803b16562c8c2bb83a90e7500ee00a801300620f0c0238a9e80632cc40108b010d461b5c12b8a3f118e00b458785df118a3822016c02116022cc436b8759002a004c42d8a9f0bc602ea010c0211661009e4c68b228043008459b86d10eb200540098027153e0f0c0388b2b0066013c4818b1b115a416458789191645009e4b880a700422cdc01387cd04ae2cc435686d103ce216c587875b002a004c55b826d0782092c03880330075009e5708b23002a004c19d80eb0ee6216c587875b00422cdc2e9852100e21b7c595943329be30244878647114e03bc23c86c516621ba436886ad131e10bc6ea8ab680431d8ca188b23153e008482c802d15c2009c3e6402da0b22c3c29080150026068c2eb83c301d61c5c3508b2b0be616bc2ae4027867a1e1408f8a2880432c8c00a8013153e068c2eb83c31636395c0d088af10be473400440159662008401380150f861c3a010c019004e00544348033067e1d8ca188509153e008455b92eb05861be4050805c80430f240bb401596620054010833f000634ca00ac01503be014c00ac0270dca2c0459886d700422c3c2ef833f12e2095c1328267002a37241618f1f04460f2c0ce931500322c8c0db942b0d46171c3a38b1b051e163c01686e90b0d00a61398018802b009c5808b310dae0cfc6e4822303520f2c00a4021867e00841e58dc900372cc442d801b153d0086591833f166200c42f28b2b0042243c8e8873b1636045400c4021966200c42f28b2b28662c8c580885b153e178c4538455156e00a458d8021217d00c642d8a9f0062006e00d8ab68063009c3b192cc804f443401380310dbe2cc459b8ab704820064328825d064a1ab43ac8971168e01c40038b2b15c200cc0b58a9f10b617bc5f68b0f1646151c895809b033a08241e591da80770c940b0809c80673b4442d806680632cc455b825d166e0c943ac8b01088a000c54f4027867e1d8c78f8dc90dc206741e5910d04ae09941338ebd0a22194453e8b1b016a1ba43b884790f6a243c4538fa11645005637480150031000e55b825d0ec62c0436d8003126e17a411b87c5161e36342ef840d166e0c9435694150cca139c46492311be2225c5338b1a80072adc018800312d21e8c205802680632c04587840d004e2c8c046825d00321a8c01885c6804f097458086db166e007419286ad2829006e580801b0bc60f2459b808d02ee0062002c005000e02541cc89e080231e0c3b1811d080a00ca002c005007600444c280050086266401389bf00e2285402286dd1506006c5394045808626640028027137e01c450a86db002226142f183c900fe020c79285e514a228ac41d875b21b9010e008800501fe28ac021885d008a28243868a15130a178403f808300fa294441d88af104a16144df81b700a6191c12b8a73081a126a022c011130a00143e2807f00fa02041d283c3258a0ebc1d889bf07960cec4f887cd22aa06ec1f591ad05c23be2021c07f010622b40224011800a01ec03f80810022010c02489bf28ee29cc3a0804d15061b4402a804b28fe2822025c7f700950156021800501fe28ac2e98a50809b010c0a2800480971b8416183948093010c00280478bd21f143b18a68808b20ec5284043800a01bc0028a731332097436c807d01020c8416d8843118a4ad40e7806b010201f44cc825d0db20c8416d8841114a210c46280110622001411b87c500f601fc0418a8317de1ab40b3865f14361cdc2f985cd14a1004678a800580860044002896e804f001c1c889f0800b00e4021801114a2174403f808300fa3aec4578825000a29240228a2b004e29144cc8985079208840e94045808600440028a4914a201fc0418ebb115a245445488930bf2174403e875b0a42167c29f8285025a05e40c5915513e2537c3198773079628243d98d9f253e1ba4a9994ad008a0dc413c88d12a32073a022ceeb23823902002c0430022294403f80831d76229c45b88a9113e17e42cc8523000a1dc409d8a7b0aca27c44c2817923b23ad451540118002163c02591432766004402385b9039e0114033804d00921dd402a839713a901562fe807f0106148c002827b274e272c0bc8eb4809b01fc4a8894b010e24c2025c0010096013401c85b912890136000858f1d6a0134028813312ea015439189a280ab00042c7808300fe44e44da404d810601fc41d88a9112600042c78eb50f7e1d7c4368139123e0f4449f913912bd012e01c89508087298c021801113b6) (q (ReplayFast.packedGroup 5 0x32012c01500e6274c1358015056600848068009000a063c0039223041a0d7c091816e804300540398005015a0024159818f1d46274c1cb81fb0042032c07e832d1e2600dc01280271b3e28640df81c31a29009e00a807313a63a8c010832d04d50096844802504d5008610f801500e63a8c4e982b3001e03dc01382cb05ce00847894027801e00540398ea313a603dc199815d001e00540398ea305660c4c01389d323ae378c0158747296d00ae36486c71f0a09ac127874d07660d7a013c74f296d008600a803700e6001405681fb00120acc0c789d3072e277c4e48f5d037e070c02c8fed0c7a367c1d688f2800b00540398ea313a60acc0078009072e0f84188900d004e16fc049802b20ee042c19982cb000a0b9c78980370041001600280150566003c0398ea30622009c312800713a616fc049802b20ee01a46aa810b01ee415c18283330596185c3be874b07c2403407683e300c617c4a5d83a529820f5c83e84bb03fa470a015c61707c2403430f910120f900860fa82151392070c7f64015802a008474b401780061efc00b402180120e641cb80030f7e007400bcde70c6d00560048399004218940078009072e00aa007c009072e001c00e87c3004e241c8a1800102aa1ae477b85b90e96005c007863706be483c096802d0796303413c80151d2e1a8c5848089162900560188009004e007400085b922860e5c48386b9002e05543a5835f025a00b41e58c0d04f2001c77b86370f86003c9078ea307c201642308b47021a3fd421180af037e0acc01e801480630024013801d000216e48a18397120e1ae400b81550e960d7c096802d0796303413c86370f86003c90780071bfe3bdc72082b31f5d00b600e80270d7218dc3e18907001e483c00391431bfe3bdc004818f02a20a74159836b1c8100a69449594804f00241cc8021872e000a005c02507d5002600580350011002e0038021004e002c35c8adf2286000465a85bb0b72331c65480890266035a013c021000e002c34e86b90d6e33346688c9b228600043248cb50b1e16e40c88ca88043450c9d980010b1e16ec2dc80070042081c0138ada8043001c010806719962b746598cc5194e1b4405f4027800e081c3758cb1198604a46524025a21a050c6cf40218eb21d6c652401d8032006e01c805080330e7c00c8391073a001c9d9800b15ba1ae456f820715b500660038391073a2b8200ad54b201900468aa8f8322e10036ab781b88007009400a802116022cc43ac801b0032003455b800304ba2a7c46b8b370d6a03147bb400d80422c0459886d7002a004c4b88029166e1ab40068ae103ce1f3413280111d52) (ReplayFast.packedGroup 4 0x440048399072e000c00085b91c5a00347c1833f01223c7a006c00907320e5c0018e2d043e004400085b90b76019c2c780050036005c005869d001e001c8b88e1900262644442800d138e2c940bf8023162500460048399072e000c00085b90b76019c0028eb708d6163c003801b1bfe005c00780111c5a053c071821f06ce0dbc0108013001a2ca4592817f1626046c59340219f060cfc02c809124320eea008c009000e006c0028399072e000c00085b90f1e1efc00b8e510ec6002c007831107c22fbc1998bdb07be00441278b47025e033c036401b802e001400791430d75005e0048399072e4ecc001400b80120e641cb80032286006400d80010b1e1efc0078009072e27749d985b90b76087c0058067002600345948b27040e2c92006c009079a003c0048397001a2c640618b32802b1de408d400d80120e5c3b989650bfa2c541038b16800b0024002836d05220a741cb8019000e003413a8fa32a620d8c028400d801200141b48295053a007400680ad24ba425a006c00907320e5c00680171d4500360068219000e3ae44198f82801b0024002836d05360a5414e8fb724ba394a002c00f00120e5c00c8007002a01cc15989d31d46378c002818f00424034083820d244603dc7ae802505960ba417381171e26039401f8fed03ba))) (q (ReplayFast.packedGroup 3 0x440068021016e003c8458012801f002c003800d00120e641cb8003000a006c000846b002200842dd80b7001e004ea0d8040801f007c00483970732000c0028007003600042358011001a0084009833b00163ae410a83e10b7216ec0338eb70b1e005c00782e7004604840be8a9315222a6c00a8a9c80470044133801f002e003c005800907320e5c0018005003600042dd85b90f1e1d8c1e5869d025a315c3238023181a2c9a011c279031a3a4a00fc00b000e00340048399072e000c0088021002e003c70c928707c239444bd802f003e2d347184021800216e48868f83067e050c13382e907763fc40f08834801b) (q (ReplayFast.packedGroup 1 0xc6c18e81032b39001600e8001000e00a2001c01d0002001c8b5958723c50006004839700320144005800500120e641cb80070036000c000846b0b76) (ReplayFast.packedGroup 0 0x380012a6600740018ef7000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37370 : (runProg 6 (evenMask 217) (s37370,get4 s37370 0) p37370).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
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
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 51] [57] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h76 h84 h94 h96 h100 h109 h114 h117 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37370 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3413,Z7392,(R u1 Z4 1)⟩,⟨(R u7 Z719 7),Z4403,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1695 65),(R Z5285 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u63 Z2413 63),Z6662,(R u63 Z2413 63),(R u63 Z2413 63)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3670,Z7632,(R u7 (R u1 Z206 1) 7)⟩,⟨Z958,Z4704,Z958,Z958⟩,⟨(R Z1897 u53 53),Z5420,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2649,Z6800,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z365 71),Z3875,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1141 7),(R Z4857 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2061 100),Z5720,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u117 Z2863 117),Z6926,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u28 Z552 28),Z4088,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1386,Z5007,Z1386,Z1386⟩,⟨Z2235,(R Z5854 u114 114),Z2235,Z2235⟩,⟨(R u121 Z3058 121),Z7174,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3454,Z7486,(R u65 Z25 65)⟩,⟨Z771,(R Z4568 u114 114),Z771,Z771⟩,⟨Z1756,Z5320,Z1756,Z1756⟩,⟨Z2472,Z6725,Z2472,Z2472⟩⟩,⟨⟨Z289,Z3722,Z7724,Z289⟩,⟨(R u28 (R u20 Z981 20) 28),(R Z4768 u76 76),(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,⟨Z1954,(R Z5465 u109 109),Z1954,Z1954⟩,⟨Z2668,Z6835,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z424 65),(R Z3976 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1182,(R (R Z4878 u76 76) u109 109),Z1182,Z1182⟩,⟨(R u57 Z2089 57),Z5745,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2911,Z7017,Z2911,Z2911⟩⟩,⟨⟨Z605,Z4260,Z605,Z605⟩,⟨(R u28 Z1410 28),(R Z5036 u114 114),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2258,Z6006,Z2258,Z2258⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7209,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3527,Z7535,(R u1 Z41 1)⟩,⟨(R u1 Z823 1),Z4604,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1808,(R Z5367 u114 114),Z1808,Z1808⟩,⟨Z2504,Z6751,Z2504,Z2504⟩⟩,⟨⟨(R u7 Z316 7),Z3775,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u117 Z1056 117),(R Z4790 u76 76),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1986 7),(R Z5486 u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u117 Z2761 117),Z6879,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z476,(R Z4008 u76 76),Z476,Z476⟩,⟨(R u121 Z1270 121),Z4927,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2161,(R Z5777 u114 114),Z2161,Z2161⟩,⟨(R u121 Z2951 121),Z7076,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z653,Z4308,Z653,Z653⟩,⟨(R u62 Z1509 62),Z5203,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2306,Z6174,Z2306,Z2306⟩,⟨(R u126 Z3304 126),Z7267,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨Z88,Z3606,Z7599,Z88⟩,⟨(R u20 Z880 20),Z4666,(R u20 Z880 20),(R u20 Z880 20)⟩,⟨(R u100 Z1859 100),Z5388,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2584,Z6776,Z2584,Z2584⟩⟩,⟨⟨(R u71 Z333 71),Z3831,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1103,(R Z4811 u76 76),Z1103,Z1103⟩,⟨(R u71 Z2022 71),Z5552,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6899,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z515,(R (R Z4028 u76 76) u114 114),Z515,Z515⟩,⟨(R Z1339 u94 94),Z4955,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2207,Z5809,Z2207,Z2207⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7112,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z685,(R Z4347 u114 114),Z685,Z685⟩,⟨(R u96 Z1640 96),Z5230,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u62 Z2367 62),Z6426,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3353,Z7308,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3425,Z7408,(R u1 Z12 1)⟩,⟨(R u7 Z725 7),Z4415,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1706,Z5296,Z1706,Z1706⟩,⟨Z2434,Z6694,Z2434,Z2434⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3690,Z7667,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z967 u84 84),(R Z4735 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1919 u109 109),Z5426,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2656,Z6806,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z369 71),Z3879,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1148 7),(R (R Z4862 u76 76) u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 Z2068 100),(R (R Z5726 u109 109) u114 114),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2879,Z6940,Z2879,Z2879⟩⟩,⟨⟨(R u28 Z556 28),Z4190,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R Z1390 u92 92),(R Z5015 u114 114),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2239,Z5962,Z2239,Z2239⟩,⟨Z3071,Z7193,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3470,Z7493,(R u65 Z29 65)⟩,⟨(R Z782 u32 32),Z4582,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R Z1787 u36 36),Z5325,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2478 u64 64),Z6731,(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨Z293,Z3737,Z7783,Z293⟩,⟨(R u28 (R u20 Z985 20) 28),(R Z4774 u76 76),(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨Z1965,Z5470,Z1965,Z1965⟩,⟨(R u20 Z2675 20),Z6857,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u65 Z431 65),(R Z3986 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1210 96),(R Z4886 u76 76),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u121 Z2117 121),(R Z5755 u114 114),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2923,Z7038,Z2923,Z2923⟩⟩,⟨⟨Z621,Z4278,Z621,Z621⟩,⟨Z1450,(R Z5044 u114 114),Z1450,Z1450⟩,⟨Z2269,Z6021,Z2269,Z2269⟩,⟨(R u126 Z3204 126),Z7221,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3550,Z7556,(R u1 Z45 1)⟩,⟨(R u65 Z845 65),Z4615,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1847 100),Z5373,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u57 Z2509 57),Z6757,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z320 71),Z3782,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1070,(R Z4794 u76 76),Z1070,Z1070⟩,⟨(R u7 Z1993 7),Z5492,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u117 Z2769 117) u125 125),Z6886,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z486,(R Z4014 u76 76),Z486,Z486⟩,⟨(R u121 Z1277 121),Z4937,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2175,(R (R Z5790 u109 109) u114 114),Z2175,Z2175⟩,⟨(R u121 Z2956 121),Z7084,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z658,Z4330,Z658,Z658⟩,⟨(R u62 Z1520 62),Z5212,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2319 u61 61),Z6270,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3318,Z7278,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3613,Z7615,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z911 u84 84),(R Z4675 u114 114),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u100 Z1863 100),(R Z5394 u109 109),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2619,Z6785,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z337 7),Z3839,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1115,(R Z4819 u76 76),Z1115,Z1115⟩,⟨Z2032,(R Z5566 u114 114),Z2032,Z2032⟩,⟨Z2825,Z6903,Z2825,Z2825⟩⟩,⟨⟨Z531,(R Z4038 u76 76),Z531,Z531⟩,⟨(R u28 Z1346 28),(R Z4960 u114 114),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2219,(R Z5821 u109 109),Z2219,Z2219⟩,⟨(R u57 Z3020 57),Z7124,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z696,Z4352,Z696,Z696⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),Z5261,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨(R u126 Z2390 126),Z6506,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3373,Z7326,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3441,Z7438,(R u1 Z16 1)⟩,⟨(R u71 Z740 71),Z4536,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1734 u36 36),Z5304,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6714,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩⟩,⟨⟨Z264,Z3708,Z7677,Z264⟩,⟨(R u28 (R u20 Z972 20) 28),(R Z4741 u76 76),(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨Z1931,Z5455,Z1931,Z1931⟩,⟨Z2660,Z6813,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z389 1),Z3883,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1163 71),(R (R Z4868 u76 76) u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2072,(R Z5732 u114 114),Z2072,Z2072⟩,⟨Z2888,Z6965,Z2888,Z2888⟩⟩,⟨⟨Z561,Z4220,Z561,Z561⟩,⟨(R u28 (R u20 Z1396 20) 28),(R Z5021 u109 109),(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,⟨Z2243,Z5977,Z2243,Z2243⟩,⟨Z3118,Z7198,Z3118,Z3118⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3501,Z7498,(R u65 Z33 65)⟩,⟨(R u96 Z794 96),(R Z4592 u109 109),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1791,(R Z5332 u109 109),Z1791,Z1791⟩,⟨Z2486,Z6735,Z2486,Z2486⟩⟩,⟨⟨Z297,Z3754,Z7827,Z297⟩,⟨(R u20 Z989 20),(R (R Z4778 u76 76) u114 114),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1972,(R Z5475 u114 114),Z1972,Z1972⟩,⟨(R u20 Z2684 20),Z6868,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨Z452,(R Z3991 u76 76),Z452,Z452⟩,⟨(R u96 Z1228 96),(R (R Z4892 u76 76) u114 114),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2131 u109 109),(R Z5763 u109 109),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z2930,Z7048,Z2930,Z2930⟩⟩,⟨⟨Z628,Z4288,Z628,Z628⟩,⟨(R Z1472 u61 61),Z5054,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2274,Z6045,Z2274,Z2274⟩,⟨(R u63 Z3231 63),Z7226,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3568,Z7563,(R u65 Z65 65)⟩,⟨(R u65 Z853 65),(R Z4643 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1851 100),Z5377,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6761,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u71 Z325 71),Z3789,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1082,(R Z4802 u76 76),Z1082,Z1082⟩,⟨(R u71 Z2007 71),Z5500,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z2783 62),Z6890,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4019 u76 76) u109 109),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u28 Z1299 28),Z4943,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2185,(R Z5796 u114 114),Z2185,Z2185⟩,⟨(R u121 Z2963 121),Z7091,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z675,Z4335,Z675,Z675⟩,⟨(R u63 Z1569 63),(R Z5216 u114 114),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u62 Z2351 62),Z6357,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3322,Z7284,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3635,Z7621,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z915 u114 114),(R Z4686 u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u100 Z1867 100),Z5400,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2634,Z6790,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z341 7),Z3860,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1126 u94 94),(R Z4824 u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2050,Z5579,Z2050,Z2050⟩,⟨(R u63 Z2834 63),Z6912,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4044 u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1352,Z4972,Z1352,Z1352⟩,⟨Z2224,(R Z5830 u109 109),Z2224,Z2224⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7148,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R Z703 u94 94),Z4363,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),(R Z5269 u109 109),(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u96 (R (R Z1658 u92 92) u94 94) 96)⟩,⟨(R Z2396 u109 109),Z6526,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3380,Z7347,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3447,Z7474,(R u65 Z20 65)⟩,⟨(R u71 Z748 71),Z4554,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1743,Z5316,Z1743,Z1743⟩,⟨Z2455,Z6718,Z2455,Z2455⟩⟩,⟨⟨Z270,Z3715,Z7712,Z270⟩,⟨(R u20 Z977 20),(R (R Z4745 u76 76) u114 114),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1948,Z5459,Z1948,Z1948⟩,⟨Z2664,Z6817,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z415 65),Z3914,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1171 71),(R Z4873 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2076,(R Z5738 u114 114),Z2076,Z2076⟩,⟨(R Z2899 u64 64),Z7003,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u28 Z565 28),Z4247,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u28 (R u20 Z1403 20) 28),(R Z5029 u109 109),(R u28 (R u20 Z1403 20) 28),(R u28 (R u20 Z1403 20) 28)⟩,⟨Z2249,Z5994,Z2249,Z2249⟩,⟨(R Z3123 u92 92),Z7202,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3519,Z7516,(R u1 Z37 1)⟩,⟨(R u96 Z804 96),(R Z4598 u114 114),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u100 Z1796 100),Z5337,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2500,Z6744,Z2500,Z2500⟩⟩,⟨⟨(R u7 Z306 7),Z3760,Z7847,(R u7 Z306 7)⟩,⟨(R Z1046 u53 53),(R Z4784 u76 76),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1976,(R Z5481 u109 109),Z1976,Z1976⟩,⟨(R u100 Z2709 100),Z6872,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨Z459,(R Z3995 u76 76),Z459,Z459⟩,⟨(R u57 Z1242 57),Z4921,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2151,Z5771,Z2151,Z2151⟩,⟨(R u57 Z2946 57),Z7055,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z649 u109 109),Z4294,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5198,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u100 Z2282 100),Z6094,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7259,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3591,Z7582,(R u65 Z69 65)⟩,⟨(R u20 Z868 20),Z4655,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R u100 Z1855 100),Z5383,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6765,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 Z329 71),Z3827,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1098,(R Z4806 u76 76),Z1098,Z1098⟩,⟨(R u71 Z2016 71),Z5540,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z2790 62),Z6895,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z500,(R Z4023 u76 76),Z500,Z500⟩,⟨Z1313,Z4947,Z1313,Z1313⟩,⟨Z2189,(R Z5802 u114 114),Z2189,Z2189⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7103,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z679,Z4342,Z679,Z679⟩,⟨(R u96 Z1582 96),Z5224,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u62 Z2360 62),Z6386,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3335,Z7293,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3647,Z7627,(R (R Z188 u76 76) u84 84)⟩,⟨(R u20 Z926 20),Z4699,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1871,(R Z5406 u114 114),Z1871,Z1871⟩,⟨Z2644,Z6794,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z361 71),Z3866,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1132 7),(R Z4852 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2056 u36 36),(R Z5711 u114 114),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u117 Z2854 117),Z6920,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z547,Z4064,Z547,Z547⟩,⟨Z1379,Z4977,Z1379,Z1379⟩,⟨Z2230,(R Z5841 u114 114),Z2230,Z2230⟩,⟨(R u57 Z3034 57),Z7164,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z710 7),Z4388,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1672 1),Z5278,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u63 Z2404 63),Z6622,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3386,Z7380,Z3386,Z3386⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3415,Z7395,(R u1 Z5 1)⟩,⟨(R u7 Z720 7),Z4404,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1698 65),(R Z5292 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u63 Z2415 63),Z6674,(R u63 Z2415 63),(R u63 Z2415 63)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3675,Z7637,(R u7 (R u1 Z207 1) 7)⟩,⟨Z961,Z4723,Z961,Z961⟩,⟨(R u117 Z1900 117),Z5421,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2651,Z6801,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z366 71),Z3876,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1143 7),(R Z4859 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2062 100),Z5722,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u117 Z2864 117),Z6929,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z553,Z4103,Z553,Z553⟩,⟨Z1387,Z5010,Z1387,Z1387⟩,⟨Z2236,(R Z5855 u114 114),Z2236,Z2236⟩,⟨(R u121 Z3059 121),Z7182,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3456,Z7489,(R u65 Z26 65)⟩,⟨Z773,Z4570,Z773,Z773⟩,⟨(R Z1763 u114 114),(R Z5321 u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R Z2475 u64 64),Z6726,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨Z290,Z3732,Z7728,Z290⟩,⟨(R u20 Z982 20),(R Z4769 u76 76),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1955,Z5466,Z1955,Z1955⟩,⟨(R u20 Z2670 20),Z6837,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u65 Z427 65),(R Z3982 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1186,(R (R Z4881 u76 76) u109 109),Z1186,Z1186⟩,⟨(R u57 Z2095 57),Z5750,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2914,Z7022,Z2914,Z2914⟩⟩,⟨⟨Z609,Z4271,Z609,Z609⟩,⟨(R u28 (R u20 Z1414 20) 28),Z5037,(R u28 (R u20 Z1414 20) 28),(R u28 (R u20 Z1414 20) 28)⟩,⟨Z2261,Z6010,Z2261,Z2261⟩,⟨(R u126 Z3200 126),Z7213,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3530,Z7552,(R u1 Z42 1)⟩,⟨(R u1 Z825 1),Z4610,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1817,Z5368,Z1817,Z1817⟩,⟨Z2505,Z6753,Z2505,Z2505⟩⟩,⟨⟨(R u7 Z317 7),Z3776,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u117 Z1058 117),(R (R Z4791 u76 76) u109 109),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1987 7),(R Z5488 u114 114),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u117 Z2764 117),Z6881,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z483,(R Z4010 u76 76),Z483,Z483⟩,⟨(R u121 Z1271 121),(R Z4931 u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2162,Z5780,Z2162,Z2162⟩,⟨(R u121 Z2952 121),Z7078,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z654,Z4315,Z654,Z654⟩,⟨(R u62 Z1510 62),Z5206,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2310,Z6182,Z2310,Z2310⟩,⟨(R u126 (R u96 Z3305 96) 126),Z7268,(R u126 (R u96 Z3305 96) 126),(R u126 (R u96 Z3305 96) 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3608,Z7602,(R u7 (R u1 Z89 1) 7)⟩,⟨Z882,Z4667,Z882,Z882⟩,⟨(R u100 Z1860 100),(R Z5390 u109 109),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2585,Z6779,Z2585,Z2585⟩⟩,⟨⟨Z334,Z3833,Z334,Z334⟩,⟨Z1105,(R Z4815 u76 76),Z1105,Z1105⟩,⟨(R u71 Z2023 71),Z5554,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z2812 126),Z6900,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z517,(R Z4030 u76 76),Z517,Z517⟩,⟨(R (R Z1340 u92 92) u94 94),Z4956,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2210,(R (R Z5817 u109 109) u114 114),Z2210,Z2210⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7113,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z689,(R Z4348 u114 114),Z689,Z689⟩,⟨(R u96 Z1641 96),Z5233,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u62 Z2368 62),Z6442,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3355,Z7309,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3427,Z7417,(R u1 Z13 1)⟩,⟨(R u71 Z733 71),Z4416,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1712,(R Z5298 u114 114),Z1712,Z1712⟩,⟨(R (R Z2448 u109 109) u127 127),Z6698,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3691,Z7673,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z968 u84 84),(R Z4736 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1924,Z5428,Z1924,Z1924⟩,⟨Z2657,Z6807,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z370 71),Z3880,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1149 7),(R Z4863 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u100 Z2069 100),(R Z5727 u109 109),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2881,Z6943,Z2881,Z2881⟩⟩,⟨⟨Z557,Z4192,Z557,Z557⟩,⟨(R Z1391 u92 92),Z5016,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2240,Z5966,Z2240,Z2240⟩,⟨(R u28 Z3081 28),Z7194,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3471,Z7494,(R u65 Z30 65)⟩,⟨(R Z783 u32 32),Z4583,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1788 u36 36),Z5329,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2479 u64 64),Z6732,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨Z294,Z3738,Z7785,Z294⟩,⟨(R u20 Z986 20),(R Z4775 u76 76),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1966,Z5471,Z1966,Z1966⟩,⟨Z2677,Z6858,Z2677,Z2677⟩⟩,⟨⟨Z436,(R Z3987 u76 76),Z436,Z436⟩,⟨(R u96 Z1217 96),(R Z4887 u76 76),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u121 Z2119 121),Z5759,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2925,Z7039,Z2925,Z2925⟩⟩,⟨⟨Z623,Z4280,Z623,Z623⟩,⟨Z1461,(R Z5045 u114 114),Z1461,Z1461⟩,⟨(R u100 Z2270 100),Z6022,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u126 Z3205 126),Z7223,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3563,Z7557,(R u65 Z62 65)⟩,⟨(R u65 Z847 65),(R Z4624 u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1848 100),(R Z5374 u109 109),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u57 Z2515 57),Z6758,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 Z321 71),Z3784,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1076,(R Z4796 u76 76),Z1076,Z1076⟩,⟨(R u7 Z1995 7),(R Z5494 u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u117 Z2770 117) u125 125),Z6887,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4015 u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u121 Z1279 121),Z4938,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2177,(R Z5791 u109 109),Z2177,Z2177⟩,⟨(R u121 Z2957 121),Z7088,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z663,Z4331,Z663,Z663⟩,⟨Z1553,Z5213,Z1553,Z1553⟩,⟨(R Z2320 u61 61),Z6281,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3319,Z7279,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3620,Z7618,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z912 u84 84) u114 114),(R Z4681 u114 114),(R (R Z912 u84 84) u114 114),(R (R Z912 u84 84) u114 114)⟩,⟨(R u100 Z1864 100),(R Z5395 u109 109),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2620,Z6787,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z338 7),Z3854,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1118,(R (R Z4820 u76 76) u114 114),Z1118,Z1118⟩,⟨Z2038,Z5570,Z2038,Z2038⟩,⟨(R u63 Z2830 63),Z6904,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z535,(R Z4041 u76 76),Z535,Z535⟩,⟨(R u28 Z1347 28),Z4961,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2220,(R (R Z5823 u109 109) u114 114),Z2220,Z2220⟩,⟨(R u57 Z3021 57),Z7139,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z699 u94 94),Z4358,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),(R Z5262 u114 114),(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨(R u126 Z2391 126),Z6510,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3375,Z7329,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3443,Z7455,(R u1 Z17 1)⟩,⟨(R u71 Z742 71),Z4546,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1735 u36 36),Z5305,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2452 u127 127),Z6715,(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨Z267,Z3710,Z7683,Z267⟩,⟨(R u20 Z973 20),(R Z4742 u76 76),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1936,(R Z5456 u109 109),Z1936,Z1936⟩,⟨Z2661,Z6814,Z2661,Z2661⟩⟩,⟨⟨(R u1 Z392 1),Z3884,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1165 71),(R Z4869 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u100 Z2073 100),Z5733,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2890,Z6969,Z2890,Z2890⟩⟩,⟨⟨(R u28 Z562 28),(R Z4230 u114 114),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u28 Z1397 28),Z5022,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2245,Z5978,Z2245,Z2245⟩,⟨(R Z3119 u92 92),Z7199,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3503,Z7499,(R u65 Z34 65)⟩,⟨(R u96 Z798 96),Z4594,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u100 Z1792 100),Z5333,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2487,Z6737,Z2487,Z2487⟩⟩,⟨⟨Z298,Z3756,Z7830,Z298⟩,⟨(R u28 (R u20 Z990 20) 28),(R Z4779 u76 76),(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨Z1973,Z5476,Z1973,Z1973⟩,⟨Z2697,Z6869,Z2697,Z2697⟩⟩,⟨⟨Z453,(R Z3992 u76 76),Z453,Z453⟩,⟨(R Z1231 u84 84),(R Z4895 u76 76),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2136,(R Z5766 u109 109),Z2136,Z2136⟩,⟨(R u57 Z2939 57),Z7049,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z631,(R Z4290 u114 114),Z631,Z631⟩,⟨Z1487,Z5193,Z1487,Z1487⟩,⟨(R u100 Z2276 100),Z6057,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7232,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3569,Z7564,(R u65 Z66 65)⟩,⟨(R u65 Z854 65),(R Z4644 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1852 100),Z5379,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u121 Z2547 121),Z6762,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z326 71),Z3823,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1084,(R Z4803 u76 76),Z1084,Z1084⟩,⟨(R u71 Z2010 71),Z5501,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 Z2786 62),Z6892,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z491,(R (R Z4020 u76 76) u109 109),Z491,Z491⟩,⟨(R u28 Z1300 28),(R Z4944 u109 109),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2186,Z5797,Z2186,Z2186⟩,⟨(R (R u121 Z2964 121) u125 125),Z7092,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z676,Z4336,Z676,Z676⟩,⟨(R Z1574 u32 32),Z5217,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u62 Z2354 62),Z6370,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3323,Z7287,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z141,Z3642,Z7622,Z141⟩,⟨(R (R Z916 u84 84) u114 114),(R Z4687 u114 114),(R (R Z916 u84 84) u114 114),(R (R Z916 u84 84) u114 114)⟩,⟨(R u100 Z1868 100),Z5401,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2635,Z6791,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z342 7),Z3861,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1127 u94 94),(R Z4849 u76 76),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2052 u36 36),Z5584,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u63 Z2842 63),Z6913,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R Z543 u76 76),Z4058,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1355,(R Z4973 u114 114),Z1355,Z1355⟩,⟨Z2225,(R Z5835 u109 109),Z2225,Z2225⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7149,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R Z704 u94 94),Z4364,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1659,Z5270,Z1659,Z1659⟩,⟨Z2401,Z6530,Z2401,Z2401⟩,⟨Z3382,Z7350,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3449,Z7477,(R u65 Z21 65)⟩,⟨(R u71 Z749 71),Z4556,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1749 100),Z5317,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2459,Z6719,Z2459,Z2459⟩⟩,⟨⟨Z286,Z3716,Z7718,Z286⟩,⟨(R u28 (R u20 Z978 20) 28),(R Z4746 u76 76),(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨Z1949,Z5461,Z1949,Z1949⟩,⟨Z2665,Z6818,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z418 65),Z3955,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1172 71),(R Z4874 u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2080,(R Z5740 u114 114),Z2080,Z2080⟩,⟨(R Z2900 u64 64),Z7010,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u28 Z566 28),Z4248,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u28 Z1404 28),(R (R Z5030 u109 109) u114 114),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2252,Z5998,Z2252,Z2252⟩,⟨(R u62 Z3191 62),Z7203,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3521,Z7518,(R u1 Z38 1)⟩,⟨(R Z806 u76 76),(R Z4600 u114 114),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u100 Z1797 100),Z5338,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2501,Z6745,Z2501,Z2501⟩⟩,⟨⟨(R u7 Z309 7),Z3762,Z7849,(R u7 Z309 7)⟩,⟨(R Z1047 u53 53),(R Z4785 u76 76),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1977,(R (R Z5482 u109 109) u114 114),Z1977,Z1977⟩,⟨(R (R Z2714 u84 84) u114 114),Z6873,(R (R Z2714 u84 84) u114 114),(R (R Z2714 u84 84) u114 114)⟩⟩,⟨⟨Z461,(R Z3996 u76 76),Z461,Z461⟩,⟨(R u57 Z1248 57),Z4922,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2154,Z5772,Z2154,Z2154⟩,⟨(R u57 Z2947 57),Z7062,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z650 u109 109),Z4295,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5200 u109 109),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u100 Z2285 100),Z6114,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u126 Z3301 126),Z7262,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3593,Z7584,(R u65 Z70 65)⟩,⟨(R u20 Z875 20),Z4656,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u100 Z1856 100),(R Z5384 u114 114),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2579,Z6766,Z2579,Z2579⟩⟩,⟨⟨(R u71 Z330 71),Z3828,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1099,(R (R Z4807 u76 76) u114 114),Z1099,Z1099⟩,⟨(R u71 Z2018 71),Z5544,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2792 62),Z6896,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z503,(R Z4024 u76 76),Z503,Z503⟩,⟨Z1322,Z4949,Z1322,Z1322⟩,⟨Z2194,(R Z5804 u114 114),Z2194,Z2194⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7104,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z680,Z4343,Z680,Z680⟩,⟨(R u96 Z1584 96),Z5225,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u62 Z2362 62),Z6390,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3341,Z7294,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z194,Z3649,Z7628,Z194⟩,⟨Z943,Z4700,Z943,Z943⟩,⟨Z1876,Z5409,Z1876,Z1876⟩,⟨Z2645,Z6795,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z362 71),Z3868,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1135 7),(R (R Z4853 u76 76) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2057 100),Z5712,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u117 Z2855 117),Z6921,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u28 Z549 28),Z4068,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1381,Z5002,Z1381,Z1381⟩,⟨Z2232,Z5844,Z2232,Z2232⟩,⟨(R u121 Z3046 121),Z7167,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4392 u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1689 65),(R Z5279 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2406,Z6638,Z2406,Z2406⟩,⟨Z3388,Z7383,Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3422,Z7398,(R u1 Z6 1)⟩,⟨(R u7 Z722 7),Z4412,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),Z5293,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2423,Z6682,Z2423,Z2423⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3677,Z7654,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z964 u84 84),Z4724,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u117 Z1903 117),Z5424,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2652,Z6803,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z367 71),Z3877,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1145 7),(R (R Z4860 u76 76) u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2064,Z5723,Z2064,Z2064⟩,⟨(R Z2876 u127 127),Z6932,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u28 Z554 28),Z4115,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1388 u92 92),(R Z5013 u109 109),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2237,(R Z5860 u114 114),Z2237,Z2237⟩,⟨(R u121 Z3060 121),Z7185,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3458,Z7490,(R u65 Z27 65)⟩,⟨(R Z779 u32 32),Z4571,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1765,Z5322,Z1765,Z1765⟩,⟨Z2476,Z6728,Z2476,Z2476⟩⟩,⟨⟨Z291,Z3733,Z7730,Z291⟩,⟨(R u20 Z983 20),(R Z4770 u76 76),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1956,(R Z5467 u114 114),Z1956,Z1956⟩,⟨Z2671,Z6850,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z428 65),(R Z3984 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u20 Z1195 20),(R (R Z4883 u76 76) u114 114),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u57 Z2099 57),(R Z5753 u109 109),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2917,Z7025,Z2917,Z2917⟩⟩,⟨⟨Z615,Z4274,Z615,Z615⟩,⟨Z1447,Z5040,Z1447,Z1447⟩,⟨(R Z2264 u36 36),Z6014,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u126 Z3201 126),Z7215,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3531,Z7554,(R u1 Z43 1)⟩,⟨(R u65 Z840 65),Z4612,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1845 100),Z5370,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2506,Z6755,Z2506,Z2506⟩⟩,⟨⟨(R u71 Z318 71),Z3778,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u117 Z1064 117),(R Z4792 u76 76),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1990 7),Z5489,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u117 Z2766 117) u125 125),Z6884,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z484,(R Z4011 u76 76),Z484,Z484⟩,⟨(R u121 Z1274 121),Z4932,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2169,Z5781,Z2169,Z2169⟩,⟨(R u121 Z2953 121),Z7082,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z655,Z4316,Z655,Z655⟩,⟨(R u62 Z1518 62),Z5208,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2316 u61 61),Z6198,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u126 (R u96 Z3306 96) 126),Z7272,(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3610,Z7603,(R u7 (R u1 Z99 1) 7)⟩,⟨Z895,Z4668,Z895,Z895⟩,⟨(R u100 Z1861 100),(R (R Z5391 u109 109) u114 114),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2586,Z6780,Z2586,Z2586⟩⟩,⟨⟨(R u7 Z335 7),Z3835,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1108,(R Z4816 u76 76),Z1108,Z1108⟩,⟨Z2024,Z5557,Z2024,Z2024⟩,⟨(R u126 Z2813 126),Z6901,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z518,(R Z4031 u76 76),Z518,Z518⟩,⟨Z1341,(R Z4958 u109 109),Z1341,Z1341⟩,⟨Z2212,(R Z5818 u109 109),Z2212,Z2212⟩,⟨Z3018,Z7115,Z3018,Z3018⟩⟩,⟨⟨Z691,Z4350,Z691,Z691⟩,⟨(R u96 Z1642 96),Z5258,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u126 Z2386 126),Z6470,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3359,Z7311,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3428,Z7421,(R u1 Z14 1)⟩,⟨(R u71 Z736 71),(R Z4532 u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1729,(R Z5300 u114 114),Z1729,Z1729⟩,⟨(R Z2449 u109 109),Z6702,(R Z2449 u109 109),(R Z2449 u109 109)⟩⟩,⟨⟨Z247,Z3696,Z7674,Z247⟩,⟨Z969,(R Z4737 u76 76),Z969,Z969⟩,⟨Z1925,Z5429,Z1925,Z1925⟩,⟨Z2658,Z6809,Z2658,Z2658⟩⟩,⟨⟨Z386,Z3881,Z386,Z386⟩,⟨(R u71 Z1158 71),(R Z4865 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2070,(R Z5729 u109 109),Z2070,Z2070⟩,⟨Z2884,Z6953,Z2884,Z2884⟩⟩,⟨⟨(R u28 Z558 28),Z4196,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1392 u92 92),Z5018,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2241,Z5970,Z2241,Z2241⟩,⟨(R Z3092 u64 64),Z7196,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3472,Z7495,(R u65 Z31 65)⟩,⟨(R Z784 u32 32),Z4584,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1789 u36 36),Z5330,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2480 u64 64),Z6733,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨Z295,Z3739,Z7812,Z295⟩,⟨(R u28 (R u20 Z987 20) 28),(R (R Z4776 u76 76) u109 109),(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,⟨Z1968,(R Z5473 u109 109),Z1968,Z1968⟩,⟨(R u20 Z2679 20),Z6863,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨Z440,(R Z3988 u76 76),Z440,Z440⟩,⟨(R u96 Z1222 96),(R (R Z4889 u76 76) u114 114),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2123 121),(R Z5761 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2926,Z7040,Z2926,Z2926⟩⟩,⟨⟨Z625,(R Z4284 u109 109),Z625,Z625⟩,⟨(R Z1470 u61 61),Z5048,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2271,Z6026,Z2271,Z2271⟩,⟨(R u126 Z3207 126),Z7224,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3564,Z7561,(R u65 Z63 65)⟩,⟨(R u65 Z849 65),(R Z4631 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1849 100),Z5375,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u57 Z2521 57),Z6759,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z322 71),Z3786,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1077,(R Z4797 u76 76),Z1077,Z1077⟩,⟨(R u7 Z1996 7),(R Z5496 u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6888,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4016 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u121 Z1280 121),Z4941,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2180,(R Z5793 u109 109),Z2180,Z2180⟩,⟨(R u121 Z2961 121),Z7089,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z664,Z4332,Z664,Z664⟩,⟨(R u63 Z1566 63),(R Z5214 u109 109),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2321 u61 61),Z6294,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3320,Z7281,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3632,Z7619,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z4683 u114 114),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u100 Z1865 100),(R Z5397 u114 114),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2623,Z6788,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z339 7),Z3858,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1123 u94 94),(R Z4821 u76 76),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2044,(R Z5574 u114 114),Z2044,Z2044⟩,⟨Z2832,Z6909,Z2832,Z2832⟩⟩,⟨⟨Z538,(R Z4042 u76 76),Z538,Z538⟩,⟨(R u28 Z1349 28),Z4963,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2222,(R (R Z5825 u109 109) u114 114),Z2222,Z2222⟩,⟨(R u57 Z3022 57),Z7146,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z701 u94 94),Z4360,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),Z5265,(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,⟨(R u126 Z2393 126),Z6514,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3376,Z7330,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3445,Z7462,(R u1 Z18 1)⟩,⟨(R u71 Z745 71),Z4547,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1739 100),Z5310,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6716,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩⟩,⟨⟨Z268,Z3712,Z7699,Z268⟩,⟨(R u28 (R u20 Z975 20) 28),(R (R Z4743 u76 76) u109 109),(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,⟨Z1937,Z5457,Z1937,Z1937⟩,⟨Z2662,Z6815,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z398 1),Z3885,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1167 71),(R (R Z4870 u76 76) u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u100 Z2074 100),Z5735,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2891,Z6976,Z2891,Z2891⟩⟩,⟨⟨(R u28 Z563 28),Z4235,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 Z1398 28),Z5024,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2246,Z5982,Z2246,Z2246⟩,⟨(R Z3120 u92 92),Z7200,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩⟩,⟨⟨⟨Z35,Z3505,Z7503,Z35⟩,⟨Z799,Z4595,Z799,Z799⟩,⟨(R u100 Z1793 100),(R Z5334 u114 114),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2493,Z6742,Z2493,Z2493⟩⟩,⟨⟨(R u7 Z304 7),Z3758,Z7831,(R u7 Z304 7)⟩,⟨Z1023,(R Z4781 u76 76),Z1023,Z1023⟩,⟨Z1974,Z5478,Z1974,Z1974⟩,⟨(R u100 Z2698 100),Z6870,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨Z456,(R Z3993 u76 76),Z456,Z456⟩,⟨Z1235,(R Z4896 u76 76),Z1235,Z1235⟩,⟨Z2145,(R Z5768 u114 114),Z2145,Z2145⟩,⟨(R u57 Z2940 57),Z7053,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z646,(R Z4291 u114 114),Z646,Z646⟩,⟨(R (R Z1495 u94 94) u125 125),Z5194,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u100 Z2279 100),Z6086,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7242,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3570,Z7572,(R u65 Z67 65)⟩,⟨(R u65 Z856 65),(R Z4650 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1853 100),Z5380,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u121 Z2548 121),Z6763,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z327 71),Z3824,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1086,(R Z4804 u76 76),Z1086,Z1086⟩,⟨(R u71 Z2012 71),Z5506,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z2787 62),Z6893,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4021 u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u28 Z1302 28),Z4945,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2187,Z5799,Z2187,Z2187⟩,⟨Z2965,Z7093,Z2965,Z2965⟩⟩,⟨⟨Z677,(R Z4339 u109 109),Z677,Z677⟩,⟨(R u96 Z1580 96),Z5219,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u62 Z2356 62),Z6374,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3326,Z7288,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3644,Z7624,(R u20 Z158 20)⟩,⟨Z917,(R Z4688 u114 114),Z917,Z917⟩,⟨(R u100 Z1869 100),(R Z5403 u114 114),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2640,Z6792,Z2640,Z2640⟩⟩,⟨⟨(R u7 Z343 7),Z3862,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1128 u94 94),(R Z4850 u76 76),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2053 u36 36),(R Z5709 u109 109),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R Z2848 u53 53),Z6918,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R Z544 u76 76),Z4059,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1358,Z4974,Z1358,Z1358⟩,⟨Z2226,(R Z5838 u114 114),Z2226,Z2226⟩,⟨(R u57 Z3032 57),Z7155,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z705,Z4380,Z705,Z705⟩,⟨(R u1 Z1663 1),Z5274,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2402,Z6594,Z2402,Z2402⟩,⟨Z3384,Z7371,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3451,Z7483,(R u65 Z22 65)⟩,⟨(R u71 Z751 71),Z4562,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1751 100),Z5318,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2461,Z6720,Z2461,Z2461⟩⟩,⟨⟨Z287,Z3718,Z7719,Z287⟩,⟨(R u28 (R u20 Z979 20) 28),(R Z4748 u76 76),(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨Z1950,Z5462,Z1950,Z1950⟩,⟨Z2666,Z6823,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z421 65),(R Z3974 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1174 71),(R (R Z4876 u76 76) u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2083,(R Z5741 u114 114),Z2083,Z2083⟩,⟨(R Z2904 u64 64),Z7014,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z599,Z4254,Z599,Z599⟩,⟨(R u28 (R u20 Z1408 20) 28),(R Z5031 u109 109),(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,⟨Z2254,Z6002,Z2254,Z2254⟩,⟨(R u62 Z3192 62),Z7206,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3522,Z7519,(R u1 Z39 1)⟩,⟨Z811,Z4602,Z811,Z811⟩,⟨(R u100 Z1799 100),Z5363,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2502,Z6749,Z2502,Z2502⟩⟩,⟨⟨(R u7 Z314 7),Z3763,Z7852,(R u7 Z314 7)⟩,⟨(R Z1049 u53 53),(R Z4788 u76 76),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1981 7),(R Z5483 u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u117 Z2757 117),Z6875,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z472,(R Z4006 u76 76),Z472,Z472⟩,⟨(R u121 Z1265 121),Z4923,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2157,(R Z5774 u114 114),Z2157,Z2157⟩,⟨(R (R u57 Z2948 57) u61 61),Z7068,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R Z651 u109 109),Z4306,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R Z1499 u125 125),Z5201,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2291 u76 76),Z6154,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u126 Z3302 126),Z7263,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3595,Z7586,(R u65 Z71 65)⟩,⟨(R u20 Z877 20),Z4662,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u100 Z1857 100),Z5385,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2581,Z6772,Z2581,Z2581⟩⟩,⟨⟨(R u71 Z331 71),Z3829,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1101,(R Z4808 u76 76),Z1101,Z1101⟩,⟨(R u71 Z2019 71),Z5546,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z6897,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨Z506,(R (R Z4026 u76 76) u114 114),Z506,Z506⟩,⟨(R (R Z1336 u92 92) u94 94),Z4950,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2196,(R Z5805 u114 114),Z2196,Z2196⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7105,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z682,Z4344,Z682,Z682⟩,⟨(R u96 Z1585 96),Z5228,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u62 Z2364 62),Z6394,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3351,Z7301,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3651,Z7630,(R u7 (R u1 Z195 1) 7)⟩,⟨Z954,Z4702,Z954,Z954⟩,⟨(R Z1894 u53 53),Z5410,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2646,Z6797,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z363 71),Z3873,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1137 7),(R Z4854 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2058,Z5715,Z2058,Z2058⟩,⟨Z2857,Z6923,Z2857,Z2857⟩⟩,⟨⟨Z550,Z4082,Z550,Z550⟩,⟨Z1384,Z5005,Z1384,Z1384⟩,⟨Z2233,Z5845,Z2233,Z2233⟩,⟨(R u121 Z3047 121),Z7168,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z714 7),Z4396,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1692 65),Z5282,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 Z2407 63),Z6646,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3390,Z7384,Z3390,Z3390⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3424,Z7405,(R u1 Z7 1)⟩,⟨(R u7 Z723 7),Z4414,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1704 65),Z5295,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2432,Z6686,Z2432,Z2432⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3689,Z7661,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z966 u84 84),(R Z4734 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u117 Z1909 117),(R Z5425 u114 114),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2655,Z6804,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z368 71),Z3878,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1146 7),(R Z4861 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2067 100),(R Z5725 u109 109),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2878,Z6933,Z2878,Z2878⟩⟩,⟨⟨Z555,Z4116,Z555,Z555⟩,⟨(R Z1389 u92 92),Z5014,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2238,Z5866,Z2238,Z2238⟩,⟨(R Z3069 u127 127),Z7188,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3469,Z7492,(R u65 Z28 65)⟩,⟨Z780,Z4580,Z780,Z780⟩,⟨Z1779,Z5324,Z1779,Z1779⟩,⟨(R Z2477 u64 64),Z6729,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨Z292,Z3735,Z7782,Z292⟩,⟨(R u28 (R u20 Z984 20) 28),(R Z4773 u76 76),(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨Z1957,Z5468,Z1957,Z1957⟩,⟨(R u20 Z2673 20),Z6854,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨(R u65 Z430 65),(R Z3985 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1206 u32 32),(R Z4884 u76 76),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u121 Z2112 121),Z5754,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2922,Z7037,Z2922,Z2922⟩⟩,⟨⟨Z620,Z4276,Z620,Z620⟩,⟨Z1449,(R Z5042 u114 114),Z1449,Z1449⟩,⟨(R Z2267 u36 36),Z6018,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u126 Z3202 126),Z7216,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3534,Z7555,(R u1 Z44 1)⟩,⟨(R u65 Z843 65),Z4614,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1846 100),Z5371,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2507,Z6756,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z319 71),Z3780,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u117 Z1067 117),(R (R Z4793 u76 76) u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1992 7),Z5491,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u117 Z2767 117) u125 125),Z6885,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z485,(R Z4012 u76 76),Z485,Z485⟩,⟨(R u121 Z1276 121),Z4935,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2171,Z5786,Z2171,Z2171⟩,⟨(R u121 Z2955 121),Z7083,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z657,Z4328,Z657,Z657⟩,⟨(R u62 Z1519 62),Z5211,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R Z2318 u61 61),Z6210,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3317,Z7275,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3611,Z7612,(R u7 (R u1 Z100 1) 7)⟩,⟨Z907,(R Z4674 u114 114),Z907,Z907⟩,⟨(R u100 Z1862 100),(R Z5392 u109 109),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2613,Z6784,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z336 7),Z3837,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1114,(R Z4817 u76 76),Z1114,Z1114⟩,⟨Z2030,(R Z5561 u109 109),Z2030,Z2030⟩,⟨(R u126 Z2818 126),Z6902,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z519,(R Z4032 u76 76),Z519,Z519⟩,⟨(R u28 Z1344 28),Z4959,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2217,(R Z5820 u109 109),Z2217,Z2217⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7117,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z693,Z4351,Z693,Z693⟩,⟨(R u96 Z1652 96),(R Z5260 u109 109),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u126 Z2388 126),Z6502,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3372,Z7314,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3430,Z7428,(R u1 Z15 1)⟩,⟨(R u71 Z739 71),Z4535,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1732,(R Z5301 u114 114),Z1732,Z1732⟩,⟨(R (R Z2450 u109 109) u127 127),Z6713,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩⟩,⟨⟨Z263,Z3707,Z7676,Z263⟩,⟨(R u20 Z971 20),(R Z4740 u76 76),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1928,Z5454,Z1928,Z1928⟩,⟨Z2659,Z6812,Z2659,Z2659⟩⟩,⟨⟨Z387,Z3882,Z387,Z387⟩,⟨(R u71 Z1161 71),(R Z4866 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2071,(R Z5730 u109 109),Z2071,Z2071⟩,⟨Z2885,Z6957,Z2885,Z2885⟩⟩,⟨⟨(R u28 Z560 28),Z4200,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1393,Z5019,Z1393,Z1393⟩,⟨Z2242,Z5974,Z2242,Z2242⟩,⟨Z3105,Z7197,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3500,Z7496,(R u65 Z32 65)⟩,⟨(R u96 Z787 96),(R Z4590 u109 109),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R Z1790 u36 36),Z5331,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2485,Z6734,Z2485,Z2485⟩⟩,⟨⟨Z296,Z3741,Z7824,Z296⟩,⟨(R u28 (R u20 Z988 20) 28),(R Z4777 u76 76),(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,⟨Z1971,Z5474,Z1971,Z1971⟩,⟨(R u20 Z2681 20),Z6866,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨Z447,(R Z3990 u76 76),Z447,Z447⟩,⟨(R u96 Z1223 96),(R (R Z4891 u76 76) u114 114),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u121 Z2125 121),(R (R Z5762 u109 109) u114 114),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2928,Z7047,Z2928,Z2928⟩⟩,⟨⟨Z626,Z4286,Z626,Z626⟩,⟨(R Z1471 u61 61),Z5049,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u100 Z2273 100),Z6030,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u126 (R (R Z3210 u94 94) u125 125) 126),Z7225,(R u126 (R (R Z3210 u94 94) u125 125) 126),(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3566,Z7562,(R u65 Z64 65)⟩,⟨(R u65 Z851 65),(R Z4642 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1850 100),(R Z5376 u114 114),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u57 Z2522 57),Z6760,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 Z324 71),Z3787,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1079,(R Z4799 u76 76),Z1079,Z1079⟩,⟨(R u7 Z1997 7),(R Z5497 u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2772,Z6889,Z2772,Z2772⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4018 u76 76) u109 109),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1288,Z4942,Z1288,Z1288⟩,⟨Z2183,(R Z5794 u109 109),Z2183,Z2183⟩,⟨(R u121 Z2962 121),Z7090,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z674,Z4334,Z674,Z674⟩,⟨(R u63 Z1568 63),Z5215,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2348,Z6326,Z2348,Z2348⟩,⟨Z3321,Z7283,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3633,Z7620,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z914 u84 84) u114 114),(R Z4684 u114 114),(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨(R u100 Z1866 100),Z5398,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2632,Z6789,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z340 7),Z3859,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1124 u94 94),(R Z4823 u76 76),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2046,(R Z5575 u114 114),Z2046,Z2046⟩,⟨(R u63 Z2833 63),Z6911,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4043 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u28 Z1351 28),Z4964,(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2223,(R (R Z5826 u109 109) u114 114),Z2223,Z2223⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7147,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R Z702 u94 94),Z4362,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u96 (R Z1656 u94 94) 96),Z5266,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R u126 Z2394 126),Z6518,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3378,Z7337,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3446,Z7468,(R u65 Z19 65)⟩,⟨(R u71 Z746 71),Z4548,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1740 100),Z5313,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2454,Z6717,Z2454,Z2454⟩⟩,⟨⟨Z269,Z3713,Z7703,Z269⟩,⟨(R u20 Z976 20),(R Z4744 u76 76),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1939,(R Z5458 u114 114),Z1939,Z1939⟩,⟨Z2663,Z6816,Z2663,Z2663⟩⟩,⟨⟨(R u1 Z405 1),(R Z3895 u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u71 Z1169 71),(R Z4871 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u100 Z2075 100),Z5736,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2897,Z6986,Z2897,Z2897⟩⟩,⟨⟨Z564,Z4236,Z564,Z564⟩,⟨(R u28 (R u20 Z1402 20) 28),Z5027,(R u28 (R u20 Z1402 20) 28),(R u28 (R u20 Z1402 20) 28)⟩,⟨Z2248,Z5986,Z2248,Z2248⟩,⟨(R Z3121 u92 92),Z7201,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3517,Z7506,(R u1 Z36 1)⟩,⟨(R u96 Z800 96),Z4596,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u100 Z1794 100),Z5335,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2495,Z6743,Z2495,Z2495⟩⟩,⟨⟨(R u7 Z305 7),Z3759,Z7846,(R u7 Z305 7)⟩,⟨Z1028,(R Z4782 u76 76),Z1028,Z1028⟩,⟨Z1975,Z5479,Z1975,Z1975⟩,⟨(R u100 Z2700 100),Z6871,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨Z458,(R Z3994 u76 76),Z458,Z458⟩,⟨(R u57 Z1239 57),(R Z4901 u76 76),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2149,Z5769,Z2149,Z2149⟩,⟨(R u57 Z2945 57),Z7054,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z647 u109 109),(R Z4292 u114 114),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5197,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2280,Z6093,Z2280,Z2280⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7246,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3589,Z7576,(R u65 Z68 65)⟩,⟨Z864,Z4654,Z864,Z864⟩,⟨(R u100 Z1854 100),(R Z5382 u109 109),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6764,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 Z328 71),Z3826,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1088,(R (R Z4805 u76 76) u109 109),Z1088,Z1088⟩,⟨(R u71 Z2013 71),Z5537,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 Z2789 62),Z6894,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z493,(R Z4022 u76 76),Z493,Z493⟩,⟨Z1305,(R Z4946 u114 114),Z1305,Z1305⟩,⟨Z2188,Z5800,Z2188,Z2188⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7101,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z678,(R Z4340 u109 109),Z678,Z678⟩,⟨(R u96 Z1581 96),Z5220,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u62 Z2358 62),Z6382,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3328,Z7290,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3645,Z7625,(R Z163 u36 36)⟩,⟨(R u20 Z924 20),Z4698,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u100 Z1870 100),(R Z5405 u114 114),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2643,Z6793,Z2643,Z2643⟩⟩,⟨⟨(R u7 Z344 7),Z3863,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1129,(R (R Z4851 u76 76) u109 109),Z1129,Z1129⟩,⟨(R Z2055 u36 36),Z5710,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u117 Z2852 117),Z6919,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z545,Z4060,Z545,Z545⟩,⟨Z1378,Z4976,Z1378,Z1378⟩,⟨Z2228,(R Z5840 u114 114),Z2228,Z2228⟩,⟨(R u57 Z3033 57),Z7158,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z707 7),Z4384,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1666 1),Z5275,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2403,Z6610,Z2403,Z2403⟩,⟨Z3385,Z7377,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3452,Z7484,(R u65 Z23 65)⟩,⟨Z758,(R Z4566 u114 114),Z758,Z758⟩,⟨(R u100 Z1753 100),(R Z5319 u109 109),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2463,Z6723,Z2463,Z2463⟩⟩,⟨⟨Z288,Z3719,Z7721,Z288⟩,⟨(R u20 Z980 20),(R Z4749 u76 76),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1951,Z5464,Z1951,Z1951⟩,⟨Z2667,Z6833,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z422 65),(R Z3975 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1175 71),(R (R (R Z4877 u76 76) u109 109) u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2086 57),Z5744,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2907,Z7016,Z2907,Z2907⟩⟩,⟨⟨Z602,Z4256,Z602,Z602⟩,⟨(R u28 (R u20 Z1409 20) 28),(R Z5034 u109 109),(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,⟨Z2255,Z6005,Z2255,Z2255⟩,⟨(R u62 Z3193 62),Z7207,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3524,Z7533,(R u1 Z40 1)⟩,⟨(R u1 Z817 1),Z4603,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1805,Z5366,Z1805,Z1805⟩,⟨Z2503,Z6750,Z2503,Z2503⟩⟩,⟨⟨(R u7 Z315 7),Z3764,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u117 Z1053 117),(R Z4789 u76 76),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1984 7),(R Z5485 u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u117 Z2758 117),Z6878,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z473,(R Z4007 u76 76),Z473,Z473⟩,⟨(R u121 Z1268 121),Z4926,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2159,(R Z5776 u114 114),Z2159,Z2159⟩,⟨(R u121 Z2949 121),Z7069,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z652,Z4307,Z652,Z652⟩,⟨(R u62 Z1507 62),(R Z5202 u114 114),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2297,Z6162,Z2297,Z2297⟩,⟨(R u126 (R u96 Z3303 96) 126),Z7266,(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩⟩,⟨⟨⟨Z87,Z3596,Z7587,Z87⟩,⟨(R u20 Z879 20),Z4664,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u100 Z1858 100),Z5387,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2582,Z6773,Z2582,Z2582⟩⟩,⟨⟨(R u71 Z332 71),Z3830,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1102,(R Z4810 u76 76),Z1102,Z1102⟩,⟨(R u71 Z2021 71),Z5549,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6898,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z514,(R (R Z4027 u76 76) u114 114),Z514,Z514⟩,⟨(R (R Z1337 u92 92) u94 94),Z4952,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2198,Z5808,Z2198,Z2198⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7107,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z683,(R Z4346 u114 114),Z683,Z683⟩,⟨(R Z1605 u127 127),(R Z5229 u114 114),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u62 Z2365 62),Z6414,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3352,Z7307,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3663,Z7631,(R u7 (R u1 Z205 1) 7)⟩,⟨Z956,Z4703,Z956,Z956⟩,⟨(R Z1895 u53 53),Z5415,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2648,Z6798,Z2648,Z2648⟩⟩,⟨⟨(R u71 Z364 71),Z3874,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1139 7),(R Z4856 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2059,(R Z5719 u114 114),Z2059,Z2059⟩,⟨Z2858,Z6924,Z2858,Z2858⟩⟩,⟨⟨Z551,Z4084,Z551,Z551⟩,⟨Z1385,(R Z5006 u114 114),Z1385,Z1385⟩,⟨Z2234,Z5850,Z2234,Z2234⟩,⟨(R u121 Z3048 121),Z7173,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4400 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1694 65),Z5283,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u63 Z2409 63),Z6658,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3412,Z7386,Z3412,Z3412⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37370 ok37370)
