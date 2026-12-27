import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
private def s37326 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309929) (lf 8781650082664010203198) (lf 90117)) (node (lf 12013887651) (lf 1035951066443415563) (lf 12013887651) (lf 12013887651)) (node (lf 14295802051) (lf 8043645206227906461748) (lf 14295802051) (lf 14295802051)) (node (lf 66527500738633) (lf 666607517010395144) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 13490069641) (lf 119856096296984) (lf 13490069641) (lf 13490069641)) (node (lf 129204361732267) (lf 900819985864507416) (lf 129204361732267) (lf 129204361732267)) (node (lf 120959836651660) (lf 9371900852629469298742) (lf 120959836651660) (lf 120959836651660)) (node (lf 1859763) (lf 7305766411889671651336) (lf 1859763) (lf 1859763))) (node (node (lf 1812111379) (lf 1053936877918584839) (lf 1812111379) (lf 1812111379)) (node (lf 11879686289) (lf 8486313007608072929308) (lf 11879686289) (lf 11879686289)) (node (lf 1843401) (lf 8634058121173113978952) (lf 1843401) (lf 1843401)) (node (lf 3260675) (lf 720660612706942996) (lf 3260675) (lf 3260675))) (node (node (lf 15944730714125) (lf 981890280943468608) (lf 15944730714125) (lf 15944730714125)) (node (lf 12752076954) (lf 7084369473998944649260) (lf 12752076954) (lf 12752076954)) (node (lf 23623114846) (lf 9372063007504822370404) (lf 23623114846) (lf 23623114846)) (node (lf 3391797) (lf 91270203179046) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1138823) (lf 3252619) (lf 1138823) (lf 1138823)) (node (lf 12148121765) (lf 1144039658134208523) (lf 12148121765) (lf 12148121765)) (node (lf 98531217785703672605851654) (lf 8265096207105371308084) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130857656139946) (lf 6272586614173472079880) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 95118293082253) (lf 810733703893778460) (lf 95118293082253) (lf 95118293082253)) (node (lf 3020201997) (lf 1008916274136809496) (lf 3020201997) (lf 3020201997)) (node (lf 14966972615) (lf 8634112154473037873206) (lf 14966972615) (lf 14966972615)) (node (lf 2040055) (lf 999873891047030792) (lf 2040055) (lf 2040055))) (node (node (lf 29139004497941) (lf 954862086109429812) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466515) (lf 8412580074508629049372) (lf 1466515) (lf 1466515)) (node (lf 122610379350219) (lf 9372062992111659581512) (lf 122610379350219) (lf 122610379350219)) (node (lf 3244301) (lf 8191102047635353419796) (lf 3244301) (lf 3244301))) (node (node (lf 990879889489084556) (lf 954873081225707592) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 140200686117023) (lf 8633941012189639344172) (lf 140200686117023) (lf 140200686117023)) (node (lf 7181492323) (lf 134701181567012) (lf 7181492323) (lf 7181492323)) (node (lf 3522881) (lf 107762877792324) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1409392645) (lf 3539327) (lf 1409392645) (lf 1409392645)) (node (lf 10847144912192639614982) (lf 1144050654123114616) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729259986953) (lf 8486529193584326639668) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943791) (lf 6272631650169745866760) (lf 16040943791) (lf 16040943791))) (node (node (lf 81605370723245044590002182) (lf 1026906486276390940) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 1026943867054456856) (lf 3154468903) (lf 3154468903)) (node (lf 1794259) (lf 8412670166292385923136) (lf 1794259) (lf 1794259)) (node (lf 2105589) (lf 8781316788803793485836) (lf 2105589) (lf 2105589))) (node (node (lf 954862087049461892) (lf 1053941278180196404) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 34638307581975) (lf 8634031075386093895708) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101305045) (lf 9150621005030519259220) (lf 15101305045) (lf 15101305045)) (node (lf 3490073) (lf 747685509140365334) (lf 3490073) (lf 3490073))) (node (node (lf 14966579355) (lf 1144024265575612488) (lf 14966579355) (lf 14966579355)) (node (lf 141300197744825) (lf 9150539918246993887276) (lf 141300197744825) (lf 141300197744825)) (node (lf 57731139018789) (lf 134702926594110) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178833) (lf 882806693175001126) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1105927) (lf 98965106622488) (lf 1105927) (lf 1105927)) (node (lf 12416589989) (lf 1026915279751708696) (lf 12416589989) (lf 12416589989)) (node (lf 12175328519692063694858) (lf 8633941017687197483062) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 2097328) (lf 828755799051681800) (lf 2097328) (lf 2097328))) (node (node (lf 1187857) (lf 864785695515344940) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 7084324429206577840156) (lf 1450033) (lf 1450033)) (node (lf 14295802005) (lf 9371972915721065496640) (lf 14295802005) (lf 14295802005)) (node (lf 1153061708850118846) (lf 8781388846397831544844) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 153933305790472) (lf 1026920779927552054) (lf 153933305790472) (lf 153933305790472)) (node (lf 9076653869361651826838) (lf 8634112140179386712092) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101321435) (lf 9150639022727563657306) (lf 15101321435) (lf 15101321435)) (node (lf 3211559) (lf 909815095994433562) (lf 3211559) (lf 3211559))) (node (node (lf 1008911880453079184) (lf 1008926169741606923) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15235326147) (lf 9150620983040286703660) (lf 15235326147) (lf 15235326147)) (node (lf 131407143526599) (lf 134706147213416) (lf 131407143526599) (lf 131407143526599)) (node (lf 3211615) (lf 891809490222497840) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 155659) (lf 3457387) (lf 999906875724660804) (lf 155659)) (node (lf 55528894275619) (lf 1117015860944044043) (lf 55528894275619) (lf 55528894275619)) (node (lf 15369576645) (lf 8633941016587685855284) (lf 15369576645) (lf 15369576645)) (node (lf 1925227) (lf 6124994647185017716744) (lf 1925227) (lf 1925227))) (node (node (lf 221195) (lf 125351036649483) (lf 221195) (lf 221195)) (node (lf 11745452195) (lf 1116992771199516696) (lf 11745452195) (lf 11745452195)) (node (lf 5436465223) (lf 8634058111277509328950) (lf 5436465223) (lf 5436465223)) (node (lf 2007269) (lf 882780299124572168) (lf 2007269) (lf 2007269))) (node (node (lf 10134659219) (lf 1116987273641295883) (lf 10134659219) (lf 10134659219)) (node (lf 12953460881) (lf 7379517370382741323804) (lf 12953460881) (lf 12953460881)) (node (lf 16711950549) (lf 8486511190180933402696) (lf 16711950549) (lf 16711950549)) (node (lf 3449251) (lf 765699907515662356) (lf 3449251) (lf 3449251))) (node (node (lf 156132597514252) (lf 1026926277217255488) (lf 156132597514252) (lf 156132597514252)) (node (lf 35738356211759) (lf 8264961094718503436332) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101321437) (lf 9372063010803357253738) (lf 15101321437) (lf 15101321437)) (node (lf 3522869) (lf 107764488863812) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1204363) (lf 3449251) (lf 1204363) (lf 1204363)) (node (lf 15369412773) (lf 1117019160485757030) (lf 15369412773) (lf 15369412773)) (node (lf 13893181639) (lf 9150539922645040398388) (lf 13893181639) (lf 13893181639)) (node (lf 876645) (lf 693629114774667272) (lf 876645) (lf 876645))) (node (node (lf 10537246853) (lf 819740897712504843) (lf 10537246853) (lf 10537246853)) (node (lf 95119232770189) (lf 1117002666804314136) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750412361) (lf 9371999931821271629878) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114783927) (lf 6051198665889813790732) (lf 17114783927) (lf 17114783927))) (node (node (lf 29139004465157) (lf 981883680853491723) (lf 29139004465157) (lf 29139004465157)) (node (lf 169328347856916) (lf 7822320292945868685340) (lf 169328347856916) (lf 169328347856916)) (node (lf 122610245066907) (lf 9150566961834990714964) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244303) (lf 909828289731313684) (lf 3244303) (lf 3244303))) (node (node (lf 2080595991) (lf 1026930672914726919) (lf 2080595991) (lf 2080595991)) (node (lf 17114325167) (lf 8043681230626878980140) (lf 17114325167) (lf 17114325167)) (node (lf 15369789603) (lf 1103473179177041956) (lf 15369789603) (lf 15369789603)) (node (lf 3227973) (lf 111061412479050) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630683653) (lf 100064618266635) (lf 4630683653) (lf 4630683653)) (node (lf 12282290339) (lf 981870486713761816) (lf 12282290339) (lf 12282290339)) (node (lf 57729796874249) (lf 8634112153373526245428) (lf 57729796874249) (lf 57729796874249)) (node (lf 17114718415) (lf 8191093033839028895752) (lf 17114718415) (lf 17114718415))) (node (node (lf 1433745) (lf 1053928083772227612) (lf 1433745) (lf 1433745)) (node (lf 7449468967) (lf 1144037459110920216) (lf 7449468967) (lf 7449468967)) (node (lf 14698569875) (lf 9371900858127027437632) (lf 14698569875) (lf 14698569875)) (node (lf 2089087) (lf 6051225687487578062860) (lf 2089087) (lf 2089087))) (node (node (lf 30238247673875) (lf 1144013270459334708) (lf 30238247673875) (lf 30238247673875)) (node (lf 101717107957927) (lf 8412697168098940895260) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832803997) (lf 9372062998708729348180) (lf 14832803997) (lf 14832803997)) (node (lf 3277083) (lf 999887088273571862) (lf 3277083) (lf 3277083))) (node (node (lf 8191210140627843104918) (lf 1008922874092453972) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 141300197695649) (lf 8486484153190006341676) (lf 141300197695649) (lf 141300197695649)) (node (lf 134155788370116) (lf 16443179112) (lf 134155788370116) (lf 134155788370116)) (node (lf 3342673) (lf 999900283486847014) (lf 3342673) (lf 3342673)))) (node (node (node (lf 581639) (lf 100064886702104) (lf 581639) (lf 581639)) (node (lf 828759099600830600) (lf 1144008871808172056) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14698504387) (lf 8043681236124437119030) (lf 14698504387) (lf 14698504387)) (node (lf 811091) (lf 765686708812726280) (lf 811091) (lf 811091))) (node (node (lf 3288473609) (lf 900814488306286603) (lf 3288473609) (lf 3288473609)) (node (lf 1369121227842879504) (lf 8264916049926136627228) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1827015) (lf 9150639008433912496192) (lf 1827015) (lf 1827015)) (node (lf 17249067257) (lf 7453250294686092181516) (lf 17249067257) (lf 17249067257))) (node (node (lf 85232590831888008332066826) (lf 1035927979182309430) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526455) (lf 9372062967922403770396) (lf 12953526455) (lf 12953526455)) (node (lf 17114603743) (lf 8634103170363527299168) (lf 17114603743) (lf 17114603743)) (node (lf 3326247) (lf 891813891624452122) (lf 3326247) (lf 3326247))) (node (node (lf 2885984291) (lf 1035947767908483083) (lf 2885984291) (lf 2885984291)) (node (lf 14161633475) (lf 9372062976718496792620) (lf 14161633475) (lf 14161633475)) (node (lf 135805726941351) (lf 720652915320127496) (lf 135805726941351) (lf 135805726941351)) (node (lf 3375457) (lf 891820490707484740) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 548883) (lf 3285391) (lf 999907975907491910) (lf 548883)) (node (lf 10773348923200854310916) (lf 1035953265466703883) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15369674949) (lf 8043681235024925491252) (lf 15369674949) (lf 15369674949)) (node (lf 61030076604459) (lf 7305586267904576503816) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1269899) (lf 128651921014808) (lf 1269899) (lf 1269899)) (node (lf 1417261) (lf 1008911876090232856) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 8486511180285328752694) (lf 6375989323) (lf 6375989323)) (node (lf 8523817079) (lf 891787498379329544) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403111059) (lf 1144008872681259052) (lf 10403111059) (lf 10403111059)) (node (lf 12282405043) (lf 8412535038512355262492) (lf 12282405043) (lf 12282405043)) (node (lf 1794139) (lf 8486529204579442917448) (lf 1794139) (lf 1794139)) (node (lf 3178761) (lf 882793497827508244) (lf 3178761) (lf 3178761))) (node (node (lf 88521223397517) (lf 1035933476740448320) (lf 88521223397517) (lf 88521223397517)) (node (lf 69823350956063) (lf 9150404810258172526636) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101304993) (lf 134699302060040) (lf 15101304993) (lf 15101304993)) (node (lf 3277119) (lf 122058140024926) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 125905692565637) (lf 1144040757645852683) (lf 125905692565637) (lf 125905692565637)) (node (lf 15503843527) (lf 8634058110177997701172) (lf 15503843527) (lf 15503843527)) (node (lf 1957999) (lf 882793497022201864) (lf 1957999) (lf 1957999))) (node (node (lf 253969) (lf 900805696441352220) (lf 253969) (lf 253969)) (node (lf 96768634470540) (lf 1035944469373550616) (lf 96768634470540) (lf 96768634470540)) (node (lf 12396644407632502259728) (lf 8265042170506912530496) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2039929) (lf 828743704692031500) (lf 2039929) (lf 2039929))) (node (node (lf 117110136283283) (lf 1026919677798285319) (lf 117110136283283) (lf 117110136283283)) (node (lf 99517816152213) (lf 8486403079600620503068) (lf 99517816152213) (lf 99517816152213)) (node (lf 999920078253867162) (lf 8634085149367948017748) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3162391) (lf 8191237155624174780436) (lf 3162391) (lf 3162391))) (node (node (lf 6375596055) (lf 1035937874518523976) (lf 6375596055) (lf 6375596055)) (node (lf 1581121) (lf 8633977040986658373676) (lf 1581121) (lf 1581121)) (node (lf 15772442819) (lf 1103512761596231716) (lf 15772442819) (lf 15772442819)) (node (lf 3260743) (lf 122056528953438) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074084997) (lf 128651921014795) (lf 11074084997) (lf 11074084997)) (node (lf 127005875298467) (lf 1053928081825431576) (lf 127005875298467) (lf 127005875298467)) (node (lf 13490512069) (lf 9371999930721760002100) (lf 13490512069) (lf 13490512069)) (node (lf 140203773485263) (lf 7010510420318724866056) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1695883) (lf 1116978477548142603) (lf 1695883) (lf 1695883)) (node (lf 12819243183) (lf 1144039658134208536) (lf 12819243183) (lf 12819243183)) (node (lf 186922681647124) (lf 9371927879724791709760) (lf 186922681647124) (lf 186922681647124)) (node (lf 1720444884563509310) (lf 765699906978791436) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10256632915856606773254) (lf 864791193341919286) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 101717107859607) (lf 8412724189696705167388) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825498701915) (lf 9150593986731289870426) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391773) (lf 909828289865531414) (lf 3391773) (lf 3391773))) (node (node (lf 106113677893777) (lf 1035944469373550603) (lf 106113677893777) (lf 106113677893777)) (node (lf 1153027620231053472) (lf 8412724198492798189612) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1892455) (lf 1103490773510832196) (lf 1892455) (lf 1892455)) (node (lf 3473749) (lf 891803992664358950) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1630343) (lf 109960223064088) (lf 1630343) (lf 1630343)) (node (lf 101166882275464) (lf 954862082686615576) (lf 101166882275464) (lf 101166882275464)) (node (lf 129207314768067) (lf 9150485880549023481910) (lf 129207314768067) (lf 129207314768067)) (node (lf 2023669) (lf 7453277314084833198088) (lf 2023669) (lf 2023669))) (node (node (lf 10805715085) (lf 981879282806915083) (lf 10805715085) (lf 10805715085)) (node (lf 11879702701) (lf 9150359765465805717532) (lf 11879702701) (lf 11879702701)) (node (lf 1630359) (lf 8412670170690432434248) (lf 1630359) (lf 1630359)) (node (lf 2105593) (lf 855785093665898508) (lf 2105593) (lf 2105593))) (node (node (lf 120407060603027) (lf 1116992772206690358) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711622837) (lf 7822230229749414133804) (lf 16711622837) (lf 16711622837)) (node (lf 14967070927) (lf 9150621011627589025888) (lf 14967070927) (lf 14967070927)) (node (lf 3309867) (lf 101166076919844) (lf 3309867) (lf 3309867))) (node (node (lf 6644129827) (lf 1117012563684425818) (lf 6644129827) (lf 6644129827)) (node (lf 55531042054213) (lf 8264961099116549947444) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108016365720846502) (lf 6493884492663606050824) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3514795) (lf 108864000032838) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3359091) (lf 1138821) (lf 1138821)) (node (lf 15369281699) (lf 1117018060974129252) (lf 15369281699) (lf 15369281699)) (node (lf 8412670170696942895236) (lf 8633977045384704884788) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407411962027) (lf 675614717875765256) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 80999653353768227677749252) (lf 136348770959384) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3020251149) (lf 1116998268757737496) (lf 3020251149) (lf 3020251149)) (node (lf 7449862223) (lf 8486529194683838267446) (lf 7449862223) (lf 7449862223)) (node (lf 8523800631) (lf 909801896888844296) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161240211) (lf 864790093830291508) (lf 14161240211) (lf 14161240211)) (node (lf 1499315) (lf 9371765730346996776988) (lf 1499315) (lf 1499315)) (node (lf 1558297154224275482) (lf 8634112164368642523208) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293449) (lf 999887088139354132) (lf 3293449) (lf 3293449))) (node (node (lf 121506840682645) (lf 1116998268757737483) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953575599) (lf 8043645201829859950636) (lf 12953575599) (lf 12953575599)) (node (lf 6913040483) (lf 134700913033236) (lf 6913040483) (lf 6913040483)) (node (lf 3375425) (lf 104464342908990) (lf 3375425) (lf 3375425)))) (node (node (node (lf 872488965) (lf 3383707) (lf 872488965) (lf 872488965)) (node (lf 56628540137507) (lf 1144042957273284714) (lf 56628540137507) (lf 56628540137507)) (node (lf 57729259987013) (lf 8486511179185817124916) (lf 57729259987013) (lf 57729259987013)) (node (lf 13503584176538181550126) (lf 999887087334047752) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 385031) (lf 981870486713761803) (lf 385031) (lf 385031)) (node (lf 3288719403) (lf 1026940568519524376) (lf 3288719403) (lf 3288719403)) (node (lf 1745107) (lf 9150485886046581620800) (lf 1745107) (lf 1745107)) (node (lf 25233924200) (lf 7453151215494289850380) (lf 25233924200) (lf 25233924200))) (node (node (lf 117110136283269) (lf 1035926879402246196) (lf 117110136283269) (lf 117110136283269)) (node (lf 1098977826827436180) (lf 8043735265026314502172) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101305051) (lf 8634103163766457532500) (lf 15101305051) (lf 15101305051)) (node (lf 3293463) (lf 81370840432660) (lf 3293463) (lf 3293463))) (node (node (lf 12819112095) (lf 1053952273028038728) (lf 12819112095) (lf 12819112095)) (node (lf 175926223028272) (lf 8265096202707324796972) (lf 175926223028272) (lf 175926223028272)) (node (lf 6778806341) (lf 134701315129382) (lf 6778806341) (lf 6778806341)) (node (lf 3195211) (lf 891813892295540772) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221601413) (lf 85771235328024) (lf 13221601413) (lf 13221601413)) (node (lf 11208532105) (lf 900814488306286616) (lf 11208532105) (lf 11208532105)) (node (lf 1663051) (lf 8043645207327418089526) (lf 1663051) (lf 1663051)) (node (lf 2097390) (lf 747672310303211528) (lf 2097390) (lf 2097390))) (node (node (lf 1433759) (lf 810742494416699403) (lf 1433759) (lf 1433759)) (node (lf 16040452267) (lf 1144042956669141016) (lf 16040452267) (lf 16040452267)) (node (lf 14295916741) (lf 9371954901322555981888) (lf 14295916741) (lf 14295916741)) (node (lf 141304358756543) (lf 87970326118412) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 12282224791) (lf 981884780365135883) (lf 12282224791) (lf 12282224791)) (node (lf 7010591510958326464662) (lf 8486529180390187106332) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825364451407) (lf 9150612001129799385178) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178789) (lf 891795196571336726) (lf 3178789) (lf 3178789))) (node (node (lf 864779649745649808) (lf 1117009263874179083) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 5033746499) (lf 8486529189186280128556) (lf 5033746499) (lf 5033746499)) (node (lf 56631493189671) (lf 134703462809670) (lf 56631493189671) (lf 56631493189671)) (node (lf 3391835) (lf 891813893100847152) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9740205138888510980100) (lf 116553869885451) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90068884478223274941366282) (lf 1035926877187244056) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14832722061) (lf 8412670160794827784246) (lf 14832722061) (lf 14832722061)) (node (lf 2023651) (lf 909828288926007304) (lf 2023651) (lf 2023651))) (node (node (lf 11879587985) (lf 1026915282369413164) (lf 11879587985) (lf 11879587985)) (node (lf 11879686289) (lf 7822230220953321111580) (lf 11879686289) (lf 11879686289)) (node (lf 1108007568218308758) (lf 9371900862525073948744) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 17248821441) (lf 1071957875780075532) (lf 17248821441) (lf 17248821441))) (node (node (lf 14698143899) (lf 900825487650652224) (lf 14698143899) (lf 14698143899)) (node (lf 12819194011) (lf 8486313016404165951532) (lf 12819194011) (lf 12819194011)) (node (lf 17114587295) (lf 9150621013826612281444) (lf 17114587295) (lf 17114587295)) (node (lf 3244337) (lf 90170691747876) (lf 3244337) (lf 3244337))) (node (node (lf 15235063971) (lf 1144034161448697946) (lf 15235063971) (lf 15235063971)) (node (lf 11953940565910645915652) (lf 9150404814656219037748) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9076870067985174806694) (lf 5534689829625983565832) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359079) (lf 130854232637544) (lf 3359079) (lf 3359079)))))) (node (node (node (node (node (lf 155653) (lf 3342697) (lf 891820483728162884) (lf 155653)) (node (lf 15235113123) (lf 1053965467167572064) (lf 15235113123) (lf 15235113123)) (node (lf 15369543875) (lf 8265006135112823734324) (lf 15369543875) (lf 15369543875)) (node (lf 1621361843598311524) (lf 666607518621007880) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 900799099506311300) (lf 123154362794008) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11611234467) (lf 1008906378532012056) (lf 11611234467) (lf 11611234467)) (node (lf 14765555852) (lf 8265123229802647207990) (lf 14765555852) (lf 14765555852)) (node (lf 1728691) (lf 855758701360300040) (lf 1728691) (lf 1728691))) (node (node (lf 1812127763) (lf 1053936877918584843) (lf 1812127763) (lf 1812127763)) (node (lf 12953460881) (lf 8633886960198017777692) (lf 12953460881) (lf 12953460881)) (node (lf 2040033) (lf 9150566955237920948296) (lf 2040033) (lf 2040033)) (node (lf 3318163) (lf 7453178241490100633620) (lf 3318163) (lf 3318163))) (node (node (lf 1279038238836817932) (lf 981890277923356683) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11946770586) (lf 7379517379178834346028) (lf 11946770586) (lf 11946770586)) (node (lf 193520556818512) (lf 9150639029324633423974) (lf 193520556818512) (lf 193520556818512)) (node (lf 3424565) (lf 91270203375654) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1204359) (lf 3375481) (lf 1204359) (lf 1204359)) (node (lf 11611185285) (lf 1144039659006836836) (lf 11611185285) (lf 11611185285)) (node (lf 12027736546106405347334) (lf 8412670159695316156468) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 130857655943338) (lf 6493947543058389352456) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 10537279629) (lf 810733698323546123) (lf 10537279629) (lf 10537279629)) (node (lf 11068262641749675245580) (lf 1026930672914726936) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16040714439) (lf 9150620988537844842550) (lf 16040714439) (lf 16040714439)) (node (lf 16712130743) (lf 5534689831825006821388) (lf 16712130743) (lf 16712130743))) (node (node (lf 46731190542357) (lf 954862082686615563) (lf 46731190542357) (lf 46731190542357)) (node (lf 1482805) (lf 8633941003393546321948) (lf 1482805) (lf 1482805)) (node (lf 122610379350171) (lf 8412697198885266473044) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326221) (lf 7453250299084138692628) (lf 3326221) (lf 3326221))) (node (node (lf 990878240020267148) (lf 954873081494143048) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819292335) (lf 9150449846254446313516) (lf 12819292335) (lf 12819292335)) (node (lf 15504023779) (lf 134701315784742) (lf 15504023779) (lf 15504023779)) (node (lf 3547567) (lf 108862389223494) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483134469) (lf 9059893259) (lf 2483134469) (lf 2483134469)) (node (lf 10847144912193109417990) (lf 774704900767711256) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57729796874309) (lf 8634103146174271488052) (lf 57729796874309) (lf 57729796874309)) (node (lf 17114718439) (lf 6493992579054663139336) (lf 17114718439) (lf 17114718439))) (node (node (lf 1187979) (lf 1035913685262712860) (lf 1187979) (lf 1187979)) (node (lf 4228243499) (lf 1035951066443415576) (lf 4228243499) (lf 4228243499)) (node (lf 1728707) (lf 8486457142587358347328) (lf 1728707) (lf 1728707)) (node (lf 2105565) (lf 6272568601973985820684) (lf 2105565) (lf 2105565))) (node (node (lf 7822230220957683957892) (lf 1116991672695062580) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11437512784544503578662) (lf 9150539909450900865052) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1843421) (lf 9371981933915436531796) (lf 1843421) (lf 1843421)) (node (lf 3522841) (lf 792721505414152214) (lf 3522841) (lf 3522841))) (node (node (lf 12819095703) (lf 981901276059746388) (lf 12819095703) (lf 12819095703)) (node (lf 106115691323553) (lf 9371900847131911159852) (lf 106115691323553) (lf 106115691323553)) (node (lf 6778560549) (lf 134703463465030) (lf 6778560549) (lf 6778560549)) (node (lf 3211601) (lf 891813892429758502) (lf 3211601) (lf 3211601)))) (node (node (node (lf 73735) (lf 98965375057944) (lf 73735) (lf 73735)) (node (lf 11879620745) (lf 1035922479140667416) (lf 11879620745) (lf 11879620745)) (node (lf 13893198019) (lf 9150449851752004452406) (lf 13893198019) (lf 13893198019)) (node (lf 974947) (lf 7231889363602151653384) (lf 974947) (lf 974947))) (node (node (lf 1140957193) (lf 864785690750451723) (lf 1140957193) (lf 1140957193)) (node (lf 35737416622125) (lf 7379472334386467536924) (lf 35737416622125) (lf 35737416622125)) (node (lf 9003002017000365523092) (lf 8634112159970596012096) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153061708849987774) (lf 828753600296828940) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 153933305774088) (lf 1035927976698888199) (lf 153933305774088) (lf 153933305774088)) (node (lf 9076653868811560468630) (lf 9150620974244193681436) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025195727) (lf 9371999951612480929882) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227943) (lf 7453223280784909303834) (lf 3227943) (lf 3227943))) (node (node (lf 1008911880453062800) (lf 1008926172627337306) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 13624729795) (lf 9371981911925203976236) (lf 13624729795) (lf 13624729795)) (node (lf 131407143526567) (lf 5460866824533992112136) (lf 131407143526567) (lf 131407143526567)) (node (lf 3277151) (lf 891817192172601406) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 286731) (lf 3342701) (lf 107759119499332) (lf 286731)) (node (lf 55528894341157) (lf 1117015862219309152) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490495621) (lf 9150449850652492824628) (lf 13490495621) (lf 13490495621)) (node (lf 7449960523) (lf 6272568599774962565128) (lf 7449960523) (lf 7449960523))) (node (node (lf 352267) (lf 125353654517784) (lf 352267) (lf 352267)) (node (lf 15772016811) (lf 900825483422728216) (lf 15772016811) (lf 15772016811)) (node (lf 6376005711) (lf 9150566945342316298294) (lf 6376005711) (lf 6376005711)) (node (lf 2007253) (lf 882780300735184904) (lf 2007253) (lf 2007253))) (node (node (lf 10403094675) (lf 1116987274916986924) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 7822239228152575868956) (lf 1466419) (lf 1466419)) (node (lf 16711852233) (lf 8634085142770878251080) (lf 16711852233) (lf 16711852233)) (node (lf 3514795) (lf 792721505279934484) (lf 3514795) (lf 3514795))) (node (node (lf 1279038238836817932) (lf 1026926274868150283) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 35738356211743) (lf 8412535047308448284716) (lf 35738356211743) (lf 35738356211743)) (node (lf 17248821471) (lf 1103473177297993736) (lf 17248821471) (lf 17248821471)) (node (lf 3359031) (lf 108864000491590) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335435) (lf 3473785) (lf 1335435) (lf 1335435)) (node (lf 15369281669) (lf 1117019159478976523) (lf 15369281669) (lf 15369281669)) (node (lf 127007486189767) (lf 9371900851529957670964) (lf 127007486189767) (lf 127007486189767)) (node (lf 876589) (lf 747685508200841224) (lf 876589) (lf 876589))) (node (node (lf 11610988677) (lf 819740903416971292) (lf 11610988677) (lf 11610988677)) (node (lf 97318390243469) (lf 1144024264971190296) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750363153) (lf 9372062982216054931510) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023655) (lf 6124985642184786214924) (lf 2023655) (lf 2023655))) (node (node (lf 46732801187861) (lf 981883684142137396) (lf 46732801187861) (lf 46732801187861)) (node (lf 1387137825643986964) (lf 8043681221830785957916) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610245001371) (lf 9371927890719907987540) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260687) (lf 999900282278887444) (lf 3260687) (lf 3260687))) (node (node (lf 4228112411) (lf 1026930675263766600) (lf 4228112411) (lf 4228112411)) (node (lf 17114325151) (lf 8265042159511796252716) (lf 17114325151) (lf 17114325151)) (node (lf 15772475619) (lf 134702523777060) (lf 15772475619) (lf 15772475619)) (node (lf 3162439) (lf 111061412675658) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630814725) (lf 116557292929035) (lf 4630814725) (lf 4630814725)) (node (lf 15503515811) (lf 1008892084880637976) (lf 15503515811) (lf 15503515811)) (node (lf 12101532530700077023300) (lf 9150620987438333214772) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 17114718383) (lf 6272640657369000624136) (lf 17114718383) (lf 17114718383))) (node (node (lf 1695889) (lf 1053928081825431563) (lf 1695889) (lf 1695889)) (node (lf 7449600047) (lf 1035953265466703896) (lf 7449600047) (lf 7449600047)) (node (lf 1744981) (lf 8412697187890150195264) (lf 1744981) (lf 1744981)) (node (lf 69826438225983) (lf 6272586616372495335436) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 30238650343447) (lf 1144013269854748683) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015777091751) (lf 8634058096983858167836) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810589) (lf 8412724223781565628506) (lf 1810589) (lf 1810589)) (node (lf 3293467) (lf 87970997403670) (lf 3293467) (lf 3293467))) (node (node (lf 106113677910173) (lf 1026937272333533268) (lf 106113677910173) (lf 106113677910173)) (node (lf 141300197630113) (lf 8634058105779951190060) (lf 141300197630113) (lf 141300197630113)) (node (lf 134155788370084) (lf 134706147819630) (lf 134155788370084) (lf 134155788370084)) (node (lf 3375445) (lf 101166210678822) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1122439) (lf 105562176487448) (lf 1122439) (lf 1122439)) (node (lf 101166882275492) (lf 819754091852234776) (lf 101166882275492) (lf 101166882275492)) (node (lf 15772246211) (lf 8412616117599299239990) (lf 15772246211) (lf 15772246211)) (node (lf 811059) (lf 8191120055436793167880) (lf 811059) (lf 811059))) (node (node (lf 5435957257) (lf 954857684640038923) (lf 5435957257) (lf 5435957257)) (node (lf 1369129474381430800) (lf 8412490002516081475612) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 2023647) (lf 9371999937318829768768) (lf 2023647) (lf 2023647)) (node (lf 2105599) (lf 765688907835981836) (lf 2105599) (lf 2105599))) (node (node (lf 10404368998033136959498) (lf 1053942375476805639) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 136902151184567) (lf 6715425585324827770924) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101321375) (lf 9150612004428334268512) (lf 15101321375) (lf 15101321375)) (node (lf 3162411) (lf 909828290133966874) (lf 3162411) (lf 3162411))) (node (node (lf 2886000675) (lf 1053962166686400523) (lf 2886000675) (lf 2886000675)) (node (lf 15235375299) (lf 7084369478396991160372) (lf 15235375299) (lf 15235375299)) (node (lf 131407143297191) (lf 6051162634893771505672) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408225) (lf 107764488208452) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 548899) (lf 3309935) (lf 548899) (lf 548899)) (node (lf 10773348927598900822020) (lf 1035953267949748324) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14295801989) (lf 8265042163909842763828) (lf 14295801989) (lf 14295801989)) (node (lf 58830516477995) (lf 7453160220494521352200) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1400971) (lf 128649974185995) (lf 1400971) (lf 1400971)) (node (lf 26941055131685) (lf 1026926274868150296) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 8634085132875273601078) (lf 7449731147) (lf 7449731147)) (node (lf 8121147495) (lf 8191246156226359771144) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013723795) (lf 819754097288069172) (lf 12013723795) (lf 12013723795)) (node (lf 1482931) (lf 8486322014807327686684) (lf 1482931) (lf 1482931)) (node (lf 52232909840411) (lf 8634103157169387765832) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211529) (lf 891800697082265620) (lf 3211529) (lf 3211529))) (node (node (lf 86322065875085) (lf 1053947873035026443) (lf 86322065875085) (lf 86322065875085)) (node (lf 11732696719620923834398) (lf 9371765739143089799212) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 17248821409) (lf 1103512759717183496) (lf 17248821409) (lf 17248821409)) (node (lf 3309887) (lf 12349341800) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (node (lf 125906229436549) (lf 1117021359509012586) (lf 125906229436549) (lf 125906229436549)) (node (lf 8486430125394151096454) (lf 9150566944242804670516) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 69826438324327) (lf 891800696276959240) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 385041) (lf 954848891969896476) (lf 385041) (lf 385041)) (node (lf 95119165653132) (lf 1053958868151468056) (lf 95119165653132) (lf 95119165653132)) (node (lf 1728595) (lf 8412616123096857378880) (lf 1728595) (lf 1728595)) (node (lf 206716307161192) (lf 7010429357724455305228) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 99516339626117) (lf 1026919680147488820) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973625493) (lf 8633977032190565351452) (lf 101716973625493) (lf 101716973625493)) (node (lf 999920078253801626) (lf 9150593983432754987092) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3211543) (lf 891794095449096212) (lf 3211543) (lf 3211543))) (node (node (lf 6375858207) (lf 1035937872303685643) (lf 6375858207) (lf 6375858207)) (node (lf 175926223028272) (lf 9150485875051465343020) (lf 175926223028272) (lf 175926223028272)) (node (lf 15772442787) (lf 134702523793446) (lf 15772442787) (lf 15772442787)) (node (lf 3293511) (lf 1071978767843180638) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221568645) (lf 136348502523915) (lf 13221568645) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 1116978477548142616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490512009) (lf 9372062981116543303732) (lf 13490512009) (lf 13490512009)) (node (lf 140203773485231) (lf 7231871349203642138632) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1302663) (lf 1116978478823964700) (lf 1302663) (lf 1302663)) (node (lf 16040468655) (lf 1053968763756265496) (lf 16040468655) (lf 16040468655)) (node (lf 1531270608053633044) (lf 8412724209487914467392) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1720444884026638398) (lf 101165808320524) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 100615985488019) (lf 900819990092513334) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802102669479) (lf 8486511165991677591580) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332690034719) (lf 9371954915616207143002) (lf 53332690034719) (lf 53332690034719)) (node (lf 3440925) (lf 101165136936982) (lf 3440925) (lf 3440925))) (node (node (lf 123705863938193) (lf 1053958870097805396) (lf 123705863938193) (lf 123705863938193)) (node (lf 1153027619828400288) (lf 8486511174787770613804) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 61029942616135) (lf 134703328591940) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490133) (lf 91266445082662) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1122313) (lf 109955994812427) (lf 1122313) (lf 1122313)) (node (lf 101166882259080) (lf 981883680853491736) (lf 101166882259080) (lf 101166882259080)) (node (lf 8634058124478159274122) (lf 9371846809433940754486) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007267) (lf 792708306576998408) (lf 2007267) (lf 2007267))) (node (node (lf 11879456909) (lf 1008900883591462956) (lf 11879456909) (lf 11879456909)) (node (lf 1450159) (lf 9371720694350722990108) (lf 1450159) (lf 1450159)) (node (lf 14161600663) (lf 8486457146985404858440) (lf 14161600663) (lf 14161600663)) (node (lf 17249018049) (lf 891813890684928012) (lf 17249018049) (lf 17249018049))) (node (node (lf 14698127515) (lf 1116992771199516683) (lf 14698127515) (lf 14698127515)) (node (lf 16711688377) (lf 8043591158634331406380) (lf 16711688377) (lf 16711688377)) (node (lf 17114587355) (lf 9150639026026098540640) (lf 17114587355) (lf 17114587355)) (node (lf 3457325) (lf 891802896910827556) (lf 3457325) (lf 3457325))) (node (node (lf 11208532131) (lf 1144034160575987719) (lf 11208532131) (lf 11208532131)) (node (lf 55531042021381) (lf 8412535051706494795828) (lf 55531042021381) (lf 55531042021381)) (node (lf 1071983720075411622) (lf 7305541231908302716936) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3539297) (lf 1071965575314260038) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1204357) (lf 3391859) (lf 1204357) (lf 1204357)) (node (lf 99517413499043) (lf 1117018059967332363) (lf 99517413499043) (lf 99517413499043)) (node (lf 1630279) (lf 9150485879449511854132) (lf 1630279) (lf 1630279)) (node (lf 131407411765419) (lf 720660611901636616) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 9887580933094851559428) (lf 139647037456408) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 26941055082509) (lf 1144019866924613656) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198023) (lf 8634103147273783115830) (lf 13893198023) (lf 13893198023)) (node (lf 7986798647) (lf 8191264170624869285896) (lf 7986798647) (lf 7986798647))) (node (node (lf 7748434236364146507923) (lf 900818886352863239) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388643) (lf 7379562406379015110684) (lf 12282388643) (lf 12282388643)) (node (lf 1558297154224209946) (lf 9371981927318366765128) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3326217) (lf 87970863185940) (lf 3326217) (lf 3326217))) (node (node (lf 121506840682637) (lf 1116998270033264704) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953575583) (lf 8265006130714777223212) (lf 12953575583) (lf 12953575583)) (node (lf 7181475939) (lf 134702523645972) (lf 7181475939) (lf 7181475939)) (node (lf 3408193) (lf 891820489096872004) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409359877) (lf 3408255) (lf 1409359877) (lf 1409359877)) (node (lf 56628540203047) (lf 1144042956669141003) (lf 56628540203047) (lf 56628540203047)) (node (lf 40136939708425) (lf 8634085131775761973300) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943847) (lf 87970057879560) (lf 16040943847) (lf 16040943847))) (node (node (lf 385055) (lf 1008892084880637963) (lf 385055) (lf 385055)) (node (lf 3288719399) (lf 1053962166686400536) (lf 3288719399) (lf 3288719399)) (node (lf 14698586323) (lf 9371846814931498893376) (lf 14698586323) (lf 14698586323)) (node (lf 16712130745) (lf 666609716033650700) (lf 16712130745) (lf 16712130745))) (node (node (lf 810733704834072708) (lf 1035926877187244043) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1098979476296204436) (lf 8265096193911231774748) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14832853205) (lf 9150611997831264501844) (lf 14832853205) (lf 14832853205)) (node (lf 3326231) (lf 720660612841160726) (lf 3326231) (lf 3326231))) (node (node (lf 14966595743) (lf 1053952271081603083) (lf 14966595743) (lf 14966595743)) (node (lf 21475369008) (lf 8412670155297269645356) (lf 21475369008) (lf 21475369008)) (node (lf 6778806309) (lf 134701315325990) (lf 6778806309) (lf 6778806309)) (node (lf 3244363) (lf 828755801064947750) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11074183301) (lf 94567060045848) (lf 11074183301) (lf 11074183301)) (node (lf 12416589991) (lf 954857684640038936) (lf 12416589991) (lf 12416589991)) (node (lf 58829979639883) (lf 8265006136212335362102) (lf 58829979639883) (lf 58829979639883)) (node (lf 17181819056) (lf 8191102041038283653128) (lf 17181819056) (lf 17181819056))) (node (node (lf 1695903) (lf 810742500255236140) (lf 1695903) (lf 1695903)) (node (lf 12819226791) (lf 1144050653250650136) (lf 12819226791) (lf 12819226791)) (node (lf 14295916693) (lf 8486529200181396406336) (lf 14295916693) (lf 14295916693)) (node (lf 140204310388927) (lf 6272631652368769122316) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 819742003734659206) (lf 1008906381149601846) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651925158) (lf 8634103132980131954716) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825364451359) (lf 9371972930014716657754) (lf 69825364451359) (lf 69825364451359)) (node (lf 3195173) (lf 82470352060438) (lf 3195173) (lf 3195173))) (node (node (lf 1008894837821505680) (lf 1117009265149542484) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13356277955) (lf 9150611975841031946284) (lf 13356277955) (lf 13356277955)) (node (lf 61029808136231) (lf 1103512763877933126) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440987) (lf 999900284157935664) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9740205143287027277830) (lf 116557561364504) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 10994736873683535806474) (lf 1053941275965161496) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 14765605060) (lf 8486457137089800208438) (lf 14765605060) (lf 14765605060)) (node (lf 2023635) (lf 101164197216264) (lf 2023635) (lf 2023635))) (node (node (lf 792721505079361672) (lf 1035922481355735084) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1450157) (lf 8043591149838238384156) (lf 1450157) (lf 1450157)) (node (lf 1843413) (lf 8265123239698251857992) (lf 1843413) (lf 1843413)) (node (lf 3187075) (lf 909804097522712588) (lf 3187075) (lf 3187075))) (node (node (lf 14698111123) (lf 954868683179196480) (lf 14698111123) (lf 14698111123)) (node (lf 12013887643) (lf 8633886968994110799916) (lf 12013887643) (lf 12013887643)) (node (lf 9371954918371161129118) (lf 9371981942711529554020) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3309873) (lf 101166211137574) (lf 3309873) (lf 3309873))) (node (node (lf 11476983971) (lf 1026943869403299936) (lf 11476983971) (lf 11476983971)) (node (lf 11953940565910847266820) (lf 9371765743541136310324) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 66527500755045) (lf 720657313366704136) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457383) (lf 891817185193279550) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 286725) (lf 3391851) (lf 8191246189211708604484) (lf 286725)) (node (lf 8338730055520019054755) (lf 1053965465221333003) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377182403) (lf 8412580087702768582708) (lf 125908377182403) (lf 125908377182403)) (node (lf 1621353597059760200) (lf 5682272789415183171592) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1138699) (lf 123151744958475) (lf 1138699) (lf 1138699)) (node (lf 129204227498147) (lf 1026920777309929496) (lf 129204227498147) (lf 129204227498147)) (node (lf 1695823) (lf 8412697182392592056374) (lf 1695823) (lf 1695823)) (node (lf 1108019663920054450) (lf 7305793433487435923464) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 3422740499) (lf 1053936880133685292) (lf 3422740499) (lf 3422740499)) (node (lf 1581233) (lf 9150395794262824747036) (lf 1581233) (lf 1581233)) (node (lf 2040009) (lf 9371927884122838220872) (lf 2040009) (lf 2040009)) (node (lf 3326211) (lf 738678309751390228) (lf 3326211) (lf 3326211))) (node (node (lf 1279038238836817932) (lf 1008911878707740736) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 104465551409306) (lf 7822239236948668891180) (lf 104465551409306) (lf 104465551409306)) (node (lf 193520556818512) (lf 9371999958209550696550) (lf 193520556818512) (lf 193520556818512)) (node (lf 3473717) (lf 909820593955225642) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1335431) (lf 3408249) (lf 1335431) (lf 1335431)) (node (lf 15369347237) (lf 1053968763756265483) (lf 15369347237) (lf 15369347237)) (node (lf 12027736546106338197510) (lf 8486457135990288580660) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 129207784521898) (lf 7305604282303086018568) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 11611021453) (lf 810733704162213916) (lf 11611021453) (lf 11611021453)) (node (lf 97318390292645) (lf 1035937872303685656) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040845519) (lf 9371981917422762115126) (lf 16040845519) (lf 16040845519)) (node (lf 17114783975) (lf 5682263784414951669772) (lf 17114783975) (lf 17114783975))) (node (node (lf 46730922074117) (lf 954862086377865268) (lf 46730922074117) (lf 46730922074117)) (node (lf 29140480991253) (lf 9150449837458353291292) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510733373595) (lf 8486484175180238897236) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162383) (lf 855785094202769428) (lf 3162383) (lf 3162383))) (node (node (lf 990879889489035404) (lf 981894678989979720) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12819292319) (lf 9371810775139363586092) (lf 12819292319) (lf 12819292319)) (node (lf 15772459235) (lf 16443179168) (lf 15772459235) (lf 15772459235)) (node (lf 3178821) (lf 999907979665588294) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630618117) (lf 85770966892555) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 810733698323546136) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120437257) (lf 9150611980239078457396) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911055) (lf 7305649318299359805448) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187975) (lf 1035913683047514123) (lf 1187975) (lf 1187975)) (node (lf 7449468971) (lf 1053965465221333016) (lf 7449468971) (lf 7449468971)) (node (lf 1728659) (lf 8634031095177303195712) (lf 1728659) (lf 1728659)) (node (lf 2007261) (lf 828744804203675660) (lf 2007261) (lf 2007261))) (node (node (lf 954862087519248516) (lf 1116991671687872523) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 11437512784544503578646) (lf 9371900838335818137628) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101304989) (lf 9150639019429028773972) (lf 15101304989) (lf 15101304989)) (node (lf 3195163) (lf 101165808402454) (lf 3195163) (lf 3195163))) (node (node (lf 14966579351) (lf 981901273039798283) (lf 14966579351) (lf 14966579351)) (node (lf 141300197744801) (lf 8265123224305089069100) (lf 141300197744801) (lf 141300197744801)) (node (lf 13134550210374361710628) (lf 134703731900490) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3244369) (lf 909828290939273254) (lf 3244369) (lf 3244369)))) (node (node (node (lf 188423) (lf 100064618266648) (lf 188423) (lf 188423)) (node (lf 12416491657) (lf 1053936877918584856) (lf 12416491657) (lf 12416491657)) (node (lf 14698537163) (lf 9371810780636921724982) (lf 14698537163) (lf 14698537163)) (node (lf 974931) (lf 7305676339897124077576) (lf 974931) (lf 974931))) (node (node (lf 3288473613) (lf 864785695783780396) (lf 3288473613) (lf 3288473613)) (node (lf 35737416605713) (lf 7822194192156302082076) (lf 35737416605713) (lf 35737416605713)) (node (lf 1728711) (lf 9150620994035402981440) (lf 1728711) (lf 1728711)) (node (lf 1153061708313116862) (lf 828755799320117260) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 1269787) (lf 1035927978913873974) (lf 1269787) (lf 1269787)) (node (lf 106115288719541) (lf 9150638988642703196188) (lf 106115288719541) (lf 106115288719541)) (node (lf 140202833862875) (lf 9372063002007264231514) (lf 140202833862875) (lf 140202833862875)) (node (lf 3260711) (lf 828753601236353050) (lf 3260711) (lf 3260711))) (node (node (lf 1335331) (lf 1026940568519524363) (lf 1335331) (lf 1335331)) (node (lf 14161600707) (lf 9150638997438796218412) (lf 14161600707) (lf 14161600707)) (node (lf 127008828350631) (lf 5534653800828964536328) (lf 127008828350631) (lf 127008828350631)) (node (lf 3318163) (lf 999903583229689918) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548875) (lf 3162479) (lf 999907975236288582) (lf 548875)) (node (lf 55528894275589) (lf 1035953265466703879) (lf 55528894275589) (lf 55528894275589)) (node (lf 125908377215173) (lf 9371810779537410097204) (lf 125908377215173) (lf 125908377215173)) (node (lf 7181459531) (lf 6493929528659879837704) (lf 7181459531) (lf 7181459531))) (node (node (lf 614411) (lf 126452897726488) (lf 614411) (lf 614411)) (node (lf 15771984035) (lf 954868679756480536) (lf 15771984035) (lf 15771984035)) (node (lf 7449747535) (lf 9371927874227233570870) (lf 7449747535) (lf 7449747535)) (node (lf 2007221) (lf 8781532959386884407304) (lf 2007221) (lf 2007221))) (node (node (lf 12013707411) (lf 1144008872412823596) (lf 12013707411) (lf 12013707411)) (node (lf 3691421747) (lf 8043600157037493141532) (lf 3691421747) (lf 3691421747)) (node (lf 16711950537) (lf 9150593976835685220424) (lf 16711950537) (lf 16711950537)) (node (lf 3547567) (lf 101165808386068) (lf 3547567) (lf 3547567))) (node (node (lf 156132597465100) (lf 1026926277485690944) (lf 156132597465100) (lf 156132597465100)) (node (lf 69823350956087) (lf 8486322023603420708908) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101321377) (lf 134702523547656) (lf 15101321377) (lf 15101321377)) (node (lf 3424567) (lf 111063023747146) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597579) (lf 3506553) (lf 1597579) (lf 1597579)) (node (lf 99517413499013) (lf 1117019160754192486) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503794375) (lf 8265123228703135580212) (lf 15503794375) (lf 15503794375)) (node (lf 827437) (lf 101165808287752) (lf 827437) (lf 827437))) (node (node (lf 11611119757) (lf 864776899422322716) (lf 11611119757) (lf 11611119757)) (node (lf 96768634470564) (lf 981901273039798296) (lf 96768634470564) (lf 96768634470564)) (node (lf 12396644407632502259728) (lf 7822320312737077985344) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16577781943) (lf 6272559594774731063308) (lf 16577781943) (lf 16577781943))) (node (node (lf 99516339626131) (lf 1008905281637974068) (lf 99516339626131) (lf 99516339626131)) (node (lf 169328347742228) (lf 8265042150715703230492) (lf 169328347742228) (lf 169328347742228)) (node (lf 120410684874907) (lf 8412724220483030745172) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293455) (lf 101165002719252) (lf 3293455) (lf 3293455))) (node (node (lf 6375596059) (lf 1026930672914726923) (lf 6375596059) (lf 6375596059)) (node (lf 140200551833759) (lf 8412616112101741101100) (lf 140200551833759) (lf 140200551833759)) (node (lf 15504007363) (lf 1103490771363348516) (lf 15504007363) (lf 15504007363)) (node (lf 3211591) (lf 122056528871504) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9463472261) (lf 125353386082315) (lf 9463472261) (lf 9463472261)) (node (lf 15503581351) (lf 1026906483658555416) (lf 15503581351) (lf 15503581351)) (node (lf 12101532526851584983048) (lf 9371981916323250487348) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 140203773485287) (lf 6494001586253917896712) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1302667) (lf 1053928084040663068) (lf 1302667) (lf 1302667)) (node (lf 11879702699) (lf 1053967664244621336) (lf 11879702699) (lf 11879702699)) (node (lf 46734814781461) (lf 8634058116775067467840) (lf 46734814781461) (lf 46734814781461)) (node (lf 1720444884563640414) (lf 828747003226963980) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 84022336846697872777953286) (lf 1144013270727770164) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015777091735) (lf 9150566931048665137180) (lf 105015777091735) (lf 105015777091735)) (node (lf 1826911) (lf 8486511200076538052698) (lf 1826911) (lf 1826911)) (node (lf 3326235) (lf 828753600967917590) (lf 3326235) (lf 3326235))) (node (node (lf 123705863954589) (lf 1026937269984591883) (lf 123705863954589) (lf 123705863954589)) (node (lf 1153027620231119024) (lf 9150566939844758159404) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1099004218327990436) (lf 1103490773108179006) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3391829) (lf 1071957877524906022) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1237127) (lf 105557411430411) (lf 1237127) (lf 1237127)) (node (lf 96768164659336) (lf 864790088797028376) (lf 96768164659336) (lf 96768164659336)) (node (lf 15772377291) (lf 8486403093894271664182) (lf 15772377291) (lf 15772377291)) (node (lf 679987) (lf 8781415865796572561416) (lf 679987) (lf 679987))) (node (node (lf 5436219409) (lf 981879282806915079) (lf 5436219409) (lf 5436219409)) (node (lf 1369129474381414416) (lf 8486276978811053899804) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1826967) (lf 9372062987713613070400) (lf 1826967) (lf 1826967)) (node (lf 17249067233) (lf 8191120057635816423436) (lf 17249067233) (lf 17249067233))) (node (node (lf 10671595675) (lf 1053942375476805643) (lf 10671595675) (lf 10671595675)) (node (lf 16711622839) (lf 7084360466799689891884) (lf 16711622839) (lf 16711622839)) (node (lf 140202833862863) (lf 9371972933313251541088) (lf 140202833862863) (lf 140202833862863)) (node (lf 3195179) (lf 999900282681540634) (lf 3195179) (lf 3195179))) (node (node (lf 3422871587) (lf 1117012563415990362) (lf 3422871587) (lf 3422871587)) (node (lf 8338874188302428700867) (lf 7379517383576880857140) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805189808295) (lf 6124949611188743929864) (lf 135805189808295) (lf 135805189808295)) (node (lf 3440993) (lf 107764488405060) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342703) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611185315) (lf 1053967666190827620) (lf 11611185315) (lf 11611185315)) (node (lf 15369543813) (lf 8412616116499787612212) (lf 15369543813) (lf 15369543813)) (node (lf 13355938164155175485482) (lf 675614716265152520) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1663115) (lf 136348502523928) (lf 1663115) (lf 1663115)) (node (lf 26941055131661) (lf 1035933474257109016) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 9150593966940080570422) (lf 6375989319) (lf 6375989319)) (node (lf 8121147447) (lf 891787499989942280) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161207443) (lf 864790093561856052) (lf 14161207443) (lf 14161207443)) (node (lf 12148170915) (lf 8633895967397272535068) (lf 12148170915) (lf 12148170915)) (node (lf 50033349713947) (lf 9150611991234194735176) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227913) (lf 909815095591780372) (lf 3227913) (lf 3227913))) (node (node (lf 121506572230805) (lf 1053947875249963072) (lf 121506572230805) (lf 121506572230805)) (node (lf 11732696719070564040734) (lf 7379562415175108132908) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1153045214564941984) (lf 1103463281961631756) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326271) (lf 130854233047150) (lf 3326271) (lf 3326271)))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 1117021358502264843) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646665) (lf 9371927873127721943092) (lf 1646665) (lf 1646665)) (node (lf 13503516619794991923246) (lf 909815094786473992) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 647185) (lf 954848888546885643) (lf 647185) (lf 647185)) (node (lf 96768634421388) (lf 1117009263874179096) (lf 96768634421388) (lf 96768634421388)) (node (lf 6107603027) (lf 8486403099391829803072) (lf 6107603027) (lf 6107603027)) (node (lf 206716307161192) (lf 7231790286609372577804) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 117108525670533) (lf 1026919677798285323) (lf 117108525670533) (lf 117108525670533)) (node (lf 1098979476296319140) (lf 9150485866255372320796) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 990912328639266970) (lf 9371954912317672259668) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3227927) (lf 8191246162823429537812) (lf 3227927) (lf 3227927))) (node (node (lf 10805829787) (lf 1035937874786959432) (lf 10805829787) (lf 10805829787)) (node (lf 21475369022) (lf 9371846803936382615596) (lf 21475369022) (lf 21475369022)) (node (lf 8634112179769926238370) (lf 1103490771497566246) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3342663) (lf 828753601907441700) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10000375941) (lf 85770966892568) (lf 10000375941) (lf 10000375941)) (node (lf 11879637157) (lf 1144000075715018776) (lf 11879637157) (lf 11879637157)) (node (lf 13490495625) (lf 7379562420672666271798) (lf 13490495625) (lf 13490495625)) (node (lf 9372022478413690945710) (lf 7305658325498614562824) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1433735) (lf 1144000076319801372) (lf 1433735) (lf 1433735)) (node (lf 11745452199) (lf 1144040757645852696) (lf 11745452199) (lf 11745452199)) (node (lf 1531270608053633044) (lf 8634085138372831739968) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 141304358887647) (lf 891800696545394700) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10671546515) (lf 900819990360948790) (lf 10671546515) (lf 10671546515)) (node (lf 105015642742935) (lf 8634085118581622439964) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825498701903) (lf 8486529214475047567450) (lf 69825498701903) (lf 69825498701903)) (node (lf 3490077) (lf 891795194960723990) (lf 3490077) (lf 3490077))) (node (node (lf 123708011454621) (lf 1053958868151468043) (lf 123708011454621) (lf 123708011454621)) (node (lf 4765294659) (lf 8634085127377715462188) (lf 4765294659) (lf 4765294659)) (node (lf 61029942616103) (lf 134703462613062) (lf 61029942616103) (lf 61029942616103)) (node (lf 3539285) (lf 891813892698193962) (lf 3539285) (lf 3539285)))) (node (node (node (lf 9739988966106397196292) (lf 109960491499544) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1400875) (lf 1008905279020367896) (lf 1400875) (lf 1400875)) (node (lf 14832722117) (lf 8043735279319965663286) (lf 14832722117) (lf 14832722117)) (node (lf 2007251) (lf 882806691161735176) (lf 2007251) (lf 2007251))) (node (node (lf 10805715081) (lf 1026915282100977708) (lf 10805715081) (lf 10805715081)) (node (lf 12953460911) (lf 6715425576528734748700) (lf 12953460911) (lf 12953460911)) (node (lf 14966907031) (lf 8634031099575349706824) (lf 14966907031) (lf 14966907031)) (node (lf 2105569) (lf 909828289194442764) (lf 2105569) (lf 2105569))) (node (node (lf 10671579283) (lf 1116992772475125814) (lf 10671579283) (lf 10671579283)) (node (lf 1116998273120780468) (lf 8264952087519248678956) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 14967070879) (lf 9371999954911015813216) (lf 14967070879) (lf 14967070879)) (node (lf 3178801) (lf 90170691551268) (lf 3178801) (lf 3178801))) (node (node (lf 11476967587) (lf 1144034161180262490) (lf 11476967587) (lf 11476967587)) (node (lf 11953868501719538221060) (lf 8486322028001467220020) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1108012517094375590) (lf 7453115184498247565320) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3391845) (lf 999910180299456586) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1335429) (lf 3424627) (lf 1335429) (lf 1335429)) (node (lf 125905692565667) (lf 1117018061242564708) (lf 125905692565667) (lf 125905692565667)) (node (lf 56629748359235) (lf 9371846808334429126708) (lf 56629748359235) (lf 56629748359235)) (node (lf 129207851638955) (lf 6051225685288554807304) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 9887652990688889487364) (lf 774704900767711243) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3288703013) (lf 954873077803057176) (lf 3288703013) (lf 3288703013)) (node (lf 14966972619) (lf 9150611981338590085174) (lf 14966972619) (lf 14966972619)) (node (lf 17114800375) (lf 999873890375827464) (lf 17114800375) (lf 17114800375))) (node (node (lf 1220629) (lf 900818890580885556) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 8043645193033766928412) (lf 12282388627) (lf 12282388627)) (node (lf 1558295504352788506) (lf 9150639012831959007304) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178765) (lf 8191093040436098662420) (lf 3178765) (lf 3178765))) (node (node (lf 720662262378037388) (lf 1144019867529101376) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 17114341567) (lf 8412580083304722071596) (lf 17114341567) (lf 17114341567)) (node (lf 6778806339) (lf 134700107366420) (lf 6778806339) (lf 6778806339)) (node (lf 3440961) (lf 107762877595716) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483101701) (lf 3441023) (lf 2483101701) (lf 2483101701)) (node (lf 10846928735012479320070) (lf 1144050653854679160) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729796874311) (lf 9150593965840568942644) (lf 57729796874311) (lf 57729796874311)) (node (lf 17114718443) (lf 1071944681372106760) (lf 17114718443) (lf 17114718443))) (node (node (lf 647199) (lf 1026906486007955484) (lf 647199) (lf 647199)) (node (lf 4228259887) (lf 1117012562409111576) (lf 4228259887) (lf 4228259887)) (node (lf 14295916739) (lf 8043735284817523802176) (lf 14295916739) (lf 14295916739)) (node (lf 17249018041) (lf 8191020978444014092300) (lf 17249018041) (lf 17249018041))) (node (node (lf 954848892909928580) (lf 1035926879670681652) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1499191) (lf 8412670146501176623132) (lf 1499191) (lf 1499191)) (node (lf 1810651) (lf 9371972926716181774420) (lf 1810651) (lf 1810651)) (node (lf 3408153) (lf 828747003898052630) (lf 3408153) (lf 3408153))) (node (node (lf 10671579287) (lf 1117002667811340360) (lf 10671579287) (lf 10671579287)) (node (lf 106115691389105) (lf 8486457131592242069548) (lf 106115691389105) (lf 106115691389105)) (node (lf 7047258181) (lf 1103512761730449446) (lf 7047258181) (lf 7047258181)) (node (lf 3260747) (lf 828759099599880230) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13221666949) (lf 94560952975371) (lf 13221666949) (lf 13221666949)) (node (lf 11879637129) (lf 981879282806915096) (lf 11879637129) (lf 11879637129)) (node (lf 12175256455500754599946) (lf 8412580088802280210486) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1949872) (lf 8781397851398063046664) (lf 1949872) (lf 1949872))) (node (node (lf 1695919) (lf 819749693805658123) (lf 1695919) (lf 1695919)) (node (lf 16040452263) (lf 6641602571436743295004) (lf 16040452263) (lf 16040452263)) (node (lf 14832804037) (lf 8634103152771341254720) (lf 14832804037) (lf 14832804037)) (node (lf 140203773386943) (lf 7010501415318493364236) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 13745439023113) (lf 1026920777309929479) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651925142) (lf 9150611967044938924060) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12913288357932668928030) (lf 9150621008329054142554) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3227941) (lf 765699907918315546) (lf 3227941) (lf 3227941))) (node (node (lf 1008911880453079196) (lf 1144030862645379156) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 13624713411) (lf 9371972904725949218860) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798918) (lf 16442523728) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490139) (lf 101166881767472) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9731907717) (lf 119855827861528) (lf 9731907717) (lf 9731907717)) (node (lf 10994736874783047434250) (lf 1116991671687872536) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 13557596300) (lf 8634031089679745056822) (lf 13557596300) (lf 13557596300)) (node (lf 2023603) (lf 101164197412872) (lf 2023603) (lf 2023603))) (node (node (lf 1204243) (lf 1035922479140667403) (lf 1204243) (lf 1204243)) (node (lf 106114751766673) (lf 8264952078723155656732) (lf 106114751766673) (lf 106114751766673)) (node (lf 1745097) (lf 8412697192288196706376) (lf 1745097) (lf 1745097)) (node (lf 3195139) (lf 720658413683654676) (lf 3195139) (lf 3195139))) (node (node (lf 8043492070650799079562) (lf 954868679756480523) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12752142506) (lf 9150395803058917769260) (lf 12752142506) (lf 12752142506)) (node (lf 1843297) (lf 9150639028225121796196) (lf 1843297) (lf 1843297)) (node (lf 3326257) (lf 882796797167697958) (lf 3326257) (lf 3326257))) (node (node (lf 12013854883) (lf 1026943867054456843) (lf 12013854883) (lf 12013854883)) (node (lf 13490495683) (lf 7379562419573154644020) (lf 13490495683) (lf 13490495683)) (node (lf 57731273498697) (lf 6124985639985762959368) (lf 57731273498697) (lf 57731273498697)) (node (lf 3178857) (lf 8191246185913173721150) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 548869) (lf 3441003) (lf 891820485338775620) (lf 548869)) (node (lf 1351717) (lf 1117015861950873696) (lf 1351717) (lf 1351717)) (node (lf 14295834821) (lf 8486367063997741006900) (lf 14295834821) (lf 14295834821)) (node (lf 1621361843598311496) (lf 720658412878348296) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 106507) (lf 125353386082328) (lf 106507) (lf 106507)) (node (lf 15772000427) (lf 1053942375476805656) (lf 15772000427) (lf 15772000427)) (node (lf 5436465227) (lf 8486484158687564480566) (lf 5436465227) (lf 5436465227)) (node (lf 2040053) (lf 7453367386077380771848) (lf 2040053) (lf 2040053))) (node (node (lf 5570224147) (lf 1116987273641295879) (lf 5570224147) (lf 5570224147)) (node (lf 1450129) (lf 9371756723147742019612) (lf 1450129) (lf 1450129)) (node (lf 15101239497) (lf 8412724213885960978504) (lf 15101239497) (lf 15101239497)) (node (lf 3416479) (lf 747685509006147604) (lf 3416479) (lf 3416479))) (node (node (lf 156132597514260) (lf 1008911876090232843) (lf 156132597514260) (lf 156132597514260)) (node (lf 1564735) (lf 8043600165833586163756) (lf 1564735) (lf 1564735)) (node (lf 23623114832) (lf 9372063008604333998182) (lf 23623114832) (lf 23623114832)) (node (lf 3506485) (lf 104465953980478) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597575) (lf 3424633) (lf 1597575) (lf 1597575)) (node (lf 12148056197) (lf 1053968765970890854) (lf 12148056197) (lf 12148056197)) (node (lf 13490512067) (lf 8634031088580233429044) (lf 13490512067) (lf 13490512067)) (node (lf 1071985919098699946) (lf 7453178234893030866952) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 95118293049477) (lf 819740903148535836) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390292621) (lf 1053952271081603096) (lf 97318390292621) (lf 97318390292621)) (node (lf 1071978770998051014) (lf 9150639002936354357302) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2089207) (lf 720657313635139596) (lf 2089207) (lf 2089207))) (node (node (lf 46732801155093) (lf 981883683873701940) (lf 46732801155093) (lf 46732801155093)) (node (lf 169328347856932) (lf 9371810766343270563868) (lf 169328347856932) (lf 169328347856932)) (node (lf 122610245066955) (lf 8634058127770183745620) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211535) (lf 891813891221798932) (lf 3211535) (lf 3211535))) (node (node (lf 1302559) (lf 1008916276754251848) (lf 1302559) (lf 1302559)) (node (lf 17114325175) (lf 7822320301741961707564) (lf 17114325175) (lf 17114325175)) (node (lf 15369789635) (lf 16442982504) (lf 15369789635) (lf 15369789635)) (node (lf 3195205) (lf 108862389420102) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483200005) (lf 98965106622475) (lf 2483200005) (lf 2483200005)) (node (lf 11745419427) (lf 900805692213133336) (lf 11745419427) (lf 11745419427)) (node (lf 57729259970569) (lf 9371972909123995729972) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911023) (lf 7453223270889304653832) (lf 16040911023) (lf 16040911023))) (node (node (lf 1302673) (lf 1035913685531148316) (lf 1302673) (lf 1302673)) (node (lf 4228243495) (lf 1117015860944044056) (lf 4228243495) (lf 4228243495)) (node (lf 14698569923) (lf 9150539929242110165056) (lf 14698569923) (lf 14698569923)) (node (lf 17181868252) (lf 720660612170072076) (lf 17181868252) (lf 17181868252))) (node (node (lf 1237015) (lf 1116991672963498036) (lf 1237015) (lf 1237015)) (node (lf 11437512780695877238806) (lf 8265123215508996046876) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1810645) (lf 9371999948313946046548) (lf 1810645) (lf 1810645)) (node (lf 3244315) (lf 891800697216483350) (lf 3244315) (lf 3244315))) (node (node (lf 14966841503) (lf 1008922873824018516) (lf 14966841503) (lf 14966841503)) (node (lf 106115288670369) (lf 8412697176895033917484) (lf 106115288670369) (lf 106115288670369)) (node (lf 125909316706469) (lf 16443179088) (lf 125909316706469) (lf 125909316706469)) (node (lf 3293521) (lf 101166210482214) (lf 3293521) (lf 3293521)))) (node (node (node (lf 319495) (lf 100059182202891) (lf 319495) (lf 319495)) (node (lf 12416589961) (lf 1116987273641295896) (lf 12416589961) (lf 12416589961)) (node (lf 15772278987) (lf 7822320307239519846454) (lf 15772278987) (lf 15772278987)) (node (lf 974899) (lf 7453250292487068925960) (lf 974899) (lf 974899))) (node (node (lf 5435957261) (lf 900814488306286599) (lf 5435957261) (lf 5435957261)) (node (lf 11215908654132681342992) (lf 8043555121041219354652) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1728663) (lf 9371981922920320254016) (lf 1728663) (lf 1728663)) (node (lf 1148553160883421374) (lf 7305676342096147333132) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10404098780955983101962) (lf 1035927976698888203) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12416639157) (lf 9371999917527620468764) (lf 12416639157) (lf 12416639157)) (node (lf 123710025195679) (lf 8486529217773582450784) (lf 123710025195679) (lf 123710025195679)) (node (lf 3309863) (lf 7453250302382673575962) (lf 3309863) (lf 3309863))) (node (node (lf 2617548835) (lf 1035947770123173978) (lf 2617548835) (lf 2617548835)) (node (lf 15235342531) (lf 9371999926323713490988) (lf 15235342531) (lf 15235342531)) (node (lf 135805726941383) (lf 5682227753418909384712) (lf 135805726941383) (lf 135805726941383)) (node (lf 3342687) (lf 104465953521726) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 286739) (lf 3244399) (lf 108858631127110) (lf 286739)) (node (lf 10773132750418740527108) (lf 1035953267681312868) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125907571875973) (lf 7822320306140008218676) (lf 125907571875973) (lf 125907571875973)) (node (lf 7181262891) (lf 7231799291609604079624) (lf 7181262891) (lf 7181262891))) (node (node (lf 1155211) (lf 126450682494987) (lf 1155211) (lf 1155211)) (node (lf 8633859947400709554314) (lf 981890277923356696) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5302214727) (lf 8412724203990356328502) (lf 5302214727) (lf 5302214727)) (node (lf 2023543) (lf 7453376393276635529224) (lf 2023543) (lf 2023543))) (node (node (lf 14161191059) (lf 1144008871808172043) (lf 14161191059) (lf 14161191059)) (node (lf 3557187619) (lf 8264961085922410414108) (lf 3557187619) (lf 3557187619)) (node (lf 136354475966664) (lf 9371954905720602493000) (lf 136354475966664) (lf 136354475966664)) (node (lf 3383707) (lf 855771900063236116) (lf 3383707) (lf 3383707))) (node (node (lf 88521223397525) (lf 1035933474257109003) (lf 88521223397525) (lf 88521223397525)) (node (lf 69823350956079) (lf 8633895976193365557292) (lf 69823350956079) (lf 69823350956079)) (node (lf 141302345490593) (lf 1103490769484300296) (lf 141302345490593) (lf 141302345490593)) (node (lf 3522871) (lf 12349341776) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335443) (lf 3539321) (lf 1335443) (lf 1335443)) (node (lf 125906229502117) (lf 1144040758250029158) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503777987) (lf 8412697181293080428596) (lf 15503777987) (lf 15503777987)) (node (lf 200118230614060) (lf 855771899257929736) (lf 200118230614060) (lf 200118230614060))) (node (node (lf 6346382602072256233604) (lf 864776894657298443) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 792728653582860428) (lf 1026937269984591896) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1513254010252492816) (lf 8043681241621995257920) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2023607) (lf 6493920523659648335884) (lf 2023607) (lf 2023607))) (node (node (lf 117108525670547) (lf 1008905281906409524) (lf 117108525670547) (lf 117108525670547)) (node (lf 101716973740181) (lf 8412616103305648078876) (lf 101716973740181) (lf 101716973740181)) (node (lf 999920078253867210) (lf 8486511196778003169364) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326223) (lf 1071957876316946452) (lf 3326223) (lf 3326223))) (node (node (lf 4228112407) (lf 1026930675532202056) (lf 4228112407) (lf 4228112407)) (node (lf 9371810785588483047582) (lf 8486403088396713525292) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15504007331) (lf 134701181108260) (lf 15504007331) (lf 15504007331)) (node (lf 3227975) (lf 10738270288) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000343173) (lf 126452897726475) (lf 10000343173) (lf 10000343173)) (node (lf 15503646887) (lf 1035913683047514136) (lf 15503646887) (lf 15503646887)) (node (lf 12101532530700077006856) (lf 9150639001836842729524) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 131407411994831) (lf 828753600028393480) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1433739) (lf 1116978478555529244) (lf 1433739) (lf 1433739)) (node (lf 11879702695) (lf 1117018059967332376) (lf 11879702695) (lf 11879702695)) (node (lf 186922681647172) (lf 9150566950839874437184) (lf 186922681647172) (lf 186922681647172)) (node (lf 1720444884563640382) (lf 7453178237092054122508) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10256524826167014998022) (lf 864791188308672523) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 135802505339063) (lf 9371927859933582409756) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332690034767) (lf 8634085152666482901082) (lf 53332690034767) (lf 53332690034767)) (node (lf 3375389) (lf 891813891356016662) (lf 3375389) (lf 3375389))) (node (node (lf 123708011454623) (lf 1035944471588290644) (lf 123708011454623) (lf 123708011454623)) (node (lf 1153027620231119008) (lf 9371927868729675431980) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 134155788124324) (lf 134702925938750) (lf 134155788124324) (lf 134155788124324)) (node (lf 3424597) (lf 891803991053746214) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1368199) (lf 109955994812423) (lf 1368199) (lf 1368199)) (node (lf 101166211170440) (lf 900818886352863256) (lf 101166211170440) (lf 101166211170440)) (node (lf 129207314800843) (lf 8633977046484216512566) (lf 129207314800843) (lf 129207314800843)) (node (lf 1666396739890462770) (lf 7305703361494888349704) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 9731940489) (lf 981879285827190828) (lf 9731940489) (lf 9731940489)) (node (lf 11879702701) (lf 8633850931400998748188) (lf 11879702701) (lf 11879702701)) (node (lf 2023623) (lf 8265096218100487585864) (lf 2023623) (lf 2023623)) (node (lf 17249067201) (lf 765688909446594572) (lf 17249067201) (lf 17249067201))) (node (node (lf 10537361555) (lf 1053942377691824182) (lf 10537361555) (lf 10537361555)) (node (lf 12953526453) (lf 7379508371979579588652) (lf 12953526453) (lf 12953526453)) (node (lf 140202833862815) (lf 8634112177562782056544) (lf 140202833862815) (lf 140202833862815)) (node (lf 3260715) (lf 747687708834709540) (lf 3260715) (lf 3260715))) (node (node (lf 6644097059) (lf 1117012562409111563) (lf 6644097059) (lf 6644097059)) (node (lf 1613893) (lf 8043600170231632674868) (lf 1613893) (lf 1613893)) (node (lf 1108016365720846534) (lf 6272523563778688778248) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3490145) (lf 108863999836230) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 1106053) (lf 1106053)) (node (lf 12148056227) (lf 1053967664244621323) (lf 12148056227) (lf 12148056227)) (node (lf 125908377182341) (lf 8486403092794760036404) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407411962059) (lf 8191029983444245594120) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1155085) (lf 136347495104523) (lf 1155085) (lf 1155085)) (node (lf 24741897609229) (lf 1053947873035026456) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 9371954895824997842998) (lf 7449731143) (lf 7449731143)) (node (lf 8523800679) (lf 8781541966586139164680) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013756563) (lf 864790088797028363) (lf 12013756563) (lf 12013756563)) (node (lf 12148170899) (lf 9150404801462079504412) (lf 12148170899) (lf 12148170899)) (node (lf 1558297154224275530) (lf 9371972920119112007752) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260681) (lf 87970862989332) (lf 3260681) (lf 3260681))) (node (node (lf 88521223348365) (lf 1116998269764829248) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953575607) (lf 7822284272944942678060) (lf 12953575607) (lf 12953575607)) (node (lf 1859683) (lf 134699570495500) (lf 1859683) (lf 1859683)) (node (lf 3350935) (lf 999903581619077182) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3359103) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 1117021359777448042) (lf 1368103) (lf 1368103)) (node (lf 44535120453701) (lf 8412724202890844700724) (lf 44535120453701) (lf 44535120453701)) (node (lf 13503584176538449985582) (lf 87970057682952) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 385035) (lf 954848892238331932) (lf 385035) (lf 385035)) (node (lf 1433647) (lf 1144030862041055256) (lf 1433647) (lf 1433647)) (node (lf 5704933443) (lf 8633977051981774651456) (lf 5704933443) (lf 5704933443)) (node (lf 25233924214) (lf 7305577262904345001996) (lf 25233924214) (lf 25233924214))) (node (node (lf 117110136348821) (lf 1026919680415924276) (lf 117110136348821) (lf 117110136348821)) (node (lf 1098979476296319124) (lf 9371846795140289593372) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 999919527894007962) (lf 8486529211176512684116) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3277079) (lf 891794097059708948) (lf 3277079) (lf 3277079))) (node (node (lf 10805829783) (lf 1053952271081603079) (lf 10805829783) (lf 10805829783)) (node (lf 175926223028272) (lf 8043735273822407524396) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876069) (lf 1103492970520854566) (lf 1876069) (lf 1876069)) (node (lf 3457353) (lf 7453250307880231714852) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11074117765) (lf 85763786211339) (lf 11074117765) (lf 11074117765)) (node (lf 12416508069) (lf 810742494416699416) (lf 12416508069) (lf 12416508069)) (node (lf 110514207752328) (lf 7822284278442500816950) (lf 110514207752328) (lf 110514207752328)) (node (lf 17248936113) (lf 7453232278088559411208) (lf 17248936113) (lf 17248936113))) (node (node (lf 1695879) (lf 1144000075715018763) (lf 1695879) (lf 1695879)) (node (lf 12819226795) (lf 1117021358502264856) (lf 12819226795) (lf 12819226795)) (node (lf 186922681532436) (lf 9150593972437638709312) (lf 186922681532436) (lf 186922681532436)) (node (lf 141304358887615) (lf 909815095054909452) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12282159251) (lf 954863185621057590) (lf 12282159251) (lf 12282159251)) (node (lf 135802505322647) (lf 9150593952646429409308) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825498701855) (lf 8634103167064992415834) (lf 69825498701855) (lf 69825498701855)) (node (lf 3522845) (lf 8191246163922941165590) (lf 3522845) (lf 3522845))) (node (node (lf 123708011454609) (lf 1117009264881107028) (lf 123708011454609) (lf 123708011454609)) (node (lf 5033730115) (lf 9150593961442522431532) (lf 5033730115) (lf 5033730115)) (node (lf 57731273252903) (lf 1103503967784779846) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359067) (lf 999900283755282474) (lf 3359067) (lf 3359067)))) (node (node (node (lf 79791760533807327459983364) (lf 116557292929048) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10994466657705893576714) (lf 1026919677798285336) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13624713357) (lf 8265096208204882935862) (lf 13624713357) (lf 13624713357)) (node (lf 2007219) (lf 891813890416492552) (lf 2007219) (lf 2007219))) (node (node (lf 11879456905) (lf 1026915279751708683) (lf 11879456905) (lf 11879456905)) (node (lf 12953460909) (lf 7379508363183486566428) (lf 12953460909) (lf 12953460909)) (node (lf 16577716375) (lf 9150539933640156676168) (lf 16577716375) (lf 16577716375)) (node (lf 2105537) (lf 999900281742016524) (lf 2105537) (lf 2105537))) (node (node (lf 120407194820755) (lf 1144014369366392843) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819259563) (lf 8412526040109193527340) (lf 12819259563) (lf 12819259563)) (node (lf 17114587343) (lf 8634112179761805312100) (lf 17114587343) (lf 17114587343)) (node (lf 3211569) (lf 999889287967916068) (lf 3211569) (lf 3211569))) (node (node (lf 12013838499) (lf 1144034160575987723) (lf 12013838499) (lf 12013838499)) (node (lf 11953940559313576148996) (lf 8633895980591412068404) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1108016365720617126) (lf 630578719991365640) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3506533) (lf 12348883024) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1597573) (lf 3506547) (lf 1597573) (lf 1597573)) (node (lf 125906229436579) (lf 1144039658738401380) (lf 125906229436579) (lf 125906229436579)) (node (lf 12027628456416746422278) (lf 8043735278220454035508) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 130857656139978) (lf 6125012661583527231496) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 9731940485) (lf 774704907143184412) (lf 9731940485) (lf 9731940485)) (node (lf 3288702989) (lf 981894675969933336) (lf 3288702989) (lf 3288702989)) (node (lf 16040714443) (lf 9371972910223507357750) (lf 16040714443) (lf 16040714443)) (node (lf 16712130791) (lf 74773770665992) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801122323) (lf 900818890849321012) (lf 46732801122323) (lf 46732801122323)) (node (lf 1466531) (lf 8265006121918684200988) (lf 1466531) (lf 1466531)) (node (lf 12765570287405265141786) (lf 9371999941716876279880) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195149) (lf 828753600833699860) (lf 3195149) (lf 3195149))) (node (node (lf 990879889489084564) (lf 1144019866924613643) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 140200686117039) (lf 8486367059599694495788) (lf 140200686117039) (lf 140200686117039)) (node (lf 6778806307) (lf 134702523662358) (lf 6778806307) (lf 6778806307)) (node (lf 3506497) (lf 999906880153960516) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630585349) (lf 3506559) (lf 4630585349) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 1144050653250650123) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120453641) (lf 9371954894725486215220) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943823) (lf 6125057697579801018376) (lf 16040943823) (lf 16040943823))) (node (node (lf 647215) (lf 1026906483658555403) (lf 647215) (lf 647215)) (node (lf 7449485359) (lf 1144034160575987736) (lf 7449485359) (lf 7449485359)) (node (lf 14295916691) (lf 8265096213702441074752) (lf 14295916691) (lf 14295916691)) (node (lf 1153058410315284664) (lf 666609717644263436) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 954862087519248530) (lf 1053941277911760948) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 30239992635415) (lf 8486457122796149047324) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832853149) (lf 8634112170965712289876) (lf 14832853149) (lf 14832853149)) (node (lf 3424537) (lf 738678309885607958) (lf 3424537) (lf 3424537))) (node (node (lf 12819095707) (lf 1117002668079775816) (lf 12819095707) (lf 12819095707)) (node (lf 106115691389089) (lf 8634031084182186917932) (lf 106115691389089) (lf 106115691389089)) (node (lf 7047258149) (lf 134701583761450) (lf 7047258149) (lf 7047258149)) (node (lf 3342667) (lf 855785095410728998) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13221798021) (lf 94567328481304) (lf 13221798021) (lf 13221798021)) (node (lf 12416508041) (lf 1008900880973791256) (lf 12416508041) (lf 12416508041)) (node (lf 12175328513094792527882) (lf 8486367065097252634678) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 17181819056) (lf 6494019600652427411464) (lf 17181819056) (lf 17181819056))) (node (node (lf 7600842271574581133446) (lf 819749699509993516) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040583343) (lf 6715389547731715719196) (lf 16040583343) (lf 16040583343)) (node (lf 14832803989) (lf 9150611986836148224064) (lf 14832803989) (lf 14832803989)) (node (lf 1153061708850118878) (lf 7453223273088327909388) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 153933305790484) (lf 1026920777309929483) (lf 153933305790484) (lf 153933305790484)) (node (lf 9076626847213796245654) (lf 9371972895929856196636) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12913288357382577569822) (lf 9371981937213971415130) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3162407) (lf 891800697484918810) (lf 3162407) (lf 3162407))) (node (node (lf 8265006124671624773776) (lf 1144030862041055243) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14161584323) (lf 8634112148975479734316) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798886) (lf 134705073422430) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3539291) (lf 891809488611885104) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13490004101) (lf 119852807421963) (lf 13490004101) (lf 13490004101)) (node (lf 11745468587) (lf 1144013269854748696) (lf 11745468587) (lf 11745468587)) (node (lf 14765605004) (lf 9150539923744552026166) (lf 14765605004) (lf 14765605004)) (node (lf 1859795) (lf 1071957875511640072) (lf 1859795) (lf 1859795))) (node (node (lf 1543675923) (lf 1035922481624170540) (lf 1543675923) (lf 1543675923)) (node (lf 12953460909) (lf 8412526031313100505116) (lf 12953460909) (lf 12953460909)) (node (lf 2040021) (lf 8486484168583169130568) (lf 2040021) (lf 2040021)) (node (lf 3252619) (lf 828744804740546580) (lf 3252619) (lf 3252619))) (node (node (lf 1286173) (lf 954868683447631936) (lf 1286173) (lf 1286173)) (node (lf 12752142490) (lf 9371756731943835041836) (lf 12752142490) (lf 12752142490)) (node (lf 193520556818512) (lf 9371999957110039068772) (lf 193520556818512) (lf 193520556818512)) (node (lf 3375413) (lf 891803996422455334) (lf 3375413) (lf 3375413))) (node (node (lf 15235080355) (lf 1035951068658057312) (lf 15235080355) (lf 15235080355)) (node (lf 125907571876035) (lf 7822284277342989189172) (lf 125907571876035) (lf 125907571876035)) (node (lf 66527500755017) (lf 7305577260705321746440) (lf 66527500755017) (lf 66527500755017)) (node (lf 3228009) (lf 891817186803892286) (lf 3228009) (lf 3228009)))))))
set_option maxRecDepth 524288 in
private def p37326 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6dc86ec06d21b91de62d880348e2b1c54410877905d51dce3c288170ee542d607490b4a30301b40db815aa2ff0f243634ed79dae060478a517d82260e128bdc1bb0b1a076a8bcc6790c4945de2bd9175898214d28b9c63d0dcb1bac37247938fca1e4a8b8c6c307991efe3cb87bea2df0ff423d516d836e037a8b5c29305cd45a616c8654a2cf03b4173423f80ce08fa395c06b22cd030639580c0a2cf140404150eba1d602728b2c08b21d9458e1839156a1571eac3884725818242ac392516185e6037a8afc7450f59433e16090cea2bb1eb43dcc8330f71456e04982cd01bd456603180c10e4a20c43888079000a43428aac30101bd1ebe07c81da8e53030439287291062208438887af22aa107a239c09508e5455e03782cf01bd45460d5808922a145560038078a2a715f4258414d868205328a8c103068243b28a7c03901391cb6060872d0fca204c31c514181d2123c8a0514b890e018c1ec914aa29b018c8a5c43f08411cbe39780c0a2931b2c1ca514781821c94418871100f14516270850ea287442c3e2514188821bfe03186fea27f1c9406050d1a1a208fa40dc835103619ba86dc06321b501ee031807aa1b700f403a476780c600fc2238076829b018c0a687e50ece08f4007800521b5053603187190e7205323c8c8110f2144f639a8746a1c3005406090e10df91dc63f28770a2770b4c32a47a990421ea289cc1f505611ed63cb87b4a1d743ac06047278e4e0302871c0c121c6059a89bc2d30cb144d689783baa267442c3904277811609da898c7c90f2e1c8a881c08f01e60aac881512f904e1e72896cab314f6309c0918b0295672acc090812716812ace559812b14a1431e25a90c68e171c2c3e9512ba0be1602894c6910d69449e41d87d9906a1f62413c829104d449639680c08f9b20d43e6512385b2196a890d0b3064d447e3c487a3223b20bc80d511b8d22445288cc3050799445e19391158f121e8c41786b6a22718b466e50e781e2439a41bc839106e42da888c4a50af5443e24a82e68e0703bc38150cb818e0334865510d80da070c1a6815a8ed720c43b5476390421d8a885c8210e2942d603390b4a1db019406090ed02a144261ee8482a20f0c9c877d0b30d691db63b690ef05d144160279048a16b00ec03a4781a16a1ad2383c707040e1e04193471f90661c7a881c057015d43d6045806703d643d413c8761220320cc3b650ff80ce43d2875c72510621c723afc0e505360ba2381c08f009a02ba37dc75f0ece1bec38187110f6643aa87ec72901811bfe06087250e521bec37f87110f5e43ae8758078a1f720843d750f98ece1f943d950f78ef60ba287ac1eb047d43ce1ec842485cf030439286fb0eea0ba20a6c0750006053204cc09905ce43c638f90ef90661dda39ac8210e6943b639a88210e511dee381877aa1d7001c21050e98c662de2873c08f032e432a398c8310e611d264088748a1af435c3af50e590621d7a3a2c8330e891eae41887aaa1c71d14870c8330e4d437e06087290dfe1cd40a750dd8212056a39bc73710221d9286dc14d00ea436639890d790621c4286ac30507a540f604a903ca1a71c0c3b34805906a2012868c76701821c0c39650cf83d608f2866c2e701821dd44188724a197015405750c9a0421aca812c229209d1e3e34890248e1b1bac32186e083ff1c343c741fd83fa07fc342506b8a9641aa863c4d1218b1f4c35b870b8e1620b2861c70f2121430634890b70e1f1c3c41b50bf860a42f637b8660a177028c24150b98d2617fc35950b78d221b4285ac32921672094858c8350f0142be41286b6a1531a348544709904e1c243ce83b28e1f1c3c41186b6a15b0b841d950ab8df61f0425750a986220cda853c11d0651429634386f10d7d428e3368328a1431a4435b509f8f320ed284ed03f0069426e3e784d0a1331c2c3f78580a12f16043f7870b212b1e7c1da5093896a1462848c6990da1423e3cc878b90721e2a846c7cd106a1faa3c1c783076a1c243ce508b906e20e43bf5089861a0ca2843c53d0d8d207640e866ea10b1d4c3e7c8290f9d1f5e3eb88390e9d420e34e86e08e831c2c3a050818f9641fe41c87d6a0fb1f5c41c8822a0f71c243c68344a0f319bc3ed8829103941de1bf8381063e0a3a83ac75320e720a43c142f586120bd406f5071805e00c42da506f8a96028c0e981a0a0db080c16c828ea0d7074405181a0a0d319cc815506785aa0a3a832c547082211ea831c53d08da11ea830c57f20bf209c41487ec8b931a242e4505d8dd21afa82dc699071a0d0a0fbc1f703ea0e0a82cc37f0706024c0fa82d7051d415e1ce837ea0ab1b0c2a181dd03b606e41e650538662043409d5051812a126c1f18472a09f1a341b78334a09b1d7c4188774a09701c43558432a09301ac07a8082a08f1ec4822c8110e6d410e1898334a083034406b8034a07f07dc0fc8684a07b1274239503b8cb219841699039894a037a81bc54308fd160e2a88582a06b03d40358455010540ce084813ca063150c24141e3818a034c0ef41dd83c6031c0ee502f8d1a08a42e7421f8466087c01a502d8cea40ae2a586c68feb20d43fa50298a861b1a813c5eb2025409635a90238d9e4086411901f907220da80ec11902f9406e34a86b6a03312f425f8034a02f1adc80ac667064d404e0fd82d504a5) (ReplayFast.packedGroup 6 0x494a92ac1d5079d494e427808524660dfc1c182d720de037a919c30b062648ca927c38706fd492629e846d0a5d491e2d385c8a0bf417c35b523d8b4a10342e44185a47a274408e921314621a44044808d248e1acc41288230ea242c43ec901f030a146c368924913d20e1c4628137127605cc1bf830b0651061691e89d10fb2489c3a8811d242628c404480870a9a15444f481850a7614c40b988c4a48f48f44e8924713d2493c2a684e1109e021426f84db0a6214bc08584fd13661804508848308d2172402a92518b5200d2927d21314624936348924ba2561ada924c11d0112021c0c55247a42628c43488089011a1544901851aa48b27a4921c5510a35489e044808d096612ec913523d823a0234045924113d248f43f587cd100a134426b866907de14f48318a250c2a18ac314863111fa28442e7865d0556120a920c089011a47f491fc4b52137426c3ed523d823a484c5188089010e16042a6855113d2130491c88250ea2062c462923b8a7e489291cd213214228c286ac6f721a948de37b86c6a46b1fac3f687cd104e134433286b6a4271bac909522da45a0ca2919c329127548c609a84e2a45f16a42d38034a45b199c35b522b899e0fbc2415229897614ba8aac2f122a9489e28e89e8a44b05cc29852238c96037a910d12f0769487e0e981cd01bd487609b8338a43304ac0c552178112023429c85412431484e90992170a96231290cc9e923fa274290bd219131e48143aa879f0e9e41fc90b921b870e0ed290bd2130d4e022404686e30a9a485a90cd2130d4e0224046839d0dc61534902874f20fe485e28d853d13d1484e9098a11242b1a2436352138c5218b451288fd0c7a0a1c36386730c4148461438620a41f16942e5520d850e0df2905c2d9241307d4147520785ee0f32902c089010e0622901d1ff0fb54806091888ea3ff209c35b51fd896a14728fdc0670f6643ec86990fd001608fa8fcc08d09261fc28fbc08f01e2037a8fac53d0a6940c623983dd206147ce38f87aca3e30f6422091ef884242ae8558078a3db019440b904702a11c76398871ca3d700fc074844700f147a62d5861ea3cf04448c051e58ae2130429745298a524072273c4e70a5d478e342903f006a169c11a51e1898214e42b0852ea3bf06648c351dd836e0f0c0f051db837207828ecc03d00f11de62d98778a3af17842f38684a3ab16d434251d38d1a1b1a8e8c3c721ce065c02a82ab2346151c34591cca33b152436343e7835a46721f2c3e707ca1a128e7c7b5083d438e04582c321c5435e86b823ea39b0f2c36351cb828215240d051c98ada1bb48e3c6490dbd43e687c8240a38b0c4419a51c388a6020a8e0c71109161fc28dfc06d0386037a8dec6a70dda15a437151bb807211148dcc077226744cc04d51b7838a056a8dac6570d8d46ce2d285c8a36318f431151af85ee1c0a8b6c06d22d946b60818166a357151c36351a9875e0c641c151a78736037a8d2c1c72071468e09e8145021a0cd28d0c3d5083d467e31f80dea33b125440f519b8576175431a503985be40e28ccc5a50c4943e687c8422a32f0c9c858879b07650f061e086c6a32b001c20f51938e8a059a8c8c02f0469463e09682170069463631285a50b6608d28c5d03f046946268858078a30f164c36351518946453e1ed8432a29b1a343438374a2831c143bf48318bae20c487f513f8d4e1b7a880c2df21ef128c06f50f58ec61f12879c6dd05be0eba875c02f02260cdc11a5069881241a42e4482990521f0a868d10b00f5415687b871890730f841ef86848daf0b7c36b83ae8b1f163c363476d8dda1a9c2b486de84f30ae414981e90eda09e241ac7ef0afd0d86357835a86b30d6433e83609067090c418d0f9084120a6880827c8133021c04c4821810e43aa40fc06721a1207604691408df701a437d4819858e454240bc49121e520562a59054902712248a64811810e453a406c2c121e901e6031807880eb018c03a407780c601da0b3c08902cd08f6033823c813b021c04e427b811609ea13cc08b04f105a6044816882d702240b5442180d2108222fc08d08bd107e034841e884b01a4212442380d2108a120c0670481091603382448487019c121415180ca05420a7c065029d1176046845c88c30234230409b810e026a13ec08b04f92026414881c8f1b20a43c6473f90521cfa3a8c8350ea11ffe41087fe8ebb20843ae47f1906244fa3d1c83110191e863d187a08f131e8c3c447578f461d5a3a1c7a30e851fbe3f887ee8fbb1fc43ee47d38fe21f4a3aac7f10ea91fee40b88088ff3205c3fd47b7902e1eda382c8390e091e5e41c87f88c5f1e5c317480b8f2e2052401c79710051f9e3cb87e68f931e5c3e447e58fca204a400c7e510011f8e40887e28dfb20cc37e47a790661e9a3adc8330eb519be40f866e8e0b2064337462f901618ba00ac70500291c0638080148dfb1bf400a50cf80ce433a836c09320d9419e0499066a0bb1a1c82e505380b6414a2e5c6890b950ce63468338a04f01bc813425380de094a147c093051d10ce038843282b701b40ad408380d6020a057c08f015d173e34485ce8b9b1a242e644e38d16138a19bc68d066d0cee346833a866b1a3419a46bf8d0e1afa80ec091203905f6048817ca0871a34821503580a640d2809c06f2025461637686c6a307)) (q (ReplayFast.packedGroup 6 0x13602680ef01054d268208432a68f128c21953459efe10fc7c051c78dd6471a9a1c0db019607820b4c101030205a29a0c6a90dc14cfe81580aea67b144c0b5514983660b2c8a4533b8352040c0a8533980ca06c4892533781e20644057533589860fac342533385820912998c1af02a14cbe91086b8a65b1f3c3ce532b83ae1652994d1f720614c9e90f9310a64b4c949938a4d024e2cf2993c12102562aba992ca7715fe048c611532390aa21dc0958860a6434c84450812711654c86091812112414c7e28c931d8fae062298dc6430d4a1b7a98cc6930d654c5e25c93158d5e1a12989c6f90d8d4b56332866725a94c462a28594a61f42cc195530d83724a12985c37325e94c262d185c8a60f0c5c0988338a60b154428b5303815a0ac2980c0a308fd103e1ff840f00694bfe0c6908509a94bf61c683b4a5f7393c7e0843b1f854be60478093045e0aca86bd0d700f145e604a809322f14bde315890a8e1b1a9438652f58de61afa979c54325bd19be33787d3099d4bc62a492e6a5df152c23f52ed860a19827b6c5511ed94bae11485caa59314e496452e9824e4452973c68b246d445688a8328a5cb48d42c052e3844a0aba970c30d02420ca296ec08f01224b7288fd11f06514b7e04a808f08fd4b2604a80910aca14ca784c09325924b7c0c08f08a5bf023c0498ed0a5bb15140ea81a0a5b712d426852cd812a024429d92cc924b4b6c4928863025621ea492c1230242249296dc859114a049c45b52d98d161b1a96bc4b5024e4b5626892d386524b463c487d4a397023c01480190122472c0ce52cf811e024c15852cd897614d2965c08f01260aca964c09301223d72963c2fb05614b1601c91f1891e47c295ec08f01264af24b7c96f11bd236e46d862b12814b0e04a809323614af617b82b0a0f7088415941ff8d2a07fa1a2d07b107907fe1a286b703fe20ba4b7c095012618ac31692bd12dd4b062a88518a57f02540489174a57b46644b052bb901220f295cc63d0cbd4ade85882a106594ad610082030d094ace342820307054ac604582b922494abe23992ad8a7a0512955c08d09221fc2954c2c7036643f2953c1e7041d4a9634b86cea54703e4950c1b901bd4a7e07c929b8376037a80bc3b50f361e748588827202d4a2602880828b1f4a240dc81e103b24a6c2c7929f0d4e49f294fc1b9075e0b4437a865aa53b18b45f0458f86ea1a342a2858e906f20dc41152258982489294dc1b925120dd40ec81e10a8a1a340dc86d70d8d4a6694280df01220e0a94bd22120354a260dc9288a52b128c36f529381e23aea948c489087e4a3e8558422a5170efc0dc833d06260dd4945928884f3184413c528b877e0c4c1ba81b901920ebc374928b0cc14a3602d8140a51706e407c92898a0607828d6c1a92359450e8a184aea50f184431b528581260b5c06f52838dfa1c4a940c79b0769437e03290dea27b06a40b3913d029d49fe02f8034a4fb1bb436f527b8b5a1ab434242fd85fa49e605282b0a4ef125c2e98420a42f126c90b5275a0e61e72934c3cf03321b1a909c39724030c641be4a2b8a9602b40d24a018f9e20f24f4c2210669274637986c69367150436348c58d22431a0a2c4c10a6104fe0a2801b027d0616909818513a1223e2d2873f881217220c2c185145628044f488c50112021c39f920103151cfe3ab87f30ea61f3c39f89e9118a061451585870a0a223c4d9812309ae11140b15213830a13fc5154a318ea21faa4f4d26913d206145158a311403140c5004a31a42628c4939c089011a154492192718fb249be3f58580a4db0b5c1d752698a7e061451592458d0e289290bc3e30865478605682b4944b1bc43634a118aa2160247ec46d23c106169098a31030a209485041858fb2484c5188089011a061490b853d248a28020c2ca25142218b447e87d9030a49a49098a31011202348fe924313a2497c500523986260e0a512ca2514021bd491c88250fb228945009217242949ae25d84e2a44f02b42414a25a4d60fbc91388fd0c5646cc5125227811a48e441287d90112061491389d123fa49a64f4875124d149ae0469239104a1f640448185244e27448fe89e91046407c3e68751242628c426784b324b2289431588fd24d3499c90288c4a4cf14f405681730345496629e86910b4a11b429792590c3d499631886cca44f484c5188089011a489c92189e90a76498e20884e2a4c31abc27c525d8d5e0d7292dc6f7060a196a92cc6310a9a1b3249dc54d216d213e20885cc830b04740448087030a280442789e924b6062c46292591276151492e89d124bf1a2c4c7525da42628c43488089011a47f425a87db20e6209c3e7832d0d6a135410385bf07de173c508525b8e9e022442789e9011a41fc8fe89d10d1606145009217131d496642789e9023a04dc92089d0a4a70a1c1c149678a9a14c2427c185140214e44278675131d213e0c28a010a720474427852f12ce2844919c689131f1bd436349678c52263a427d21314621534348925310761b441c386cd0c62158c2b3884f010a02240438967118a062c3a9907324660dfc295837d24b223f413f80df014a40da92cc62d0c56284451292578b4a187a4c7c46d1449259e1c38539242628c40b9837f0cee0c6436389670df20e344c752538ac6159c04480870ea242c40c588c502e6) (q (ReplayFast.packedGroup 6 0x9c00b868b0d1210620f7d0051e9e07bc03590090b163a840f785891e9d3a260b9934e8b1701ac21e84391d123a74270858b277940268028f4f03de01c40358e911d26162c804844327463a128bfc6a926c94026802806b00e23a52802cf4f200a10ec2228071201a16347d1500583de3d3c80285898b16162496c8023002e474c0a0500580e2401421f917f20124e8e27093bca2ff164c7d6500580e240147d284e10b264ef27d6cfad087e3e927a7c1ef1e9e45fc9d78125140e01ac9e293a327673a2c21b8e9ea75f10fc9db517fa2fe07bc9e393af03de137c345807127654f263579362a78f3d3c0928a0700e201ac9d18e94a78b10d48a253c3904a42c484441ef83de01c4799807100d63cde6ff84491e6d4e8e2ff93a283df07bc21f8f38a773140c09253a38c0227fc9ce89fa83df01ac9d18e0083db07bc0f68704a74b16ac4fd862914053d3e035857d1e9e4e94700857d274a3d3c038806b1d224e947a78435024a01ac8a293b8a78310e47445367912a1adc85c86b90d1e22343009366a77f168c2e553bd8046005c0a0813d27771a3481553b99d1210e474f53b7a75e10d4092914527624ed621d900aa76301c480753af886a111c22093b0a74b4e9421a93af276a111c9d8c12500e245146e88f9b0a1e137c9d853b5886a01c46ec81250a1e137c9d9d3b11f4d4ebe21a8125087611049d78dd30a1e151c7d093b1a46e4e529d7d3a5086a04948a253a59e9e4e9479cc4411e714eb6858832c9e933d2421253a59e9e01c479945f78822143a2f9c5f70cf217ca9cac0d3018a07828bfc435024a143a8aec00d08493d3e21a812500e201ac8bf915d1cee4e547a791451e4d3d3e8bf806b00e2457473b806d1e9e05749d24f5f9faa0a547ec4ed59ebe060476a53ab917a18a446453a98dd61b1a9b5c6eb242945769b5844522fe10d4092807122ba4ea48a28f9aa753049406980c503b607840cc83c925b2143a8aed17f26d64ea49d58435024a457428753ab80e201b47a3815d1e25457634580d3018a45740ed53a9a6d64e96224812520ba2252931c4b90a8e498a9cec6ab26b94e3e34886cca6fb11b430f536b80e245fc035806f1caa01b470884a90956034c0628e3303b607841df8e81035e0d0416388191c4a06440c78df31bfe021c07f90eca2ff10d4092850f087e034c062917f0dee07849b9517f80d610f421f84371d1613746c886c6a2bb07842a4917ea2571a949b5505da2561ae27a4d15d08b9386e21a850e9bd342c4193489183520b9a41acde90302386a00ac0150f6a10922c2c0d3018a07849c54125a722161406980c500e201bc036889103c2141435084ff27424e949ce89a7134216043f587e90f9a407c41a80eb26fa41747a48573134a4b6c0ae81251e963d1c7a085d725214df64e0937d212120d606980c503c201c4037806d00d620d471d8e2b1c66381c2eb8341271e26c29cec0d3018a07849ce53a780e201ac73b843d1cf94e8e038806b27454e9606980c503c2254c9ced39d26e54e8e701843d1bfd4e861b6937ea3df004c00291eea71f4e3c717539f80e201b40358e19087a38429cec07108924e6e21f8fa6a6e701c40358e3b087a38ca448d37327321af433086590c7a224417d862b10b54dce9b993998de24e4a7f2c38d1fc94e5e0a5814921c14e5621f84451fd14bd638887ab083d47ce8f9809a86d71a8c1b592f4a7271a8435f53918d424c2a86dd0db0e2208ec3f85197861a465a9c7d0f30bed4e361859383870e0d8a41ac0d3018a01ac0f08e388b0b16149c18834a71701b49c4806b1c594e26786938782ba3d1239bc2450e6e05429c2d02b11854e0e06b80d30af613ac34390a50d7a421a41ac4ff10694e0626f86c6906b1a84852883527064e147a4c023002e3d249c093869e9301b47a4538782ba3c629c2c06b1c714e0e06980c506e607829c0c37102814df64e0838d12f120d69be937f106a1a8497a483590ca220c2c2889b10d60e348488835107d4dfe037806d0d460c641af537d8b0a4dce44d86bb26e54dee1c6909126ef0ecc9bac7a110814dce037806b06e24c2c1b6886110d621949b8c30d071a1a64368883b108242c43d0832726ea0eca9a2c53f02e6067a2c2c58501a6031434e9359261607841b6807100de01ac7158e3b1c66175c9a2936b12c94d1634e935906da034c062930b03c216140358e3900e238cc71d806f1c56175c0368e0706e20d0471786dd0bee13fc9b94585a6b20db434e930b06e201bc0359345110621ac432858510c14d169ac83710d3a4c2c1b684ff26ee4d1428289a712a64dc448e5379a1620ca29bbc06f00d624844e3895712f616162c2830d0fd61fcc85887a1064e0eec9bac20705c209b29a2d35906e213fc06980c50d3a4c2c0f0836d26d64d149b94f9986823e629a2c07100de4d147d185d71f5d4dce4ff888d127225944e79371861a049c2c2832926df41cc3f6536d9e823d2c2eb8f46a6d701c403786430bed4da62208f5aa6cf4d744435323873a0f42990d32126454d96037806d074e4d8e18c8362a6c301c47c5535f80de01b4188835ea6bb01c4037935b8b4617d29acc69d20b909f6308827ca6af1c5c3d8843f083e001c03b53558576207a9a9c6fb047d4d4633f868304094d3e18c837ea69b079c9a5c2c9047d462625691890f89) (ReplayFast.packedGroup 6 0x4ac6cc540d82563c32a05c69d0dc550260858142a80f00d4a02c48300be0be617c82b4a80701b403884f8a80318a44e54a1588ca11a404a82a908ee02ac0528a1522ce280c31485cf13f54ffe69686291a61459e13f817901bd28561548a1522cd4fe66118629184d459e04a817b050600d44e986290b9e272a50ac2a90b9e0a9c15493f902f62852887d0a309a128560a1866106f2025437b86eb0de22852787c2bd22cd2856148827f02f2037c0ef8f0f0c522852787c07100d601844c488bd143e286409592351e1e37ec78985811e1606cc1c780e9221d285650a88c902563c142e18f10a7fb05344dc862913554fe60bd93f8a7f71a4434a8bfaa7f30254499828300694fde6228629189d4fd63148c04926724cc314893ea7e703ac8c4518f844e463a871c1ab21c543ae08490ea8133039404c535781d64d5a954c06725514a460759290a3db06c48f640ef811e03ba8eec0f923b93ce60218f389e671104799533d835a4cf298bc68b262d4a9e01e92a6a7e3039c04d52a385a24a8a89ec10322794fbe37a8660a377039c8dd481780d2205a9efc53f27bd4f4629d93d0a1ff070487f4fff83823ffa9f6c54b244d4fae1c69090a1e7071c87952258a7e4892408c0e310214fa6189837ca6371bac98d53e7838214a2836c61920d9420e3749082a7cb0f7427153e384ce19729f0c5db26a54f7e0b98532a7bb05cc9edc53127b31a0c1c153d7894a0b6406f53d5a48627aa9e9c67d06f94c460ea9310a7a305cc9b3435b86320d6a9e7c37326b14f3634f930aa79747bc12053c78d0217d29e2c3270cda133a9dec0e926a54ec6341835e8b1f0efc2c7539f86260dfa9a9d1ef26a54e5625281c70dba15ea999c1eb26654e1637686e2a6e7016c0a15369887e380a152c383054a416281ccc1519e204ac59740ef80d603bc81c5367897614c29a5c0e7091a2082989c5af0069432634890c90d994b6637b865ea0cf07ec83351c18096110c2e083f6a1ff1274295857aa1c316c4235861ea16b15144c7500d83860eba7e9c1f304a51ff614382ac816712242eb85bf03ce18143fe87ff21ca1f1411f80b3095d3f4602c80ae8dfb022408181a921c11af60ed931303b107b62ed934a829b07b40a6806d00d64e7c70a444f8e421d74108414d829a07b4036843f26d107b60a6844f087610fc22081ed2015162634586870a1d137633a8ffa889f07b480343c98a8e138a0f7c4b5099d07b680690ff029a07bc0f6815d089e01ac37e83c91c6d113e21a858902ba113c26e86c6889f16240358027002e106435e939d089d1af635e850f0dfb164c71b444f80de01ac22786fd0bae396237ec9cf02464e12227c06b1d3d07b60f684ff21fe07b435d900d07de01c403688770a06220c092854d09f212cc26787cd083b1fac2c341ed9086403421a83ef03de03fc0a68027002e22547e884190a1e21dc8e086b7104a20ac41187cd0f6e42d444d92d926ba223420e85ff089e00ec0f681b1035e20da0f6c061029e1ccc37e807100de01b47e98faf03da163425984f8a5b3225421a8fd10b12143c2a1900d0d5622342ff86c70b263eba7e8d00d09f6220c9b38fd110594706347869326ba223285ac07100da1a9c2b484f90966133a808c70f0d9940360a6843f086a43fc806937301a603140ed83c90b1240aa806c14d086a150c80685930b121b1a806c43f26e50f261e49394a00b18ec2f94fff8a5605f27fdc67109f13f8613b877125613f7e35c84b520093f463f785869f9f1fbc3cf4f5981fe053a6e8c3c50d8d0f1e0d8814e829b4ec403892d903de4ec49de83c700e201bc6e8815d01fe210c0a683bf272a16347ac84491f9e3f7c80690b503621c44398814e9eb30574038806f00c23f448078fe120220aec07590b5036247020a6cdd100e201bc7ac8fd1201e3f847ff82bb01d605327acc07100de11247e78fdf1ff60aec074814c9ba301c40368f58878f37441e34e039c061114223900ea78309842e543c7878e4e542c883c7230e4e526e8c43500e216246e853bda76201c47d1807108923e9a7accf5508923d629dbc53d08fd4ec6038806b03de39dc719807100d601b470880ff1b1e4edc9d89395079240aa9d8c07100d601b4708859301fe4edc2a2806b00e24ec29dbc06f00e201ac72a806d1c22034c062917b03b23a4c1e383bf036239bc7408e91057603b41a0848b21da4f2442453b38d5e0d8a9d8cd8f0d8d4ebe33f84e2a28b151c700c4b909c507be0f78e01200f01c403590071d0a3a442218e94a00f3ccc9d9500380e201bc35585f49e6710f49e04e019e66111c2228e0127613ce614d809c9e6738040f78f329e6f1bd42ca4f3380e2380e8018449200d3806220843f0876402c0f7c43521fe38042708023002e05041998027083207bc2a693a70b95134e3e684d29c03380c7998f3900d63802701cf3300d610fc21e8e029e6701c403591451e6e3cca9d1c1e70479451687f843527461bd48a253a780e201b433f867909f145168a286bd27454d963ea8789065943fe0359365274e43fc73d53a7a6ca10fc9d3536580d601c473b92d99fde11247f850ff88823fda804c67d09f1401638584ce9e9f03a415d87f121be1c4400180749ba337542228dd09d4307ac40f4e9d858243fa0a6c1af029920de41b91288b171a5487790888b13)))) (q (q (ReplayFast.packedGroup 6 0x358c6b086912906521635b8825245642c43368326a907081ca40c2fb056951fe23983eb283d51f634c838d0d9d51e612785f2a8ef50fc9fa837908e6068c018801f0281489e1419429244d518e35b88250f9a1f6426891fd023a05940d154298a961a2436380ad246e1bd49f684032852035e06b8472a457152c91554298a960254201841508e600d406580db02de4fe60f081a0a45720943e6922aa44f02b42a5845927f2518c913862928ee311c9228c450d2250a4a3c8c3728f71bd432c5479896a152ca2b87db0f9e48aaa14c4590c62127c8188c3728ae15443ee883f0d99489ea3b947308b2489c37a945aa44f152ca1483ef244d51de499809528e6152c37593f51e2251d68aa865ea8e7127c23983dd27d9518ea318c30a8e30fac1ee85c8a4071a449019456a2830c348a0908890430e3c410546f88124c22a36c1bd022205f2a35c38d17ed51a635b910f904a42c43e6910ea27b081c1f785cc83ff2d945a58387074e2c54186901b03fe209485887d923fa0ca4093913ca8cb448435c542da8ca12d4a1654678f064222a32c12b1ac24f0c644523fa47e515a84dd09b28ad518e3148c2ea8c318a4623545f8d3e17ba52ac12b024e2952a2ec3e900621a1c35084f9266a0c640ad4785a87a1e12a2dc2fb0cbd51669d68824a8af12d498254438d22510a84fc12b213d515601a94538642512e2628684a8831a748e3543d893e50de17d865ca6cb4d9426a5429986230ec6289081896a4c1484084cea81b154485b53f5a38e1baca1e4fad870e20da71ccc311876314460c85511f5a38e293ac4c502ae4982861c551106d1e1617d87849f3f3e7c6b9509fa11249d41dd4ffb8aa24dea3c2ca1508e60f741f585c9142a3fec3c24b2584fe2c9406f4ffb855251127cfc5511ac13c461d5943e8f0b2854239944107d2009c13f9051012a0ad405280df0f0a2c9698681b720120dfa3c2c459142a4144a1c8473004e0fa41f583dd0062007c0a1944128920ad423c809504fe029406f942b034e09d40e4838706ee0eac1d291bf1e623c4459286291f3e34b46b68b51191e04ac844878509f21aac3fd94351acd3e7e7fd8d231a7a3e7c63c507da7d641e680f909e9ff713e486190130bd21972592cb25061a3c763148c5c9e233c747888d3116aa35a46a78d731aea324c27c812b096a1a4418690890efe1aac38285991add3c467888d4718fa349c7cfc3b50aa21e647cbd01f27d53c4627c94291e222d2c5b28f9f16293c4678886ab20253cc67988ffb0d0a3e5ca1d4f9f896a406c83e93049f2f18a43558c2f188e45a46208f778aa218cc7d94f31986230ec6218c510aa23ddc2e18f9e83930dfc9a7943f03920c2c0a393f51e622c943148f971a5a352c6b68b51286e35aa7cbd0791a4634f47cb8c78a0f3051c1ba940c964b512ca089453163a2c945938b21096a1a442cd90792609514e095862918ba4f0c66f4f319e3a3cc46988b551a9e35cc6ba943782562312798cf311a8e31f47cb8d269e63051ca14837528a93c766628ceb1646335466e8ccd0256154478e85c31e614fd6a1b93f50c52514aa1bcc31181230ec5fb8f9718a150ae37a8f370d8e4c34a1b50c3a85613e43478f1116922d74588855121853c460958f191e263c447858f071e2e122c0348437057651460768724a81b50345ae8b5f28a22c42a2ad40d16ca514458a5453988e31145f99451871a07faa20c2fb2881513e1dd912f0d69510650a94412889426e25a812b213551363148cc0a89718a466954498de219827cbc551071a3e5aa23c123218d511623983dd09061b0c3305441942a11cc1bc837b07d60fa423c94408faf18a4a228d3d1a5a2cf43eb8d22a88b511490c8b4916ba480c8fe54458ea61d3c413907f23fa1adc6ac5441a87e198436094410d091f5e0c487d724855106a20865ca88741f435a54418d5645a2a1fc6eb0dc650f633886c6a63f198437586f5287a4fe43148c2f188e2bfc98f8c36a87b309c6188b031876314498fc4b50aa24c7aa1dc629186d50e637b82ff0cc150de33b837ea5b3127c96c4a15a05a2852a03c2d7264d476e86284d693a31a1c4e8502d812a11a4056853d02e60a0c93381a10a62043c33a8683205a501c91b837f0dea476a50aca15255950d62d086330c2950ce0fa85cca863017c241542f8816120aa16c12b09a21f543d08789076a4224630542b99c2360494b8c9ea7874f0c80d54299b1232a45b3911f861a04ac88f4f2f882a08c42e64f2b8812115a50ad40314293c967928f2f0d963caaa01c6f5280614f4141817b08d202542ca9427280f03140529406a84f05e40ec54038a7a1b1c338852d08ca0254995940322cd50960da80dea8470bfc96c5421882a120a525c1270256292a50aca152755507e11285cc923b053448e541d844a173aa0dc2250b95505e41286b2a82b089415a541385b21972a00c12b28314eae29e848308ca11a404a817b05064eaca00941728294eae141817b0a7a120c1f7816508d202549d58409082a00d40a6891d210a22c29d5c53d09061194234809528260a0c0bd853d09060fbc0b28469012a102c01a8933210a4eaaa0cd36509ad505e20a8035134305344d05401812a102420580352802274aa0ac0952827106400b805f05f2459a842c12b030e421426b54119982503e3148cc49b33) (ReplayFast.packedGroup 6 0x173a0f1c1c903c611e4963500982fa46a2769d3d30dc50bfe63a838d1a55078e17f81c903c63b4a7c7c319074a0df2769c0db08e60fa48288ed3037e070c80483829da7036c23983e920a20df41c0867d037a13e217fc1c903c60bfc7698381070619dc18c86c70dae1bac1d782f10cb93cc634886971af13b4e0f1817d006250f423942ff8dee0bfc15892d908f21b1c239867700620e0c763c37d164b06fc0be41e383922c940f14d99829a269a592c53d0d120254234846527b605ec0bc852d00d601c479586c70dea4914287452da2aa272c10e82ac83c7072429e93db02f2078ca1c852d164a01b403880d51b320df493083ae9b3314f49ed807100da14b48044b25812a0724232853d27b605e40bd84691099274e18691209397455401a88c981560ac2426d155055a0ac405582150069078e29e84650392025478886eb287e0ea4363839d0cea14c43c28017018a50240f187d783b23cda0f1c1e312661f5c31489cb1b3222f23ebc1e3119236644e94785a2aa49e406f41c9839221343c2828328511e1642681c9015a152c3c2922728ee2c94a429487292a525c3eb4b2593d652244ea484da05a07223ebc6291399072642681c90fae009c2a1943d28560294818484d83921f5c013854304fe3cdca1e81b526511f5ea0192ac88eb04ac92041c98fae1b0c8b387d708ea2134a3f81c88faf0724426943d08e60fac1ee8f8e83933b4ca1c884d0f0a1f5ca1e81c908e6029488447d78112021c23c81dd1d8d07267699439109a009c828827f0f0a0224043809508b250f492282fb08e6037c1f483eb07ba3c4424182a90cc21b040e4838706ee06e40e183a50d0a3cc434787d7119650b44ea41c988e600c400f8143004e025413f80df07ba491422c81c908e60fa40139051012a2c92769c84d1da61b0c84d803108e6459e24f945aa1373b4c23c884d02fa0bec06d94449da721341bc837b0f0a02240438459287a4914a1f847307d20fac1ee8483054e4c7c33086c10d0a1a3c3eb8a0513d628ec465909b13a921460638ed2909b0a0c04a8469255a05ec4268851055211dc05585cd274e00d2428d3ab25592136956817b0a7a119423482830f0a0254426803522ce02aca02484d909a18a442854c5a7fa1e12a5fc6a70d0917e635585f8a7fb4ff4a5f8ac4a987516435b54c1825e00d2a5fc0ad0506009ca5c854727da52ee04a83dd09c200d40b781a2a88720943a8818ca16742cc35c534b8506025401394b92032151c34586c704fe50e4375934a958b0a0c04a93fd004e52e480c8ac4a7cb025401a813b27c92b169fe8ac50a8e09fc14194390d161b1c37594b92697009c8289443269552e62a384130156120a9a5c13b2695510e8288031064249d4239837f270f036c1d7534b812a138c1ee80350642046c93a900d06fd3f9624f865c958b0a0c9fe8027012a52fc80c8ac49f1f1734792c2a909052b16a1c93fd297e0de42a3868b0d8e0a0c13f80270dea38e456281b503be3b4e0be80cb006211ca562c5470d161b1c37a9245287e52fc56294b908b218a4a5f94b302ca009c8288547012a138c1ee8473006a032c08884f924c21a3c1ba80831da635ac6698c8f296a35b2769ced30d6e3c3441287d91e4a4e1c7164f2595a2490c55c4ed39ab2360464e8cdf0aa23f9271cc2830a8e025420884e3021600d41f585c8958b151c34586c70dea4914a1f94bf297652fca598165004e414404a845905220f7423b8473006a032c24f810b022238e427c92610d560dd41298ac51da62d6c56681211e192b165aa8d75158a04847924ed3a8863c347bd8f871f1e3e547698f910252019c16381b32695510e5a58b3316ce2d949218601288538e60418e38a97f006c00f94bd82fa036c23952318a8e104c91854bb89c652e6085813aa967151c20394b30216138a9fec4bb0a8e4ff429854af8dd2502a9fec46508d202540b9817b295a12ec00b94b30a8e4ff420894aea96f05344de4979829a25e2a5ac38d252d26e60a689b8a967151c20394aea963151c34593a8a95f04ec27154ad82f60a0c2a39167006a0294a55c413090552a606e8472a94f3f3c1dd54a5a4561ae2a47d48f1a89528e98c8c4ca9430c34195549f8cda1472a49c40927d95046a498ad881af358c55d8691024e51a2013c02701ad285626180348f0b28543c29227050602b42a5942928ee51cca089485290e5254a4b8629293651ec696549da26a1adaa4dc6912933154492554978d2202b422c854b28c712d4a3150c7824e431aa4ad4950c5234f2a4ac62915a2524e09392d5218d521e2a592452916521ca47c6291a75521ea3986290a96491422c948728f635aaa43c4b5290d522e3148d80a90b523c141942929165234a4286291a45521634880ad0c52332ca4286b7040e20bc15a87a129230b841dd548fa8e6508aa46c6291ab5522e2a59245290718a46ac5411942a1e14a39854b015a51dc1419429248a489c8288459290652246a38d45284634e42a59411291651ec698548b8aa2522c921930502ca19b40d1811d065242643c3548b8fb61f74413883f22524fac2fd8c7d28f234faa44d47320a251ec25a854b015a1164a44948b0d22518aa45c0ad2456406c65486b70d2651e46c25489896a152c92284591ae63624a43c55124e24c12a41c54b015a51dc92292271a4e)) (q (ReplayFast.packedGroup 6 0x36c065817f08b2502437a81df29fe3e9409594691ac248fc6b94fa5986230ec62485511f4a3ec42e98fb2a9ff3144a348d88a5a755347bb852529fe53ac095817f08b255549699538a9ff3ddc292954d29d65554aad86b102561164aa894ff0c5a04acaab54ff99ba53fca82555ba8d255665f2862d1af954e6a9c862d2aaf2f2c91f8bd4aaab35fcaa9c62d17cd55360bf81e2aa73355c91f8d68a1d309d4a854f77a1d204ac0bf852508b2078c7bb92d328d254e4a388473093e5364a93862b17ae48fc5e652d38dee02542a192d3246e3cdc06e80db25b219dc1e1907706fa05f4aa2c02f051d54e622c954b0c5654e2a9fc28f06f954e609586292a713dde0bf81e30a4a4144aa2953f28e211cc06580db093e5214a0494d70dea077ca93862b17c22f5c7bb8bccaa7f55140bf81e321d21494aa6953f2a9e55462a19244aa7f04ac31484592a7d553e31494f6aa9b05fc0f1954b8c5255263158bdcaa8f49d4aa15545a8d243a2aa1c31907063e3c0be553f8c5654e65e3923f17a154ae0918a7ea5a711cc00f854320624cac0575109a26e4422874c17f0a4a43a40f192d2aa1705941858382a5a71bdca739121a8e25024239500982fa4022874c17f0a4a078c0bf90510c56539c5bf8b7328e211cc06580db093e5024a6b86f521d22dd40ef85511f6540268048380a10b4b4c26b480190021eca292c53d210a1bac90a8525224254b2292d0850a7a1bac90a85248f2f1e5c41145258a7a421437594cd22421494577853d0dd6542a292d085224253b4292952b0a7a54e4922812b0c5a51145f2553982561bac994946919ba326c6be9089281642c41c39280aa5714f4922952aaa1b18a4a865533861a1a6c382552b8c52545ea3494f6a9c318b45bd5427860e1982842d121210a509ca99952b29c1509e29e817f2a661a2491b9427210a14f4a99809522424f6ca8b953908ca05fc2348095134254faaa0c62b1a8d54fe92886f10d1214f4a6c8661226e440c32a84830d3e105401a84c1207d54f6662953b8c562e5aa9cc53d2a66025489093db2a2e143a928c5cf0b96105492850ad870e42b2a9bc62b178554d6660862d172d54ce89090852a5954be3ff90fcaa5b54b4a97862d1a7154be315952d9776547e3148bbea84f1bd4a138f36a26f44dc3305085aa3e421289dd13b0cc1521e571862b16654216a969121290e54ac842952f16ca54c63158af0aa5f5114093952f0c562942a97d445024e290aa96d487210a4484a958add0c562c0aa95c53d27b611940b993dd0a6219fc341905906fe173416b8477082a0a3c0d094cf004a4c32a8bc53d0812545c2e485cf02e654a63409058a10b14f48428f370dea521c344923702fe509ea929426aa4f18ac5f45427a84e0512a92c0f90cc1548e3158b7caa430c64356835eaa3f14f49225085aa3e4214a4354f9a15a196a842c53d028a059484283ef0b9e081ca7c551fa24214f4a8f95210a7a18ac9228c4eaa4349145be551f812a448429e93db290e05fca8b951d8d62143aa8dcb7f0c563142a8bc4090906172438186811e5601c4a8b55198d021722a8bc6890812120c2e485cf0cfe19e402b91e2aa27534c3149512a9a72bac5ad5487a90e14f489094d32a064914a88c62d17c9540e9228d7ca9a7521c29e91210c52534aa80c127148d534e92294f6a90f534c23291212a02540ca434aef95de18b45ad54878a7a4f6ca8894872a25545610589d393a6406aa89c62d15dd54469128b5aa22f0c3488b550f860e037aa86c62b1739540ea8094d32242540aa85d4cd2a1318a4575550388ca18a429e93db15d6521e0b993dd0a621a0c1bf82d7051e007401294cf261a521c0cf4aeb8c562baaa80d12129d64484a7354cd82e65332a67c0a3299d534e89094ed29a614f4a3495012a0604aca84862d17ce50f45c755099afe5416a1e8c9aaa07540c3169504aa0f1bdc3788ce8aa0b2f944e88ba0aa0735f44e88cdcaa0353fc31694fd17c953fe6be94fd8de253a2a78d06729e153e6095832d28321e1c1f78755090653d604b818ca9a74484a7694f50c5253e4095853d0c562f745c5943d29a553e631494f90c5653a45ed54fb8faa1d0c0b154f98de253de3158bdaa9eb4484a79d46929d953c61b4835aa9df18ac5e854eda9ce53ae5bd862d188545861839160a9d31a8ca7450e9a1d22dfaa74c36d0d7d539e314862b16ed539634e86dea9c718c432c54e1968218ac57254df85c21972a6ec20b29b70c3419353dd8a7e4f72a6cc6f10cb1535e9df85f329ab095432e54d3973a27445ed54d18d7e096c32d54cf8282068aa66c531299719d436354c9870e41daa63c6290c562eeaa4bc2e10cc1525624f80dea9131ab41ad5487823a5112a42c6f1281151fe6b494778c5a2f52a02c30d280951ae3c487a1076e0eec18582e128560c9a98cc5fb263151a60959444a8cf093c2fa5445a5aa51a284dc2fb213550f61c69466876f1d5c3d0838306fa05941c38189076e025c17082b0a85b0beca15c20705590fae1f585b4a813127c32c5405840e0c9aa01c49f0cbd4f6e264817b0a614f4e18691148a4b1bdc1ce943f0dc6149482bc67d20ad4eae04b82b4a6530e9c35486e2a63f428c26a52ad85f61982913c6ab0bdd459ea358c50a24314f40e493dd03c5442624f8654a1370894156502da206) (q (ReplayFast.packedGroup 6 0x1bd479b933f01b61f5a969c547082251c4241847301ba032c06d8709015e006c804478581ae1a2c29d923701ae1e1429d84110976138c9ed93d1232f120c02a813aa12b16a410c85ca8a5b05e4a56852ca0031adc1039458917b16a410e85ca8f0b18a43c288bd29ed3ff635586849397199ca3248bd8f0a035c45e89cb01ae4f44a8449cb897614ec29881650d1618a431593a917ba1a4435b8a61104a0484410c751030d04a634886b7104a20b441787510fde1e840c381890b02161c1da81290916155c0738820917b1e14a73484d880e52cc271805509051f5e06587d68f0b1e14232846901ae14ec25d853102f205949ed93d127fa21343148cde909b501c04a8629143245544e582b1063e025c1be8189070e1d5484a478588ca11a406b853b097614c40bc93db27fa1e1445e86291099245618c83a306f9213604a8989109922f629d846508d212ec298817927b64f4404a89150c52025445e884c922b14ec34586c70dd612ec298817927b651ac41786292142287c426478588ca11a404a8785122a21323c2c4650a761a2c36386eb012a51843c28629126752d45f9478586320df41d189330f091c3e08e81868ab70b84a4e45258a7612ec0e4c05f00b6138a06bc52501ae07242ad870f2abe3512387c5250ab651c4239870f01ae0724292855b1eee34fc349947108e6127c06d80dd1a4e414422c8cc522421bd43758d311a8e15448cb8c7d075e0e3441b8ffd0ba640028cbc319222747fc85dc5510fb620f49219061a16e0594927455b81ae072469c92d30c5a2efa0e4c5250392557c2ad953103911c3e18292d88e1350cc147455b81ae531a0e4c1c90dd6149489081c901ae156ca6341e38e121ad20e4c52503c6072437a91208393149406b81e31eee1c3c0e4862b17813dde82885a329ae172424f840308e51c3e7bb80d70a4a0724315869117722ef45db85510e1e55327bbc0d7039254da0ffc3af06f9078e31481ff0a4a1bd406b862b1776078ca39865883ff18a40ff4f11a0c244a25e4c31907092d6e1c6919695d7025406e80db08c600d41d7885186420df20ffc52501ae348c69e8d3b293634b206bc52501ae1bac89080d70dd61494013809503fe502ca2083a907562f2406f46e5a2262e820ffc52501ae2bac2ad94eb16b6544429280d715d61bac2ad94eb004e116478884730dca00cc1ee864b051e214435386e3288a04ac0ff4f118d4e471a5add31b004e025422c8d571afa35dca34869316b6152ca31943f1e224fd405183a901bd2bae575852501ae1bac8904aeb81ae1bac292905115d6502ca2083ab28ba11ca5e4c30728912bae5e4852501ae156c7bb802708e600cc1ee86e50c960a3c42886292a2e2baa428c6eb2056152c76986771e22361494c46e588e600cc3758027012a1b9436f83a9075619f4338828f01be40ac42883829eef1baca044d858a9642ea5e4c0d729ce156e2928027012a5414a7f8f1127ea45522acc7e50f65035e06b85252abe2f2406b86f10d0e3ddc2ac902b15dd1566a9880d79b0a149406b951a820b049c26840d78a4a3ddc5e48d852822035c25a86f508b2515c6278b65146a4c446748ad7024e13443e587d520fe1e843a187890a2e0eec1da815f02c60ca42ad8559071e0e3408280e921d9515e22c86910a86078c056946281af30c406b8d60a823358c62894111b1136165e4852525a6540ca388473093e1964828950328e211cc24f94d701ba116437b8d852aa612d4a648d732a0e360ca2b85510d2e1f6c3ee87cf107e4fac3688ca7070e0c641be84cf051e0fbca19c5a928655326348955d19aa197417086b7012a1164412882f0fb21e848fe83b302ca5322aaec4592405554e6b08ccd0d221adc41787a1292219726c2c09508b2358c6c48d8519d61a4c35b8825105e1f643d091fd02ca486c83b550388b2540caaa95532ab251fc34894570aa21f7441f94e30d99554e5e5862d1aad540ea8195532aae51dc316920317c9555e3168bcaaa071b0c6ab8d7f2a06480c6b44bc997923ddc29295572aba557ea38948508e55576378868720565422aabcbc92a631bc434386c72a0b152c0f14bc98a4a2f24a82951b8dea150c79b9409267d501e3148b5ca67f009c04a84732062007c078933f266e02bc33b8383280e0dfaa82cbc90dea1494a2d849f206202b40f1542985f64fba874c05f08312f267bb852508b254143449429179248dc2a590e92a624804901862b15d148063158ae6a1d318ac5794bc9a0a251c4239849f29ae546c22c8bc92a7243a43158bd6a1d3515c2a887dd107e55343158be0979311645e492010c561a445e990af0b4212d43ec8805103647f48749434a40318ac5e24bc9a40618ac3488b991792168431986b7104a208c402901f0c2a51f43678275170e0e1c90055278c562dcaa8dd47108e6414424f94d701ba546ca939557096a025422c862b17c62e942d08693288a1adc41287d9103647f4192816520ee556e1c39016aaaf18ac5e7554d8c661a5c3665429aa0a07260f1852528520724056821d0565552e186881b215d52261279488aa0b4b4c29284592a965414aa792030c5253baa9cc62b17995416314862b178d53fe0f181c926054b4e0f181c91f493ece09394449f4b0bec9814f778a4a3ddc969947108e6127c92d947108e6127ca6c905129ae) (ReplayFast.packedGroup 6 0x4ff60b79458a7cb0c7c1908034a6ef024404781a2a5a70e041bf80930cfa4b4a82bd057232d0f3e1ce83cea61f067c0d180f103c14b66166828ea5a71bbc1ce907707024b1e16c86e0a4270df48368684a32f1bbc1ce86e2a23b13ac88e951928b144863489114a23b1a2418f85a90d09428e8518518a22707441e850b38d5a093c2d185f099d712cc3368ceaa15f4ddc36750a78a9219fc2d485a72982138a816c5c92a52173a7cbd30f0d6d38e606c81c720ed35be344902a99d7429c2714cd582ca1472592c39724261abca784aef86320e9c1bf4aeb8f360eea518c1210659213637494e48e131a4434a8ca8825342cc196402781ae22ec094870901ae1a2c2a394331462009c5758c4f1812310c3168b7b29721b1c9fe86eb18a22c9457792c710992c963848fa516f52bae06b85470d164ea438480d7025228c4a19854715d652e45928aef19aa33a46c493fd258e138c08e9463287a329a66ac0d702522baca5c8b2515de50cc384854727fa4b1c271946319aa33ac5b38ca928d6447266ac54709c60474348942d29852c9657580ad01ae04a48574aeb804e1c2406b81292aaa28c4aac943308b251fc3488aeb0c5a2e845e585510d6e208c413901f21764fac18c8b8e95d71a446ab8cdd15d6154418c86b719363e5c4114aeb8d22444c6ab4027825244843758026909b138ca3194b517ed009e09480d70a8e10442419433004e2134a5c93ed205a2bbc71c84e3055a518c10e8aeb08e600c409d4aef804e0254592828320312136208943325a650fca2b412981ae1a2c29d923701ae14ec09486f5097614c40bc93d11e6e54940ec46e5904a42c457786e50c5a2e3c9708a648dcb326c9708acc825304a427f80d68253035c29d868b275204a2296c4110b9104a638480d7286612ec29d93d10a6221344dc846508d24f6c04a852d19aa35bc23b92d929d614ec25d853102ca465caac86e515de1a4435b8825105e1d443d0818907760a7c4808128a5b305e48aa94ad0561465e6c48d7f16ce347c30086b9104a1d440c3812115b135be06b93d10a764f6c25d919709c53356a1984bb0a7621344dc846508d2025466a8d751ae635a468586910c021ad441290b11ade138c08e92d89adf1a4435a88250fea119423484bb0d1602541f7841308ee00d418f93e51ade51cca5a8c92a7cb16642e2862d040e4f945ea52d9987605e496c832d22aa52b4a15452d897614ec42689b9082214b498484e30906015405780c901e6195432e53f78c5a2e8296ccd73187635a496c8bd4a7cb52b41594a31804e1bc434585472056521423980330062007c1f493e48e13035c27f87088faf0484a1e470981ae22ec3844785832646a2384c7d70f0a1c2451886eb22424fda518c7d70f0a1c2461e80d729564ff4518941127ed28c62a38c3318a615445828b25258e138c241811d012e1604518818ca9571f5ca91870981ae52c438449338dd646aa384c9330e1202b406b8785215f52e42a38027215e4fb2384c93301ae1f5c3c294ab0e1152ce6458ccf071a3592a55c4b901ad1c26384954ea95315449f54709a8ae0c7c38454738d5a16bc34247098a8e104438484e30906064c1c149338c5224ca9a5c05501e602ba499c7850fae035c49993fd164a4b1ca19854709c60474a31909b1b02337ca1e8c9c9c73035ca5c80271c724d2a499c0d728661f5c3c292d329ed1f5e06b868b0a8e4ea406b94330f0a24cc017803308e6037406d87d705063e9480447d79266035c3eb9472a933419c1be5473a9ce1044a1fc5a90b913dde3158b7e9267035c3c28547004e50fca5c8933015a52ec241493381ae1e14a1f87d727fa18a42a38095004e52e480c94331eee426c9638c0509c624cca31c3192a86510e08583829eef151c6238b0708223ddc9318483189a047404b869328861adaa1fc0d70fae1e14a1f945729cd51762a380a9295551661c1837f05ae0a3aa2bd4330a8e009c20894710e12515c2418473063202a457554578a8e1044a388709090611cc1c180a902de4102a1fc0d728661f5c3c292d329cd1f5e06b87d728671a2c99fc547246d4b66348820b29851f5e31487d6a15f52ec1418fa4964b1a0c25f90af164a0e0a3ebc0d71176151c34593a90fad22ee2a3925e8faf035c3eb878511764b64a1f950d0a8e10447bb8709090650cc348933ea867339c349933ea5b3035c59088af286522ee3c287d701ae22ec96c943fa7fa3e9296cc7850fae22ec06b943f25b21a442a384110e124cfc241543faa92151c2088f770e12120c99f86930c562f8a99fd33f0cfe172245dc0d7004e025422c88bb287e52e49fe94570d2251645a485512142208c413901f21764fac18c8b10a8b3151c2088483205a0ab4103821d2032138c08e94c2a8af426c5af543f81ae4b4ca8448bb81ae2d4445d9433a5a6531484d541188224fb2384d47129521c22a03c319262d4cfe271811d03261adc1c1882506164de23ebc6290fad42be34184bd097e52f41c247d78f0a1f5a562c6c30cb11f5e0bf905101ae1a2c2a387d70d8e1bac562909b267e4b1c34890af0972501a963c477258d501e85887510a8e120c2718097023a0ca4a85818aa7eb1a041be533f82fe3384a35882f2036551c64f47d781ae151c34593a901ae05fc3eb92d32a924b66348862b178e52645e847d78a8e))))) (q (q (q (ReplayFast.packedGroup 6 0x15c414487088e0313e4216850e8ae3167408f821f0e022f9c2b8460d8c56539c5dd8b8b17ba2f1c25a860c97cf0c645f3460da4061834aa145718e02167408f821f0ae24f443158bdd29362f1a5f3d50d0c562e2c47ad4b517b915c6380859d023e087c2b8862b17762f745e384b50d22154483047098c562eec5ee9007178d15c60b984c1290a15c4a2c83830d5e1a3495a47018dce167e34595468b3b087c08f950b29ed047ea3b88f50c52047ca67954f07e6152418c8677043e167491b87090d6e54a4316882317962e845c7901f2951167647a86772a8d0fce2a4831906161a0c0b985352ace047488a94bd0e11047e47a831920d618a4373870902fe533c811862d17962f9c4818901177e2e3c25a85512a861adc2ce859f104a208c3e687d9203e07bc26892c1216e0fcc08f8700a04723d481186770a7e48da811d4cf11ea0c6483586290dce1c24189830b20461adc41290b10f9a53bc19395370b8607ba380c1ab0e01533e47a8313299d55a63008bfcaacf15242718477034555963558685262716b49895561880e11ea9e8d3d10ae65582a82c5af2a09558634584bb02e64acc357948491eb23d4a3b507782e60dfa2b8c571290923d647a906b293641da830d0610d6d538625a9061904a208c3ec901f20c21462a67c62929c123d647a82892a6d52ae2a49236a7fb0da488cc6f7223123d6a5586af11ea1a2c25c92b302e654da47ad4ab11ea54dc2b8d3fd02e6489429f837f28b215d42b883a3003a0094a679298a95741dc3649537290b05cca429224a0ef41dc345821f2a8e54a2144d4ab02e64164a2c838320ce0a22a42c57524d923d6a42906b20ee23d4a775485826e0cdc1b795610d9204dc19c905902da0cdc2a493fd042e089c1b39485097a558e20084e2aac304dc19c854927fa52ac10f862909fa26e4a948227042e1a34aaf901909c61a9c41c555f842e089c01a48f591ea401ca9b48f58d2205cc1bf9059070e0ce408e86b7104a208c3e6901f09a223d485b5499a0b2063c19b50778dce087ca94506baa16087caa7955c90130c3434c8808851305cc1c1820306fe0e6c912857120d60a22811c53f02e61b9c3418319064248ec95f857520ee03248115411898616b47fe527b898649ea5bbc6f7205523d62a684b324751b9eaaf9559043e5584ab186e716ee51140938a608dcf087ca4c83131716406c41287cd0fb252f45e384b509a204743538337067241640b290930a9a1b9c2a688f52821558eaaf821f2ab25584aa9862b188651140938acca41718ac66e46e7a7d2482c373541186264ff4a55868d221a085c113941109860f9427c5561977618ac69c5499874e1aa4a4c555faab2542c10f955d97b618ac6be5559a9de554caa7862d2ab25114093862914c955663148b7aaaab1bac3218658aaa71a34aa3554b8c5a552aaa7c62d2a16552e3148be49fc30ae47f0549986ce5262aa3c6eb2055550e34a954aaa6f18b43148bcaaa3f0c1c32e54ef8c5a547a6b4d4ef1ad151de3149476a9330c64a4c835aa7fb00bc9fe502383c2408aa98c30d024e0ca2a94c6292aa95316aa48d7ea9770c84a2c54a3a7d6422ca6d52b3a566516296bc46927c947fe1f881ee8e871d0c3f951e38dd2420c252940aa1ef01c487b50a782e651fa820c37126b140b6330826308ad408e0cf81a100aa0502501c30d25ad087e10f853f1406087c0b983132975280e92291e2921b408c35b421fa946087a213c4c3084e0fb210fc21f0812508481690410b9123be26186848aff0594960421f8afe542c8f188ef1406087a477c57f2a16478c10f862b11e515fe2bf950b23c6429c4d0821e8aff542c8f1857f11de47fc68048ef91de47fc68f48efa00e28cc10f457faa16478c2bf862b11de087a2bfc57f0c56243410f51ff829a087e18994bb02de08cca5594c50b92172c201821e8aff401c315857f1765401e2a8869123fe1f6c41e92c1216e05941c3939e8aff15441898233295652ec0b292c10fb61f643e787eb03de15fc1f784450b92401ca62552596de18ac60c5485862652ac01a948501aa0ebc9f44233826608cc19c552380b2068aa8dc54d09f154661f781eeaa2f103c2e4526d870649b41bf5511824e0cb2a85c54b24894b4e1ce92d2a0ef0ebc83b5509824e4b6aa83c6490cb153ae35594eaaa0b092c2fa5503885a489aa7fc54d0dc553c635694eb885a17d2a72c6a7232d535e34a94d6a27b165c89e54d7a18a07ba380c1670e921c02a64c05304d952eea5d90590b954b0625a92c0a98f08ac2e754c58b52169ca0854bd8ae648928f1d1e32947152c9b554218a9602a4a10504182de05b40b980910b52169c82094a32821478e85391e30812143aa5dc6810b5251628f1d02d0a96429c8f190ff08f5478e0b780910a961a2406b8481015217242e7867f0d0219e49d391e29c73033471c4871829a21c2a5cc0910042515aa56d3e506f90a2601282050512037aa42d485282152ae048802b28b1447634886950d263292853c4110a924dac85384bb27a205cc88e50a78a9212e427181370d1248dca1585c90a9212e42718135025e16a42d390a72082034ca51c57b274d521606a828ea8ff4c3c1bf94738372067aa35d1292945515e1bf838101264f92a1fc09101260e02a16c4b9297d50ae06180cd03c2472aa08d3e5006a) (ReplayFast.packedGroup 6 0x15344128751129205343924949a40a2612489c6b104721abc48986a71291244e48980d501a60314364838d075e07841ba8f869e4303b41dd4d998d4e226a503c68f2496220a4ffc53f214d27ee22c861e938f0e1c86049a7825642224c2d23b1089041e08380ff09a1256e18695de847308e4338933e84731a9c35586af0d421a3c27582391452249e4a18971061a220c51e89d701a60314038806f00da008c00b88950282049c49389ed244a076c844877f1dfa3c4c783901f0bb60d049524927824e1544a8484b51e423cd4a8687ca847313ac35386ab0d5e1a3c33e888312b6244c490894912721adc412882d0f9a1d043f78239244a249c25bc55129c108e60118017028221844418921108e034c062806f03b64c8426884d70b0212dc2aa858702be058c783803f01d608ec11c939692b71abc4ad89571f6621924adc68f0d6e2094858895b0ce22dda4add321211124b6353807100da1304afb48f38d5e57ea441c8f312b61abcafd888309fa3662441c9c7125a57bc5038fb3110523ce479814d134e57bc50393a513fe1a4c037806b09fa220c4e3911704da081c4fd898506de24b4093830d1f2d57de2b984f893f70cf4af783b113f60dd288bd5ef140e4e944ff869305c20c14a4e898491e757bc50393a513fe1a4c037806b04e209bc17d820711e6445c49682292bed4e96355900326ba4e92afdc36726bd27ee114822113f618b447955f982ba38eaafbc62d13f557d6037806d2be71a0433c835eabe303a41dc5283a50601e2af7c14d0a0a269aaf6c6ad26bd55ae2d1807100de55aaaf5d211050e4fd2af4d23721e54d5e2449356879f1bbc1e743f38dd60fcaab3c0ad2acd51de29f9476aac3151cab053118df24c42077c1c701dd3ce60728f38a8171ba4a0545618a7215820b8c53f02e1436e03390daa72f01949cb52b7800a004c24784412156107a575c445007e01da14fc29f256e2baaaf3c2fb044209caaedc6ed0a72576aa05c69d0dbe0b7ca0555e5809e020aaf1c5c9212a103aaf0c7452359087e37082d9043e0e0408b817ca443488435a55df82424452911c649244557761e683a185a64a7a1cfc3a1073e037aaedc5650b2944ee89d8658a5d7168c97555d98aa242429fcc091011e4fe22fbc5f72baf02b411294808bef1a2485a85f6abab023c04a8480aba7024404a8534aba3485c23d55cf82ae0d7a1aec35d04ae0d8aae6d5792b05553e048808f01860334aa755cb8862191491355c985e6191c32e55c7882a531aae2c2f30c8219722fbc11f0b4a17dc2e454b98122024c06680cf235252e2202c5a7080a1722aacc53f2ab14b1607192c4882f105ca6355c386b209542e586810cf20d72ae0c249040956fe2f4868489ab12d426a5559aab214d48f281c101bd56f635685f4ab174f94ac55511a1625442ac5c5492b1600d2addc05d028156e601a816f28ad23be35788ee985b30840f78c2cab6f190431045618ac20512adad3891c5956ce62685ff183956c60f78b98ab5f10cc2bd84f8ab5b101425e84e2ab5718ec310544b8d56512aad4c09101260e0aad3d57b0cb94fe606180cd27f1566e04a959aab4b15ec87f95a3838e0dfaa94d579262905c60b89528a62b130498a55a1a2ee14caacfc05f0b914fc602293f0ab3b0c4c19b41bd837a04440ad559b87ba00d282fc69120bd1e5631b880b0f29566607986608f071e0c193559782b20d7aacac2df0ca9564e1889314ab2311a423d558f98b2154462d558da68e1972ac5c12f02de51faac4c6ad2af21a12ac3c2b91039561621e84491ced560e357944aab03172c3408334aaff172c34085a70b520ce4abec12d00690c5e18a8317006955e618d9578aaf703240658654aaf30c7401a490d8d222432808c69120213d3e0338f4eaaef199426755758d5e131418e8684aae7153486453b3a72a15ec0e293b2aae31b4c9528d5d0aa235c2ab7c0ad25dd55b60ac926099af333c2a88cd6821b04340878684aad71a7c2fa55678a961202aacc53f0a5d553e0f0819caa87199428b5529899214c2a86c5d90e09469e36d868487330e648d35499a9320cd2a7bc459206d118e81b903108c640f2a77c0290e11533e19284d4a9571aac2f852cd8d0648c40b992cca8ef05cc29a4025804a4f463458b7aa5af032406383aea59b1a0c96692d70a694b1e1038268a4bf15148c250d584e24a24135506f8a8a497a835c36f21a92f2e2a286f923a50096012867716f742d408f4025aab2553c31494ef20460094a9486910c5a2dec5e590c714c941861d391bca047047c71cc6f51ad315148e94be7aabe0cd2592c56926351c2600c814126ed1b9e1ce91bc8acf1584912456382da38e2012c11f0dea05cc2b1802528b1158e2a28173299a0dfc1c1906f0ac6159c942460d871a167683c947c8ae30eac0b6837e87e70ea432586e0851318b45e6421f87524b1c1be411f823e087c6b4821f023e15c42ce82891aae542c6be83f3293635fa1f9c59f0b390a262a4821f2a16047c2b88d7d097605cc29a9567026e310c1f9828927a1167610f950b023e15c46be86e71afe1a4469c859d043e542c08f85711afa1b9c6bf8691244a1534925459d9aae401c62190c7159915c62b8859d0cee2dda2cec59d0d1652ac2b8459d8ae22c942b882890dce167408f821f0c1a087c08f859d0dce)) (q (ReplayFast.packedGroup 6 0x254049809102d238847338e0b1cd6144c37e416982d250fc06680290c9a056c04a834d1cf11bf6066802902b6025404886ad069a0d54ade867f0a6e42944f8464d8d461744326943f0ba21a8c066802901221ef43d990d30dfa056a3dec3d9091e174421246fd867a0d549998e1f0a26396a326c3d9091e3d220b4c5d10d460254047802d003202447028de51c2e384c2898495035a0f6422e87bb0f7a43ec3a4842102d210d421c8df91c1e138420c43e781a20334281857a855f13fc20c41e985f60aba00ac70d0c9a00549ac8a37012a024c7308e790c86184473f40e58126024491c40158d463a4c1ce83e70d0e193435285d1011e024c04880e5002a217c12b825b055e07a436e945f0cfe1a0495941e9801e024440b81e91c3a1bf47244817812602447108e6b0dfb205c8af933c81cb217c12d8043811e010c6f880ed1bed010e07280e71ce500561f383d9091e01a4066808f0052024c04880151c4237bc46f931b0dba17cc73682571c82096c021815b1cbe382c15f86fc91bf174419e834b069a17cc70586dd020647b4735401587ce0f64247864d0ba2005442fc6430be5005603480cd011e00a404980910696095c12d815b055e217c7118df11c8638340218103002a1bf242fc08f10be0a541498dea90bf0334014815b0186217c46f88f91fc200940a581d91c0d0f9e32680cd0186025404780931bea399c74b83e704ae391c9e6825b052e0abc47c802503b238d21f3c093012a399c0488e270ba2021472b85f3058207ac36e83e71d353a5e04a808f1bea039c74c4e938c9a5a124b4c629146d0a6e6f78e410536397a326c6a50b561932351c6a312d23a4c35286430126399404a8e8f1d2e17bc30885ab146d3a4e9798e9292d34f344b456878d020e0a4b4c0cd0186140cb4446a392d25a1c3518373019a030c979968983c238cab43d2f31d264b0cb42ca370c522872749c0d1019a02540488e9322ee14f42bd4e938122389404a8e9313e245e626085368d474d6485280d1019e00ac8bc86a30caa094c740ce970baa39524b4ca2d019e03340618029005653f412989691caa39dc0ad8e1106823a042c78e32a75f151c20893af109d5a0e15382d1070606fc06f5681acfe0a0ca56567f806a05eca2b5199812602548cc567d8b520874427567b84420ab2b3cc573227d37666c88dd91bb959de16f8620aceb03d494454678ce619c42169466ace71b043304dd9887e3762b38c0ff078d37a63fa8de90cd61712877c69521de536ab37c5c50cd60c9a8f9c0e723e64dc2575c0eb15d559b60fa95faab6f19ccadb566b804e14bab34d2230ed9471e2bb91c696af2d5c0958d32accf036c360903aaccb29f41058aceacc72d0c0938b04acc30474362868b0d1a4ddc492464b8c96196ab2fc6c1284d597618380faacb70e8432c55dd8d5a0d8a8f1c63d29b13d4e7e58f5306823f9a841c36f22310f3e1ce91e3295e420c37783cea3d30dec9f39212879f57741e7452788b247a21f4c3e90a4e11cab2cd2b5051d595e14183828c9b19342f7565581ea076aae6d5cd00690e8625283a0a7bf11b49ef56538d4e15e4371565186ea09aaad1c1c12b45592e031964aac9b03a4b26564f861e0ca2b26c0ed1c6d592e03280691c2158a60749628a71f15449c756498a7215140be4fff850e0e041be8681022e3ffc31255ab8b5656aab23c10b021e14c2b22c54909c5590e1b391c4ac8318ec8f44fe39fc6175c7df48338bae0b1c419563f8d565414b048034a7c3125c9f0563d81c601e2b1dd37525f958e650e890b0416251ab1bcf0b1e0a113e021829b089e3ce204cc039013158d6081814eac67043409d4e939d26144c7475631807201dab17c08b01123b2ab16c5c72c1958ae07b8660ac530ae4175562781ea06dc0f04b2b966e2cb42a88b2aa61f4c3c0db819eac4b013c0a0534d8baa4d343b488030c09588e00696218026207ab0fc62b0c6915662e984250ab218d2b0ec06500ce0d1ab0dc04d04d1586623691f4ac2f14e42b28530ac2b0e649f4915b07994156074905500f1584e2df89d2ac23190c2f7560f890e12bab06c05f0469582e09184d6ac1316b421785f4ac0f04dc85452bba5761b42b02c7d50f422612a7dd4fb09ad580e2a38482ac0316ac2f85403a80618fc30f55ff86de0884821436586ca42a2afec36523894336076848b219957ee02f959aabef01b4a2b8111006957be2ed85d51fe14ef615d93bc868b1a641a29090aa1b0a2c13f811e8173076c0ec8543239902de07684ae802b02fc05c80b70029451e0319146a9ff03b417484af0f921df29d2c09305aa037a9b8c48f07b2107a9b3c1111ffd4cfe0d88150a58f1694310519d8c7a188288bc53b26cd429e345919c9f2f0e1ca7f4f3581d201e26ccc54d0b01281e2e68886929318c492d49438b564842493c68306fd244e4e38362847308e44898949124e04944a1806f00d61abc353897126e228f2493c9130a9a1a8434786af0d561a9ca5b8a2909fa249a4a4c6a1132d244e11c8023002e1ac4489886b12f21abc27e837502821612489ca0711062524489887d0aa23662489c6af0d1e244c35b882f0f421ac411c806f00d60eec17083750b0a047496394c2930b525c1dd4949940e1a3c44186b7105e1e841dd882d0fde161c0768061076a0af40d9848b0cf6) (q (ReplayFast.packedGroup 6 0x244ad04099802a00b401480190056026428293488133059c9e68015019e0334274931b075e50fa021c2fb259d00560728167002a051c4a38975061a018c03980cd012a023c0428029003222640ad809911a604ec09090890efe1e2c14d943f00860efc0a48eff1e4e3ac4794810302d1010e1c38095011e02449c4860308b63c2477e8043077a3b5c0d495871e150a6e00c8029027603340ad80c306ea0764ada40998132472c06680c303c2151401484fb0e1102660bf8015028e25d4066802902b601cc067808f012600ac1d8943f23960efc1e1827104a6174414d8fd51fb23bcc15c829501310a6e00a807304e6081c0a38095011e11044df829b1ea24b14762429b928e2264186802902ba0cac3c384fd0fa6276c38492db0a7e27c20a4c063012a023c04280911e7a3dac7668f69029205a61ec80e30072110495b9282828f051c0b494fd05360334014815b0186023c00c809102760764301885908b6110443a850b124a3c02301cf0102ba3cea284c1211e0105a60b4829ba396051c06680c30536078222ec4411c050a6e2a280290a121c220b4c147019a030c0ec8168828f024c0488147261505a60b484ff124905a600c802902760254047809102d2116c76b80cf011e00ac7538f0d01c600e41b691f10ba2175c1298f0682d30064014813b114a059c049809111560c34194877f0f1605a41c3838082d3010c04a808f1e263a9c9628f1480871a6c1a185d71e2500560b38015008605a49df82550f2105a6a1f80150d12030c067845d008605a48cc8b7b01ca0a6c0158253019a023c014801901220ebc30182610276076430388c7106a37ea303c08f012602443de86a30bae399472286071bfd1a8e04780930122392c71f8dfd0c0f0a5c41a889e8c070054021829b019e00ac1299359145a393c2eb8e7682d30054021829b01260244a1f839d02d1117617d80428537024c048829b2d0e506a14dc26304ce0c142e586812332033c066809301220e141d793590c05010e00a919901260244a1f829b259e010c22e83830cfa4c2c301d2f7146d117696780e5070e033c06683af0d46033c0158253011e024c4ba8947121628b434d830d2ca2081c13294db0efe1e2c1a185d71ebe3bca22dced51e25010e00a845d0536181c067802b04a646640668095010a00a4049809102b6010c35288ff0ede116c7378e711cbe388c7268e0d091e0b040f581a9103d116eb258015233216dc04a808501260244171829508b638847338e0b0c0606a4247952e8edf02540478085012602446f78df51be6379c6f88ded1bca07ac24781a926a91a96047876f0d4a1ef66f985d71bd91dbe73785d71c991a96b258095010a024c048845b0bae392c72b8e1f1c120a5415c848f1121116eb258095012602447478e651c4a395470882c103d60a540d48103120a09dc7f0876f08b61d240b54607819e00ac14d8253287e0e1c00a808f01260394303839d12a224644c8830d0d36117413688e5040e0c9c3bf878b0686175c7328df3052a39ba303c29b287e033c066809301220ebc0b4c38302d219f49858a2c853750fc00a80cf019a1a943c8845d0c0e0a6c85e83ae85370e744cd88e526b2095c14d47918126024437e83828d4b00542d1943f019e03341d883af0d4a584214dc08f01260a6c3c88deb052637c23c8c295052e390a0b4c0cf002a466406886550056094c74085d702d11a8e9ac80c30032099404184550b9d181e12c93be88bb023c04992e2802b033c06180190056005422e86a301061e4412987bd287e023c00c80930056039430382b10469181e0728947086a2264014801904d659441df91cb11a604ec09086068f7b1a8c3c88a2d019e00ac129826305f6099c07296391f72175c7da47918d46287404995ab12d11bf633e93c68d47006406185050105181e7848f071e26175c74e860710061da2326c2931d5d156675485c11d691176a7e809501265a1431286812b510e4e0498091074e2f2200ac01502cf0c64ad44015802a1a8c0b381690bae284c22e8393012a024c311445d819e0344049809108b905a606780d1012602440b4845d8caa5a1c1f34169819e00ac12980951cae024c0b48e5d0ba6188c5134167819e00ac12980950126059c22e8e5702d239742e991b1144d11762eb8a2d0bae025401680190126141427f89b5083210e47318e871d1a0b0424783d90c2215620b3c1670bae284c2eb92c3072718a45134167819e00ac1298167145a00b400c850509fe26d420c84391ca5059e067802b04a60334014816702b638220b3c0cf0056094c364864d1cb61b740498e4b0122387c72882c30352040c04a8e570d920334061845d0dfa10d49b887ad0f621d143c88167072605fc1d881d91c551bf601680190dfa17f421c8a1d055e394a37ec093137e25549f484ff10ea247c50189a288bb025472b83d9091e024470f816b0e9a1efc22e464d8122387c0d480951cae0f6424785130abe1f843dc845c87cf0254049862482d3392c3088e5c802b024c0488015028f19f41c14015802a0f9c0b481472b521a0c27c4015812a024c048801527b214da00ac0150c9a03440668095012214f48bb464d812a024c048853927b214d20b4c16907ce025404884c123e90f9e00a86a301a2033401680190af60f9c27d850108323ccc4df4169a87e) (ReplayFast.packedGroup 6 0x1f1c46f41ed802607b23e3c0ed059210fc9f040b18162175474e8769101624f430887c71d7124f68cd8919891a3aea31ac5d50c6a207e0458089101f3ab41bc8ea48c6b0aec033881f224a0b9c0f281eb0fca0a44756863506f218241bb945890071754407880291bf378c414c2651d611f1e05e8ebb0efa3adc3e388df10523aca46fc1b303563af42958ea48f8f0f8c24d84730c1212bc8cd87e50f8d20a675d877d1d6e0aec4148ea5035206b475184f51d7920a62ea80bd0a563af41bc8ead1d3a1da43e4880b0962155c31c480f8002002c86b47ff811a121c8ac40bb9b2a02ec75981ab035e3a94751936703a640ac36a90fe8177127405880bb0dba5654304861b095e20a4756477d857e03b43be82e90ba612243ff880f2c3d1ffe15f80ed0efa0ba42e9843d0ffe18b4302477d887a122446f877c91cb3abc15f80ed087e4f8475588e511f3095c75848e59d5e10fc24480ed1d5200f403c871b11bf1f2405b48db9d4e4604466c1111d4a06b4463c4ed1d7923062c684f8916f0cd4854805b027922ae36786912ae1229617d967a913f13bc272868491333f4c1394891a036327a43ac2bd0e49217e3518ab690b3216442f8ae5024e2b7242fc12102462dc242cca5b148604ac52b48358dd6594a40bc54b08f52036278815d1b3d200e16491588fc307c415947bd8f7a17542eb8dda8f7b36f42e98db48f7344c4257479187ba1062162c2c5250d1dbe34f874b8c765802391c383037e0df2384ca4f167e049c58046a5850e0ac2351ca552a562c1a309cf4b1f323e0a307c6810c320e0a284c2fb040e1ff222dc62d07e256c21dec57b0206037a1a2c62d17290abe281845b0a9a13fc15791e3068a343c67c8d051556542c59b81230b02423496d43458de2196431d86310a120d145508d0919f61a5c25a86cd10761f3426881232a162cb21a2c6f10cb218ec318866105c20ef436686970d3231b41b58345196914266798cef0d2e1b341ded099107d0abe1579062868b529c2c042af8de2196431f91370cc20d1415783bd0382543a1dec5030de2196489b866107de116c31d86310a9a478c28486a122224e540e284ff077a184c35186cd107e183c3f7858119dd184e30986a39a1e33e4682862f83de1f3493746138d2e1a649b18c6c8c1f20fc3f7883b0f9a07bc2c08cfa8c0f28040f745098a7a1422288c62d1705116e37886610a22116c07b860380a6020a22dc6f10cb244dc330863b09d2116c28886030c0e110421e860f038e07047418e2909fe0ef472c85d7058e0d0499d87390e76434c3da9333048a39a4009861b084a123c74c460f8de219643308511055e18fc89b83452a1d180e27684e908b6180c220843d1c29180e27684e908b6180c21f8e188c0f0d1437886590c7e44dc33084e908b61444157929f0c0610fc71d4603868a1bc432c863f226e198428882af253e3eba288c4e908b614447998515201610ec74f4515887e10dc74545118de21984274845b04ce14447fb84371fd9144621c843d1fd5116e22d83450de2196431f91370cc2144474a8e03055e1454a8742af803200b48cc82ae8a2b116c0dd8fa68a23116c378866104ce3fc222dc6f10cc2116c07b808304ce014c7f484431fdd116e1a286f10cb218fc89b8661002a4a7c22d8e328a1311b48ba445b868a1bc432c863f226e198400a929f08923e8a1dec255241e53a4129801d006610621a2c50323c61a84092854d110601c4036814d1382154427c84c113490a6625c8ffc84f71b0c23f4149826e05220cec24f04e105262a49376813312d409184d08087023c049907a802b026400a86b125e6039402189370536052428740438132005404985fb127a010cad588da8133005404a834501320a6cab0888b0c0221d204cc09902420064014832302fe04ec13d8f09011e06747868ea705320ef431787231022058c6fd873d04ca099c858964f2c6d0ef6784808f1d4e0a6400a85fb0b7e203478282571e0d0676090850881330d1414d834504f6023c0488099033a152427095d48133024c46080992b5618a44664345864609ec00a808f005200640488141033a24941a2809104f60c8c0478019005205040ce8925002a1ac428892f30a1e024404783bd1e12025423e8f1708a2121c22d937107b21eb43dc860f08bd144600a86b1086a4bcc2874509877a183c78443bd812a023c0488ed71e050d16a2288b68537151c20895d484f7033406192f303c2076c07280290a964b9c38441f1803200ac14d4099802a231c2fd88c0804358ec9f54015802a026401089f1012a024427284e90a6d008604c92f3077a234c0f88099077a234c010851125e6282c06880cd012203948e5943f077e0e74520857b1ed9008604c83bd25e600820f8c54b27f100864698511141603440668021012a023c016801901260244072894702ce56a4a2b942b239625d41858387073a0f0c1df8a410af6154484883451fb63fd477b8fd7107a46b414a851510121d2c0f886130ee209ea1dec09925e60334061817f03b600541de80e502fe226401480190122251c09d8508877b226406680c302fe076c1de80290032144c0728947027604842748f18877b05fc04a808f005200640488f611dae039409d429b85f608d20b4c6eb0cb1052604a808f081211f20a3c67f07cd040e06880cd012a)))) (q (q (ReplayFast.packedGroup 6 0x3f40188d950db61b743428ebd035a108475c84910e9303043a4933c8843185c70241ed8e8e2c0475981ed1d620d3446d41ed890a1564755806702223a9404482c10036030489290fd0e92434c87d87bf1d82382c24d8eb71d76176c0f68485019610844098e089c1704447528089058212142ac8eab00ce03043a487bf1d8243f487d80cb01fa006c75c933d1d7a128475b8ebb0bb60f648a584211c13378c21a80828f7f03f4252849f0f7d3816239853d0a612c06088838702260dfa52ad0fd21f613c475b85db2c421092500c5d51d7d156640085588dff125c3268de3087e1bfc2e98ebe8ab30454089802f1b2a094c2ac8eb7136b17942f686848ab30454089802f04a6044475282c10ab21d1e6f98eba8ab315646f18d9508c23b0424b85d101123afc22088db0dfd0b0615b874714023b0401782c1136a18ec12949b5858218e475782bd1369280650082c08e8f0b043a38ec114030afc3d847bf9d7a4cf475c474d940205423a3c2c1056e03f401787470946129424f8ebb1d6e3af475c874d04a60cf458087bf1d464cfc500d04726e11efe01782c1056e1d34129811106aa4d3a3a6c74709463adc24f8eb907b2129475e8ebb058202fc07e80310036008c0148d950ba23afc21e84210f5a1d149f2933d08c20464752474780520adc01180e901be0b04018801b005e36549f284c508c2094c32a8307074e280475744618bc656fa160c2b7004600a401780e91d560aec1608eaf1d5a1d1c2309155051d118675582c11d5a0b1c7598379006200a4011801b27ca0b24760802f1b2a18642308ebd098a515427b811a88c33aac1608ead05923b0430d8eb90c120b1c75983791d4a02fc07e8513267a1d343df84608e8f3aac1648ec1093e3ae42518eb707b2129475e8ebb05823ab41638eb3017e03f41bc8ea5267a1d1c87d8b0114a9380e0d988db069a3aca258c5d5059208fc3b487c9101612c22f5c5d10bd6204c75b4dfd9d5a37de045916a81d337dc6f180e9086a3aec063808300a63ad42218ebe9bef03a475d880388923afa074cebb01d2122c75e8dfd042313a475b40e99d4e3aec6f9880301d23aac0d38211036a06e46f18ea51d66022416391589be703ac6fb48038ba237f475b88031bc6114c6fe8eb701b6031c219801f0105200e2e88dfd1d6e069c06d8df3100610cc90b83db1d723ad40468e029be703a475582c71be63aca401c5d11bfa3adc0748eab034e036c06c84511d7e3ad4401803f1d82451c045808d01123ab475c8ea50c3606fc41a86549c0700fc8a34dfd9bfa3a8c0db8ea69bff10dc8d04dfd9d4e3aec24480e91d5608440da81b91bc63a9475980eb103120ce1a085d7088220cc00990f890070b2440140e9834e3a9c30281b5037606e46f18ea51d7a3acc0448eb104b6095c75f8eaf1d5203a415e803d1d7620c622488309bf303a46fbcea70c0a378a6fac2bf05d537ce0dc8ea6936b254475948df889203ac418c48b228d20a62788eb68fcb15646f147b19d5e18e612d8eb0816301c400a80df250a0b6c1688ead1d563abc04581eb0fca03a49aa80b108923aea258c2c9090a128424d86391d7a3aec75c844901d61ffc2ab84b0890f03ac8a3445f8882175c9e543d7890e0f5c22f464d84ba25a475746058422156612f8eb084233afc07a8eab0c0a40d43268eb708a620a482492891d5a007c01b8ea90ab207ac108464d90623af481a8eb50c0a3aac75f801501ea175c21c83d5092a10843d990fb21a61f1474e8ead05b21934751916d093e3aec75c89b51d5e03b4b07464d9d563afc2eb90351d6a10e41ea88311d7a125421087b321a63a7475687b1208a181432683411d623acc132826703723aa446f8eae8c9b0904007933e84234d1c2e88e9d0ec21d6c758821104ce1932302d0351d823ad475f8eab0c0a37cc2218eba8c0b3afc07a928908a63aec3028eb69be73aa42ac934c956f10d4223843307b63ad2414c4a301ea01ac049930d05b23acc06f916d058e06d47518ea506824cec39c90d3274620a246fc2d9012603d40358ebb156e037a3f2c0150bae175475b91011d811cde760848d01da174415b84f11d4601940d782451d560b5475692b10fca18e43658df0848b06bc032834105d243f48768763001e0912174c00900161cda16bc0ed056e0b6c16b8eab1d5a237c7548e9d209a0ba26f8c4e91d7937b675183551d6537ae15c82e88527056c751427785720a4c13b4de7836206b47518ea523ce3a9a6f2c2db1b2a00bc08b8de50d0a560c35582529bcb00bc16d85e312a2094a6dec7ab12a2409c8098eb70ba2108c2208ebe9a1f3ac412b8ea8905320a47544cfb81160b0c87e4bc9907249fa596ceb106a23a8a418c06b01ea40d40dd8eb509d23adc75d83d5091210dc75f80150c0a129406f82b705b20b7475688311d552c0621e8ebe956f079c15d80ed094a127c75e8eb91d4e0234244806912aa2adc3d990fb21a643f411e81b1035a0cf475191e71d492ade1ec8a55884229062eb8ebe944f03d49498de312aa284e01e8a0b81d601e2500c2bd1d65181681a8eb507aa3b043be8eaf04c618124dac2671d61264607684b092d31df475f4955887e10dc6f190351d690ba614982e890030d4475846058ba63ad42ac843924ee200430243e9893a0fa24a8c34b1d6124f60458ea091bf) (q (ReplayFast.packedGroup 6 0x108a152c2a51d82005407482c905d23aac2f9835722b6037c756874705a2022c74e8eb30ec613a448c92a91d790ba6164801501d2455c2188eb704aa3aa43a382e885930b2427b42e983da378c220803d090a4a3a164c2a51d8207b46f180e905920d5c8ad8ead0e8e3a74872871108be3adc24b82e888bf07b46f18ab703da378c03c803f1d6a0f6c228843286af0b240f68de3090a1d1c1748eb70942126c75d8ebd1d7211243ff84b1035a06cc0f58ea50abe3aca174c44126a50a9600a81ed1bc603a41698ebb01be37cc24284a3093e129475b8eb91d7a452c04687b321f6434c8f8803d1d52095475592a91d3a0ba47598ead0ca20de41bb82a485d307b46f180e92552117c759833d075e0f0c75342d7806a0b161ed83e31d6a3ae4221960e84f3122c6f841fb9d82129475e80691be612140f981fb1d523ab415c8df70582379a122ceaf1bf2128c24d8ec11d7209140f981fb1d5209e4756424589363ae42508ebd09463b0412982c10fca112412242c1836206cc6f6424580c6023415f848528a1045e2d285cc822b03a403793a51d5a1c643bd87110f46018c00a80df22ae0b7416d8eaf1d823acc6fc849323f237d41c882c480cf0ba475b80670177122475d40679d763a9c08a8ec10b1e124475e8747022e3aac1748eb700ce3a8c03282c1004600a430283a112aa378c757872901761ecc3da90d30e361d240a5807a81770ba475b81171d5625540148023022a3b042488ebd07423abc3028de3277a17440338ea30582019412287470b1e1ca407484a501be4dc420f8eb9002602ea08acebb05d23adc08b8eab0e8e0b0475386050229091608b8eab05d23adc0338ea305821d1c1ab8ec10bb6091475982d11d5e0b5c75d4357822e3aac0338ea3058203f416f82d91d663ab40d7834122c9045e75386051bc6045c16782dd1d820ba475b88e51d75045e1ab8ea50232045c0338ea3058203f40178d950e8e178476084610b1e094c19e90ed035e379475945e19d7617846f182e91d6e18e447245e185d2193475b44918bc23aac2488df90f6112461ab8ea50922179c19e802f0bc23aac16d82531b2a046408b846106f23ab40458ec100ce3a8c0d882e91d6e0b0437f8eba8bcf12440338ea303620d5c75282c101fa1d1c876808b0abd12463a38eb30bce0ba475b80fd00ce3a8c248933f0e761ed439a85e11d5606c41ab8ea5022e0194160802f21da33ec0068ead084a0b542e8925d04a5179e24882e91d6e03f40338ea3267e1cec3da85e11d5606c4160825b0bce3abc20f8df9001a43b2248c5e11d56019c75181b105d23adc160833d0c723abc7588df904be095c2f38de31d5200f403c871b0922451c3da85d122b9179e12f8ebf0882378a2f0c7470bc1163e1ab8ea50062163a2f0c0671d4606c41748eb70582144e52085128b1f022c0468ead1d72127c30d817b08e5144e8fd962308490d5e014802300ce0594018801b27ca1782174cd9506ae0ba475585ed0bca514a174c0671d46144c01880290046006c0338ea305d20d0475982c106ae17442c793e51d7637cc49e8ead06f21786262811a8b1f0d5c018801b004600a40178d9512323b042f385e128a90d5e75d8df11be600c41ab843300ce3a8c0d8848b0b1e114c6f1458f80620d5c2198435098a0ba419e80671d460b042288eb11d4e3ad401f84911d560d0475991472516022c08d855f86f23ab2248c2c120263ab4045914686af0ba419e80671d4600bc06e80cb04a63aac1a08eb31d62163c75342e980ce3a8c16080fd05d21214250849b1d7a3ae475d81b1011a37cc87642e99d7637c46f9803106ae10cc2e884c500ce3a8c16080fd1b2a06c424590ed01120ba47528eab022e26d21abc55f208a1c5c2298de309223aac3078eaf08a20d5c75a460f805203a48b1449188a6378c2af90450e2e1ce4869843505821d243078eaf016a1242307c4350582183c03c47499e6a183e002823c8abf019c75185130abd02c60588ec08abf019c75180fd02a112460338ea300ca0b0407e855f05a20b347598ead035e022c248874721f9157e011802901d2037c2acc0f91d4d14867518513836237c227bc6391d55124639a81508843128424d8ebd0a263ae21abd1eb1d7d044e1a0823c80cf044c0338ec105b20b7c088917c80cf044c0338eaf02220b44166917c80cf20a40338eab03da378c03181111d4a044c16d8eb305aa3ab46fc88cd0192022416080fd01d2125c89290e30ef605fc1ab83b103b23a9a1abcdf91be907b63028ea680cf37e42768ebd0932233403381111d4a02241608a54816302c475f41139052044c7608029004603a40f680df0ab23aac1608ea701c21814949811592aa4f846f140c181821f8c2af4113822204540898d9509220d5c307868486af10840f680e90222044c5808eb30922148475c80290046037c0708ea5058203f41ab83af07620bd475782eb0eee1d1499e84f71d79148630d838289231084014802301d207b406f80e116023acc2ac8eab022a044c08882c100623654aca85d123ae3adc75f84911d72381423985212bd23aec19e8489087a12bc87a8242892300a401180e903da037c07085591d56044475282c101fa123c4638067011206b43a444218052008c07481ed01be03845808eb30ab23aac03381111d4a022408a81130582) (ReplayFast.packedGroup 6 0xd2c1df929321e63b044728210801707b46f180e91d463ac41a580031d4e0efc07c929303623af48798037048a3b02000c1ed1bc6000475481e700060384004800d0e22439411e800f0ed6002c75782771d5a08fc0748ea3103e0de486d81a91d49003e0008ea903ce003438890e5047a002400180e103da378c03182d5103e1fc2006c0011d5207b46f1803d0006038403c8ea710064a4a000c003018a07b46f180671d4e4a4c006871106ae3ad4000876921a61ed4007808b011a3ab4b368eb8801f07b46f1800301d23a8c753929301c24ce475e84e91d6e10fc8ca82e88003000c0f68de300023a9c949800d0e220d5c75a805f001e1f0407c8eaf0012038411f823d0ba20b540fd8ebf1d6e18d41628451268e3b02007c1ed1bc60d5c75a8003018a030c03381e5000a00d417483db1d6d003600481ed1bc603a475180010006038403190e5103e1fc416a81a9219e203a000c00301c2002c757807b07621c5400180e103da378c03a800f0002003203dc00b1d5e00240748ea3000607b46f1881f001a06a40d88ea51d7a3a9c949800f0e22439401b8eb70f8e3b04879833d219e157a01bc0e90a41003e00180e91d463a9c94981b11d7a03840f68de300f62554108400d80163abc0748ea303da3d3c6f1400b8ab2000a004c00304fa000c07081ed1bc6018c0748ea31d6606bc00590fd0ec61cd40048eab0682044c0079330801300240748ea31d6606bc0f68de300c6000c070800b0fe21c440588eb5001a00dc01e8ea903e6000c06480c5018607b46f1806704a6174401a959b07b63ae475b881d1d7d00360748ea31d6606bc0f68de300c6000c070800b0fe21c4475382932525002e75980e91d46000c0628067011602340058ead1d72003475481f52bf63ad4058871121ca044c47c8eaa8163000c0f68de306ae02c2006c2e103da081c136800300123a9c94981ed1bc6022c756800d00020b8407090131d7e112403c87110f5617ac32e40099d66000c0b58eab03d602c40048001067a03a475182930e221cc4998429383da378c00180e1100601e213ec5591d5d07ae0748ea3035e000c07081ed1bc6018c3f887111d7607ac1ab8eb483d703a475181af03da378c00180e1018a030c0338d951d620d241a981eb1d5200f4401914683d707cc5e4416b81d208dc9e440e98006156441480e90e2207ac7558a4109da05ac75e40e980ce03a40ad8eaf03d63aac19e88c7057607b46f18003092a3a9c949895505d21d2400391cf0ed107ee00180e10a2507ae03380e91002056a0b5c4950f56000c0f68de3084610fc058d2931d4d000e1608eb7000602c425081fb1d7902c61608eb703da378c00182d71d4606bc75982ed01d206a4752809100e206c475e91a50161000e75d82ed05823adc03882a500063aac15d81ed1bc637e403380e903d63ab40b58eb5007e11141ab91470e22023400590e51d7208f424d833d250a0a4c759416b83d63ab40498ebb05da0b0475b8071054a000c75582bb03da378c6fc806301d20f6c0b590fd011a3ae424d928501be3acc16c8ec10e6e000c7558a01030905ae0f58ead01263aec1608eb700e20a9407483e102d610cc94280df1d660b6439b416b8ec607b46f18063054a37e417680031d560aec1608eb709363ae404687270e8a128475e92ab0eea0bac1d880dd03d63ab4074827d1d66117c36483af067a0de411e8ea5001e10840b5445f854a000c75582bb1bf207b46f1806305da0b0475b849b1d720234397880b09463b04173829101ba07ac7568d950c6e182427284ef2cb109f615280031d560aec6fc81ed1bc6018c17682c11d6e126c75c808d0e5e1f9c2508ebd25561dd42518ec105d60ec4365855d1d4e15f49a141eb9d760bb41608eb7054a000c75582bb03da378c6fc8063011607ac49e92b121fa17443b8910b06ae3ad41ed83e1242e4d1c75c827d1d810f860f68de31d76442c1ab8eb50582114475b4357807e1114505429386820a4a176c2ed1d7a122c75d42ed8582084216bc2c110510b5619e806701d2052c14942c19d760a940018eab057607b46f18df9087e12245209352849b018c39441158a4605f2001c2a505c207b46f1800305ba3b0475d8115048b239475b41158582000c1528ebb05aa3ab46fc81ed1bc63afc2248245049a3aa490b81148583000c16e8ec1054a3aec24682d51d5a022c16d8eb3056e033c0378df903da378c21a82451d5207cc4b48eb71d7e37c40f68de300c6019c0d988310fe200dc3e082d6848b00f403c87190ef637aa08ac1f3054a07b46f1800305aa3ab416e8ec1056e0374067806f00ce3ae4308811523d63ad402f803507b60f8475b86270882174c1268d188007000c75d41fb86ae3ac2001c06f054a0b840f68de301d23afc00a844901be0bb41228eb70efa3b040fd84a5093e094c75e8eb9067a0b04596874d26e2000c3da871b05d10bb675f82ed08623ada176c5d1090a07b46f18449054a37e4074877d1d82127c3278eb922961ecc87d877b0f8a26442be8ea703c20ec4b1482ed1d5a0a4483343579c0606c475142a5854a3aba174c43f14150a961528ebe859301c406f802d08650a9627b82a5002a03a42ea85d71d823adc16990f6854b07b46f182a500de01c43a38eab1d6e110475882611d52079c01e80790e221eac872823f017e))) (q (ReplayFast.packedGroup 6 0x58d208ac1c10216065408a481f8a5640f240ec2d90c364822407c67b27611cb60d986cb0e591f1e09a812f26251f062fd8d1881731ffc62780b918761f04407854d0b021fb441386b70d261f1a407c7c10d4e42fc60487ff189e1bac98d86e318920e1c34986b7105e1e84a4b83b88f8302e461d8c51101e1544618853d017230ec3ff8c4f0f82314440785511862204e260966a901f314405c8c3b0b021ffc82f8c4e9017145c22c88168fff1bc43ff47b38a761eca401c551212d1ffe343902b0ffd200620884050b9219fc2d49645246253023ffc7ff188642fc60496050d421afc05c90bf03ba29ec581850509fe3064613813f02463c6c26b844707de37ec13285ce8fff42fc6048b0314f6141460c960509fe309c3f8c3f12c151f9e1bd88c927c91f9637b90868fc714fca6647c7aaaa31223e0c54d18a21a443e086f718a24e4462794e320211f066288c090f821f1c62747c18ab61f023e3cc5129fa2fdc8b3907c8f8340443dfc6310cb9094612882048efb0c2c40d45678812507206bc6892051002e8de800b0ed902e605c88bb0f7d02e637a9551189e035c2b390a70171035eaa88c4f01ae1bd43be8c490a02306460490b9105e1e841da83870dc619c41f047bf8efa4c6c2b38503189d159e6288c270a02306435880b90bee310c30083f1225220943e681ef0ace30c23d8c027206d035e06b8941127e1df437a85430f464cac0e7966881af02e43be931081731ec43be86f50a861e8c05c80d708fe11ec02c80f1255a02ba05cc77d0f461bd434580b90cc11ece01392288f631ec445d8c268f63314434887b1039a06d4581856114f6511c61847b18efa1e8e37a85430b291df637a86590a06313c2a686310efa1bd449f89410ade509c911477da02231423bdc4112611118e05284628eef1bdc903477585b6404c1be436186c2056a3b9c62927ed1dc62d086330bbd1dae664812b164d000eaac846f0006037a3b1c5a50e7e17da3a6d65b0cc11d2607c81e08e8f08dc82d4745851a0812134c26905b70b6c129473b837e0eba39cc62917611cde84783428e6b1304924472f8f9a533c40d4727891212ba38cc0e10cfe586238ac06500c60582384c8410da11bfe3bc86248d9312940e386ff0342024438481a502161c5436487190d1a1a2c17a962501f50c0e18183d28e331bfc91b87088e2b1bfc0d0854d27721b740e3871502e6444238ac6dd070e1534280814d296e43044e047098dfe0684879817302de06949ca8709002e13ec47981408e131bfc0d08173272a1b240d2816f216a1a3434596252cb91bfe29f854527291b2636e81c705be12948d29285012246a40d092dd0a7e4442327c681063a0c6ca8b464d84f216d4838801d027502e607c80b88c9712a42aa8f108c730e7c41a92228c6f10242e746358bf61a4c8834293893a0a4a313c01d005e04f2308c133025a4c4a307c33325191816b1580828bdb1c242f68123025629e22f6cab1024230922f5d5770d6d179e241853d08e611f22f0c2e909124bd22e6c1a100aa067a2c7c05b00ae068a2afd0ab26e1157606180cd03bd15660878a148a4745a4aca837c8a43042c0be4519821606d40be45138d864bb227bc68d062e1a12258c63d092f1a9c37586e08927154493885188567189423b82b2892311b48d8445f8b660382211c28703d11086b249184881f151c92243e18dea40a21dfc6f513650d6e907805f23650d4e1119480869718f437043498dd60bcc32542edabc64254917840f298d0baea6d908b28f90b5e320919e85ab0c5c19c42b988260f2213ec2b905aa1a4c6a6870d05aa1a4c6a6827d0d2a320c8598d4b0d2a0b5464182b9075a278c441827d0d1e18b45e286eb238e51d216ac2b904fa1db215cc27d0d221a4c6af8695191a0ae4162c42d28f10ae634882c5186a0ae46ad86931abe341430089cb04162f3c31489431ac50b163488695191a590c348868f13ea1a5464686931abe27e418882c1049e0d9cae7955e858316b421785ee85731a4434a8c8d0d2642cc6af427d8d261a54348868f04fa27d46468d5f13f218ec6b182b90d12168c9df930900be093c10c96092b990ae6348948c854b10b49ad42a38442590a13ec64304f90a4e1ee847284fb1a4c6a686930d2a418464342798062007c09d42778246049c57e4257848a2ce40908c1e848b048c0938afa847f025403782dd2929084604a849d253507ee0da965483e71be492a41ed8a7a474a0f5c2a30ee60c9a0f2d4df076505ae14395aa82270a1c31240e9806a16cc14680e188da189205dc22d02720ce2058c03520321004b22407b8d8611ea033c5490152104c240400f8d5e0d6a006c225277d002e16f92a08013013c8e140038aea48ea000cea70002000c07c8eaf057a3acc15c8ead057e3b0415d8eab017e07b46f180091b7a1c42004c00301f23abc0048eb700020aec7558a271a1d002600082bd1d660ae475682bf1d820aec7558951204d00060008ebb017609e475b400180023aac004800301c207b46f180631d623a9c1a58257077e03e475492d71d5e002c006803706ea003c4268eb7144e1c446de8dfc806f0c4c19c400f801a00240008eab0016000c0f68de31d4e03e47578eb106960efc96b82571d5203840318375109a409c6fe400d80120004755800303da378c75380f91d62) (q (ReplayFast.packedGroup 6 0x4d742d585b88aa71744038806f0be618c4895880b20064e9c2a690110c52154a405d12b00de01c42f98631273a400c9d38a1f0a9a40423cec20713a517e631489b88b7328cc3148a18877316047e783b88aa701c40378a39200a28ba083d24b1f2e4a5a06ac0d5020e262443b410781aa23840838894857714044414107820e26744414107857657d4036806f101e041c06a88c710c10aee2be886b01aa034c062807100de01b4035884303c221947a28f8b1ef638b434a901b0682492c417849503621e847a783b8820f03543ce88e110d6041c28083230472132c038806f00da225499085530a9a0aec34886950d26226c432888d06b257d436e85f885771adc41288230f9a1f6480f82bb113624b443e84b50b0b07bc1f7880a8aa701c4036883309f24e9c43284b309821a5418689d3203621f4103882529ae206c1f785b9140d0aee037806d21824fac1c3835910c9041e06a88e1288a225206ac0d50f3a008c00b8989028214042c240d58f3a21ac06a80d300de262472b8f7b26c20aec083855313ba21244ab83af12f52126037806d06b257b41c38997139d154e2a9897912ad154e425806d00d64d840378f7b086a406c416882f0fde1e8442484950a0224b444189c30aa63d147168587068203ac12683b89093406c41687ef0a02160444141079cae041c15d938b023a1e7428092e51105134634683130d09041e2a682bb1cae4e2c08e806d26c201bc7bd8071274e20cc08386a709f212cc26887d3105a406c35c85d70bea2592419c07100de01b44079260820f01ac72b879d00da14044418e2d05764e2c08e92350b0e03ac7a281b126c212540378f7b01aa034c1d78f87058e0d0441988490d7243b441287cd020d0aee72b938b023a01b4035936100de3dec4c4868d0f3a10d4470886b01aa034c4eb9043066235a44418f451c5a28f42a6849503624e9c15d88c7297e25c41d783411f0d0aee429806f00da12cc40784d112e21f541a087a1077257c4126c2bb049928f69c5811d1f22160427587eb0fd24d7c3e6901f12e24b6c9f589ed125a28f26b4c6f51312395c9c58023002e35a409e4e5b8a02078272bc0d3018a07844cec5010f39262627e879d91c221ac037806d029a52dc4c48f7b1e8a1e744a98341252d265e2ed890c93132384a5b886b01a603140f0814d0f3a26244a9479d80de01b41ac95f5070e0534038806f076a1e7441395bd0d6e1a4c4d84989829a4a5ca5a8387237a27024c0c69523b525ee1c68f8691c34dfc28280d501a64d641d7886b26b201c4037814d12a627041c686f111c21afc34f8fe313610496a8d812492f31aa49af48e180de01b47a9486b90d626743758979131218b495688e092f325e4038806b1e5522b69be867f249121ae72b886b110622b42a68551244a2602456c9790a0a265c926888290d722b44bc8505132e1a44038806b09fa1adc435897b104a048c3e684d71cb30fbc22b4e578a0225e272ac28d0705394e02e95229ca30a1c92983810cee1a0418c81c70d8e1b5c9084e4d89764072725c37b0d09145628a8e9f276a403a724cd130c562eb228ad3690a2a3a5231cc3ad10690e7e31c839f092d391e1d3834a9be300c40118df1231e590a722c6c10cb1390e04894249c831b041e94e3f9ab215446b54e35a77e1062714c087011a3b3a713d01909c5389647795cc9c471a14710c4c9098e00d257ec67f15f9387e089849f242138762d2941e9c330aa4b284e1788a2485a142c5b3050a188270ac09327ad384e34591aa9c23406c810947c9c1f06c47a5414582ee15d40a24e0d9ff257bc7e54147828e574a705c48d28a138269f2926c9c0719fc30f4dff8dc20e843714dfd8b56227a464c3fd119137e637a85431bef198423f80f31bd937d637592b89be70a1c9634df186ce42a22f8c67d0d0217c26f6c47f1fa211ea6f5d54b2ab9379e14285b32b813796208941c840b16cc1024de38d2e154436847378e6e0ed26ded0b1186136561b68f0c9a1f4b4496d4c87a5b6423450845778d4e0f6c2bb8432964f2c9c4124c51831a0af43afcf3921e21d7a627c3bb293a1e6c624c66726f1310e9389092987755e401a85b3262d30c63f5879b076a3e5c2c04c27801a3302612c3b5225e44a242fc6a310be2d140908c2a8237055c08d4c19995e18046654c098c5202e2556c215044600d212bc257155a04ac5394bf7830e1d4c3a7907320fe428a596cb370c022d7a593c7cd25b52c0e1da879b0f3a42c4413922c96032c04b318123024230a2580cab514a604ac53e4afd82364c4a55bcf1b2bf23d2a53dcaa30c522a9a52ac62919e9290666186331989289e3a087ef02c611242c34a15825650f2161c2c705863eea4b3c16512cd284e31e96788aef15dc94a4a01a90635824fac6291a951dc634b87708a2b10f428a42998d160a6205bc48d016d278e0a4942a804b16dc01240b3887a02ca4e5c449142526d62448dfe86971bac1a542c18d560b024c8c5472ac507e60fc962c92d3038cb184955807258f24a8c6ab2c11233601688cc928714ec9144519831e14624a0c0872c5d087e1d4821e927f1274ad2493d894a4eca48cc313293123e62a392cc91cb52f4a4248db803643aa466c0192971232629e9590918f1a34ac948998dd6541a420c09f285d20c644c82709053016c84e41a98352) (ReplayFast.packedGroup 6 0x49428081e1110603540a58553000a223434986b71046407c358824d00de01b4003811d268a21f400b837504720c648bf836311360e1c6f14017800a0c4c35d8338800f0934092800509fa21dc06a814b0aa6223434986b7104a1f3406992db288a21f4430892d02e60d9c189926c800b049428081611106034c06281e1016a052c12681250aa601c403584fd000a38cc71d85d7139e53ec093893911e6259434a94d72496279c2a69224800b058406980c503c201e40a6807102ba005c00287590eb61eac3898955000e3e8c7ce8ed926e211dc7d44007824a13f406a814d00e2008c5058007007a0184789860f1ee50186244841e802f01e40ae812509fa21ac06980c503c202d40a5814d00e201ac0308023002e0c8c0a08b03189e51147898f17035e0b1cb26884b09121ca2002c07902ba049427e80d3018a078405a80d5029a008c11d820f002600140f385e11e2e183c7ba420f816a034c06281e102c2049427e807902ba08ec06a8023041e0aec3078f17091217e412142bb9eea122412185d71ef1090e09284fd0296154c0a690f91302273a107c20f016908ee06a807100463c4c3078f7303ce083e01e823b254d0586092807100d6396205ac079029a034c062807100de01ac19f81e11efe38ac0ae8f071f0202d47be803f07aa178205ac0d3018a0784037806b1c5601c47bf814b01aa053401184e12b763e0c30783231ede00f44e592910bc21c4c2fd80130eb6084a03cc06f00da01e409280d3018a396c7a04079857602d405f820f0aa605840a586b101aa0534174882d0e82057c08e803b00f21c448728243067a0dd401b8221045223ec3168a0e85d3154c0a5812501a603140368023002e406c4b284fd0a0223cc4e781e1028224e40938efc8577083c0b0814b01aa053406980c500e201b419f81e11e8e4ef47a182611e7e079c15d901b21f10aee89a886a841f049406980c500da01ac72d8e0682c3052c34986b7105a1d040a680d3018a01c4036815f02c200ec1078f4703c216342be82e8841f052c34986b7105a1d040af81610076053406980c500da175c10781e10afa3d6c07584892311083e0368f4a8297049427e8553024a083c15d889501a60314038806f00d6052c19f81e1101e05747198e2b0bae57e219fc50102490ba67aa8f5709164fca15dc5050249083e2828a288297049415d824d024a035406980c50046005c2be81e10a0a275c0a585870fd61f3496d89ed125a4d140b9860f02820cbcb21926c8297034c062857d03c203540a6807100de01ac011801702963dfc7838e2b0c1e05047b78323007a0ba42f0871300261d6c107823b8c5a084a0a5c1250a0a214c44a80d3018a15f40f0886b01aa0534038806d00d6008c00b833f1c663d1c789860f02823dcc1918367007a25c4505823b02960d0438984870eb6122c953829d07710cfe092850510a6034c062857d03c203540a6806b0046005c24485d71e36183c0a0836712e208ec19f8f791c7600f4243433f824a14144b8889501a603140f0806d02963d2a126c1250aa6034c062807100de008c00b81d90a0a13f409e833f049a28a444a89d702463c1c2fc8f12849b04942808883067e21ac27e8553029a018412684d10d26527435b8825105a20bc3a887ef0f4248142c085870bb30ed424580ed057a06cc39244d1911a048c4e7424d824a1404441833f10d6008c00b84fd027a034c06281d9029a01c4037806d00d63bf46fd8f071e26093491a85810b0e125407584d1277a1bec8f7949d0d2a0902268c6930bae1adc997882510322082126c0d3018a0764038812510d6008c00b84fd027a3c4c0378f0700da3bf4126855301aa273c2eb8367265e0d044ab424d824a1404435833f09fa14142a980d500de01b49908375047209344e7887712421a4caef938d1605093606980c503b201c40928501110621ac19f8023002e13f409e93211e2601bc783806b1bf601b477e8553029a51a491a8939108e16042c3869303621254075824d29390cfe09284fd0a0a22cc467833f11424c84a22433f824a141446784fd01aa1404441855311861a4c42a924b0d6e20b43f78587091615349d38823108a008c00b813d01a603140ec814d00e201bc0308367114e206c0a5833f02ba03ac7838f1304761ca219fc8a7203e034c06281d910d601c4037806b1c6638ac2ed85d906820cfca3e8e3d1c5e1c1446a86db0966134240dc0d3018a0764407c07100de01b49b646bb84520884443862d10b517e62eb8f1a8b73047401b412581aa053443580d3004604941b3837112a626f42dc9297296a0e1c4e0939f125a05f22dcc0d5029a04941b8868d0aa626c42dc85f907c2143a2fac68309c516e606a814d06e20d9c4a9814d137a21ac35389c10bee0e344d585fb265d04962a9814d136221c448e81250b7217d409088b10bf241bc11c45f989f605344de86930d6e20b43f7807100da220c25c8d9909f117d606a814d0aa626c409289bd10d61a4c35b882f0f4220948588375123a01bc0368329061617d411c9383076917d627d85b9829a04944de891d10e23ecc4d0412581aa2474438814d00e201b435d93a109fe254c4d09531024e1e1c3e992db134a140c26081248aa70534038806f0aa616e4a5b956b0d3e26ac2fa85ab0bf1202e110921c8b73154c28286ab2006)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd8a621ca1f0cfe093c215842d002a49d4ab6887d11aa01fc136805f08ad30eeab48c048857191421585f297cf304c3008c36979330743008c4681a70d9c0694b1ba8c202e257eccd30c0232c2556c121144d29ee67c86011a7929565688601155528f665d860119c11dce3b983e494730af482a816289a7049c35b94c3222a20942e0866d09a528ce2458f0e945f04c401a4a2989960c8c992944491b70e1c74443e5a4162e72069d043044e0a8c3468319002a1ab4127835f11b6034c46183e52b79284e1888365142604241af4a1f849e53c250cc84b1239284e42395fc941f34dc620946916b11e468f0956f27da017c3c84a0b86de5674189904f042e089caff868d0ab221c445986110b5604c450348718ab23ff2261c4c311650c0e37c80e50626413c1b7905902f221c40eb8302940f0c4c827836f044e4164ace8a03821604f24f6c46b00f5279e318820705d527760e3926c93af18ec92d497b8aa20c34aec883712f620ea4e8c62d1769273ea5a8cb29383270468b49cb937a31aa4e1c0ad0a9606824e0c6291a3d26f63148c6e9373154401049b18df207541e849ab8a86474a268c54b09a1269618c81c106fd2686a368362933b1bac330484d8c7a118c42649978612197a2b6c62d175d118e2b68462931318b452c41078dd6384c083422d8d4e15cc371421b897222ca035c4e300d612fc25e822d043600d24c0c0c905ba020c136480b8626202a4bdd0b10b7e0c9a4bcc62b14b125c6a4891e092cb092c9a84957838613e2409c26f04d61b9e07b8082879f06f49874373837e51ca083c107073a50fc3738373079d1ffe37d95008dcf041c373850e8c4f189c19c439f91320e7a174c2e9182902d62b280b48aa70af4a2843dd85f64782083c10719e218b42a98ba6820f0f740838cb323c61c2e3148cb687bb041c65c870b17fa0f74a348b1a8e17041c65c8cb30dd61a3481586c70a7a32bc58d834505462a2c62a901b0e160262083c957020e15a437587ff0ae614f450988128fff1a1c375902b12ca18a4a7e91e314f61ffc6808a0318dd259634e8d07207233f496d87cd1861255e8208106800b00147134953800a385249cc0051c8524b60028e209243001457e491d800a389247dc005187520a6002882891f300146ff48f3800a2ab2470c0051c110f3e00283ce8017001400547c7800a1f1a001c00500051d36002874c9003001440047e7800a1f9a46ac00522c11bfe00286fe8c9f001432742d5800a0b52108c005042115660028558919f001499348c3800a4c4a459c0052ac91846002861089ef001427b42d7800a0b5a1cfc005073d22c60028bc88163001405848a7800a5a0a450c0052d01226e0029588912b0014b3f488d800a48ba1dec0050779221e002945491070014b33487d800a58fa43bc005295921c6002961490d7001491143a1800a0e82176c00505d9219600295b890c30014abf485b800a562a42ac0052b35214e0029528873300141cc4317800a0c5a425c0052af1212600288f8908f0014aaf4845800a4f92421c00528ad20ce002925090430014986481b800a456a40cc0052509203e00292988fdb001495147b1800a45523bcc00523ed1db6002921e8eb700148c74759800a469217ac00505e91ce6002903a81bf001406f4035800a00d21dcc0052031041e08387391a2a0f74316862917660cfc1dc4739800a041c35383f311321bac39c83dd0c5a18a41dc863d25860d2c1d580df0cbe0c042b8cae328d22dba1eec0050d4e0fcc44c86eb205652f42a586770ce656a42b880df0146361423f83dd08e610641a5919d06f2394a39ccc150d773ecc55141078dd61a34363853d0ad21a9c08386bb02d2093235dc5690d4e1a3437586c70a7a041c35d862d083e0d2c1c383a7252e2e0a35dc6a70d1a1bac363853d020e03940b486bb0e721f343148d01013229ea39cc00511321bac3f5882520364c643ac854d0af216048aa8d090c86197a35dc6290e71041e68a8d0719fa041c2a6858118861fb40b2882715de1aea3acc6eb26364ca463641078dd64c6c9948d1118d61a4c08347398dd64eec0b48b328ad3001439486a7113215a48de876d07e61e8c1d5863d23ee1ec2394c68d07c11bee095812314dd1b6e0929210829b18f42b280d5029a45cc33d919d06f2585a35dd01b18d5118e00292f30dd615bc8aa865f0c7a118c911460fa3c618ac3ff45f9a9fa31aa2fac62d16dd17863158d1c8bb734542c6c62d1765154e19f8a5489a302b4ab381a308b23352210ce49083f18b439c43b981722ccca348d1c867f1bac31e945a85d340e4a2242bb8a962742126c6291a3905a631e8168848700142d2846d0c4a0a34121835b1c41090e002846d0b4a1894146823920c61054201967e8477104c0744239800a58640bd924908da0de437f8623234a027c9db422f850e4fd4089420f98e654545da4161894a45da0a6c5390aca19fc33c852f0c2e0352074c0052c3205ec074414b8d0a0496002877881ab159493e40d3800a2f9a062c005042e557c2d88e22816b465c338905702f605e42104079800a04ccabe4071800a02b48f082f10602152c51581a31c8655bc233849d006e009a037c3d507e901b61179580800b42fc002406b8bea0ce2030d04526ad008e29d926a802f1b0c32f4007840e483a002c0d3018a) (ReplayFast.packedGroup 6 0x47242bd86a9075a15bc371407d80fa13ec06244d399c233045498c052022431c2a687e3199501f6062850100fa0e5c2698a0d018a287c349855a943f01f41cb84d3141a03146bd86910ab71bd42ad8660941b336c2ff8cb289a7180403e85fb1a361a4467980c50dea28342a284d323a6305a269c07d0c0217ec2698aa4941b180403e85fb19e62cc4a348c17054615b24ffc6f528f644246fc40c5918a031249dc62b1aed231637580150eb718e4321c8990af7235433042e5a0e255d2171c62d0c522f7a062c57b05ca0b8c2ff8d0709fa03122f8d1110cb1176646a826c85cb031417185ff0af60b9427e8d168aab1adc41787a1105a1fbc2c085870bb25272172c0c50aaa0b8c2ff857b09fa0b922aac0c505c617fc2bd839709fa32ca25bc2fb0ff90b964d68643154503162bd8015063203146b68d2d15820b9461b868d06ce410cace82a30be2089c10b811d116e247446285551a950b967d98d2c818b0c6417186930af600540628ad11a7a3ecc35b8c47104a1a341b39043054617c43e68227042e22dc5af8099123a15546ad40c5818a0b8c34985ff0af60e5c00a84b705ca17c4925854d0aa2489461745f186321a341b390432b3a0a8c11382170eb6047c2d8891c85cb0b9418c833d0be21adc9258825105a155c3e687410fde161c49d83672b3a047445b815f02c6135c07e815121b20d5a49dc9350c8517c618c801514ee1a341b390430546401c1138217116e2ae42aa891c896f0c6435b882d105e1fbc3d085f1096e0ed450883871d12348a25bcfb3288a04744ff84b7157117c651482e5939a190c55740c586321abc17186930af60e5c00a8ce119820b94602868d06ce410c1518227042e401c48e8ccb0aaa22dc062811e8aab0c64357817b02ae0e0c1af906d29a90b9654990c728d21adc6658b21104624ec74442e385c61a2c2bd807d063235ec6b3839719b6061400a86af15960b948508c41105a0d9c821959d2c0e1d0410b811d026207740b188b10c86111c7c442e5872e01f466d8185214220b441787ef0f420ed450883871aaa3a245ac8aad0c850b8e2bd807d1af6359c1cb8d370be231041b3959d054604745ec8cdb0d2228340c28acb214248d4a4e924b105a161c17282e30aae155451387248be33ecc565457b80fa17ec2bd8a3d09fa17c22bdc5fb00fa15ec56185f1143e13f46974a1f8bf601f434884d3145d15ee2f886010bf601f450f84fd030a190c5588a4f14f20a8c2bd4a4fa8d2293c316862914c62bf45694a1f8be217ec1cb807d143e13f46614a1f80fa17ec1cb8a950bf60e5c03e8fb3143d24ee912901f070e24ea51ecad51a863ecc51e4afd85f60a1c9814a9b8c5a2e7a51ecc4d054618b45f14a2f98720a8c3168bd2943f18b460382a3173d17c603e85fb0c020e5c65a8d090be2346a509c2e127dd24f6143838706f91ece00a85ee8c87428441687410e2a20bc3d087ef0d2216042c3949d076a155c2aa80ed071e1c922f8d0a1105e1e8441687ef0d2216043168587293a0ed42aa838f29fd17be3d88660872f0e5c9fe457b8c5a298a2b0c4b909f113d668b85ff1af513ce32284310bdd0bd637b86310c8a191c48682f501be0e1c88943a3818e032c2bd43698c7619620cec19d0cb90b1614182ac83cb0e8c1d280de833b59cc23040d3827228ba03ec6ad002a093c4a8807d06d20c14509943904d60674028884b046a0d7c2d784f3143e59d4720918a80fb093c356874b0d620b1403e80d303ca2f9c27a86310c862f24808854d0f66143a27ac2c501a601f40f28be70d5a093c3a585f10be6158427a87b3a6362f24850882d0fde1ecc5088c2f0c02304227ac4f52aaa2f222b0c2c52a3a0796162807d01a6093c00a8b2517921a448508823203e079431886450d9e0e1c18c93ef2bba056446a41e58d5a093c2f984310be213c41b183a50dea005443e407daaaa0c8c03e81e528f60c8c03e81e5058a1bf451e86910c6240442a685611832431c27d8913995a180466045618c8e191437a85390ac216543308307127107961628a3d0d5a093c3a586b115fa07942f885f309ea143c2788363070e43042a887b318311bf65498601151507961628afd2142208c80f86b10c6240449c7854d18322a6c287407d858a01f437e81e5214220bc3d086f512260e1ca7c4913849e17c42f984310dea0054aee815910fb235432d46fd80fa0b1412786ad002a18c432281e5121a0e1c9f788d502b24d8a0f2ca5509f63ecc53d407d8d5a093c03e85f10be61bf4850882f0f4213c41b1838703c913d62a684f512251bf61628a55049e01f42f985f10d5a1d2c2788363070e2c0c0908b2d0cba0bec08f407d858a093c4a886ad0d62005431886450c8e1bf44868387063257740ab815901be2354279850f0d1622cc03e826d10520ae2279c67f09e656f237ec2c5049e21f437e893d188613b4aee4c4394aa0e1c581811d024227fc59646fd849e13a437e487d858a29547d98a7b063212e434586470c8a093c4a886ad002a475c93a956d10fa151c06f88d500fa10ac1368b1b9052138a54dc24f0d5a1d2c3d9442b80be5322162c6ad049e1d2c21682c508561bf431886430c8e034c621854d1962404458d84fd0a02153462a8cc919b22a6c09392e4996315ac2ba893c98ab005406f88d5010209b427682072ab6)) (q (ReplayFast.packedGroup 6 0x26dc6858555196d0ba60a980bb041e13d421041538176083c27a801502a60ba42b7c2290a3321842e5868104650ba605d820f05d213d603e83bf914a088417d901305eb254415a415385ea083c17485470822498c2e7813102a50bd6a8e80bb002a002e37a89ff28f61984324830711aa15bc00587a2841f0bd410780bb077e305c2fd8c151bca0bd4a9283bf841e146427a89490a920bec3459237077d146610784f51bca0bd405d807d1396146405d87c11a25146603e8107223a17cc2fd8b2f061a577c55144f591ea146434984f491eb0bd4210451985ea02ec27942f5841e02ec17a86010bfe31046f285ff0a310bd605d88f505ea17fc300807d0d6217dc64c86950d6e209485885ff0c0201f464c82fb280a478247ac20f05ea02ec6f285ff0c0201f464c8b590d2a0c34aef8aca85eb0ba405d82f50d2a13d6107841124c6047454a42f58bfe24ea174c5ff0c0202ec47a420f841e0bd427a82e8929342d417d967289eb1ac42fb80bb00fa041ca1c89490bf631ac27a94b51419252668c85f38c523442174c2f5041e01f41748c67255a1bac37b894919f10ba617a820f017601f43588a290bf60bec2f982e8937b04ac842420f85ea17fc30080bb041e273c4de95d71881273e2ff86012bae34da4dec6b10bee17fc30080bb00fa326434a86b7104a42c4a2294db023a081c038420f85ea02ec03e86b1041e0bec2f9c2252136404c13590bd06e90bd617a952505ea17cc08f85450dea485421045f385ea17cc17a89cf00fa26f217ac5ff017614642ff860101762cb437a82f50a8a485447a42f585ea17fc05d8ad285eb17fc05d807d16620bd2596c5ff017601f4569811f165a2cc634a93d302562bb43158b60965b047c17a4ad395a618ac69f4a7b8dea0054a3d86610c92233c2b788d4927701f449d4a0f98de18ac5c149cfa786521c09585f2937b51a4584493b994218ac5c648f592762f6228cc0b90c562de217ad4691625083e2ff8601141d02ee17a8519041e0c4c05d801504424c1c10d43bf8a92005405691e106a6085442d840109050bd628c800d077e01f44e589bd085e18a42df82f48a3323d44e74303862641ac1b7904f0606567428c905886070c1418186450cb9273e1df8420885f041c4e78d168717406c41787a1105a1fbc34a83b507120e2ca4e83e58b0e12ac25482e6877f083c34583bf07c90aae155865c87cb0f94217822107ca10bc1078015260e0c4c05d821b8d16086a4a8c04d04d9117622e8f331d0a110c748442f87ca26f453d943707ca088c10a820f05f6555403e86b106ea2cb4217895104b2561473d84411fdd2cb625c86ab0d160054422846123ae435406392d7114257dc888856094f70bec03e86b114ab0ad41ba804d04e50f961f288f58ef6083a1f2c9bd2aaa180403e8b2511ea0f94a5a862b1afd23d647a8b9c94170a744e949bda866083a489cc2b13a63202107c20f212a00549df930900be168c34486ab0f7f156c44346fd8c5602e22f9ccf50c562e9a17ac9d30171092e20184731bf1083eaaa82f50d1a083c358801504420bec15a804d04da092c189803700aa156423086fc85eb0bd453d8bc914aa17cc03e83d1193d17ce03e860118e60f4634a830d25d10bd610783d10be60bd4a1c94b512250bd62f982fb28720bd460287bf1c210bd6a5a82f48be701f417d86910d622fcc5428c79024e530c10382b5009a09cca1c837487a3083c30083d10be650e44a4d4b5195917ce1e886b105f650e42f98e110c621bf632d86f50a1d17ce37e8c3b024e17ca1e8c60100fa26f217ad0a1104a42c44d38b2113a6081c8f0420f841e0f44a62420f841e00541e88a0b1659083e17a8bc9298a01f4300820e85eb0bd44a483d1165925261c3894912190f46300841e85eb0f4420f82f516590f4630083d1165b01f459294b507c90f4630082f5a9da01f4592830d0dee0c143488015222a4c941e881cb05ea496a592cb8b0c56326a2f9c30d224110c632284310be52c6e12c826506bd2c0e37592ac8af700542bd4ad3974e17fc5de4ac3821a04f2462c0a508fd01f6462807c8eb71bac3ad4ab1a84e037a556c34d04e52a5680085ce944f08a4b214a198d5e1a2400a920f2366193c84a8319116116a684a822b006914062d385a901a503162018a1880fb0314280807c89e734643158bae82a7101434480150b9219fc33c8b1a80fb031437a92ad018a01f435885f709e6425437a801528f619846fc95c713fe0c1c24f8a27241e0b5c130815303ca570a279d30908064efc37a866122060da4984805f0d5e168c2798689002a214c8188df894c704bcb22464f8d121694aba40c580fa193c06242cd851e0b34a094a4f911a172250fd0c5099d193e204946f0c6e46ccae3941d0e7e169c51e8a2f102e0054176867f0c9e1a24527927521fe287a527d05109d205c251ec47d0bce120c24f8ac4945f02bc88195a694532cc46799469182d289e00a87e290672164315912c8fc700d4446855b880617221aec0150b9e100c41940c5818a1ac403e85f7002a143c20284110a8e498c35785cf0b9246ccae8805b20a6081c2d4888d01a6055c93a854d0fc60d741c390c10ab6405cad94a1f8d5e4aca3f1c1570d5e0d7492d957b0eb1156e67385ff19750316358807d0b46501c287407d802a031437a807d0d52) (q (ReplayFast.packedGroup 6 0x1a8c1ee8b211526026466586eb03d91a8e05d86950d6620948588a932a6230122dcc2fb0d450e2e2dc952d0b720e2c47b89330c52088434a8b3d006e047439d49338b72513247bc38b044216e4a26901b10c320bc3d089708b730e2c2dc88610c5252d4aa4868d126521863b985b9833a13f41df442f8b7206321c5c8612a5a21843b984fd0c5210bca7680bb0d2a1acc411878b061a587427d862b11ee0e2c5e8486181761a54359882f0f4220948588861289a18a461194db2112081c4b8932490c302ec34a86b3105e1e8441290b10d620dd4345886109fa18a42a3898d25fa27769d48c46931b12e4a6d9089040e047417c82b901060eec170827290c302ec4c688610d2a1acc41290b10c5230149708b20931b02ec27e84b90d2a1acc41290b12462277410382150c5230144c694a1023a24ec4ffc4fb10b5277635889cf85f629524c8c2fb13210f7611083dc938f34e4a988acc8fff2fcc7d98a848a334be428c46fb8df61ffc57b49bb820e33e24dbc62b14ad21863148a92846708cc43049a5845218da4c8c2ad056a404cb0d46e581721b944e993c3040e04749d74501909e0a6c28093ae85db00a41764965874a2692231c56508c5220e065888292a3041c68b455b8b4e156a4a4c0891c5124ee25e899092330de48f448b7862222da15fc2bf1c15229e04788a6843f036410f40038982000a489c69512b52256a1f889490030a6c400488381a2220a43bd43f10ed02c60b780b091eb18ac42c46e581761b9435c48e980ba468a420c0ab06a51c060b78846833b067411083dd033a088401b95ff06260394151868d0d62210412582fb2aaa0f8415a80ab0e010be605282f88e031aac09e85590216042493695a30e01228609e80310216591c4ee88a090830674110803706260394983880f8272086a0ffc72303fd0cbe341832f101d13ce3b6819e833b4bac0ce836701ca2102181c38d1fcd0676279836f060a41ac88c81b920860c4c48c9059140e393418181db01ea067413844f38e52047c3b984f32a2521c695f84c111652106821883586221ab41b3824f06be1a340ab927b108d0a4e828829309f1203e4c8831501a60ae418b43a987560ea440744d187de13423e0c6331c211cee35b949d104a0b843a894f5056906fe0df83b88daf2b44542838d152506fe141896482ef10342e7410f837e1b5a05dc0bb09fa05dc087873b2ade0bec95693030cba3f9437591688e7702ec087817727da0ff403e95552ade50e42a5801505f647847f282150e7623ca308c61110e11cee018801b10ca4b5c39d41c5838a070c37147b38af244fa39dc03100360bb40b7832111c20e0c0dc82a903411a8eb289013055919160b788f285ab029c1a9410f82ee02ec03e8015021e032406380cb0f6650e436186eb075e2104052848308fe0ff44508472821f01f408780db01ba05dc05d889928720ebc17d92ad1fca1b0c23d847f07fa102c322801504420b5418b813d02160dfa322c17705f61974322807d01b6037444c9439075e1ac400a887720263862087c1770176159c581817705f602ec32e92ad0d861b0400a86a3114a08848b482d9056a037c0558313006e04f4ad1810b0062043c702846108f6115413646a3827e01f405d8177217e1ac41ba82fb0cba18c495686c32852077400a87c1040e0854111873b0d451f0609f807d017605dc85f86b106ea0beca1481dd04e63c347b88455264a17047c4473b921a40441c3854d05da009c8b780348d47244c3518f0c869305e41a485330d06568a1a4c1790a690bb6018801b10ee210c13f817501bd05de0bb84fd01750b8e1ba883082ef05dc05d82e311321bac00a82ed212a0d241478ab106420eac0ba83848e5b1bacb29886b092d179e31b84090e7e198488185a70bcd0b8e171872d02ee1bac89b8a7a8e5b047c171c4d302ee1bac00a8661113223541d582e327d11c3e1d5883489a7544ca79952c85c70b340fa824a841f19fc531888c82ef05dc3448b7b041d05de0bb80bb0a0e1cb20bbc17705c6083c396873b00fa05dc88e80250dea51ec39486310e1e134a39dd311060a15344e389b08e5b047c107470f804a52d459245f380fa327c2fd8ca4841f05dc05d820f0be60b8e17185fb29890b8e1718d7a841f42fc03e8177017617cc107462782f652ea2f9c01505da18dc20480310af728f402b8a2e8ac71a2491b44f58be6089c10b857a82ef13d4ae486f502ee0054a3d86610c8a23542b188ce8be70cd419d8133062d15ee03c8317066d13d608f8176841f13d43b9417782ee4bac107951289eb52d4174420f82ee01f410784f386260ba480d95c9104a20bc3a887a1076a0e1c1be837f24120594387803686bb1264396420f841e1dca174c2e9171618a45c742e98c5618b464d42a58626410c152873b20b10a96189904324120df2107c17701760054835836f21060c140dc9043042e089c50385070772076c040820e84970c54313420f84e20c4c0ce4177817651bc05d84fd2a5a53b40bb89d3041e16fca69420f82ee447ca76417780fa53cc588862d15bd054e35582a48177083c34680bb09ea2dec17480bb041e13d40a986f513fe51ec3248229205e15ec2e5835d049605dc33f961682a7083c1748153017613d427986930452172c34090250be618ac47488e7175615545ca45f39376) (ReplayFast.packedGroup 6 0x75c13483d30d5e0c4427d88b70ade00c4262835f1182093cac6426983ae1ffc37c836f0d1a26cc35783112bfa15bc12a835e83af0dbc3ff83050df20f4c0e781d701ca09a411084fb140e0b5c92d426981ca0cd433e868306761be41e9826923062304346827300b60cc410b84c30bca09c23ffd39106de1bdc287868d270256723f0d39b1f5d1f062d584c3a896130c01a4797a42e4d1c92b473b8b560a62383d6750e0d0cde39d8e4e862f0c5c19b44818a8e12023b9c7730baa175c7f947739f86174c7e647439f2a57bc7bd473b9f8610fc7e3472d8c42188c04a81248e0f441419d46e580ba2b0a18ac05d083109a619a831504d118d68d1833a8c270c4c01b945900ba280a2dcc62b14cd145601d80390001117622e851484d309a41e645198a3216e422484431ce916e673e84451fd9167e944808302720cea26dc68d01ca0c4cace84db0d0216b42d7833781a60cda2b7c335066e016c81945199fee39ec2238fea89b7136c342450191d20cea269c74302c5083e14d8411041d13463cb86b488e711cc9d7449788c63cda239c29b0822151cad6848300ae0014b3e80af019611cc832442f820e307217ac2fb049e0bd216ec2dd0dc10f9696d81ef023a13421eec093011e1f84158438b896a54ca0cec865033a00d21c4c0eb00ed0d1e2c08967030d0d0e2088022858b00cc17d88f305890cbea4985f685d3168c14c4233a07a009a104c135025e22320cec16f06e6238204cd3ed10aa55ba005c0bb0016026463086b9105e1e84358819d04122e3c11983bb05c20ba411493ef03ba0a747bc42e980160264543823301761ac41ba80b91f263ecc0ee84fb18f908ce24b819c8413089400687c10b71067600582e90176002c04c8c610d7220bc3d0882d0fde25ac4b6829104122c5499783bb04661a340ce8ca10d260cbc1f08c92865f0af42c0855503660f92119c09900162a1c05d82fb0d7220b43a086b106ea02e4090812902c6081c039827284130bec1c5800b0132318454380b9041250a4649420981761ae441787a1105a1fbc7d983b518fa0e1c2cf8ca9142232244249076813302641048233065e425437a854325e6571c6fc93ef28f6156c89b8307093e00d406f814508e50cbe00582e9046750a4104c6b10466082411489a50a02143a104c32f04110d061ba8f92865f02ec35c800b04660cbc0ce87c1052202ec416882f0fde1e84314895d12be323c2c0932f0b0e06cc51983ba865f06743e08f1c8467026405d86b106ea23d204cc00b01320cbc1a082290b961a044b782328683002c174832f87ba0262135cc7718f632046f18c74813302641a080990413002c1744099801602ec3588099041213ec13542098d620264104826b8c521ffc63c420985f64b3c16a86b101321a2c2cf820909fa273c10382150c522fcca32885b061600c426142098d62026435c8823203e16e4103862917e6327c6478c9928ca5534185855111ca3212021c2bd2199002e1048729008609ac005820901761a54359882f0f4207741da838727d24e7c83381bd0c2509ae02190230411002e104804301761a5400586b3104a1f3454b8ba104d62c8c1978cc50246135c1f7862d205e3372197c043041223dc3b9426b8412002c02189950ade1dca104c04301761a5400586b3104a42c405c908904121b945594209a7a20824a6e8341138d08265329531177d010e005804304d60824197822105f60ad496780bb0d2a1acc41787a1296a0ed41c383431a8e2d9c56c81230e750d0e052872c865f08240ce822104d6010c17d92cf0d2a002ca5884fd13220cbc19c811d296a1cec5b342098d62134c104426b85f61ac404c838b0413010c17d80bb0d2a002c35988230f16209485886b106ea02e418694db2112081c02385b92aaa273c7ee827304d610b422a82371fe23fb47fb94b506860d1c1ea848901da35fc51d8ad9071208249cb404385f6002c54b80bb0d2a1acc41290b100862c8c97080b904420ad404b8751085d010e0058a9701761a5435988250d62010c0ce80b9061a14647d98cc48a3313f438389ce8087002c358809919ba0bec6718043071708848f040438d6202e42dc830d040e18d2005c38b0a32010c0ce87c111ee1ac44d2850f25e6002a47bc2290a011f062b383be8a331ac41ba80bb071614643e084fb11eb07747c947c1827e23d4796451980861ac4269c225001a16e224bc6890d6202645bd438b8d62010c04c83418d122dea04cc225001a14642dc404380860e2c04c862909a606741a0838b0086026431484d30d1a02ec34a86a70ee618aca898a61265e511c1c38bc7092e0c4c260921289a7132c2694099808602640ce95530c520d063b9862b17b21f045ee409981761a5435988252162010c1c586290c56539ca988a6080870d04110819d0c5202641c582fb0086478447b901b105e1e8434a873b25fa048c56848f796b21f045af40438682088402188a511320be4396870f10311a8e34686a2868318a404c901b104a1f34858838b09961ac41ba8341027e4c9484492db1b3630bc29e94b513b91a8e85a850e868318a404c80bb05f626748f08207296a43bc623409987161a5405d862915261acc4158823105a1fe480f87410d46067466d83dd1642048c04c8ce10c661dc4952834102bd02661c580bb0d2a18a435988250f9a)))) (q (q (ReplayFast.packedGroup 6 0x5de85f80b08273410c096d0bf06ce02c6058800a823309846fa40b182d2005a03fc0e51092034a01bc63b1285000e2a5846d2602000a00bd0bf00fe239400b822105f60ad401b83130232064c0584119823213f403f8017077d046603f8221006e0bec15a805511ca005c18990bf140602c6936837f01b6565432e407f8232408c08c90bf0626039434690b500fe152490e813728fe085c11380b080ff046418990bf0272190403f81ff051a186c07290bf0a96205c20583fd025a067203fc07f06e21a8a09cc68d216a0c4c07290bf21c2152c09680370e0251fa08cc017217e04e40bb82a5023105de189852301ba036c31a849f094a22ac01787070495046608c84fd02ee42fc03f83710272190418981ff023213f445d81dd0c360a3400b901303861a342a391b5048e11ec6f6833304ca089c20092d7112a06fc3168be114ce2ecc2fe8ab682ef01fc1b890bf023222ec00b8139062619040ff861b202618c40e1868d0a8e46d4123847f1bda0ccc1328097018e49b40b28177223a1adc412875103ba18b40c48aed148617ec55b417783ba223455b836f0a022834a5a8c6a823301fc1b890bf02ee08a401b826127de089c09c83130c8207fc30c861b051a18c4072868d0cc21b0c03d847f1bda0fbc1fe8097018e4b5c423926d112a04640b286850d1e09ec3a181bf04d218b4533812315e109ee35b882504f61f343a8862d05aa07bc0c48ae685ab18b45c289331c222e5a13dc7cd0ea2062459e81ef169108a6394807f06e208a485f8333023a04e4189864103fe186430d8017202618c434682470cae4d2c843847d07de1b943478268845301fc85f833302720c4c32081ff0c36005c8098229048f09b4330870304f508a688e811d0c8207fc30d82e1269611f41f7805d05aa280c92741778e52259a09cc139048e08a42e7920f02ee092c3094247a17e01fc1b8827300fe257403f813909fa4f8c01b90bf00fe0dc4a8f801706261a34125877504da0b84179934b03fe0474a3d86590d86136c6f684830c3a0fbc02e8ac314061a3c1bf838705aa091c0df42d58d6e209441787cd0f42135c1d99534848f0cc426b932d048d06fe6b581bf1ab215446c042478c5a0ecc5d14139802e0c4c072807f217e4f8c09c8229241e4254123413980fe0dc485f813904e5091e3ba863512d6176209cd47b00fe2574072803712ce4c1c09c872d051a438406941bf993a36040108cde822b51644b58520802f0c4c072868d022a005c11082d5048e184401b4115a17e06fc00b822105f62294a148247006e0ad402a865d0626070c072868d0d56130c21685590b5a13e406995a312a6045445083a2802f4bac85f8017001601fc1b88dea85d3101cb0141bf86260394346896d05d2088417d82b5006e013402a826d0bd211842f181bf158525b6a1b82e98e520ba24b5c0d9051e1c8a174c96700fe0dc485f8313002e002c1748dea92cf01fc1b8850e92bb098432e40178c76005c4a1c5ab2a05005e03f83710d1a18ec2d594ab04b6005c4c7850f06261cea123c283048d0bbea458d88848f088418990bf03fe0bbc15641338a9a18c4456412d8626039403f90bf066604cc0968079024a091a499c62d1785239618990bf04420a1c3fe82ef03fd091e3a2828d048e07fa0e1c1bd24da070c1bf44db88da418c1a4805d09b50456ad1811524d922ae90481fe8e0f250c383483185fe32f23e0c38d1b0118d606e83172a7d1816029860489eb4cd401a42a58452483a03fc07f1c720c4c03f80e509ea27a408f82a521c10c5e06e9386854b0c5c03f831313d2047c07284f5208642fc15286410c6a0b5c0b68383103a152c8b74743998e35243068c7e8c6b020418388308b3f18a46c145378c523582280cd1b1a4217ec4a842698662135c3e5901f0a0209a46c045018d9e1b34a598cd70aa251f464a43319a660cc469485511a910dbe2ff8601141a35ec7088c98854b18ec32382a48663331c6a4802118fd09ce0058dea80ff1ca4198850500fd09ae29b94091c0905161358d4280ff0c4c472807f044e5674501837f070e088482c8383217e167cad180e50662085c34687c10eea089c09e8a030442432c08e814504c60dbc330414581b208a485f81dd10623e4c170814504e635e464e8cdf1b0218342ea8f7a84e744747bd949d19b633842ea890c828b036441882e1217e07747c9822104e60514134c62d17d10516110868d0a021964361814504d21d0c22884828a0318c430c881d113e45e422b88ab07de20ec3e6862d09ae2f02139d11d0bf61adc41787a107662a6a03fc8e50662092c280863500fe09cc13782cf04a610b422b48f7959e23a63168a6691cb13f4198459f8626567426dca0324d90cc6394831781ca0cc445b8317217e0c4c15290430192167c179821709b61dd413844db8d56136a198c2212bce0cc402688c181ee0ad218bc317116f4e64287488d95262b3c56894b515090c5e8218227042e0c5c424c40113da384a3ffca8f0aa22a42383c17d24d916e62dc8ad68bcb18b4567456f87ce247224ec46b0c490f4e24e8622873718ac6c1426b84d634bcaec8d2486df1b0c3818455090509a66ae82691ae10cee1cd939e866b18a45674331a512020c027833a83af0dbc835870703ae2f2c9c881d725e2143a134c5511f21075e3ff86f906de) (ReplayFast.packedGroup 6 0xe3439b42dd847617ec30090bf0a46140416e9613296a313216ec185223a002c3218b1312c60b742aa8c908a0342fc11d85230bf6180400a800b182e346c636838d0ab233fc4bd8501142634222acc2390ad9148e2fd8015001657143168b9f050e115c22d849d075114062df8b5a85bb0b74283946918f50ea619088f283870a1c21180ab014a1274047884510ee1c8c1d481c309eb119c3114457850e1ff4211849d011e02ac4228877062e1562152c56f070108ee85f800b0476115c37582870a0246c41d584670549115e11d90bf0016115c345854702d6447435a882f0f421b541c383b50476148c2b884570b6e42fc27a86c300161a2c2a386d5070e05ac88e86b5104a42c4372858b18c91b9641b85512b1e2c7497087fe8d8742fc005868b0a8e1b541c3816b223a1ad441290b10d86078c17087fd040e43bc1968b0f02422a0a36ac287093a57ac9068381236a15ba361c00b18b6162e28490ee89eb002c9fd86b5104620bc80f87a1050e0f7424e84f5181a2c1c1db83bb108a0b8405586a489eb002c143849d0f42162c27a872d184a0edc1c383bb07020b842b744f58016300427a8bea8b171c0460144578ae242fc291823b001616dc143816b07ba127488e86b5104a208c416882f203e1fbc3d086e508ae1c1c2c590ef0ed6081c26dc4230ca602ac4224457a17e447435a882d0fde208c80f88252162115c26d86c3184a51a450888308d87208c80f86c3167252a458546c39046407c41287d9217e002c3618551096a538434083988d8752d436a44db8d6a20bc3d088250f9a42c426d865125fa31da26dc6b5104a2c3c5a38b53167643bc2cc84b50b861cba22bc00b08ae1b0c2a8938f09b620da361c6c3197d1b9685f800b02d6447414385b70dca30d46068c2b160e313425a83b70b321df2372c7a100160a1c24e83dd0dca1c0439683b710822112396caf529522bea380d2fd17e11b966018a1118011b0e62d89a7163d15c685f852304761c3c0054523a17e002c11d84bb8a861bd414386c72b6e19dc0ff445b850e07fa22bccbd18b2269c58e43bfa5e61bd4380423ba17e002c0b48457047618b4291423b88b642fc22b83bf0c5a08ec85f86b5105e1e8441687ef0dca4bf45cc8a11173508ee2a3800b020612ec36185b10476418a22dc4570e5a116c85f8457077e1ad441787a1105a1fbc41290b10c5a1d1437288350fce269c2b8483595c22ba45738add071a25ea3f3d2fd16d91d16005853d08da23248318ded08164b5c44a86ff851a21da22dc6ff217e115c1df86b5105e1e8441687ef104a1f3431687450dca116c2b8d2fd172d116e2b887e7071a116a3f3cc2508b51d1685f800b0b6e14f4236906308fe016420c85b1098e1b0a3a1c54d1159115e348869508ad0efe27d83be8e5b1ad441290b10c5a2f0c5798b7f134e2e4a1dfc6b1217e18b41ba813f077d1bfe31686ff16fd1c3e29e810304711c1e58c836f19011c0629e846d210e19d4339852f23ea4df40e088c505ad0bf695e8543131e19dc33982fc8dff2bcca348bc288af18b45c94399a71e115c982423988da044c117867f04710bf6143920d1c3e0bf41cc46e5971228445c346d598ea51a458646c3a6fa492431895728d67016c8c8813a8c330c7c30c46ad8632194a351c07d06dd1a3e12785b48caf2c9c8944653a41a42b43fe465182560cb42e1931e8c87002c5f6803717e918d600b8c4d0c7a51ea121d199048518662d98744892f150c24b42c580560b12128c5af04a1184e345942c8c231bdc4cb449d8b621272302c0172ca113ce2a284f28bd30b4c4c045e3802e462a1aec2cb06b917662bc8cb084af05fc12b456f81221f9a2acc0f3114d148e5c98af316fe256c5344501850e3ffc76944f5abb24e3c26dc3870c6257aa239c091012a14ca230c6a91c8d115e31889fa885b09243a2424589ae07bc12282571491082633f82092c890efe42c8f2c82a7093c0a94251863609421b8c28d10b50dbe09592d5221e1aca1b3c57329c90d7e31e92c685670a1c15943438d56221a199c5230f621972198c9a106fd0b9690780ba85bb18eca3d42db88ba115c08342a39072085a114d217268e188a113c46701bd085e81f91d48387194c32880de822b1a0449040e588da14f4b0c85330cfe1b549be40b1868611ca03fd1b30175005e00b80e505b620d4b21401780fe53f403f9041002d01fe058868d01ca0c4c16d82a3144e590c10b8227123a01fc6f881251bd501fe07282db2c86089c10b868d062624741b390a90d5e289c151807f05ca04541f588b10a7a01ec363407f85b60394b218227042e1a34189891d06ce42a4151807f0386280c12a822885b7039400b82d58dd61c3c32142a58dd618f4961887c84f701ecaea84f484db0b849d542698c0a09b2125c0c30105020604080fa848f127c36f419589c2173a0bbc25305b60b72096d1b7221a1b8a058c12d217e0a8c05841398d5a093c3a5412d825a1a340bb831102720394821959d20b2085c113810b006a1abc99a88b1032a045429e847a832b0c44821959d20b21a3408f8195131d04e6096959d01ca04e4113821702ee0c44346856f0386049412a810b0453197483683828443186c32e41c3844e085c188868d0d5e15bc1af85b102ae039442341bf85ae18820cec2550cb5062601a84710dfd)) (q (ReplayFast.packedGroup 6 0x43524c0c017027d25ee00b814092e3114c7e1496f9bfa385a4b6cf7b01ea03e41384955a21625524b5cfc71f8610f47e5496789da3d32486cd9d0d8d20de1f795669013542c3b14803842255ba09bc173050e04da380c01718451bee03e88368dcb039408f459f901e07822bfc6fb153a2ca40908c0e8ac712d4095914084db1e843ab83bb04da063206bc701065e005c62586e516c6158c06b8d41283a0bec11283ef056a025c97f866d2109035e2b194291af235c406b8d870afe167a06bc32f16c61c046a0856301ae339400b8c4b0dca18a46c185f31946269c84f878705c21d54a7a86a48aff158c3808d41065e2d8c06b8ce5145a0a1c11c8d5d0aa200846518319076e494c3ef857e8e031c046f285628e03158c6bc94290ac6151c06b94b11b0e1a2c6728a2d1ae218a46c182390daa35741c388028ac7005c6258be101ae33941978b630ac61b9437cc29f031a18463a9875520e61e7c486832c8ac72f844b38be1082218ac8d98d82826f39449ee406b8a9204dc035432f8ac62f84197876312cd15be9ca893f0c45158e57e832e804b0a0c146802481af50e406b439b84fe0ac204cc56f013106260bd8188841308242fb40d7a866035a195c1210e024b8206bc96b17c20e6c94e8d790ac61b946a080d71ae20e5c6518a2d0c22361c34c82431aba0cac2a8923f107a11643be4611873e18f430840d797c2259c37c80d6865712d418690730f9e2024195913d09a9181e30395d88ac7152c5f0856312cd0cbe6c1862b0c522f841978d7892d7005c62549678c5a35e24b1c50503ad257699280031601256e34d86971955250e58b812b18fd24ce25a812b26c920e627095ba8fc3136420c47958c5a295a24cc7e10932110421e8e3689333e8c2248e3285970b2c24c91490d961e520e8c1d101bd09ee01a883904f524862a88bf687474edc81b83a2921b0a741dd48e5a166002a467c65125010ace2d282b3022d23260938c31116342c43e688b08ca31f348588650918b1bbc97648b1865219b408248ab8be620d2453c3870c3d092e00c824a914b37bc773843f1dd5226e35a91290d26346a118c231043a00d228ac51500ed1f863f08e3a911b21141c2442b849e56f41ed88d50856226a2d6c88d1142501c97885ad25e6278a2d6c67f0b5a16bc34588a505f62dea452d3ef0c69228685f800a911b04e4001440b83ea2234420840b00ae11f4241881d1589223639f85a5059921f600b837490934b648914847a68e1962140d50b03ea0b34140876310811f9e343902a88731f9c21c84471c6521060fa80170469044e92986810225144620485f6814714fc236851127be0d2433f80a2906b1a2411c85a51be60a1c797849d10ee211416f92530e46116c80e91a69063082c00b8bf88733209441187d9203e0e62410c4370e4d203e0dc81bb295d1f9e7cd84411c6106960d287e703451ffeb328a66892b00bc00d8234881b3f0c24a8fc8842b01f43c74209881a08242e440c5842a1a242d28e1d1e5e03123f3c1b50e91190e35786428bcf24b492c431d8d0e1ba4815411b863a046a214c6f7081218dc834902d236610a42f34745a12a1a242d287448fc74254ae387e28efb499492b476b8b4a4df23a2c3190e6f17242e5805f12391cbe4a8855119f9100e201841510951cb6098880e8e0f0b5c32c4701a0ea063237fcb6502563512372cd4102562d8a364cbc102562bc2361d3ed2ade0fbc22c9080814f0c6417d86a5241a494c14380a1074a06fc2d8816f024a23cc05384228c870c74ae74081814a020231cc2791275085618d8214840b0c6c124903f256a081231ad23110b5187e18c920c8be70c641d3920c85db079417642c5858a00d210ac2151bcd0a2e2a3847a844f06fc16b828b044e187a2f7c05b0469162e23381e4885b0c642164571894a197208dc4c50235156631c88990dd617ba1fec6772169000e11d8003015a42fc005834185f61a9201bd45d028a1402001d0bf001608ec2db80030dea4bcc01b85fb28f657140b483690c6218fc467854d202217cc5f195150c6900de358823b217e000c00b83751b9242d2001d0bf001608ec001945d006e0516200846b102d00deae28169119a21141b881fe80071ac42878003217e005c005823b02d215bcae283fd217e4d0c005823b2856211428081ff25ae2082001c6b10a1e42fc00583412b8a005c11d90bf001615bc2db81690bf6005401b83fd000615642b8911d0d6e20bc3d08823203e2094858814507660b8432e8631121a17cc56a9531189915c600a83870a0115662fd90bf18be584c6034341a17e1ac400b83408503152c054943083434bcc00b93ed2ade119c0d081cd05010686056854b145615640d0456f8a9602a4a1742818eda1ec41409302884f08d40fa918c814740dc30f86250146254a0b0c46b0069039607285110cfe0582072c54b01ca532c28840e582e603921fec46b07fa16c4213456d8772052a123c211048d156608595ba8aab56ec2414523a1c2188414680348a2311b4a3b41618a9611b49be93df02e60d240b041d583aa1e8c96e830524b626c43ac80a30d91140637f886482671e3c09988368477005c11d434587de171216ec3bb057e160a11dd0bf001605a485f800b05ba18ec0b58037217e002c2d5823b0c0252ac11b83450a221a542fa89d1061a) (q (ReplayFast.packedGroup 6 0x1143994051886e014202ec0091e3e01040098e4f00ba3f1c0368e4e80a7002478f801309e259c47a6403980a610d422884551f86393c7e380eb00721f14393405380123c7c009896d0136014c27484f11f923d340d88f59208a1c5c4b488131c9d026e7e3809b016e393a04dcfc30136039c00980091e3e010403b871b0f921c9a05bc96d0c05026e4b68813066d014e274843512da3f2404d860300a5026e24d84771f8e3b8c073848b00ca01a604380091e3e004c4b680ff0362437c15b89391ef5014e72780091e3e00ec0098f6508ee3f1c0348ee301ce3d340c08053013501be00b813a80db11247e54009801236cc1f0406989e20cda030c7671f9501764b480e32265014e38e81a8809f0424027897a8073393c00990d080133dec7e38069086a00fc009896d00123f0402e845508a2393c7e1803922f604f48198fc901fa3d3403083c680733f1c72780eb002605fc0cb8ee3007246e2022c71f013500260348435007e25b40298e4f00123f0c00b8489027e05fc0cb8ee3008a0142029c03f12da014c09f81dd03b606d419d4053802605fc0cb805280d300fc45b4053a3763b8a01fc4fd007d010e1ea87ad21f61e9c3e291c11f6a098c7de80ed104100fe7e384e11f82010c265801312da2a84af28e4f007e2bac38887130e621e9c03783f507f63f0c00885b7020e13a455584f11f92155c0a78f4c808725b421b84451f86002472740139f8e3dec4b6801300da010c0298e4f0e06150c40a82f703b9014e021806d1ef625b4029859103b5014e021806d00263dec0dc81b700d23d340ee815d22e2474478f404392da01b47bd804300d2014c0ec406980da004c7bd81b9036e0d64034804d0e0614342838567002e257409f8f1e80d33dec0db8f4d00da393c0ae85931e3e26ac27d813e80a736cc4b68f7b00da010c0e786bc808701b40298fc300d2004c7bd896d03b607740d381b5037606e41d88f651f923efc04480b70e0646bc14880431f7902de7bd896d00da076c0db8f4d037207740098e4f02ba3c7c3bb90e680db014c7e1848900263dec4b681970322066c78f8f6500da393c19b815d00763d340db80b703c203bc0d684ed1f9103be72780891b6637448e68fbf1f7a0af424340b780263dec0cd80b680db014c7e1896d00263dec077806d1e9a204c7e081911eca05fc4da95e10f5903be009804d086a3dec0cd80531b6647347bd8fc3091201a432e8fbd03223d94044819701de0f147df81ab0aa503be7de80ed1e3e3d94080817f079a03bc7e481ad0f8501b67bd8013033636cc8c3962680a7004c02984530099014e0098f7b12da36cc727805300da3c7c0cb805503e645ec0cc83e3242e11e424d86ab0d7a1b1c0da8593255e07742d581d72c6507ce0098f7b00da3c7c02a819712da07cc0db90330a0e076a0f9c0131ef601b478f90e70522065c72780531f8200fc075806312da36cc7a6917b1f923f2c24581b1033211e435e81b503723d947df808903e63ef415e82e683e70a9c16188de833301540cb847b09be205488191a280db01b4727409d8fda09c2029c0131ef6014c78f806d82ba01962788f4c80a70f6c0cb90e708a2138418a806d027d004e6d980131f82014c7a681f3019a036c14a8e4f02ba3c7c02e84e100ca0f6c2288315209610cc27285a309ee043441c40659dc63dec0f981b503763f2414a80531e9a004c7e08e4f02ba3c7c27081b91f7e027403280e7010e36cc7e58247054206648da42a1a73e04fa14acf7b002640d47e042479f9a1dcc1ae41f380263f0404e80531e9a3dec4b68db31026393c0ae8f1f03e607648ef874883e736cc4b68f7b00263f0404e8053048e3d344098e4f02ba3c7c14a84e1054207cc4c042a1813a3dec1e580531e9a36cc4b680131f82091c4098e4f02ba3c7c14a926903b50a5616883c3075e076492f8748848f0d644b68f7b078607643a48545016f36cc8c3405389e23b8c7bd81b700a6437478f8041037a3d940c0809d02b6006c4b68fc3016e3f148f9843501060cda05bcf7b036e06f40ad8031003625b442181b702b600a416883c30fda477418b86a70dda091a029c09d00263f047718f7b0d5e190c05b8f1f00820a540bf8fcb002a01f415087ed23ba140c1698fc300a610f4a8291f3065e3f1424f877285a7128ca3d42a19dc6004c7e0809d016e0a540bf8f1f0082190c7bd81b706c20c6c27880539f9600544b68fc3087a47cc7e2885500a6393c948877305a6127c8b642959e3e3dec0db896d0f5e076428184fb06ca2c0403e8fca816f004c7e08017021220e204ec0131f823dec81a827080a3039c3dc809a8027004c2218fca80273b8c1f7801300a2027404a847c813b393c0738f7b0426450c1ab40518026393c7de8ee312aa1c843dd87c510223ce405b8291052a3ed47e68fbb03ea207416c828f1f8a18241eb40139dc6027400c8051009e3ed478f8fcb0b82004c150897080273f2c2e080451ef625b486a821307421d743d491c100260fea1d0c0e71ef61c843e293f1095a05fc0c0857d03f63d92150c04507aa0fdc3d287ab136902767e5896d0106263477182631f6a02743d491c107aa25c204ec04501ce1c84150809c842712342458fcd07423f22009c013024e084a4c6c3ef1ef625b440a84828f8712bc8c987c290271154029881304c6) (ReplayFast.packedGroup 6 0x1bc437b84690202009c00e881f029e51620c0c53d08da11fa0bcc02f0c4d04f63b98e0c820303ec37a86eb0dee1b0407780270a7a040c260857508da11a440f884525661abc93640fb81de03ec09e853d0dca05cc0518100827b03ec29e91d301de04f4236809f0486210420580490a4a05e20a7c31904e504f60a7813d01f603bc29e91d301fe012440f8101820207d407e413d81de04f20bcd0e908f5053e077853d23a6009c6fb40ff8a7a485207dc0fb013e03fa0a3c4ed09cd0426363867706f9027e29e846d028e1c6422f84910c4a188c0c481790cfe0b5c297809f074503fe08480ef01f603fc09ec53d1bed03fe0b980ff16f504de4188c9c821303ec29e91d3004e14ac080c6c701ff19dc1c140fb8a7a03ec23680ff0a561b1c346802681ff03bc07d846d01fa0804234853d01fe040432c86dd06fd040607780fb08da14f423480ff01fa080c83384650cc244eca7582030402007429e8575103603cc14c8e35090503fea65826a81fb212414740fb8a7a1b1c9db867528ee03bc29e95991bd903be29e80ef01f60d2407e82fb01fe0ad415680a512a6197a07fc0fb0a7a03f4363921503da03bc07f82a9276d03fe17d867707ba0ac41be80a50eb2196a07ec53d01f60d2437586f502064edc05580ff02f6040408487b1055a03f42ad823081fb1b0407d853d0dd61bd408193b7014a0d240778109077a02b405580ff27ce05ec07e88b30c8e0b0442240fd802e040407d853d0dd61bd408193b7069203bc08487b1055a02ac07f817b0e1e491447980ad0f620ab431c86f7014a1bd437583bd122a002c06b854d05561bd437b800b0dd6256c318847b07de523c09b80fd0d9904de00582ee81fb20ec41f87cd0fde135c2c080fc82130bec2b880ee820303ec29e86eb0dea040c9db8349014a09fc8f280de81ff47d43419657125903ee17d80fb08d2025447982b5055a02ac141803481f703fc23680ef07d211a4232852b012a14f4017801b06422254ad1838310321ec405282b50906198436086f70dd6238408088530d5e055c07d85c7042e099412c952082031bdc37a81dc81ff11b4077846908ca14ac04a84590a9a14f40569267138604740dd87b123c24c0c0fb858f04ea09fc4328845006a1db44018483070e04bc330965f07de197437583330c62130c2cb80ff09ae1f443e587cd0ff6407c3f586150da616046ba40ff807216043f587e9100a407c30a86d31a8d03be29e847301de14f49ed84730a5e131c9db80ab058903f65ab8c3c81df08e400b802681cf46cc08f40e39e42161a05ec4b5073102de02a810b032604ea04ec09d1bea02e437592ad136d027605b94fd013a29f205bc305017a29f417d80b6817b05a400540b78c1e295a04ed55514f21a4c03e86b5105e1e84182949114d9026e1c3838d0c3e29aa02ec0b9136e02ec8948823203e20ac3fc8691001602e4431809b0c5229dc006805d14f1026e2cd85a114ee003453c40778b5604e403b85cb000629da03bca6d2aaa29fc09c8a6b0d620dd4ad585ab0c7652ac913819d0d8201dc1818377113d01de03e80bb14d6555453f89d7296a29b2036c8630472295c316824314ed01a625a83e480cb0fbc83140639f6634f2030c69309a2177a024c033003e08d201cc04900722ee4029c6f12559012669980410092000c69640499a66010463b80391772005c610804921de081c1598d3300822282024c0391772089417240418082012469a4041808234c4699807d13921a44894882b10464ffc3fc901f00a634bc2d0805d8c6655342ee854d083649d43f140538d120c6401c8bb913924efc2d1821d0e6d01066998397197e00e45dc807d139217cc143861f1a6a0e1c8948215105e18c43d0862307660b8435280a50b1500e601c90bf197d00e602083b100a634cc005803902d234d201cc017184201041d88d33001631dc3168d2d0b4a483c01c82071a5e2d6c31d94de80a7010463b80171842012469a862d0c5634b4698920f13ce5362024c9c905a9010e46a899c808318ac698862d1a5a27243a2403b8a7e04da01cc0171842172c10390ef0bfe1cfc6774013871a42ba004cfc70082019400980391c9e3f2c22480091e3e00ec07580770e221cc4885801500823dec4b68f59035206c47b28fc90942010c49c403980823dec01c8453206a013423e40419f8600e47e280091e3e004c7e3896b26e21ed438d80411c9e00ec1c440419ef63f0c7e3903500823f2a022c85102f900e67bd80391f8d010e06c8fc71c9e03ac031896d013a3efc0d782710426206c67d8fba8083010c7e0403980723f0400980450e222bac0208e4e808b00e47e087ab0e6226d47e184e900a63f22020c0411dc600e47e0804d08a63f0c7e58043808626d2020c0391f82002478f8049008a3f0c7e3804101ce26d4244843702fe060487d8f650f8a454c0fd4045808a039c7e3404589e23d342748fc90936002478f804503023d947e3848b00d1012604b80391f82004c72780e3009213a47e48053208a1c5c03040499c9e00e47e080091e3e004c7e192fb0a2a1c443d58731234202f42068f5912cd01160048f1f00723f040248044807311dc01c8ee280a3006c1909253015d01067e380091e3e01044b6805d00da3f0c02888131f810146244805080db039c0048f1f008201162748fc900a6))))) (q (q (q (ReplayFast.packedGroup 6 0x4dc678809f0e5e341c3948503182a1aec68a405780ae26bc0d581890a9a06b421080dd0f4619cc0e681d3044d06b60d5813712a21ca460a9039287906ae6838189013e1cba0c4c95100ae2eb49bd829d002e528c60a413792a21a2ca198cb3026e31ac0c48b2f01ba00820c4c13718d650cc65989510312341c3948c150fae2a8a0c4c09f026e31aca198cb3035a254209bc13729fa345209bd433196625444d489ad0d2201f48948823105a20bc80f87ef0f42027c67e84fb1a0e4e3c39786d102230e4416e405780ae50e465940dda16a06dc6834057835626bc08383b100a63454005816b050e073c0ed845b24a61c8c06480dd0c820bc409b81bf050a1ff402b867f0cf216c436d8189022256ba0edc3b10356014c68a800b12a231ac340831324223054318850905d5073e08383b10976002a0d6c72f004106aea7e83191a2a06b449e81aa835b254468a869100fa1ad40d5882510460e1c3ec901f269e05940d686f51a0e344c4a8809f19fa1cbc28d860b271d06b60d58387269e05944a8869100fa1ad441287d9035a027c7098d0719fa4b0467841b78a9a489439741ad92a21a4418c88bb19e206dc71c9077182a06b467e41b7836e027c67e41b7965e254434884fb19e2511c55141ada18e2a8a0d5c07d12a21e3c3189423196630944a8419da17e04f20cdc1e50c3d01a63e687d900d104f609e8c39033605ac08c419b817250ec09e8c39001a046209ec13d033a066c61e419d823202ec2fd8287213630da09ec5d1180604f461f819b187a51ac411901f033a2fc4a3e86310232002c6f98003186d06762e8819b027a30f4a35882b0ff230fc08c819d017218cc31487710f1e30dc11b83872bae027c3578102833b066c09e8c3d187e1a5c6019221114e04620cdc053023104f609e831d033a304c285807703ba066a0cec119125e06ac61b8559033906ae49781191812069e44c86eb0c7a1ecc3d88df4833b10d409e869d0dd604642e888bd02ee0894a0e82fb04d1066e01c813f04ee3c6a09ecc3d0d261ad441287f5023224bc09e95d70a9602b461b82fb056a16640018207033504f66018c3d0d26046449786b5105e1e840ce8c37027a24bc61e81190ab2002a0cec23b0d5230241a590ad1be9066e35485c50c520fbc05c834b1bea11ec1d684670f6104f6aeb88aa8233066c09e85a5023230f4378866127824e620cbc69f0de253443b7413d986e18b45ba411996ea069c0cd8197033a169461c863d06be118439f90e120261e5c2e581190279065e5ba81a7032e46cc0cd41a9a47a17da0cecb75033a069e3168c36833b55540cb930883371bf45ba419796ea1bf41f78c3f0d22104412190c5185905361d38319242614a4577413785e20e6a06ac6eb086615dc92340b58aca4c6caed85650dda4ca49648565016a5104a5787ed27dd02d606a81970372005c05a92c90c920b7c43587ed01ea0b8a06ac017029a159429c813701a9065e00b814d0aca14e49c281378cf659aa07fcfa71f4210ec71d40f3853e063205ec137172102763ce884e8137027c1194077813a0172036c6ef2645017653f809b14e201b453b80ef14ea0174537807714fa03cc34886b70b4a02f453980ff0ed501de0368a7701de1a2443180770d42156c2d2835b212a221a036c19700d9026e27f8a7d013629dc07780f3013629dc0ccc5a50a5903fe3188a7d098203fc05c863b14f217fc864854d249103fe53e809b14ee03bc30480f280ef02e407f850514de1a84378807714ee4c2435f855b0b9e211c132845c81ff1bc4350807714ee1afc538809d14fe29d41f780ff14e615440f787cb203e553453c85a32782198207fc6f100ee03fc53b40f394ea02e403b8a77033229c404e8a7f00ba29f42fb86910d6e20943e6862b14ae50741f7841501e609120ccc09d14fe017405c84b924c610442a384ff023a4c2453e85f714f21a4405d86b7148a18cc412882d21921d443f78551068e29ca03bc09d14fe01b604d8a7d00ba01dc2a3806c80ef026c9228a7c80bb017427e8a7080bb141453e809b14ee03bc53a86890d22218c0cc86f714da017435b80770b4a46cc05e8825104629e40a783ef07fe29cc3e6878b099e214c3368a6b06ea416c70884512bdd06662828a7d013629dc0778a750d12218c850819914da01742d291b3017a053c1ff8a7310a629aca718e108333141453e809b085229da036ca7114ea29bc1f886a114e253f49858a6b14da0e343038a7300da30220cbc09b0a0629f204dcc090f2a026c04e8a7e813742fc536809b184a17ec0cb405d80ba29f20cbc07714f106461d5886a83030e5c6534179802e306a0a7d59f0b95040e18c83308203250c5fc40fb819e034432a40ef8a8648ca04fc0ef002e040407980fb003a0c64a2c809f0a56009a04fc53d013e11ea080c09f20c503ee29e80fb0dea1bac08180ef02f21f8c37886f704e503ce00b809f01f6040403d409f81f61bd429e86eb02061b04079809f0e6a0a340c08059125a58640bd837b09d609ea079c53d029e03cc02c847e81e714f407d814f01de1bd437281790dd61b049db8ded01e61974abd8191063e21c20c8c0ef029e03ec37a86e50a7a37b49db80f30dd6040c0bc87e30cba55ec46180cb06921bc437b86c1125a10ac139414f802e03bc07d86f502f214f437581030fc6) (ReplayFast.packedGroup 6 0x18a4aeb8a1a8447542c0c98999007627bc111833f147d08be148811f2a1628240c98999010a022404680e50a9627bc1118a3f045e1dfc83f862d23fa286c10489d8845f53749b58a1a84470e34044808d2486449caec41e9824e00e20d2c089011625043bc8f5c8327064c281819303d206943148a34834b06944848193043718b40f4c0ef1435069617e8193813e06940f48897013e06940f489ef002e25140c989d9034a027c0f489ef24e6085ea588a3e83d3005c0f48217043613fc43c421b842e086c04680890446146c921854d09fe1a848cb89de84471bcc34380890fbe1d5c0c384ff205622d210dc4ff1245085e920821700ee048c15d88a2842f023404491fd0fb61f3c92086f30d0e5424095902b10ad07a63798687010e24a443f836b12b20cac81588b8834b027c50489e112c613fc0ce8039110a064e093924082f718ac4654161802e25120a3cb7b05024b1a089c287045e044c0878622822b152c40b848301520582081d2051145034e03d8c1a812331c465c80211a4100fe01f8549012202b40d1409189c24fb201fc2fb01a6064c03582b125e2013485384fd29620a1c378887d0dea04d40978091006a063c345837b28221dd401f81032af64352081c87d1f2a002c06b887d0baa3e4a069d2f1012224ec27d8549097202b431a81a500d502de43e88f481070f64247842480d744e415a404d80de01ac0268de50632020c35784b90d164c5c81f82a307d6559a037c06b009a379418c80830d5e12e43458217002e18e2035c04d04460c640378029016e01ac18c8547009a3c94a2140b786324c5c35784b900de093c0ab83630a8e00a404184e3022a05ec0ab80290d5e0a4c23f80a508620792037c54706324b7c10d404d89fa0bd418c804d1bca020c17d82ad0d5e12e43459317256a24ec2da404d84ee379418c80830d5e12e43459317016e01340fe868e809b02dc18c93171bca020c069804d06324c5c27085af242e137c23d404d809a1abc18c8363262e57cc05b8de5010612e4345856109be071c36383c10db2034c01792b503d20ab4168878500dd034e17a85b4816f1a2c18c86af266a138400b956704f101ae98b87c704e901362708319262e01340ab92cb1bca020c03591c50276193402a81e9056a056496584ed016e14849a7835508621ec205bd11706f25222035c31902ae020c35784b90d160d44886810306fa14ec0a392b5266a034c04d404d863201ac09a9481009a02dc1c1837f054e2ab20b0c09502c109de02a835281070c6400d404d809a2304041401b89724c5c39d85b30b6209ec27d84fd096e56a492985f3050e187c3918229003600d413b92748037006c02f85252c8a05f213dc6af002e4c5c2d884b90d1656a49298287021602dc41481e884ef0a1c387856e84eb13844c042718d12100c2e3891c84d70e4c3ad426592ba09666cd86c6848f1fb447c4245840e18da0a4d031206d01ae0a4806a846705bc24e902b024a21dc087862084631a243b18b7a844f50cc10ec4112366002a101d31f023a01c4103966e840301f435a41fb80fa1ae2088c017013e080431481fb0c561f34304820314c204441098a5b10b24b6a109c6390822026c145420380ee027c10086290c1202ec1018a4d157251a42a89129155e432441394330c16002c18c90ba84071ac42be8de50ace386c00942018afa182408f86290176027caeb8ab90aa244a486488270c16480c85d8aaf06324bc400541fb8d22182405d9416822318ac52e401383f6005c03b807b002e044455381fb00ae483c10380770026274c5544013a17e044455381fb00ae478c55586f11516005ca7e80771502004c31894d883f707ec85f8a8a83f7005c4c481fb155216dc0838111154e05ac552859915560444553816b154a1a5c14380770762542c207809f2aa2291c54e857f027e2a7c55081dd0ac615445408f19063215bc30f41fb840207ec1038111154e18b425b8a588403044455385fb154a05ac4c441fb8b6e041c555869102222a9c00b80770c5a43bc52c8a810c3e07de1c3922082230444029897880271a6418682eb28fa004c103883d05c2173c3c6874704d1044608881f58c52015a088c1110c56575c52c4111802e01dc5238aa903ee2aac0888a8b0dee07d20fbc6eb255a25e20fad4691c262a72088c609017644a441787a1105a1fbc411901f10e621bc04f8a9f0c52015c0778aa1076a04449c740ff887203fa0f9d2670dc907be6879088832f18ec0cb41e38246321a0edc3df0fc1075e2d9842c83a702d442641cf814603920e6c09306e106feaeb8790830f04840c341378d2a2d6c1c68207026d06de103826c80f7037402b94fd00f610440d6c0ef0a1d01ee02b80dd035653f418c8323035a169c2fb809f0b9e026ca0e807b04c20954af9946d20b101ee03d8660835b172402b41ab8c9e46642d283190d1223bc2d485ca826f0b940f140dd80ae03745848137241e16948d9820707de027c2968c691266319a09bca0f00a650e40058c7081bb17dc3788d6e80af04dc67880571966075c60a80dd06d631ac0d59531154506ae3c387d301ba015c65981d7026e33c415d809f20724b6c67e40dd9a2a015c65981d7182a04dc35d8cf080af04dc678895100ae31ac18c809f01ba33f40d58d1529c206220d5c0570bf1062603e912881bb)) (q (ReplayFast.packedGroup 6 0x3c0c1928f62815f02141178061051a00d41868089011a042c05790e71ec21a2c117861d109e043435781d6815f0214117828d006a042c04e83b1000e1ac4044808712923b3430e940710f90186186866b045e02140ba80c9015e25040858125006a213c03081d6819308bc0428089011a022c7b3862502160492057c22f010a119c23b811703ae018401a812f021602bc86580c90349075e0ec800682eb0c343358547000e02149d7817503ae11dc002806103b3000c4af41d7811a022c7db83251e4505d6043808b1db60c940004061800e01f41178085005e18642d982510a4608dc0c2863100c103d60508823203e42c41178085065204749d780f50cfe12fc1dc8523051a18c40eb822f013a001c001895f28fa467451040f5814242c404e8007065204749d780850a8e09dc11783b10d62138c07a828d006a05d423b81d9036a046c43e41b588ee0764003808d266e06d403e8faa83b302240468f6b266e3e320bac085045e42c400382790d160224046808702ea3bd4766861b0c3a0de477c86851de213ac77b86cb280e000c3098a2082eb021411790b1000e09e4345808d010e06d403e81750d0a187477d41b5813a0ec400386b110f905d633c940681eb02842a390b1013a0ca408e84e3010a09e413b868b045e0ec4043808b04f63b944a080f502de08cc280834f029503d6117868b010e02340458ee921620ca408e854709c6021413c896f080e03a44a080f502fa06d476840f58116021c4a0946d1d8602748588329076205d476881d901ea22946f7815d002509ee044808d011611dc7b393371f0909e6341830b0652047449d82b9108909de04e882f0f4242c41178085050e127426d822f013a081c193830b2436483210dc089011a14744f240a18ea208bc0428223014208e410d89cd2bae481445a421b8142088c41787a1138a086c3ec90b10112023413c8207293e0c9a050c2230fb21d44117800701120234043808b23fa09dc10b89e5002e028490c8287000622e403e80ad1ddd09e61178007013a1ab400142778446023404487d923fa1d4404395d7042e0a0c90c88b8842f085c1174223844609e404680890fb247f411785a50ea2001c35885c90a22481413b4279845e088c2d28751000e1ac42e492050a2222d2111c27b04f209ec3168223011a02243ec91fd11e21d4411780872432073c44e427b8fb2022404689cd23fa027c4f242798c5a23aa117c22f0c5208bc003809d0762002c316890304f201344ea4279800e02ec35c88250fb2022404691fd013e27aa117c279011208bc51d809d000e0ec40058189104a1f6450b808d01de027c9ea8a0484f3001c05d8279100e209c35c4279800e02741d8800b045e09e40c28089011a09ec2cb86630cd219ac100882521621f6413f93bf040e1474193809f0507005c494427f8112023404f89e523fa501c4e6427b800e02741d8800b045e09e40c2808d01161854318827b144209fc412818884ff022404687d9013e27948fe9243139a22ec4fe427b800e02741d888e484f3001c046808b0d2650d41008a21104a18ac3a8890f2bae481446b422f800e02741d8819384d6002a0c5d0a11441027685f809c82f7257ca6d8934828f51c404d40a18112023449191fd12510276003817b01de262c001817b01de262c37a809d115e151404281470c5a238c36383fd0ce60beca0186a5241a02840f2414782f603bc0a3898a82f705ec4c986291316027445795d7023d05ee4c3809d115e001c0bd898b000618b4471831908c200ec906899f13060e1c2a886fa82f7001c04e88af02c31ac43b1409d800e005c48b809d013e260c23a897d0a8e0584471817b132611844cf862d0312262c41280ef08221694858898719d60e620bdc1610c56238a0b0c017122e027c4c1847512fa013404e41478c52264a04ec017122e05fc003823b0016253c4c585a528d202744be4007800e064c4368017122e05ec0b081470ea641cc97094fd129d051e003819310da005c48b808702f60484044818a800f08bc00381470447005c46c4147800e08bc42e8007045e05ec0b08089010e04840c1875320e64b84a7e88dc800f005c0bd8161028e01dc90294fd0ea6219c839862b0c5a536c44980071111051e00b8161028e088c08186f10eaa1e7c4c2422382f6022404381210c22060a0f5c62d00ad05ee0a3817b115253f40b0417b828e005c4518223116a08bc44e8089011a05ec14e94db0efe41fc31691fd0c5622fc45c8243119505ee0a3822f113a005c451830d010e022c0f58207041622fc907817a84ef027c45c422f80a60582111c40f02c1086e00b8922842f021411c4161828e23440b08a09240a1d3c83f809f042e27ba0b0c161013e27ba0b0c14711a20224043931d02c1051ea8582231212086c0a34223aa1602140448087011602b4aeb8a1b0c5228d414384231d9612743224161811202348fe84fb13b1051ea85822f146a282404f89ef028e24240b08973010e022c18c8223147e1544143861f0ade02b4776422faa16051c13b89088447542c0b0826b12e5085e044808d23fa490c10b89d8828f0a44a858a0902c225cc11189ef023e0224046813908c2061451f8697248615443ee883f0c5a1b3450d86310d12051c907422385221b920b0d50b02c2542c504822f1212542c1118a3504ef) (q (ReplayFast.packedGroup 6 0x2a340ba8cc101de03520bad1e3281d035634e91c726b2005c37895c70a0a010c01480c3002a092c09681410b3e2ada021c5050d3a1bc4aaa87e301aa1314021857912ae594a0a9d1c70dd6037c435865b05a21b820a4c1c1070904a60b480171002084a092c3950f26039a022c6ef0d4e5394969839d06ce047c10f857902fa551402240018002121a081c00111bd03d600082be81d3000439240e780024492064c00105cd028eada802280e301c407385b7020e01f40648139072e226c416882f0e821e84074820b041a22ec07a84b70b6e041c5da8ba70d22431c0518ba881eb12dc5ca8ae302424cbc51c83ba81d301f40648017117616dc0838c1d0bea303c0d083bf0afe195c60840c980e201f400b88bb1812082c3148bb119ea0bec1b781bf166501c627d80e70b6e041c03e80170192307460780710cae027c6084071802e04742bf80710be9032603e80170c5a03a40c4882501924eb4093857f1346029c5d340e98b6e041c67c81270251039e2db810700fa005c10380e701d20324412889a81d322ec07382070b6e041c03e801701d2022c44d88250c5a2dbca888ba681d3039c103807d002e15fc074857f0b6e041c44d8825275a247c60e8c0f0cae08e460840e9840e16dc083807d002e226c41293ad0be9039e1038139002e032441281fa8193302431493ad024e22ec67a40c1809a143a02ad1e32a6e1a7498594b101821a748e4849708c6074c02a92f3101e502c06f40c18d3a1ba431491e3002e02e46a78ccd1a4e232455d40afaa6e2f1c3158d5681432edc3168d22813b2d2ca348d26811b18b46174089a83a039a00dc01b1aca02342828d048037022400d8bcf013a18b46ad409d813a2d3c0508121157d028605080af21de32340468d05065a1e2441786b50d26054c6af40af811a3414204807e814302341228d04813b02746ad801b179e1ac431587631ac5027600d862d179d006e00d8d5b013a34acaeb9469169d027604684fd1a09006e358808d1a0a42fc668801b1a56101c55f93ed015d023600b8c35157e02346b280c119a202745a780a10d72209485892e1019102860608cd1011a359405d85ff13ae357a04ec0c119a2027407482070142356c3168bcf05ee4782074c08d1aca03046688017186a274c064c3971919030604e808d1aca005c55f8c35015e1524060820713a6323403e86b902525194412811d0cd61fd470083ef0b8a10446ad40c18142356c300862d0d7221845e740af969e04844898c4f191a01f435c8129105e081c14e826d179d0286a10820f109d02760468d65002e2afc61a8fb31a55023655f80010d42005c61a89f32616140c6688d5309fe34ac09380870e7a1e6c3f5815f07760ed407185870b0206c415e84a90181021e09388b08037359426586b10036005c043401b800601f43168bcf0d7202b4412922b0fea42c43e686650cda006c61a82030b86441a00dc001011a18b45e78d53015a000c03e86b9245619943148d63096620b43f784cb0b6e27cc4fc8311118e16cc2d885870b02006c997949d01da122c0d9843510e9023637a862d255a2f3a045c2fb037d022600b8c34810f34ac5a78c35025651146b24085859e404c0ff4023804642fc54c4055814a0522011c02315ae0cd402a807981de37942b3850e80ab16e4011c02310122b3c02a828711d101560118fa511ed008e02a8ab50a8e1a2c04f8abd0762008c53381990bc9008e0b593a90daa263c06b8adb070e2b1c01193751bc50156529801700ee04ac04f8abd03de4b6c54487d506321e843c4832d040e194c90787fe806348341438387076e1c22011c3b51531006e056854b00f20ce48748482800f1a442ab924a8003001c000882503f6006c0008825045e001c0118387096242844bb402380024a0404e401b8002209480d80068003005c0118001045e001c02a8207006202142f981890632006c4ef408580aa081c011822f013a0ec4030c1c308ad01560308055004642c4117809d0762001c0428835047605ea030c055045e008c143809d0762001c3588087011602b443e8ee480ab008c00090b1045e001c2f98189040240544a54031811a02243ec91fd00460004117809d0762001c10b803113ee062422b40318046070c117402384461d440188001000e008c316805500c206143498201044d01863a88031004618b43bd8055a40a22fa018c0310a921a2c000800700aa4ea40c54055800e4c642d68184806308bc00386b10351008e902889c8003005c011800101421d4446c80070d6202143168103041224d2011c00101421d4400b803f0205000613b800706460284858822f010e022c000820729b6008c2098411084e21040eb847700fa3bba011c0a121620004103832d023a24ec193866d010a151c13b84e3004612fc2d48030800302842a3822f04ee42c40008413022e33ac02a846d00631f64044808d006101562a390b1082633ac3ec8089011a120402a80230063086c316851d11e1000604290b1014209e4117868b000200cc01884bd08d616c420083ed09de15b2000c0850142001c2a382770fb21fd411786090112023404380f50cd619b41868061051a0ee405793af000a075c1f7807d01d2032400083250b8a3b7c76489e50c360de428f8ee105963b72064c547010a08bc030828d000a022404681b508ee) (ReplayFast.packedGroup 6 0x371c6e280eb0abd00c63438dc900fa008c00a86c50cee1b04345868d24ba367c0ae82591b4a04fc0dc818f0e0e5162006c0312aa203a4018808b279a0034045803100f6015c0cb870a80271544048400d80e2003404580310086065c4e0400d811600c40068043032e272a006c08b001a00c402181970841003604580310026003402b80e50c52065c68540e58062015c31486f1032e33d407280b903da26e468040e581ca285459940e58fce00c2009c0310d0e003402b80130a922892009c0310c52065c00b80b916661f5c009408b811601ec02b862d01ca2eba074d4fd0061022e0188053011503960298030812312d495d408b8062010c02b807113a2015c045803103d6107c37894fd055e2e0c04886310cb651ec45682e117563fec5d44091871a41e4952408ba17e2e540f5807b808600c2038c0310086041a018c0710122022c018833d002e0394315807b16dd039603d80b8806300c403888a08123022c02b80710059022e03880311142005c0fd8825083e18a405c808b166619440268cf48117228400b80b903f620943e690b10fea02ec056808b19ea511408294a4811701344504071811600c40c580310116015c0f58091217e0394038805700621a440fd882f0f4220b43f78823203e01f408380e911ce2eac5ca83b5289e027c1c88ba9271e03d42c140e9806207ec412801701d204cc0ce8651009a00e2099c03103f6208c80f882f00fa0c640b582870c3e0edc1c38cb51bc604cc65740e980fa027c30f8b2b1f5903960458107006207ac5da8091166e015c0fd8825002e10bc328804d1375034e15e80ed01d10246018808b03d602440698afd01c90416266820281cb00c40fd88250fb21f340838bb5174e2eac3728ba901bb12d42a8858481a700c408380570b5a07ec411901f217e03944668037070e0514a2e81cd1f4a2ed45d58baf1bc62ea2048c05700e301c4009408b806216dc00b808b067a01ec077819d02d2307448d81fb105e1e8441687ef1046407c03e8397013e2ff4608938f184a0eec2c1839101e9022e01880170b6e05a406e85a50b96022c10389d3006252d460e408b8062005c2db80dd011606845fe408b8b4a1e742e5403181220e5c01880ef00ae163401888bb011600c445d8cf701de041c69080570122005c60d8b350ca220ec12686f502d6187c06b83870d2e538c3674031812232e418c809f1a0634340828b3501a6069408380571a421544126816b00621a5c06b41a5812226fc062802c82f3154401840d39766024400b833d0c5a034a082c105176617dc0f54105812226fc0538d1d005a07d2048c179034a31c404881071a421a6404f8d03061a06a467b84b50e0a1f2c0828012834b069404880570b36166468e816b01ad06a6a198c710122041c6908cb9034a015c04f8d03035234342a894a30c52081c25b8d1c83530694048810700ae18a425d8d1c834b176c048c09103431a242899236812306145d981a101de343404f8d031a42154404841a182d217820ccc8fd0e1d062e0018056831304b469d818b29fa06220c5c12d0a0634ea0c4cc79155e062c0c48b3c831700e40968d3b0dd2005c61186a725c242c49e78c3101a90626096831d1a7503f60c4801701fa04b46a2813f225a07746ca4189802e02e407e80d5025a351437480390d4e31f48968dbd211103f607e8189002e02e4353818b032716fc2de940083171ba400b818b0171062607e86e9002e02e4353818903172d5459188c914a1062600b80b90256062207ec18b002e02e42db812d19d22d9465386eb134e19443bf879b076a0e1c386822d01ae358407e838a8317005c05c812d0d4e53f46b98ce916ca19443758c30831304fc0ee8f1a82fb0c7c72a412d84d605a4462800a81fb16642d08d7c80b300ac00c82348087005c02c80fd0af203bc07e8129279e53f402c84ed0d3a471c28285730086006401480c3002a092c0a081e1156e553c03b887b10d2220449281ee81fb03f404f812c81fb141402c81c70382033484a80530de20abc07e855b2b8e2232096c0590de203bc2f84059a892014c3789095060a0c1c17994fd0a0a1a849c9826127824efc907867f0d02169c07e884709f206f402c900d070901663789441295e04b401491be805b05f43449439117a2c0c02c802d2b46003417d8571066505f6340941a805b024c00c802d019e059c0be4059830a1a2445e831902ce1cdc2d185a7283a0bec11282b500b20b1493a84512b190616a1c800d00a6426c17d8225202618120bec1ff0d0219f44438877019a0eba0bdc1c10e71009e04f809b004e4cd4353893e81bb03745f641758b7a26f20a7d36f25c1039e076848b01cd03560a7817501aa331a0bac1690325053e0a78cc302f6331c0ba953502fa169400b920f212a08ac2e48bff030a17fc2048cac830b081c4bf90ef04e2315a0bed53d02eb05d401c8cc902fa154404f8cbc82fb05ec663814f1992430480883870c6257ac520417b82fa05ec66086a1212a1a244bf85a506b61efa0beccc500a654ea0bdc17b0006331c3168053172d05eea07817b29fa331a0bdc5b72a6a07ec411901f02ea00e40a78cc308c2187c04f8cc9070e378c65e4175a85203bca9a414f92fe05d466295ab2c8216ac0b5828d172e18b4660868928e2053c1a14175aa7618a461340d5a9fa)))) (q (q (ReplayFast.packedGroup 6 0x10c038804915f630bc02a801b00ae2fbc03d92fd0f361f34282800d09fe1fc460f407b809e010c00b8049185e015402e4049809e53f4038804f0de2010c02480550d3a2d246a58ab9190a36f4970404980e2013c00d807b161a2924a1e84ff009101ee00d8085009e022c27f8c750c5a1944314879b00f5022e00d8071009e005ca1e84ff04ad0216038804f00862d2455c87d7190901ee0388c89170e0ed41dd838705c20a1c906849d054901c603884ff009d01c685f8b1d002e300402780d50256015c62c830d0086332c0ee813f02ea3c6a02bd4fd009f42fc00b804f18022c74667946901aa015c03d8ccb00e218b40268b9880f742fc00b8c01163a51a406a85a5109e081c4e9940718b1015e85f801718022c74a3480d5199a18a41098cca809f005c027819d168e354403d80571a9e005c10989f480f7013c6a8827d0d6e005c027819d168e354402b807b0b4a213c10388252162536ca038c8280f701ec0068d4b00e218b430081fb178a209441787f50f420a1c18c816b1f1e0e0ca3186531a9a40741038599068a0f2203dd23d1a9601c43168bc5050e0c647c7838328c6101c80e83c880af51a401c404f802e013c5a68c3300ae01ec0b4801b010a34a4095943d1916193c4f887e2810b015c03d816900361694027801718660214a1e94071915021608e926280f7015c0278d61005a54e202bc04f1ab214dc0278d5900ae18b45e6807b2962006a03dc01718662d340268c8b0fae2af202bcd2905122d3400b8c33025627c402b8c8b287a069c00d40578c3e0e1c467404f809e015c03d8071010a022c59c8fb31491022e0fd882f0f4251a41da88a701410216096801b00e202145a4862d009a2b9a042c69103f620bc3d0882d0fde2094858807d076a513c1c3838f0722187c27e800d0c96161c255808511da0322042c62d053a28c455c407b80ae16942968057009e05a400d9199214220bc3d0807b28d20ed43a282fe80f7466403d8ae7018a061203dc169003606ac5868a0b026d015e027801700ae00b40a38213013a4804a34862b20ca2eda02bc04f015e42fc00580570c52013404e4057a17e002c5a49469009a348a027c017009e02e402b8629005a30ba027c017009e2fbc0b494b50035013e00b892b00fa118400d8c25070e187c3a2804e80e342fc00f823b1909015ea9380b8809f02345b940498242049c59c403d8c6e1cfca3784090ab616942bd402f8b6600bc146831f02fa0384763401f803e0cf411d8017180a0c3459086952bbe2a4a018c0171809007e096833d047652d45af901b104a42c400f8029802e311a00fd2e115a1006600b8bf28013058c043873c800359cc18280010d1219c4343800905f6006412d874b04e5006600080090d8200641b4800a8033000400482fb010a19ccae59555003e36ac3448687017a00a400c8dc10fda3692014c5bf1b91007e00082fb0ce61a24345868d04aa098c02494eb21d2146400640198d121a1c3e08cde801300240ac80db019a000436286770d821a1c345824f28ce57743f681c70b2a143a004c0010d8a1b04345868d049e10c446a801900520054b3094ef02862432000c6890ce61a3417d80010126023c00a83e703e201c46d78dbf1b2e04b414b80fb120a244447f86331bc1000600f800111aa220c07484dc8003007c00080f700621b04343826709e237246e180090bae035c38380ba803f036400080f700621b1434486c10d0e1a2c346830504c6099c01e8dab0012007c027815500ae099200fcdc9003e16242298dc30166371a00fc6c10ad613743958453003e211a01ec6710cee565a000c0310ce219dc343830500f601c406b80230116081c137914d012236ec6c8803d0002036c0ac83630fda369a000cd910cea235424288831bbe03a4930834d1b9e0b1c0d98dd900023772048c30500621a1c03d807101ae008c045820704de45340488d8b007a02fc07288d501d3128c72240e58ce219dc06d815906c61fb46d140bf8cee19d46da87bd088236e4075855f1b6e127c46a85d92ad9024618280310d0e01ec03880d70046022c103826f229a175c2ea809102b20d3446a8883017e00f42788dcd1bae0b1c0d981031ba902fe6c784a31b250246343807b01ae17542eb8031060a0c1c03880230116081c137914d0ce219dc1b180911bb61d6426e40918d82196401886770ce20c14343807b00e2035c011808b040e09bc8a68363060e128c0f2408b85f619c433b808b012245341308da90bae17546d68db1094623540ac836303723682048c6c50d121b04345868d04de363400484950bae4a346e1880d04b101ee018830500f61a2c183868705f61b1434486c10d1a3914045801500fa02ec43e82d704de1254946825912ba0a041b98108811736bc1308dc880f70c14018820704de453403e8dbb067a079c6c88e451bba03ac03d843523b21c4438d90e50f9208f405f84ae80f737746c8807b0019021633983e7001601c203dcdd922a211146e9407185f61a24343868d002a07c4b1c8dae8063096c182825d059e1b1434486770d821a1c345868d1b1a372400a803104a60074017814104b2257402b8d9f02ba008c096808480af1b140ad81bd079e036c279403184b60bec12e86871b1a09546d5803d1b920c1c124807d01ae00c40ac84f11b86174c2208dcb047e) (q (ReplayFast.packedGroup 6 0x1f343f7806b001a029401b812d00ae027c00d91ff008218a45088d46806f00dc001806b0d6222ec06040058a8e575400240a982ce05ac143819b0152127411484670c7e129a04cc19b0c7e1972035c4fd021a0c8c00181fb105e1e8441287cd006e04dc2a580ad29de01ac08e93ad040e478404c934f13861fb4092956f090611941f784d5003502662a5816f0aa901ae27e854b015a07ec41787a1104a1f6451581a324ce05940b6801b00d603e405e812503c253dc8fe406b82de02b40358098824b0b8405e8124826f13f409b813d025a04341918003006e1ac40a0885f028e229c0734147949601020a0c10d000607ec41280370a124eb209ed429006d04de01b9429217e13f40868323027e000c03e81dd0c5244b478d412587760352086c01718120296001803702ce08e4001803705f642fc08681671bea0a1c48a8f8f0d4a402405282ed02330b5c27a4115893a23ca086cafd006d039e0fd8823203e01f410a90b7218618c40864037a17e00da027c52f003500de001862d006e050c0fd882f0f4220b43f7874100fa0cf40968a11174a03b45344037826e00dc00181fb105e1e8441287510c5a2e6c5748a5f076a0eec15e80170232048402793ac806f039c09b800303f620bc3d0862d027a006c0928b9b2436059c0fd88250f9a0c64358837f06fa00dc0b7828d0082546408a4125827a006c001816701ce0c640fd807d0c5a04942308a690aa2430ca708387006e296a092c13d0036000c07381fb105e1e8441687ef0e8201f419e862d01da11845088ba481db161c99783bb142203b415e905d0e2a06cc2a78124827b04dc37240e7826e000c0fd882f0f4220b43f78823203e01f419e862d0c522e844808bd5076a0eec82e8587057a06cc073879322920e549c78142826f019c27d8729013e18b400d823b03f620bc3d088250f9a42c43a8807d10b24b6c06a8b7115ca0cb49978c51077504ce1d88c47027a0e34a06410d8e86006a036c09f00da360400d8023002e31140868b5d00ae35ac0f18d3b028e013464e814f14210436086802519bd0436086813316ba052c69d812b028204da0a5c141013e006c0998057028d03ce09080f2828301b404f801b02662d746c094291ad638fc0108c9d009a34ec0958c86826701b46c08067026501b602b8d6b004601b466f94b1028101b650e839f06121baca72874d00d9051e6b58b5d17b62b3ca198cdf02420a7c0c687570fe652c45088d80826f1be45ed4133826635ac09b8147076a1e6c3cc87d9203e027cab786d100361164aa14147823e35ac09b8133039e006c1da879b0f321f6480f86d30da218c43328f310a4e145a099c387071a327418c837f02ca3a2400d8017070e35ac50e81331bd600dc69d84b5092504ce1c68c9d063204cc000956e8287027c00d41419a76005c35386eb1192311209bc57d0a9a489471f4133870e0e3430f8c9c821b005c622410982123e8421e8f9a8213110c21b8fa6804f07ec04740018002009a083c00104650416000814c8207000410240fb80021cda07bc0010da903d6000814a81d3000448c40e580024c52070c0010219036e000954681b3000481540c580021b1a05fc00103f902f600091cc8167000434240af803e2a12054c1670c3e0a1c0cd875907a502860938c492985027629e801a8127199c3488695064e2fea047c0190d6206b4045c2270033000c00090bf002e006462e8c05003e1a54186809319a61adc41687ef222a04740f9801b1422551c6704019825a0062018c0010392178a00cd0bf002e0064018809d0142311c5ee8a23003e002c04789d3105e1e8414e808b07650286a5a809da17e006464f800b0972024c64790a1105a1fbc2c08a110a9a492400d409389f60062018d0bf003200c400f8c9f0d222584588800b050e12e427d854708ae08e424e81c9191e006c4228178806300fc00cc12d217e024401490bf01220064a5a90bf006202460488093150a52d45494093825a023c41787a10126035497e8c78812704b40478087104902460968c9f15a20f4469e408fa1422242042c0010fc901ee0009236804b00045bb401b8002006c378802480cf000485a4049861a0e343c14025a056012200dc025003604b403d4025809201ec042802500161d8c0338ccb296a3212033c025000601ea012c00100ce01240128609063242d4ab78017004d019e00080250c122dec02440258002019c0248b7b0092023c033807b0ec60284012862d002e30bc7d98ab8804b01243b18bc7004a0e1c04840258002012418c816700f607ec41287cd06fa0dfc012816f022a0fbc26784b30d5e392c0a5861d01524bba048c085173201ec03e8c24811f019c03d807d0d220214024808f02ce555c3168b9903ee00da047c0010092152404281670412355c4c7808da80e12e42d985b10c69022e1c3803680cf0124047808d000202b4174801707ba42d457e8319004e559c03384010115023e0008049216a023403d81fb104a1f3485887f500fa023c00b8afd063202e40138d27106e080a047c04915fa355a046d5d7009102160008b77009101ee024807b1ab2021457e8288811700049f680ad216a152c20c88451016009c23f40858092280403dc0010ec6575c5bd407187e2003202bc54300ab00044c7404980020f84024404f8ebe0632024c017009e) (ReplayFast.packedGroup 6 0x4676405d8002352202cc00118a5012e0008b90808f00045b4404580022df2020c0011b1100fe0008b04807b000458b402780022d0a00fc0250002021400d94331a8a009c00b80b903de007a013c001002e02e4a1986fe803f00040c0401982422482008c00101de18b4036400b813e07bc00d40078002001c674800b008a0004003943919d1002e077800a801f17f4006400b8002001c67494391bd5001e1358001002e02e406d8b65194e52c46a286ff134e1e1c3e980071ae602d496d801a800f000406d8b65002e02e4a5886ff000e1be45f240078002005c05c80db16ca52c41d8857d01fa01b437f8ca71a8a269c3c38755031a025c84f82e12829000e6f580018002007c045807d217e001c0ee8f93003e42fc00381dd0006000400584fd011601f419e85470996003c00c95d10ba2093c7c18f791f42079c12084e900961d843b284f11f621e9c8228f4b1c1e0fe400881508033003c00f90bf000e077400084fd011601f400681091f5d003e003800f0032000400f800b09fa485c04580170c72104c04a884b217e0774006849927c61b9c12f93170bd2127c13486170dd6195200cc001003e022c00b86390272026a007c3ef003e42fc00381dd0002002c27e802710561edc045807d067a003400785d1049e3e0c7bc8fab03ce13841208f1b0ed2439402387b50e22020c225844d1f4e03ac039807509e22ada007c01f217e001c0ee8001003e13f40068547007a11fc6f687030196453c24c400b80160064077803d002e0162005c019001600f437a80010a82007c9f7947b1bee0c1c1308255093e0794007400b8016000200cc03f003200fc01e801f002e1acc020800109fa005c01f803d2c1a0c6c0fc805f03b61abc0594041a28a000201fc03f0002101420b801f217e151c27e829b0ef610443f195d1001a212c357815703ba2c6c07f403fa17e0874000403d8002007c037808a803f019c00f811f007e000201dc1710035007e00f808f0d5e000401d84d90002007c047803b08261004081803d217e27fa01ec0010a924b7a01dc001003e023c2a4914509721abc09a812f007a575401d403d800200fc9e8403b863203d200fc4fd0001002e283808e800f13ec000c001015a002a000c007000642fc0008aaf003e02bc3518a4c803f001c85f80030122000c000812d15a2222c00580a7159a04440338ac0800300ec0038fb30d22000403390bf0006005c06a8007264a007c59e8c7900fa07ec9108781104a20bc1c3830f0ea242c43d0934f065a0eec0b2844f0305000685f800b000e005c001803b21420004412882f264a42c4a22832d01aa06dc59e403b800e04b400180628003002c00b90bf2856000c0038001014e0242000d0a1104a002c003812d05f6478410380a1000200e2014c1730035002e014800b067a00ec10389d3000d002e014800b05ca08ac10c8207008204b403e80bb0b4a0054003803d00723204348805d064e19b435b88230732407c2f3801a80bb002c03e812d2236320201ec029001601fc1f7803d0f0e1e243e9882f0bd500f6014800b05ca081c03f83ef025a01f4003801701260c9c3368a1e801700f400581fb104a42c402e8207000e010400b832d023e20ca02ec029008218dca8e400b805200f402e85a52332002c103803d00ba07ec41287cd2162001c03283ef278901968d980288017045c1f784031fbe002a02ec12d00ba2f0caa08007025a01740fd8825216200a400b8065241e081c42f832c80cb0584014405d83f6010401c882d0fde28440a1403d805200f45c2862b18fa223c047403d807a00a409686b100ba2e4c3158763195101760208007005200ec103803d2252209485887cd064e19b426783ef011100f601e8028808303bc014403b8c6e023a014c029000600ec660812d1a7a0104a5a8c78808300a4001803b19820cf403e81fb105a20bc3a087ef0f42010401c809f003603b45574041800600a45dd81fb00ce2cf401d88250ea2330400380f3155d00ee014800300760e5c63c403b804a001c1868029025a000c69e8691167a577c55740298076019c0148041000e000c85f8090808307ec41287d90f9a001c09380030076047c0208ac101ba039c46d801a808304b40018ad08077000c00b932500535114003c12d002e000c01d80290d22029457f8701000e0174a23801b214253b441287cd00ca582a003c029025a029485f806901760a4400b800312623014020800d2852000c00b8c05225220bc3d0882d0fde24c4348819d01c6001c325932f293a0e3c064404185f602ec8948017086a4fbc020819c80d3005c03440ad844a483c01640a58052005c077819d2936050a01ec12d007900a60968017014a02e47bb812d014a000c0168028814b04b400180290b4a005c01d894d212a029418c80fa814b000c01485a5283600f201dc067217e005c096819d0006029438080292142208c80f80ad0002000c00b8c05126e00ec053801b02662fca056c017033a428441287d90f9a047c0e780dd00350296aeb8161023d01a60018c470332015c00d949b0339002e072801a8003000c012809f0016006c0fd83192ade20944138459000201a485d880b1a7901ae39a801a807b00f40474041905e1e8441687ef0b02161c1da83bb091606cc06940379a8e05ac6a140038d62000c0fd8825105a))) (q (ReplayFast.packedGroup 6 0xeea009c02300ea02b403980870e7a1e6c3f5815f01c60ed41dd85870b0206bc1c7848b0191004604b80110646000c09f81dd0c5a00043158f1b1432001a006c06b010215343be400389fe0064017800309fe50cc43e800d09fa004c049801506261cb4ace401989fe0c8c00e800d000213f40098093000650cc00c816b005900662df862d005e01bc025804900c9004ea19800d09fe009427d84ff000602da006d26309fe13f4208829b0bee065402d8a4f236604c4109400389fe000c20b800324c6003409780030c9e005c109400d89fa000c00b85f70275000e00b854709fe13ec27e802f0026047402680250632010413a800d000601ec39d81dd01263e82006c04d00e6008c01286af097200c418c80012866077400185c30e764eb4ae8873d0fd63dcc0b1800d0b0d004e27f80010c5a006427f8012803313fc026801d00ca13ec022807300c60284001893b09720ae427f802311f6046c0b28019030e013c3ab854d0fe61602015c09904620096020801380ce009404c811f00c600ac046801280570264031811f005651740a2885b039a041c0be402b80ce004e0128099023e1d8c000803b0132007408f8763000200ac01a806900da01bc032855100ba012c34c838d061a528c2dd801280bb007404c806500ba047c01a831902720dfc06983871bc620ec3e687d901b901b604c811f0ec60102034c09900d101760158099023e05943b1800100760174034c62d00e9017604c801d023e1d8c00080350c5a019496087db0f9e5424011403b8c5a01ca01ac029006900ae00b817f005500d600e8059006a025406180cd019e0344466808503aa0ef201ac06700b2007404c811f007600d403e808501061294701403baa1a0e0c1c086812ced00d602c8099023e01a40be806d033e17344228035070600ec02e80830c3a13ac070406d80b201b404281bb22ed01b60368059013603e40638099023e027c11091a8813f08841c0409b81be08440dc8927003501b60e581d080d301a40368082810b00a402c80848133152c06c86f1000a03dc016404f8102013a04bc017005d013e028804e8127034c0078000801b10fc0064091888a0032047c4490019022e221800c8113111c006401b8a62006a042c5330035020e29a801a810311b400d407d88de006a036c471003501a6263801a80bb132400d40598a7e006a028c4c1003500fe0c48d3c805f00bca1c8045006718b40d08000805f007402c802f00660114316800101de067400f82430036067401785a50a5a46cc04883ef0c5d00cea148097005e007402c819d003e008404980050c3d00be003862b005a0112015c03f005e00ac003402f8c5618a402295d7000100ae01f802b000218b457e804480571d8c01f401f8a9a1544035401d96061a9c0b486eb003a1a04330801f04ce098c85285cb0005007e375856902d2047c8e386610056007c2ae8246803f1bac330830705c200acaaa805d003a1a0c00f8321063e15a40b4811f006642941378069014607140a9802f00a101a600b85ef02524dca019c1690dd6198400e86812782000c3759555006614140068577093100ce00e86eb0cc21a049e08307238e55541f982db00661b8c1d58505059100ce27482da80571bac3308169073a4b4c8cb8309287e05ea00ec169003a0b3437591c70cc256a418388d500660eac0a4401d8dd61984183802b006615a40b4811f0dd61964036801c80671bac36f81910dc50076019801d06fa03a4421405d8ad205a408f86eb0d520e9c994934112ca0412028c0010c5a018a017c017008604a405a80a50166029c84f80ae803f02fc0bb4005805a007c03494391c2613f424e805d0152044c57e8341005e02540558477006a0014085805080bb0c0493c401f802e00b402e80692872223c1ee801f05f2070c22b83a50232066a00fc05d111e0f74034849d003e50e41d4888f07ba0e0c17d86610102197404c810e80bb01a402e909b00010176006809f003601a4a148387287218a400395ab01a617f42cc805d00fa020c10385c50fee1f4c8ff408385f2070c054845680fb50e406a8091076a1e6c2848de880bb0e1c1f885c30072035404883b50f061e64186901f00fa378c1d3805c80db0eac353815280d30a1c016401f85f601a40dc9439003e077c07886a50059007e03481b92872078407886a52bae007a034c6f50b22031200fc01f000d01563148006805b001c016801f8c520002003c06d0a8e007c02a8007009a0222020c62d0001007e041809b003e023c034806d002e02e437c811d0162000a003c01f011e001c0208021013e02ea041c06d01060824001406d8286001c020806d010a022c06080030d8601b404280070082022c04d81e300450306016806d00d2005c05c811f003e023c04d80c10df101b6a1480ef00050006000806c8147000405140d780020402011c0010045034e00080d68197000436440c180021bfa05ec001160102ee0008f9e816b00044a340b3800225d2057c00111a502b60008906814f00044ed40a58002266a050c00115e1026e0008b64812f0004605409380022fe2048c0011851023e0008ce8811700046a240898002329a042c0011ae5020e0008a3680ff0004631407d800231fa03ac001178101ce0008bd680df00045d1406980022f92032c00117d1018e000890a80bf) (q (ReplayFast.packedGroup 5 0x327c64381428003000402b80330006003402380070bda04fc0088f1a8003015c0018001001e18a4017400f8002007c0038071001e18a40c9800316aa2acc0098a50801f18a40018007156604fc78d400d802a00340018037003a008401280d9001d0036006803b002a01c42cc869b000e0c3433784b50285003601d800d002a0074002802315a200c402280290b3900360018015000a003401b8025007d00360038015061a0074093800d00ae006484280870fd6006a006c007010e000c0028007002a009402b80350052049c34d830d0fd620ec366855100a2003409f8033210a00e42c340158006008c0028015005a001c63c8a850042021c3cd8984804b00a430640078082000c03b8057033a00ec0128033027e001c78d80130112022c013401389ae53ec3e68012800f000c0128077000a4c94091862d000e2b72007c003001e2d1200dc01b0b0d00e60458f1a805f003c5a040298c6200f200fc04100ae00ca00ac0390c5a007c003802f002e2dac01080d915be005417083bb0f3619440018028807300e40214047801e2cfa000c1970001011685f86d6808742940004041aa16000201ed4d9000100ee282800080731a840004037a17e035201ad0bf19a500ce85f81dc806342fc549402fa17e2e02016d0bf18b900462df801080530004a8580288057003c59e4029801e2c2a013c4d30b0d00960078af880431bc40004019800600040218d6d007201c400b819d29fa325c1868ac90072067400c9084801f0004010800f000a53f463c4021801e42fc00080d5004200943eb8043007d00960008043155d008600080430e01003e000800f0a0600e200fc36d0001003e00f8017000242fc06a857d003a141461581dd027e217c78d86f90c52003c01b8bc2803f0004a7e8007217e16dc06a862d2a5a2e1400f8020804753f4000401b81220022006c54d0aa20164006401983d2067200ad4490001004e047841c8013049c00440118b7a5062003c053000100160218001800e50e403c800100aa0014a1f82870c3e4834190811500c1001e0158006801b00a400d4007800e025c001800d0066032a006c007000600340198074801b001c03d809d012e00440f780330095001e00180970646004400380d7007a01fc37c804a800f025c1918003017a025c00e908921621e6c00c8007008e1be402f400780060074009908921621e6c00c877f203e1a64316862b0002001c00a800c8033019497e806e802b42243c387d309aa18b41f7862b000246cc0034013804e01d437c80d48023025c1918003017a000c04b839700220074032839700de01d4050801301de0004328879b1426) (ReplayFast.packedGroup 1 0xec00b80050082000c005800100ae2d4400f800700564c94526813f00123c6c04480128017008c00180010056001c09580570016001c095801d191e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37326 : (runProg 6 (evenMask 217) (s37326,get4 s37326 0) p37326).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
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
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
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
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h16 h28 h30 h46 h54 h64 h76 h84 h93 h94 h102 h104 h107 h108 h116 h120
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s37326 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3799,Z7795,(R u1 Z4 1)⟩,⟨(R u65 Z854 65),Z4655,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1743 102),Z5344,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2680,(R Z6743 u104 104),Z2680,Z2680⟩⟩,⟨⟨(R u84 Z186 84),(R Z4020 u76 76),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1053,(R Z4801 u76 76),Z1053,Z1053⟩,⟨(R (R u102 Z1975 102) u118 118),Z5472,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u121 Z2962 121),Z6849,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4237,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u120 Z1224 120),Z4947,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z5683,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3323,(R Z7053 u16 16),Z3323,Z3323⟩⟩,⟨⟨Z657,Z4438,Z657,Z657⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5209,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),Z5862,(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3564,(R (R Z7418 u16 16) u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3854,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z901 84),Z4691,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1788,Z5375,Z1788,Z1788⟩,⟨(R (R Z2767 u118 118) u125 125),Z6767,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z287,Z4058,Z287,Z287⟩,⟨(R u54 Z1095 54),(R Z4842 u76 76),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u71 Z2021 71),Z5499,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6881 u116 116),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z452,Z4274,Z452,Z452⟩,⟨(R u121 (R u93 Z1280 93) 121),Z4985,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2323,Z5707,Z2323,Z2323⟩,⟨Z3375,Z7104,Z3375,Z3375⟩⟩,⟨⟨(R Z702 u94 94),Z4474,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1589,Z5243,Z1589,Z1589⟩,⟨(R u57 Z2518 57),(R Z6294 u16 16),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3619,(R (R Z7466 u16 16) u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3886,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z941 u20 20),Z4732,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1828,Z5403,Z1828,Z1828⟩,⟨(R u120 Z2855 120),Z6794,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u7 Z317 7),Z4100,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),(R Z4883 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5611,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3200 126),Z6900,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z490 u76 76),Z4300,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1358,Z5017,Z1358,Z1358⟩,⟨(R u126 Z2386 126),Z5781,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3437,(R Z7189 u16 16),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z746 71),Z4510,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1639,Z5275,Z1639,Z1639⟩,⟨Z2576,(R Z6534 u28 28),Z2576,Z2576⟩,⟨Z3689,(R Z7589 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z88,(R Z3986 u76 76),Z88,Z88⟩,⟨(R u84 Z1007 84),(R Z4778 u76 76),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1895 u38 38),Z5439,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R Z6819 u28 28),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨Z334,Z4202,Z334,Z334⟩,⟨Z1182,Z4924,Z1182,Z1182⟩,⟨(R u108 Z2177 108),Z5642,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3259 u125 125),Z6958,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),Z4348,(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨Z1392,Z5047,Z1392,Z1392⟩,⟨(R u107 Z2428 107),Z5833,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3500,(R Z7301 u16 16),Z3500,Z3500⟩⟩,⟨⟨(R Z809 u76 76),Z4623,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u65 Z1695 65),Z5305,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2651,(R Z6710 u116 116),Z2651,Z2651⟩,⟨Z3752,(R Z7716 u116 116),Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3806,(R Z7809 u104 104),(R u1 Z12 1)⟩,⟨Z873,Z4667,Z873,Z873⟩,⟨(R u102 Z1750 102),Z5348,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2719,Z6751,Z2719,Z2719⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4027 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u93 Z1060 93),(R Z4811 u76 76),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u7 Z1984 7),Z5484,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6858 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4247,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u120 Z1228 120),Z4954,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u108 Z2280 108),Z5688,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3333,(R Z7070 u16 16),Z3333,Z3333⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4446,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1558,Z5215,Z1558,Z1558⟩,⟨(R u108 Z2481 108),Z5871,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3570,(R (R Z7445 u16 16) u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3861,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z905 84),Z4702,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u107 Z1796 107),Z5380,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z6774 u104 104),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u102 Z291 102),Z4063,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1108,(R Z4847 u76 76),Z1108,Z1108⟩,⟨Z2035,Z5505,Z2035,Z2035⟩,⟨(R u121 Z3057 121),Z6887,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z457,Z4283,Z457,Z457⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z4992,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2334,Z5766,Z2334,Z2334⟩,⟨Z3385,(R Z7131 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z716 7),Z4489,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u93 Z1594 93),Z5250,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u121 Z2542 121),Z6350,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3635,(R (R Z7474 u16 16) u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3915,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z945 84),(R Z4743 u76 76),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1837,Z5408,Z1837,Z1837⟩,⟨(R u120 Z2859 120),Z6803,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z321 71),Z4106,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),(R Z4888 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2128 121),Z5616,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3211,Z6918,Z3211,Z3211⟩⟩,⟨⟨Z496,Z4310,Z496,Z496⟩,⟨Z1369,Z5030,Z1369,Z1369⟩,⟨(R u126 Z2393 126),Z5788,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3446,(R Z7199 u16 16),Z3446,Z3446⟩⟩,⟨⟨Z754,Z4564,Z754,Z754⟩,⟨Z1651,Z5287,Z1651,Z1651⟩,⟨(R (R Z2607 u116 116) u118 118),(R (R Z6562 u28 28) u116 116),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3696,(R Z7594 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3992 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1017 84),(R Z4783 u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u102 Z1902 102),Z5446,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u57 Z2945 57),(R Z6824 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4207,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1205 u20 20) u56 56),Z4930,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z5648,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u126 Z3291 126),Z6976,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z621,Z4352,Z621,Z621⟩,⟨(R u84 Z1425 84),Z5056,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u107 Z2433 107),Z5839,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3506,(R Z7355 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u1 Z817 1),Z4631,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1703 65),Z5312,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2657,(R Z6716 u16 16),Z2657,Z2657⟩,⟨Z3758,(R Z7741 u28 28),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3823,(R Z7830 u116 116),(R u1 Z16 1)⟩,⟨(R Z887 u20 20),Z4675,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 Z1755 102),Z5355,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2735,Z6757,Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4034 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1076,(R Z4831 u76 76),Z1076,Z1076⟩,⟨(R u7 Z1992 7),Z5489,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3019 57),(R Z6864 u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4252,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1265 121),Z4960,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2295,Z5693,Z2295,Z2295⟩,⟨Z3351,(R Z7074 u16 16),Z3351,Z3351⟩⟩,⟨⟨Z680,Z4452,Z680,Z680⟩,⟨Z1563,Z5220,Z1563,Z1563⟩,⟨(R u108 Z2493 108),(R Z6022 u116 116),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3610,(R (R Z7450 u16 16) u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z909,Z4707,Z909,Z909⟩,⟨(R u107 Z1808 107),Z5393,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2825,(R Z6785 u16 16),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z304 7),Z4074,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z4863 u76 76),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2055 u56 56),Z5591,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3071,(R Z6891 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z476,Z4289,Z476,Z476⟩,⟨Z1322,Z4997,Z1322,Z1322⟩,⟨(R Z2344 u125 125),Z5770,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3422,Z7149,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z723 7),Z4494,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1606,Z5254,Z1606,Z1606⟩,⟨(R u121 Z2550 121),Z6398,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3647,(R (R Z7486 u16 16) u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3959,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z958,(R Z4747 u76 76),Z958,Z958⟩,⟨(R u108 Z1846 108),Z5414,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2865,Z6809,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z326 71),Z4115,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1163 71),(R Z4893 u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5631,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6934 u16 16),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z519 u43 43),Z4320,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1375,Z5036,Z1375,Z1375⟩,⟨Z2404,Z5821,Z2404,Z2404⟩,⟨Z3452,(R Z7251 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z798,Z4571,Z798,Z798⟩,⟨(R Z1656 u94 94),Z5292,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2613,Z6602,Z2613,Z2613⟩,⟨Z3712,(R Z7616 u116 116),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4002 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z4789 u76 76),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1914,Z5452,Z1914,Z1914⟩,⟨(R u121 Z2949 121),Z6833,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4223,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u120 Z1212 120),Z4935,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z5666,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6992 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z632,Z4362,Z632,Z632⟩,⟨(R u84 Z1435 84),Z5198,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u107 Z2438 107),Z5845,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3524,(R (R Z7401 u16 16) u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z830 1),Z4644,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1726,Z5320,Z1726,Z1726⟩,⟨(R Z2661 u116 116),Z6720,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3763,(R (R Z7752 u28 28) u116 116),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3833,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z894 84),Z4686,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1762,Z5359,Z1762,Z1762⟩,⟨Z2758,(R Z6762 u116 116),Z2758,Z2758⟩⟩,⟨⟨Z268,(R Z4044 u76 76),Z268,Z268⟩,⟨(R u54 Z1086 54),(R Z4836 u76 76),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u7 Z1997 7),Z5494,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3031 57),(R Z6869 u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4264,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z4965,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5698,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3357,(R Z7079 u16 16),Z3357,Z3357⟩⟩,⟨⟨Z691,Z4463,Z691,Z691⟩,⟨(R u93 Z1581 93),Z5239,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u57 Z2509 57),(R Z6110 u16 16),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3614,(R (R Z7459 u16 16) u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3881,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z932,Z4718,Z932,Z932⟩,⟨Z1821,Z5398,Z1821,Z1821⟩,⟨(R Z2850 u56 56),(R Z6790 u16 16),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z312 7),Z4091,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1132 7),(R Z4877 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5596,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6895,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z486,Z4294,Z486,Z486⟩,⟨(R Z1339 u94 94),Z5013,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u126 Z2377 126),Z5775,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3428,(R (R Z7165 u104 104) u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z739 71),Z4498,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5270,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u54 Z2566 54),(R Z6430 u104 104),(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3663,(R Z7524 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3976 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z999 84),(R Z4772 u76 76),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1871,Z5435,Z1871,Z1871⟩,⟨(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R Z6813 u104 104),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z330 71),Z4191,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1171 71),(R Z4900 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 Z2164 108),Z5637,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3247,(R (R Z6941 u16 16) u104 104),Z3247,Z3247⟩⟩,⟨⟨(R u107 Z538 107),Z4339,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1388,Z5042,Z1388,Z1388⟩,⟨Z2415,Z5826,Z2415,Z2415⟩,⟨Z3488,(R Z7276 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R Z805 u76 76),Z4583,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u1 Z1672 1),Z5298,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2629,(R Z6646 u116 116),Z2629,Z2629⟩,⟨Z3735,(R Z7690 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4011 u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1046,(R Z4794 u76 76),Z1046,Z1046⟩,⟨(R u102 Z1959 102),Z5467,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u121 Z2955 121),(R Z6842 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4232,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1220 84),Z4942,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u107 Z2241 107),Z5671,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3306 126),(R Z7000 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u93 Z641 93),Z4422,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1487 93),Z5203,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u107 Z2446 107),Z5855,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3547,(R (R Z7409 u16 16) u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z847 65),Z4648,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1737 u38 38),Z5325,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2665,Z6731,Z2665,Z2665⟩,⟨Z3784,(R (R Z7768 u28 28) u116 116),Z3784,Z3784⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3800,(R Z7798 u104 104),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),Z4658,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1744 102),Z5345,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R (R Z2688 u20 20) u56 56),(R Z6746 u116 116),(R (R Z2688 u20 20) u56 56),(R (R Z2688 u20 20) u56 56)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4022 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u93 Z1054 93),(R Z4806 u76 76),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z5481,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u121 Z2963 121),(R Z6851 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4239,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1225 84),Z4948,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z5685,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3326,Z7062,Z3326,Z3326⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),Z4439,(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5210,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z5864,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3566,(R (R Z7421 u16 16) u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3858,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z902 84),Z4692,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1790 u43 43),Z5376,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6768,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u102 Z288 102),Z4059,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1097 u30 30),(R Z4843 u76 76),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2022 71),Z5501,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3048 121),Z6884,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z453,Z4275,Z453,Z453⟩,⟨Z1288,Z4987,Z1288,Z1288⟩,⟨Z2325,Z5762,Z2325,Z2325⟩,⟨Z3380,Z7112,Z3380,Z3380⟩⟩,⟨⟨(R Z703 u94 94),Z4476,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u93 Z1590 93),Z5245,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u121 Z2535 121),(R Z6298 u16 16),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3620,(R (R Z7469 u16 16) u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3895 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z942 u20 20),(R Z4734 u76 76),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1830,Z5404,Z1830,Z1830⟩,⟨(R u120 Z2856 120),Z6795,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z318 71),Z4102,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1143 7),(R Z4884 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5612,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3202 126),Z6905,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z491,Z4306,Z491,Z491⟩,⟨(R Z1363 u28 28),Z5019,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 (R u102 Z2388 102) 126),Z5782,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3439,(R Z7191 u16 16),Z3439,Z3439⟩⟩,⟨⟨(R u71 Z748 71),Z4558,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1640,Z5276,Z1640,Z1640⟩,⟨(R u54 Z2579 54),(R Z6542 u28 28),(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3690,(R Z7590 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3988 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1008 84),(R Z4779 u76 76),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u102 Z1898 102),Z5441,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u57 Z2939 57),Z6821,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4203,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1184,Z4925,Z1184,Z1184⟩,⟨Z2187,Z5643,Z2187,Z2187⟩,⟨(R Z3260 u125 125),(R Z6961 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),Z4349,(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨Z1393,Z5049,Z1393,Z1393⟩,⟨Z2429,Z5834,Z2429,Z2429⟩,⟨Z3501,Z7314,Z3501,Z3501⟩⟩,⟨⟨(R Z810 u76 76),Z4624,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u65 Z1698 65),Z5306,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2652,Z6713,Z2652,Z2652⟩,⟨Z3754,(R Z7734 u28 28),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3817,(R (R Z7810 u104 104) u116 116),(R u1 Z13 1)⟩,⟨Z882,Z4668,Z882,Z882⟩,⟨(R u102 Z1751 102),Z5350,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u54 Z2722 54),Z6752,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4028 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u93 Z1064 93),(R Z4826 u76 76),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u7 Z1986 7),Z5486,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6861 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4248,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,Z4956,Z1235,Z1235⟩,⟨(R u108 Z2282 108),Z5689,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3337,(R Z7071 u16 16),Z3337,Z3337⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4447,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1559,Z5216,Z1559,Z1559⟩,⟨(R u108 Z2486 108),Z5978,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3572,(R (R Z7446 u16 16) u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3862,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z906 84),Z4703,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1797,Z5381,Z1797,Z1797⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z6780 u16 16),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u102 Z292 102),Z4064,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1114,(R Z4848 u76 76),Z1114,Z1114⟩,⟨Z2048,Z5508,Z2048,Z2048⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6888,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z459,Z4284,Z459,Z459⟩,⟨(R (R Z1312 u28 28) u58 58),Z4994,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2336,Z5767,Z2336,Z2336⟩,⟨Z3386,(R Z7134 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z719 7),Z4490,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u93 Z1595 93),Z5251,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u121 Z2544 121),(R Z6362 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3642,(R (R Z7477 u16 16) u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3935,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z947 84),(R Z4744 u76 76),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1839 u44 44),Z5410,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u120 Z2860 120),Z6806,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z322 71),Z4107,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),(R Z4889 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2136,Z5626,Z2136,Z2136⟩,⟨Z3231,Z6920,Z3231,Z3231⟩⟩,⟨⟨Z499,Z4311,Z499,Z499⟩,⟨Z1372,Z5032,Z1372,Z1372⟩,⟨(R u126 (R u102 Z2394 102) 126),Z5817,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3447,(R (R Z7200 u16 16) u116 116),Z3447,Z3447⟩⟩,⟨⟨Z787,Z4566,Z787,Z787⟩,⟨Z1652,Z5288,Z1652,Z1652⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6566 u28 28),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3707,(R (R Z7595 u28 28) u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3998 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z4784 u76 76),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u102 Z1903 102),Z5448,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u57 Z2946 57),Z6826,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4215,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1207 u20 20) u56 56),Z4931,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z5649,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z6977 u104 104),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R Z625 u29 29),Z4353,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1427,Z5193,Z1427,Z1427⟩,⟨(R u107 Z2434 107),Z5841,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3517,(R Z7356 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u1 Z823 1),Z4635,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1704 65),Z5314,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2658,Z6717,Z2658,Z2658⟩,⟨Z3759,(R (R Z7743 u28 28) u104 104),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3824,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z888 u20 20),Z4676,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u102 Z1756 102),Z5356,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2738,Z6758,Z2738,Z2738⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4035 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1077,(R Z4832 u76 76),Z1077,Z1077⟩,⟨(R u7 Z1993 7),Z5490,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3020 57),Z6866,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4254,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z4961,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2310,Z5694,Z2310,Z2310⟩,⟨Z3352,(R Z7075 u16 16),Z3352,Z3352⟩⟩,⟨⟨Z683,Z4455,Z683,Z683⟩,⟨(R Z1577 u29 29),Z5221,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u108 Z2499 108),Z6026,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3611,(R (R (R Z7451 u16 16) u28 28) u116 116),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3868,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z910,Z4714,Z910,Z910⟩,⟨Z1814,Z5395,Z1814,Z1814⟩,⟨Z2836,(R Z6786 u16 16),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z305 7),Z4082,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z4864 u76 76),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2083,Z5592,Z2083,Z2083⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6892,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z483,Z4290,Z483,Z483⟩,⟨Z1328,Z4998,Z1328,Z1328⟩,⟨(R Z2345 u125 125),Z5772,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3424,(R Z7153 u104 104),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z725 7),Z4495,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5256,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2551 121),(R Z6410 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3649,(R Z7487 u16 16),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3967,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z969,(R Z4749 u76 76),Z969,Z969⟩,⟨(R u108 Z1853 108),Z5417,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2866,Z6810,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z327 71),Z4116,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1165 71),(R Z4894 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2160 u44 44) u58 58),Z5632,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z6936 u16 16) u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z531,Z4322,Z531,Z531⟩,⟨Z1376,Z5037,Z1376,Z1376⟩,⟨Z2405,Z5822,Z2405,Z2405⟩,⟨Z3454,(R (R Z7255 u28 28) u116 116),Z3454,Z3454⟩⟩,⟨⟨Z799,Z4574,Z799,Z799⟩,⟨(R Z1658 u94 94),Z5293,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2619,(R Z6622 u116 116),Z2619,Z2619⟩,⟨Z3713,(R (R Z7625 u104 104) u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z141,(R Z4003 u76 76),Z141,Z141⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z4791 u76 76),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1923,Z5453,Z1923,Z1923⟩,⟨(R u121 Z2951 121),(R Z6834 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4226,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z4936,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u107 Z2230 107),Z5667,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3303 126),(R Z6994 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u93 Z635 93),Z4363,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u84 Z1438 84),Z5200,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u107 Z2439 107),Z5848,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3531,(R Z7404 u16 16),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z840 65),Z4645,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1732,Z5321,Z1732,Z1732⟩,⟨(R Z2662 u116 116),Z6724,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3764,(R Z7753 u28 28),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3835,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z895,Z4687,Z895,Z895⟩,⟨Z1765,Z5361,Z1765,Z1765⟩,⟨Z2761,(R Z6764 u16 16),Z2761,Z2761⟩⟩,⟨⟨(R Z269 u38 38),(R Z4046 u76 76),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1088,(R Z4837 u76 76),Z1088,Z1088⟩,⟨(R u71 Z2016 71),Z5495,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3033 57),Z6871,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z436,Z4265,Z436,Z436⟩,⟨(R u121 Z1276 121),Z4979,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5701,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3359,(R (R Z7080 u16 16) u116 116),Z3359,Z3359⟩⟩,⟨⟨Z693,Z4464,Z693,Z693⟩,⟨(R u93 Z1582 93),Z5240,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u57 Z2512 57),(R Z6130 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3615,(R Z7461 u16 16),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3882,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z935,Z4719,Z935,Z935⟩,⟨Z1822,Z5399,Z1822,Z1822⟩,⟨(R u120 Z2852 120),(R (R Z6791 u16 16) u116 116),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u7 Z314 7),Z4095,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1135 7),(R Z4879 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2115 121),Z5597,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u108 Z3107 108),(R Z6896 u104 104),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z487 u76 76),Z4295,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1340 u94 94),Z5014,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u126 Z2380 126),Z5777,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3430,(R Z7173 u16 16),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z740 71),Z4499,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5271,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u54 Z2567 54),(R Z6442 u116 116),(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3665,(R Z7568 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3982 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1001 84),(R Z4774 u76 76),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1885,Z5436,Z1885,Z1885⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6815,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z331 71),Z4192,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1172 71),(R Z4903 u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2166 108),Z5638,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3255,Z6947,Z3255,Z3255⟩⟩,⟨⟨(R Z540 u76 76),Z4342,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1389,Z5043,Z1389,Z1389⟩,⟨Z2417,Z5827,Z2417,Z2417⟩,⟨Z3489,(R (R Z7285 u104 104) u116 116),Z3489,Z3489⟩⟩,⟨⟨(R Z806 u76 76),Z4584,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u65 Z1689 65),Z5301,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2632,Z6650,Z2632,Z2632⟩,⟨Z3737,(R Z7694 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4012 u76 76),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1048 u29 29),(R Z4795 u76 76),(R Z1048 u29 29),(R Z1048 u29 29)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z5468,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R u121 Z2956 121),(R (R Z6843 u28 28) u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z386 u104 104),Z4234,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z4944,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z5680,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3318,(R Z7025 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u93 Z644 93),Z4430,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1490 93),Z5204,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2451,Z5856,Z2451,Z2451⟩,⟨Z3550,(R (R Z7413 u16 16) u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z849 65),Z4650,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1738 u38 38),Z5326,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2668,(R Z6733 u16 16),Z2668,Z2668⟩,⟨Z3789,(R Z7777 u104 104),Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3803,Z7800,(R u1 Z6 1)⟩,⟨Z859,Z4659,Z859,Z859⟩,⟨Z1746,Z5346,Z1746,Z1746⟩,⟨(R (R Z2689 u20 20) u56 56),Z6748,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨Z194,(R Z4023 u76 76),Z194,Z194⟩,⟨Z1056,(R Z4807 u76 76),Z1056,Z1056⟩,⟨Z1977,Z5482,Z1977,Z1977⟩,⟨(R (R u121 Z2964 121) u125 125),Z6856,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u1 Z401 1),Z4240,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z4950,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z5686,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3327,(R Z7068 u16 16),Z3327,Z3327⟩⟩,⟨⟨(R (R Z674 u16 16) u46 46),Z4442,(R (R Z674 u16 16) u46 46),(R (R Z674 u16 16) u46 46)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5212,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),Z5865,(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3568,(R Z7428 u16 16),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3859,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z903 84),Z4695,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1791 u43 43),Z5377,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6772,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u102 Z289 102),Z4060,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1103,(R Z4844 u76 76),Z1103,Z1103⟩,⟨(R u71 Z2023 71),Z5502,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3055 121),Z6885,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z455,Z4276,Z455,Z455⟩,⟨Z1296,Z4989,Z1296,Z1296⟩,⟨Z2330,Z5763,Z2330,Z2330⟩,⟨Z3382,(R Z7128 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z704 u94 94),Z4482,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u93 Z1591 93),Z5246,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u121 Z2538 121),(R (R Z6310 u16 16) u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3632,(R Z7471 u16 16),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3899,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z943,(R Z4735 u76 76),Z943,Z943⟩,⟨Z1831,Z5406,Z1831,Z1831⟩,⟨(R u120 Z2857 120),Z6799,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z319 71),Z4103,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1145 7),(R Z4885 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5613,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3205 126),(R Z6907 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z492 u76 76),Z4307,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1364 u28 28),Z5020,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2390 126),Z5784,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3443,(R (R Z7192 u16 16) u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z749 71),Z4559,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1642,Z5285,Z1642,Z1642⟩,⟨(R Z2584 u58 58),(R Z6546 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3691,(R Z7591 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3990 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1010 84),(R Z4780 u76 76),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u102 Z1899 102),Z5442,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u57 Z2940 57),Z6822,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4204,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1196,Z4927,Z1196,Z1196⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5645,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R Z3261 u125 125),(R Z6972 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z599,Z4350,Z599,Z599⟩,⟨Z1421,Z5052,Z1421,Z1421⟩,⟨Z2430,Z5837,Z2430,Z2430⟩,⟨Z3503,(R Z7322 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z811,Z4627,Z811,Z811⟩,⟨(R u65 Z1700 65),Z5308,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2655,Z6714,Z2655,Z2655⟩,⟨Z3756,(R Z7738 u28 28),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3818,(R Z7824 u104 104),(R u1 Z14 1)⟩,⟨Z884,Z4673,Z884,Z884⟩,⟨Z1752,Z5351,Z1752,Z1752⟩,⟨(R u54 Z2725 54),Z6753,(R u54 Z2725 54),(R u54 Z2725 54)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4030 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u93 Z1067 93),(R Z4828 u76 76),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u7 Z1987 7),Z5487,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6862,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4250,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1239 57),Z4958,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2285 108),Z5691,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3339,(R (R Z7072 u16 16) u28 28),Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4448,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1560,Z5217,Z1560,Z1560⟩,⟨(R u108 Z2487 108),(R Z5990 u28 28),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3575,(R (R Z7447 u16 16) u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3863,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z907,Z4704,Z907,Z907⟩,⟨(R u107 Z1799 107),Z5390,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R (R Z6783 u16 16) u28 28),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u102 Z293 102),Z4070,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z4860 u76 76),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R Z2052 u38 38),Z5588,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u121 Z3059 121),Z6889,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z472,Z4286,Z472,Z472⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z4995,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2339,Z5768,Z2339,Z2339⟩,⟨Z3388,(R (R Z7135 u28 28) u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z720 7),Z4491,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1598,Z5252,Z1598,Z1598⟩,⟨(R u121 Z2547 121),Z6374,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3644,(R (R Z7480 u16 16) u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3951,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z950 84),(R Z4745 u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1842 u44 44),Z5411,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2862,Z6807,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z324 71),Z4108,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1158 71),(R Z4890 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2145,Z5628,Z2145,Z2145⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6922 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z514,Z4312,Z514,Z514⟩,⟨Z1373,Z5034,Z1373,Z1373⟩,⟨Z2401,Z5818,Z2401,Z2401⟩,⟨Z3449,(R Z7217 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z788,Z4567,Z788,Z788⟩,⟨(R Z1654 u94 94),Z5290,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2611 u118 118),Z6574,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3708,(R Z7596 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3999 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4786 u76 76),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u102 Z1905 102),Z5449,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u57 Z2947 57),Z6828,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4221,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1208 u20 20) u56 56),Z4932,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z5652,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u126 Z3293 126),Z6979,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u93 Z628 93),Z4355,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u84 Z1429 84),Z5195,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2435,Z5842,Z2435,Z2435⟩,⟨Z3519,(R Z7359 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u1 Z825 1),Z4642,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1706,Z5315,Z1706,Z1706⟩,⟨Z2659,Z6718,Z2659,Z2659⟩,⟨Z3760,(R (R Z7746 u28 28) u116 116),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3825,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z891 84),Z4678,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u102 Z1757 102),Z5357,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2745 u61 61),(R Z6759 u104 104),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4042 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1079,(R Z4833 u76 76),Z1079,Z1079⟩,⟨(R u7 Z1995 7),Z5492,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3022 57),(R Z6867 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4262,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1270 121),Z4962,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2313,Z5696,Z2313,Z2313⟩,⟨Z3353,(R Z7076 u16 16),Z3353,Z3353⟩⟩,⟨⟨Z685,Z4456,Z685,Z685⟩,⟨(R Z1579 u29 29),Z5235,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R Z2504 u104 104),Z6030,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3612,(R (R Z7452 u16 16) u28 28),Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z915,Z4715,Z915,Z915⟩,⟨Z1818,Z5396,Z1818,Z1818⟩,⟨(R Z2848 u56 56),(R Z6787 u16 16),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z306 7),Z4083,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z4866 u76 76),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u57 Z2089 57),Z5593,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6893,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z484,Z4291,Z484,Z484⟩,⟨(R Z1336 u94 94),Z5000,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2346 u125 125),Z5773,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3425,Z7155,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z733 71),Z4496,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5257,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2556,Z6422,Z2556,Z2556⟩,⟨Z3651,(R Z7491 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3974 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z997 84),(R Z4750 u76 76),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u108 Z1859 108),Z5431,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2877,Z6811,Z2877,Z2877⟩⟩,⟨⟨(R u71 Z328 71),Z4118,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1167 71),(R Z4897 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5634,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3245,(R Z6939 u16 16),Z3245,Z3245⟩⟩,⟨⟨(R u107 Z532 107),Z4324,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1384,Z5038,Z1384,Z1384⟩,⟨Z2409,Z5823,Z2409,Z2409⟩,⟨Z3456,(R Z7273 u104 104),Z3456,Z3456⟩⟩,⟨⟨Z800,Z4575,Z800,Z800⟩,⟨(R u1 Z1663 1),Z5294,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2620,(R Z6634 u104 104),Z2620,Z2620⟩,⟨Z3715,(R Z7645 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4004 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1023,(R Z4792 u76 76),Z1023,Z1023⟩,⟨(R u102 Z1955 102),Z5465,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u121 Z2952 121),(R Z6840 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4230,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u120 Z1217 120),Z4937,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u107 Z2233 107),Z5668,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6995 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u93 Z637 93),Z4364,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R Z1443 u76 76),Z5201,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u107 Z2440 107),Z5849,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3545,(R (R Z7406 u16 16) u104 104),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z843 65),Z4646,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1734 u38 38),Z5322,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2663 u116 116),Z6725,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3776,(R Z7756 u28 28),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3837,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z897,Z4688,Z897,Z897⟩,⟨Z1768,Z5362,Z1768,Z1768⟩,⟨Z2764,Z6765,Z2764,Z2764⟩⟩,⟨⟨(R Z270 u38 38),Z4055,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u54 Z1089 54),(R Z4839 u76 76),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u71 Z2018 71),Z5497,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3045 121),(R Z6875 u104 104),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z440,Z4266,Z440,Z440⟩,⟨(R u121 Z1277 121),Z4983,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5703,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3372,Z7092,Z3372,Z3372⟩⟩,⟨⟨(R Z699 u94 94),Z4466,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u93 Z1583 93),Z5241,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u57 Z2515 57),(R Z6162 u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3616,(R (R Z7463 u16 16) u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3883,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z938 u20 20),Z4730,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1824,Z5401,Z1824,Z1824⟩,⟨(R u120 Z2853 120),(R Z6792 u16 16),(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R u7 Z315 7),Z4098,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1137 7),(R Z4881 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2117 121),Z5609,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u108 Z3116 108),Z6898,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z488 u76 76),Z4296,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1341,Z5015,Z1341,Z1341⟩,⟨(R u126 (R u102 Z2382 102) 126),Z5778,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3433,(R Z7178 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u71 Z742 71),Z4506,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1637,Z5272,Z1637,Z1637⟩,⟨(R u54 Z2572 54),Z6446,(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3666,(R Z7578 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3983 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1002 84),(R Z4776 u76 76),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1893 u38 38),Z5437,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),Z6817,(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z332 71),Z4195,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),Z4921,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2173 108),Z5639,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3257,Z6950,Z3257,Z3257⟩⟩,⟨⟨Z548,Z4345,Z548,Z548⟩,⟨Z1390,Z5045,Z1390,Z1390⟩,⟨(R Z2426 u43 43),Z5830,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3491,(R Z7295 u16 16),Z3491,Z3491⟩⟩,⟨⟨(R Z807 u76 76),Z4586,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u65 Z1692 65),Z5302,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2634,(R (R Z6682 u104 104) u116 116),Z2634,Z2634⟩,⟨Z3739,(R (R Z7695 u28 28) u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4018 u76 76),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1049 u29 29),(R Z4797 u76 76),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z5469,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u121 Z2957 121),(R (R Z6846 u28 28) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z387,Z4235,Z387,Z387⟩,⟨Z1222,Z4945,Z1222,Z1222⟩,⟨(R u108 (R u107 Z2270 107) 108),Z5681,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3319,(R Z7038 u16 16),Z3319,Z3319⟩⟩,⟨⟨Z647,Z4431,Z647,Z647⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5206,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2454,Z5858,Z2454,Z2454⟩,⟨Z3551,(R Z7415 u16 16),Z3551,Z3551⟩⟩,⟨⟨(R u65 Z851 65),Z4651,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1739 102),Z5340,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2669,Z6735,Z2669,Z2669⟩,⟨Z3793,Z7779,Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3805,(R Z7801 u116 116),(R u1 Z7 1)⟩,⟨Z864,Z4666,Z864,Z864⟩,⟨(R u102 Z1749 102),Z5347,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R (R Z2691 u20 20) u56 56),(R Z6749 u16 16),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4026 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u93 Z1058 93),(R Z4809 u76 76),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u7 Z1981 7),Z5483,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6857,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z402 1),Z4245,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z4951,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u108 Z2279 108),Z5687,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3331,(R Z7069 u16 16),Z3331,Z3331⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4443,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1553,Z5214,Z1553,Z1553⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),Z5868,(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3569,(R (R Z7444 u16 16) u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3860,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z904 84),Z4696,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u107 Z1793 107),Z5378,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R Z2771 u125 125),Z6773,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z290,Z4062,Z290,Z290⟩,⟨Z1105,(R Z4845 u76 76),Z1105,Z1105⟩,⟨(R Z2024 u104 104),Z5504,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6886 u16 16),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z456,Z4282,Z456,Z456⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z4990,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2332,Z5764,Z2332,Z2332⟩,⟨Z3384,(R Z7130 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z705,Z4486,Z705,Z705⟩,⟨(R u93 Z1592 93),Z5248,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u121 Z2541 121),(R (R Z6342 u16 16) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3633,(R (R Z7472 u16 16) u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3911,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z944 84),(R Z4739 u76 76),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1834,Z5407,Z1834,Z1834⟩,⟨(R u120 Z2858 120),Z6800,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z320 71),Z4104,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),(R Z4887 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2126 121),Z5615,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),(R Z6917 u16 16),(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126)⟩⟩,⟨⟨Z493,Z4308,Z493,Z493⟩,⟨(R Z1365 u28 28),Z5029,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z5785,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3445,(R Z7195 u16 16),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z751 71),Z4562,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1649,Z5286,Z1649,Z1649⟩,⟨Z2596,(R (R Z6550 u28 28) u104 104),Z2596,Z2596⟩,⟨Z3694,(R (R Z7592 u28 28) u104 104),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3991 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1013 84),(R Z4782 u76 76),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u102 Z1900 102),Z5444,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u57 Z2941 57),Z6823,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4205,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1203 u20 20),Z4929,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z5646,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R Z3263 u125 125),Z6975,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R Z620 u29 29),Z4351,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u84 Z1422 84),Z5053,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2431,Z5838,Z2431,Z2431⟩,⟨Z3505,Z7337,Z3505,Z3505⟩⟩,⟨⟨(R u1 Z814 1),Z4630,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1701 65),Z5309,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2656,Z6715,Z2656,Z2656⟩,⟨Z3757,(R (R Z7739 u28 28) u116 116),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3821,(R (R Z7825 u104 104) u116 116),(R u1 Z15 1)⟩,⟨(R Z885 u20 20),Z4674,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1754,Z5353,Z1754,Z1754⟩,⟨(R u54 Z2729 54),Z6756,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4031 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1072,(R Z4830 u76 76),Z1072,Z1072⟩,⟨(R u7 Z1990 7),Z5488,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3018,Z6863,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z422 65),Z4251,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1244 57),Z4959,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 (R Z2294 u76 76) 108),Z5692,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3341,(R Z7073 u16 16),Z3341,Z3341⟩⟩,⟨⟨Z679,Z4451,Z679,Z679⟩,⟨Z1562,Z5218,Z1562,Z1562⟩,⟨Z2490,Z6002,Z2490,Z2490⟩,⟨Z3579,(R (R (R Z7448 u16 16) u28 28) u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3864,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z908,Z4706,Z908,Z908⟩,⟨(R u107 Z1805 107),Z5391,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R u54 (R Z2795 u38 38) 54) u56 56),(R Z6784 u16 16),(R (R u54 (R Z2795 u38 38) 54) u56 56),(R (R u54 (R Z2795 u38 38) 54) u56 56)⟩⟩,⟨⟨Z294,Z4071,Z294,Z294⟩,⟨(R Z1125 u118 118),(R Z4862 u76 76),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z2053 u38 38) u56 56),Z5590,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6890,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z473,Z4288,Z473,Z473⟩,⟨Z1317,Z4996,Z1317,Z1317⟩,⟨(R Z2342 u125 125),Z5769,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3390,(R Z7136 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z722 7),Z4492,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1604,Z5253,Z1604,Z1604⟩,⟨(R u121 Z2548 121),(R Z6394 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3645,(R (R (R Z7481 u16 16) u104 104) u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3955,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z952 84),(R Z4746 u76 76),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1844 u44 44),Z5413,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2863,(R Z6808 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z325 71),Z4114,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1161 71),(R Z4892 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5630,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6926,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z515 u43 43),Z4319,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1374,Z5035,Z1374,Z1374⟩,⟨Z2403,Z5819,Z2403,Z2403⟩,⟨Z3451,(R Z7250 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z794,Z4570,Z794,Z794⟩,⟨(R Z1655 u94 94),Z5291,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6594 u116 116),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3710,(R Z7613 u104 104),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4001 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4787 u76 76),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1911,Z5450,Z1911,Z1911⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6832,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z361 71),Z4222,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1209 84),Z4933,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z5665,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R u126 Z3294 126),(R Z6980 u116 116),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u93 Z631 93),Z4356,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u84 Z1431 84),Z5196,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2437,Z5843,Z2437,Z2437⟩,⟨Z3522,(R Z7398 u16 16),Z3522,Z3522⟩⟩,⟨⟨(R u1 Z827 1),Z4643,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1712,Z5319,Z1712,Z1712⟩,⟨(R Z2660 u116 116),Z6719,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3762,(R (R Z7749 u28 28) u104 104),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z892 84),Z4679,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1758,Z5358,Z1758,Z1758⟩,⟨Z2757,Z6761,Z2757,Z2757⟩⟩,⟨⟨Z247,(R Z4043 u76 76),Z247,Z247⟩,⟨Z1082,(R Z4834 u76 76),Z1082,Z1082⟩,⟨(R u7 Z1996 7),Z5493,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3029 57),Z6868,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4263,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1271 121),Z4964,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5697,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3355,(R (R Z7077 u16 16) u104 104),Z3355,Z3355⟩⟩,⟨⟨Z689,Z4462,Z689,Z689⟩,⟨(R u93 Z1580 93),Z5237,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2507,(R Z6094 u116 116),Z2507,Z2507⟩,⟨Z3613,(R Z7458 u16 16),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z35,Z3880,Z35,Z35⟩,⟨Z917,Z4716,Z917,Z917⟩,⟨Z1819,Z5397,Z1819,Z1819⟩,⟨(R Z2849 u56 56),(R (R Z6788 u16 16) u104 104),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u7 Z309 7),Z4084,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1129,(R Z4867 u76 76),Z1129,Z1129⟩,⟨(R u57 Z2091 57),Z5594,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6894,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z485,Z4292,Z485,Z485⟩,⟨(R Z1337 u94 94),Z5001,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2347 u125 125),Z5774,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3427,(R Z7156 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z736 71),Z4497,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z5269,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2560,Z6426,Z2560,Z2560⟩,⟨Z3656,Z7506,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3975 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z998 84),(R Z4768 u76 76),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5433,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u120 Z2913 120),Z6812,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u71 Z329 71),Z4119,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1169 71),(R Z4899 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5636,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3246,(R Z6940 u16 16),Z3246,Z3246⟩⟩,⟨⟨(R u107 Z535 107),Z4330,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1386,Z5040,Z1386,Z1386⟩,⟨Z2411,Z5824,Z2411,Z2411⟩,⟨Z3458,Z7275,Z3458,Z3458⟩⟩,⟨⟨Z804,Z4582,Z804,Z804⟩,⟨(R u1 Z1666 1),Z5296,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2623,Z6642,Z2623,Z2623⟩,⟨Z3733,(R Z7649 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z163,(R Z4010 u76 76),Z163,Z163⟩,⟨(R Z1044 u29 29),(R Z4793 u76 76),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u102 Z1957 102),Z5466,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2953 121),(R Z6841 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4231,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1219 84),Z4940,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u107 Z2234 107),Z5670,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z6998 u28 28),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z638,Z4367,Z638,Z638⟩,⟨(R u93 Z1484 93),Z5202,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u107 Z2444 107),Z5853,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3546,(R Z7408 u16 16),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z845 65),Z4647,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1735 u38 38),Z5323,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2664 u116 116),(R Z6726 u104 104),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3782,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3840,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z899,Z4690,Z899,Z899⟩,⟨(R Z1787 u43 43),Z5374,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6766,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u102 Z286 102),Z4056,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u54 Z1092 54),(R Z4841 u76 76),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u71 Z2019 71),Z5498,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3046 121),(R (R Z6876 u104 104) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z450,Z4268,Z450,Z450⟩,⟨(R u121 (R u93 Z1279 93) 121),Z4984,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2321 u61 61),Z5704,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3373,(R Z7097 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R Z701 u94 94),Z4467,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1588,Z5242,Z1588,Z1588⟩,⟨(R u57 Z2516 57),(R Z6194 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3618,(R Z7465 u16 16),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3885,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z940 u20 20),Z4731,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1825,Z5402,Z1825,Z1825⟩,⟨(R u120 Z2854 120),Z6793,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u7 Z316 7),Z4099,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1139 7),(R Z4882 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2119 121),Z5610,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3119 u116 116),(R Z6899 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R Z489 u76 76),Z4298,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1355,Z5016,Z1355,Z1355⟩,⟨(R u126 Z2384 126),Z5779,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3434,(R Z7188 u16 16),Z3434,Z3434⟩⟩,⟨⟨(R u71 Z745 71),Z4508,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1638,Z5273,Z1638,Z1638⟩,⟨(R u54 Z2573 54),(R Z6486 u116 116),(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3670,(R Z7588 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3984 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1004 84),(R Z4777 u76 76),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1894 u38 38),Z5438,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),Z6818,(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u71 Z333 71),Z4196,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1175 71),Z4922,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2175 108),Z5641,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z3258 u125 125),Z6953,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),Z4347,(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨Z1391,Z5046,Z1391,Z1391⟩,⟨(R Z2427 u43 43),Z5831,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3498,(R Z7300 u16 16),Z3498,Z3498⟩⟩,⟨⟨Z808,Z4587,Z808,Z808⟩,⟨(R u65 Z1694 65),Z5303,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2635,(R Z6702 u116 116),Z2635,Z2635⟩,⟨Z3741,(R Z7713 u104 104),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4019 u76 76),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u93 Z1051 93),(R Z4798 u76 76),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z5471,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u121 Z2961 121),(R Z6847 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4236,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u120 Z1223 120),Z4946,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z5682,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3322,(R Z7043 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z652,Z4432,Z652,Z652⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5207,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5859,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3563,(R Z7416 u16 16),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z853 65),Z4654,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1741,Z5342,Z1741,Z1741⟩,⟨Z2674,Z6741,Z2674,Z2674⟩,⟨Z3795,(R Z7780 u116 116),Z3795,Z3795⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37326 ok37326)
