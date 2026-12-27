import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1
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
private def s23100 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9060679764) (lf 57349) (lf 57349)) (node (lf 56628540203047) (lf 105560633278528) (lf 56628540203047) (lf 56628540203047)) (node (lf 1695823) (lf 855785095410728998) (lf 1695823) (lf 1695823)) (lf 17248821441)) (node (node (lf 352267) (lf 7896026202248525037592) (lf 352267) (lf 352267)) (node (lf 7449600047) (lf 123153356193888) (lf 7449600047) (lf 7449600047)) (lf 103367511405016791359471638) (lf 3244331)) (node (node (lf 29138736029701) (lf 94564711563308) (lf 29138736029701) (lf 29138736029701)) (node (lf 101717107859607) (lf 1103478676869480486) (lf 101717107859607) (lf 101717107859607)) (lf 123710025195679) (lf 3375461)) (node (node (lf 10335977612) (lf 7896071254737473241142) (lf 10335977612) (lf 10335977612)) (node (lf 15235342531) (lf 6272586616372495335436) (lf 15235342531) (lf 15235342531)) (lf 1941677) (lf 94563637493771))) (node (node (node (lf 1138823) (lf 119855828107354) (lf 1138823) (lf 1138823)) (node (lf 1450149) (lf 1053962166686400596) (lf 1450149) (lf 1450149)) (node (lf 14966972619) (lf 999900284157935664) (lf 14966972619) (lf 14966972619)) (lf 3383707)) (node (node (lf 647185) (lf 83569729503256) (lf 647185) (lf 647185)) (node (lf 11215908654132681342992) (lf 1103472077786349576) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 9076798002144061472918) (lf 3424565)) (node (node (lf 47832447000599) (lf 8634085127377715462188) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953526425) (lf 134703463465030) (lf 12953526425) (lf 12953526425)) (lf 123710025179345) (lf 3441009)) (node (node (lf 14966579351) (lf 963870382661222454) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821735768159698950) (lf 7305658332095684329492) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 62129856716849) (lf 98961684070411))) (node (node (node (lf 4630618117) (lf 7517011979) (lf 4630618117) (lf 4630618117)) (node (lf 11611234467) (lf 128650914381908) (lf 11611234467) (lf 11611234467)) (lf 15101206673) (lf 3260687)) (node (node (lf 1433759) (lf 1008889886126374936) (lf 1433759) (lf 1433759)) (node (lf 12282405043) (lf 1103472078054785036) (lf 12282405043) (lf 12282405043)) (lf 15101272279) (lf 3227973)) (node (node (lf 48929945346057) (lf 963869282075836468) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953575599) (lf 8191029983444245594120) (lf 12953575599) (lf 12953575599)) (lf 7181459523) (lf 3187075)) (node (node (lf 2886000675) (lf 100063612010550) (lf 2886000675) (lf 2886000675)) (node (lf 14564335753) (lf 828753600967917590) (lf 14564335753) (lf 14564335753)) (lf 2023603) (lf 100064618807350))) (node (node (node (lf 1122439) (lf 7084324427007554584600) (lf 1122439) (lf 1122439)) (node (lf 97318390243469) (lf 1008926170144309338) (lf 97318390243469) (lf 97318390243469)) (lf 5704933445) (lf 3522841)) (node (node (lf 14027202705) (lf 8043591158634331406380) (lf 14027202705) (lf 14027202705)) (node (lf 99517816152213) (lf 1103496267982045206) (lf 99517816152213) (lf 99517816152213)) (lf 794715) (lf 3293521)) (node (node (lf 7969822186296669536392) (lf 8634058110177997701172) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 17248559295) (lf 6051198665889813790732) (lf 17248559295) (lf 17248559295)) (lf 1630363545429098538) (lf 819738704125280280)) (node (node (lf 55528357404707) (lf 963875880219361344) (lf 55528357404707) (lf 55528357404707)) (node (lf 129207314768067) (lf 7969885235038023893014) (lf 129207314768067) (lf 129207314768067)) (lf 7986667575) (lf 117656804573268)))) (node (node (node (node (lf 548869) (lf 1008923973335646294) (lf 548869) (lf 548869)) (node (lf 10847144912193109417990) (lf 1053947873438023744) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 7449747535) (lf 936849888703545382) (lf 7449747535) (lf 7449747535)) (lf 3195139)) (node (node (lf 1400971) (lf 864774696976515096) (lf 1400971) (lf 1400971)) (node (lf 16040468655) (lf 128649974825060) (lf 16040468655) (lf 16040468655)) (lf 122610110881943) (lf 3440941)) (node (node (lf 10182836929063844724740) (lf 94566053740588) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9076653869361651925158) (lf 1103496269055787046) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 122610245099679) (lf 3539301)) (node (node (lf 6375596059) (lf 8633941017687197483062) (lf 6375596059) (lf 6375596059)) (node (lf 1613893) (lf 8191102043237306908684) (lf 1613893) (lf 1613893)) (lf 7584211047) (lf 94567060504620))) (node (node (node (lf 1335435) (lf 123154631262304) (lf 1335435) (lf 1335435)) (node (lf 12416589961) (lf 123152148201556) (lf 12416589961) (lf 12416589961)) (node (lf 16040845519) (lf 972886383511928902) (lf 16040845519) (lf 16040845519)) (lf 3260681)) (node (node (lf 647215) (lf 8043744270026546003992) (lf 647215) (lf 647215)) (node (lf 11879702701) (lf 134702523547656) (lf 11879702701) (lf 11879702701)) (lf 66526426882133) (lf 3522871)) (node (node (lf 84023517546404981246148614) (lf 819754093865517108) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12752142506) (lf 134705074077790) (lf 12752142506) (lf 12752142506)) (lf 17248821471) (lf 3359091)) (node (node (lf 12953313433) (lf 981884781036519478) (lf 12953313433) (lf 12953313433)) (node (lf 14564253893) (lf 855785094202769428) (lf 14564253893) (lf 14564253893)) (lf 202317723467824) (lf 1008905281637974068))) (node (node (node (lf 10000343173) (lf 128649974824971) (lf 10000343173) (lf 10000343173)) (node (lf 15771984035) (lf 1008923970986836054) (lf 15771984035) (lf 15771984035)) (lf 5704933443) (lf 3195157)) (node (node (lf 1187857) (lf 1008889887468552216) (lf 1187857) (lf 1187857)) (node (lf 1499315) (lf 1103486371706159116) (lf 1499315) (lf 1499315)) (lf 123159866687640) (lf 3227975)) (node (node (lf 1261056275853246472) (lf 98962892292148) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 12819292335) (lf 7305658325498614562824) (lf 12819292335) (lf 12819292335)) (lf 55531981545509) (lf 3383707)) (node (node (lf 11208532131) (lf 1053942376416755766) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 8781397859094644441110) (lf 1663051) (lf 1663051)) (lf 1108019663920054450) (lf 963875882433953856))) (node (node (node (lf 1122313) (lf 774702705502683160) (lf 1122313) (lf 1122313)) (node (lf 1062944631225090188) (lf 119853613351002) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 48933972254741) (lf 3277083)) (node (node (lf 3422724115) (lf 7896026213243641315372) (lf 3422724115) (lf 3422724115)) (node (lf 1098977826827436180) (lf 1103478676064174106) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 53332690034775) (lf 3490135)) (node (node (lf 10404368998033136959498) (lf 1008905279423381556) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1153027620231119024) (lf 828743704692031500) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 130307900137643) (lf 1008889888475185176)) (node (node (lf 10773132750418740527108) (lf 8265123235300205346880) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14027415693) (lf 8191327228716233981974) (lf 14027415693) (lf 14027415693)) (lf 25233924214) (lf 9328951380)))) (node (node (node (node (lf 548883) (lf 117656804851798) (lf 548883) (lf 548883)) (node (lf 819750800901554310) (lf 117654455763028) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6375989319) (lf 7674737338654227218470) (lf 6375989319) (lf 6375989319)) (lf 3285391)) (node (node (lf 1206973497100812292) (lf 864774698050256920) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12819226791) (lf 8053981284) (lf 12819226791) (lf 12819226791)) (lf 122609976631447) (lf 3211569)) (node (node (lf 12147925139) (lf 8634040091381441675308) (lf 12147925139) (lf 12147925139)) (node (lf 9076653868811560468630) (lf 134702523875376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1008928926708908190) (lf 3359083)) (node (node (lf 1302683) (lf 1008906378532257846) (lf 1302683) (lf 1302683)) (node (lf 1614019) (lf 999900281742016524) (lf 1614019) (lf 1614019)) (lf 61030076833871) (lf 1053936877918584843))) (node (node (node (lf 7158066364012550996100) (lf 1053965465221333003) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 828759099600830600) (lf 6845923412) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12396716473473078771728) (lf 999917876880851032) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3195149)) (node (node (lf 1433745) (lf 8634040080386325397528) (lf 1433745) (lf 1433745)) (node (lf 11879686289) (lf 1103492968507588616) (lf 11879686289) (lf 11879686289)) (lf 66526426882073) (lf 3408193)) (node (node (lf 118209782161559) (lf 819754094939258932) (lf 118209782161559) (lf 118209782161559)) (node (lf 104465551409306) (lf 1103512765488545886) (lf 104465551409306) (lf 104465551409306)) (lf 1153045214564909264) (lf 3252619)) (node (node (lf 1581201) (lf 1008906378800791606) (lf 1581201) (lf 1581201)) (node (lf 14027382921) (lf 936849887495585812) (lf 14027382921) (lf 14027382921)) (lf 679987) (lf 100064618512438))) (node (node (node (lf 13221666949) (lf 128651921064042) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131661) (lf 117655261184086) (lf 26941055131661) (lf 26941055131661)) (lf 6107586627) (lf 3162391)) (node (node (lf 3288473609) (lf 83570937593880) (lf 3288473609) (lf 3288473609)) (node (lf 1466515) (lf 1103473178103300116) (lf 1466515) (lf 1466515)) (lf 6107521051) (lf 3162443)) (node (node (lf 12416393367) (lf 8043744285419708792884) (lf 12416393367) (lf 12416393367)) (node (lf 175926223028272) (lf 972878683709308936) (lf 175926223028272) (lf 175926223028272)) (lf 195719848296484) (lf 3506559)) (node (node (lf 11476983971) (lf 1008911876090396736) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385788735498) (lf 936849887629803542) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 8121147495) (lf 105562176798784))) (node (node (node (lf 1188963496369373188) (lf 810731501447970840) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 3288719399) (lf 1053962166686498906) (lf 3288719399) (lf 3288719399)) (lf 52232775721031) (lf 3162407)) (node (node (lf 10403094675) (lf 8633895976193365557292) (lf 10403094675) (lf 10403094675)) (node (lf 34638307581975) (lf 1103478676735262756) (lf 34638307581975) (lf 34638307581975)) (lf 6376087639) (lf 3277145)) (node (node (lf 14698111123) (lf 98962892423220) (lf 14698111123) (lf 14698111123)) (node (lf 5033746499) (lf 7453151215494289850380) (lf 5033746499) (lf 5033746499)) (lf 129207851638955) (lf 83572212678680)) (node (node (lf 12148056227) (lf 981890279936835648) (lf 12148056227) (lf 12148056227)) (node (lf 14027366541) (lf 828753601907441700) (lf 14027366541) (lf 14027366541)) (lf 2105581) (lf 9328967764)))) (node (node (node (node (lf 1138821) (lf 119853613269003) (lf 1138821) (lf 1138821)) (node (lf 1450151) (lf 117655797940308) (lf 1450151) (lf 1450151)) (node (lf 14027448519) (lf 8191291208715307974694) (lf 14027448519) (lf 14027448519)) (lf 3449251)) (node (node (lf 11610988677) (lf 963853888913047576) (lf 11610988677) (lf 11610988677)) (node (lf 62126769446959) (lf 1103458883646619656) (lf 62126769446959) (lf 62126769446959)) (lf 9076798002144061571270) (lf 3326257)) (node (node (lf 810731505810817156) (lf 981879283612598316) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416639129) (lf 1103500667773452336) (lf 12416639129) (lf 12416639129)) (lf 6510338137) (lf 3539307)) (node (node (lf 10671579287) (lf 100063075008566) (lf 10671579287) (lf 10671579287)) (node (lf 56630687948871) (lf 8191029990041315360788) (lf 56630687948871) (lf 56630687948871)) (lf 131407344681134) (lf 819754097288069172))) (node (node (node (lf 2483101701) (lf 9060532324) (lf 2483101701) (lf 2483101701)) (node (lf 10994736874783047434250) (lf 128649974825044) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 15101206735) (lf 8191327255104513048646) (lf 15101206735) (lf 15101206735)) (lf 3326221)) (node (node (lf 1695883) (lf 981868288362102808) (lf 1695883) (lf 1695883)) (node (lf 1466419) (lf 1103512759717183496) (lf 1466419) (lf 1466419)) (lf 66526963769369) (lf 3522881)) (node (node (lf 7896026205551422750854) (lf 8043645206227906461748) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228309039) (lf 6124994647185017716744) (lf 4228309039) (lf 4228309039)) (lf 6778806307) (lf 3449251)) (node (node (lf 1008911880251703440) (lf 1008906380142968886) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 1712325) (lf 8191246162823429537812) (lf 1712325) (lf 1712325)) (lf 2007251) (lf 100064618659894))) (node (node (node (lf 73735) (lf 9060679792) (lf 73735) (lf 73735)) (node (lf 1351106279510458380) (lf 1053959968065929302) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 14430134419) (lf 3293463)) (node (node (lf 1187981) (lf 1053925883205468184) (lf 1187981) (lf 1187981)) (node (lf 169328347856916) (lf 1103496267847827476) (lf 169328347856916) (lf 169328347856916)) (lf 122060489244874) (lf 3342667)) (node (node (lf 10268876937) (lf 963869284357554228) (lf 10268876937) (lf 10268876937)) (node (lf 21475369008) (lf 8781541966586139164680) (lf 21475369008) (lf 21475369008)) (lf 13208400242012121219110) (lf 9060384779)) (node (node (lf 15235113123) (lf 105560633147456) (lf 15235113123) (lf 15235113123)) (node (lf 15772246211) (lf 7969849206241004863510) (lf 15772246211) (lf 15772246211)) (lf 974935) (lf 105562176880704))) (node (node (node (lf 1253513) (lf 810731502655930392) (lf 1253513) (lf 1253513)) (node (lf 4228243499) (lf 1053962167626055770) (lf 4228243499) (lf 4228243499)) (lf 47834326425623) (lf 3309863)) (node (node (lf 14161207443) (lf 864785694508711980) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957911) (lf 1103496268921569316) (lf 101717107957911) (lf 101717107957911)) (lf 6376054815) (lf 3277151)) (node (node (lf 1269909) (lf 1053941276368257076) (lf 1269909) (lf 1269909)) (node (lf 14161584323) (lf 8781316788803793485836) (lf 14161584323) (lf 14161584323)) (lf 1062978719843958954) (lf 819749699241558060)) (node (node (lf 99517413499013) (lf 1008911877164236864) (lf 99517413499013) (lf 99517413499013)) (node (lf 114362766885004) (lf 1071957877390688292) (lf 114362766885004) (lf 114362766885004)) (lf 210014640652382) (lf 7516880903))))) (node (node (node (node (node (lf 90117) (lf 8053751819) (lf 90117) (lf 90117)) (node (lf 10846928735012479320070) (lf 105561170149440) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5436465227) (lf 882806693175001126) (lf 5436465227) (lf 5436465227)) (lf 17248813248)) (node (node (lf 614411) (lf 819738701776470040) (lf 614411) (lf 614411)) (node (lf 11879702699) (lf 123153356210272) (lf 11879702699) (lf 11879702699)) (lf 119311441748119) (lf 3309867)) (node (node (lf 46730922074117) (lf 94564845781036) (lf 46730922074117) (lf 46730922074117)) (node (lf 135802102669479) (lf 134702523793446) (lf 135802102669479) (lf 135802102669479)) (lf 123710025162959) (lf 3391845)) (node (node (lf 1302559) (lf 8043645207327418089526) (lf 1302559) (lf 1302559)) (node (lf 14161633475) (lf 7453178237092054122508) (lf 14161633475) (lf 14161633475)) (lf 1957999) (lf 981879285827190828))) (node (node (node (lf 1204359) (lf 119854821228555) (lf 1204359) (lf 1204359)) (node (lf 12416491657) (lf 119854284357716) (lf 12416491657) (lf 12416491657)) (node (lf 16040714443) (lf 1071957878195994672) (lf 16040714443) (lf 16040714443)) (lf 3178761)) (node (node (lf 385035) (lf 1053925882802634776) (lf 385035) (lf 385035)) (node (lf 11216124826914795126800) (lf 1103473177297993736) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 9076798001593970114710) (lf 3473717)) (node (node (lf 30238650327059) (lf 1008900882584829996) (lf 30238650327059) (lf 30238650327059)) (node (lf 864792845495992472) (lf 134703731900490) (lf 864792845495992472) (lf 864792845495992472)) (lf 15101321433) (lf 3457393)) (node (node (lf 14966841503) (lf 963870383332311094) (lf 14966841503) (lf 14966841503)) (node (lf 14430036163) (lf 8191102047635353419796) (lf 14430036163) (lf 14430036163)) (lf 202317723713616) (lf 963869285364187188))) (node (node (node (lf 2483200005) (lf 9060679780) (lf 2483200005) (lf 2483200005)) (node (lf 15772000427) (lf 8053981268) (lf 15772000427) (lf 15772000427)) (lf 1728595) (lf 3293455)) (node (node (lf 1695903) (lf 1008889886260592664) (lf 1695903) (lf 1695903)) (node (lf 1482931) (lf 1103473177566429196) (lf 1482931) (lf 1482931)) (lf 123709622509721) (lf 3342661)) (node (node (lf 48929945329673) (lf 981883680853753908) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953575583) (lf 8781325793804024987656) (lf 12953575583) (lf 12953575583)) (lf 15772442819) (lf 3219847)) (node (node (lf 3422871587) (lf 1053942375477198902) (lf 3422871587) (lf 3422871587)) (node (lf 1712265) (lf 7305658333195195957270) (lf 1712265) (lf 1712265)) (lf 1859795) (lf 105558753935367))) (node (node (node (lf 1237127) (lf 774702704428941336) (lf 1237127) (lf 1237127)) (node (lf 792728653582860428) (lf 8634085152666482901082) (lf 792728653582860428) (lf 792728653582860428)) (lf 46734814781461) (lf 3162395)) (node (node (lf 1204243) (lf 8633886968994110799916) (lf 1204243) (lf 1204243)) (node (lf 101716973625493) (lf 1103512760656707606) (lf 101716973625493) (lf 101716973625493)) (lf 745557) (lf 3342673)) (node (node (lf 1269787) (lf 981883682330198068) (lf 1269787) (lf 1269787)) (node (lf 12953526449) (lf 6124985642184786214924) (lf 12953526449) (lf 12953526449)) (lf 1630363545428901930) (lf 83571944095768)) (node (node (lf 55528894275619) (lf 8634040102376557953088) (lf 55528894275619) (lf 55528894275619)) (node (lf 8634058124478159274122) (lf 8191246163922941165590) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16577650871) (lf 119855827861588)))) (node (node (node (node (lf 548871) (lf 117656804687958) (lf 548871) (lf 548871)) (node (lf 88859811120685952352403462) (lf 1053947873974894656) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5302214727) (lf 972878685722574886) (lf 5302214727) (lf 5302214727)) (lf 3219847)) (node (node (lf 1663115) (lf 7896071238244798824472) (lf 1663115) (lf 1663115)) (node (lf 11745452199) (lf 7517028452) (lf 11745452199) (lf 11745452199)) (lf 119311441649815) (lf 3457325)) (node (node (lf 10182981044251920580612) (lf 8043744281021662281772) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076653869361651925142) (lf 1103503965637296166) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1008928926708973774) (lf 3359079)) (node (node (lf 4228112407) (lf 864791191529979958) (lf 4228112407) (lf 4228112407)) (node (lf 1459212463387459588) (lf 828755799320117260) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 62129856897103) (lf 94564711235595))) (node (node (node (lf 1597579) (lf 123154362843232) (lf 1597579) (lf 1597579)) (node (lf 1515697) (lf 1053965465221333076) (lf 1515697) (lf 1515697)) (node (lf 1712209) (lf 999907981276201030) (lf 1712209) (lf 1712209)) (lf 3293449)) (node (node (lf 81605370723245044590002182) (lf 8265105198911463276568) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106114751783085) (lf 1103486371437723656) (lf 106114751783085) (lf 106114751783085)) (lf 48934106603545) (lf 3309887)) (node (node (lf 84023517546408279848181766) (lf 7896026217641687826484) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12752142490) (lf 134706147819630) (lf 12752142490) (lf 12752142490)) (lf 15101272273) (lf 3391859)) (node (node (lf 1253521) (lf 8634058111277509328950) (lf 1253521) (lf 1253521)) (node (lf 1630405) (lf 882806691967041556) (lf 1630405) (lf 1630405)) (lf 974947) (lf 1053941277911760948))) (node (node (node (lf 11074117765) (lf 9060614246) (lf 11074117765) (lf 11074117765)) (node (lf 8633859947400709554314) (lf 1008923971792142422) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 6107619411) (lf 3227925)) (node (node (lf 1140957193) (lf 83569729634328) (lf 1140957193) (lf 1140957193)) (node (lf 12282388643) (lf 1103500665357533196) (lf 12282388643) (lf 12282388643)) (lf 1794139) (lf 3260743)) (node (node (lf 10268893333) (lf 1053941275965423668) (lf 10268893333) (lf 10268893333)) (node (lf 12819292319) (lf 8191102041038283653128) (lf 12819292319) (lf 12819292319)) (lf 195719848542276) (lf 3408255)) (node (node (lf 11476967587) (lf 100063612108854) (lf 11476967587) (lf 11476967587)) (node (lf 12175256455500754599946) (lf 7674638250666331865110) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 2007221) (lf 981890281211904064))) (node (node (node (lf 9739988966106397196292) (lf 774702706844860440) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1062946280693858444) (lf 1053962166686482522) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 5704818709) (lf 3293467)) (node (node (lf 5570207763) (lf 8043600165833586163756) (lf 5570207763) (lf 5570207763)) (node (lf 1098979476296204436) (lf 134702523695130) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 6510338139) (lf 3178841)) (node (node (lf 1302683) (lf 8634085131775761973300) (lf 1302683) (lf 1302683)) (node (lf 4765294659) (lf 7010429357724455305228) (lf 4765294659) (lf 4765294659)) (lf 131407411962059) (lf 83571944226840)) (node (node (lf 10773348923200854310916) (lf 981890278594658368) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13624713357) (lf 8781623039076013375510) (lf 13624713357) (lf 13624713357)) (lf 206716307161176) (lf 6845792263)))) (node (node (node (node (lf 548899) (lf 1008926172358901850) (lf 548899) (lf 548899)) (node (lf 12416508069) (lf 117654589980756) (lf 12416508069) (lf 12416508069)) (node (lf 7449731143) (lf 7969885243834116915238) (lf 7449731143) (lf 7449731143)) (lf 3318163)) (node (node (lf 1206988890263601156) (lf 8633941001194523066392) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 16040452263) (lf 128650914381926) (lf 16040452263) (lf 16040452263)) (lf 135804653068487) (lf 3244337)) (node (node (lf 10268876933) (lf 963864886311043116) (lf 10268876933) (lf 10268876933)) (node (lf 12416639157) (lf 1103486374122078256) (lf 12416639157) (lf 12416639157)) (lf 1008928926440472734) (lf 3391851)) (node (node (lf 1302679) (lf 100062269702198) (lf 1302679) (lf 1302679)) (node (lf 1613957) (lf 1071957875780075532) (lf 1613957) (lf 1613957)) (lf 61030076833839) (lf 94567060602924))) (node (node (node (lf 1089541) (lf 123154362925152) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 128649974808660) (lf 1400875) (lf 1400875)) (node (lf 1513271053890756624) (lf 1071975470918910040) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 3244301)) (node (node (lf 1695889) (lf 963853890657894424) (lf 1695889) (lf 1695889)) (node (lf 106114751766673) (lf 1103496267042521096) (lf 106114751766673) (lf 106114751766673)) (lf 66526963769429) (lf 3440961)) (node (node (lf 6715326495144419672198) (lf 8633895980591412068404) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564735) (lf 5460866824533992112136) (lf 1564735) (lf 1564735)) (lf 1859683) (lf 3375481)) (node (node (lf 1843345) (lf 1008906378935009334) (lf 1843345) (lf 1843345)) (node (lf 1777863) (lf 972878684514615316) (lf 1777863) (lf 1777863)) (lf 1666396739890462770) (lf 963870384875814966))) (node (node (node (lf 13221798021) (lf 128650377510923) (lf 13221798021) (lf 13221798021)) (node (lf 24741897609229) (lf 117655798054998) (lf 24741897609229) (lf 24741897609229)) (lf 6107586579) (lf 3211543)) (node (node (lf 5435957257) (lf 1053925882802782232) (lf 5435957257) (lf 5435957257)) (node (lf 1482805) (lf 1103478675661520916) (lf 1482805) (lf 1482805)) (lf 52232909840411) (lf 3195211)) (node (node (lf 14563877015) (lf 8265105214304626065460) (lf 14563877015) (lf 14563877015)) (node (lf 21475369022) (lf 7674737322161552801800) (lf 21475369022) (lf 21475369022)) (lf 56631493189671) (lf 3539327)) (node (node (lf 12013854883) (lf 105559827841088) (lf 12013854883) (lf 12013854883)) (node (lf 14698537163) (lf 972878684648833046) (lf 14698537163) (lf 14698537163)) (lf 8121147479) (lf 105559961894923))) (node (node (node (lf 1188963496839159814) (lf 7896017195049270280216) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 4228259887) (lf 119854284456026) (lf 4228259887) (lf 4228259887)) (lf 52232775720983) (lf 3211559)) (node (node (lf 14161191059) (lf 819749698234925100) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578646) (lf 134702523777060) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 6376087631) (lf 3342681)) (node (node (lf 1794203) (lf 1053941275965554740) (lf 1794203) (lf 1794203)) (node (lf 5570617411) (lf 7674512144379207122956) (lf 5570617411) (lf 5570617411)) (lf 1071986469458690250) (lf 1053925884748972056)) (node (node (lf 12148121765) (lf 1008911876358930496) (lf 12148121765) (lf 12148121765)) (node (lf 15906513037) (lf 855785095276511268) (lf 15906513037) (lf 15906513037)) (lf 2007277) (lf 128651921014868)))) (node (node (node (node (lf 1204357) (lf 1053962166686400523) (lf 1204357) (lf 1204357)) (node (lf 1515687) (lf 1008926169741606996) (lf 1515687) (lf 1515687)) (node (lf 14966989007) (lf 8191327237512327004198) (lf 14966989007) (lf 14966989007)) (lf 3482023)) (node (node (lf 1155205) (lf 981868287690965016) (lf 1155205) (lf 1155205)) (node (lf 62126769446957) (lf 1103463281693196296) (lf 62126769446957) (lf 62126769446957)) (lf 8191327264458147414166) (lf 3195187)) (node (node (lf 1237015) (lf 8634058105779951190060) (lf 1237015) (lf 1237015)) (node (lf 12953526453) (lf 1103503966308384816) (lf 12953526453) (lf 12953526453)) (lf 53332690018385) (lf 3285391)) (node (node (lf 12819095707) (lf 100063611879478) (lf 12819095707) (lf 12819095707)) (node (lf 12027664488512300269574) (lf 828747003763834900) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 131407344681134) (lf 864790088797028363))) (node (node (node (lf 4630585349) (lf 6845923339) (lf 4630585349) (lf 4630585349)) (node (lf 96218878664867) (lf 7517028436) (lf 96218878664867) (lf 96218878664867)) (node (lf 1843409) (lf 8781623065464292442182) (lf 1843409) (lf 1843409)) (lf 3162383)) (node (node (lf 1302663) (lf 8634058094784834912280) (lf 1302663) (lf 1302663)) (node (lf 3691421747) (lf 1103463281961631756) (lf 3691421747) (lf 3691421747)) (lf 12691900407449987498068) (lf 3547567)) (node (node (lf 1253401) (lf 864790091213045812) (lf 1253401) (lf 1253401)) (node (lf 4228309023) (lf 828744803935240200) (lf 4228309023) (lf 4228309023)) (lf 7181492323) (lf 3473785)) (node (node (lf 1335331) (lf 100062404050998) (lf 1335331) (lf 1335331)) (node (lf 1777861) (lf 8191327227616722354196) (lf 1777861) (lf 1777861)) (lf 2007219) (lf 100062403674123))) (node (node (node (lf 188423) (lf 8053981195) (lf 188423) (lf 188423)) (node (lf 1351104630041640972) (lf 1053959968602800214) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 14698569923) (lf 3326231)) (node (node (lf 1187977) (lf 1053925883742339096) (lf 1187977) (lf 1187977)) (node (lf 1387137825643986964) (lf 1103512760522489876) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 122060489244826) (lf 3178833)) (node (node (lf 12416393365) (lf 8265123228703135580212) (lf 12416393365) (lf 12416393365)) (node (lf 12953575609) (lf 8191327221019652587528) (lf 12953575609) (lf 12953575609)) (lf 1925227) (lf 123154362793995)) (node (node (lf 8338730055520019054755) (lf 105561170018368) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15772377291) (lf 7674728322658879438870) (lf 15772377291) (lf 15772377291)) (lf 974903) (lf 105560632983563))) (node (node (node (lf 1138699) (lf 8633886957998994522136) (lf 1138699) (lf 1138699)) (node (lf 7449468971) (lf 119854821408858) (lf 7449468971) (lf 7449468971)) (lf 52232641372183) (lf 3326247)) (node (node (lf 7748434236364146507923) (lf 963864884029325356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091751) (lf 1103503965503078436) (lf 105015777091751) (lf 105015777091751)) (lf 105784551419033653416149022) (lf 3318163)) (node (node (lf 1269901) (lf 1053941276905127988) (lf 1269901) (lf 1269901)) (node (lf 15235326147) (lf 828744804203675660) (lf 15235326147) (lf 15235326147)) (lf 1071985919098699946) (lf 864785690750451723)) (node (node (lf 810742502000967812) (lf 1008911877701107776) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 129756332376204) (lf 7969885242734605287460) (lf 129756332376204) (lf 129756332376204)) (lf 210014640652350) (lf 9060614228))))) (node (node (node (node (node (lf 155653) (lf 9329115220) (lf 155653) (lf 155653)) (node (lf 10847144907794593103878) (lf 1053947873035337792) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436465223) (lf 891813892429758502) (lf 5436465223) (lf 5436465223)) (lf 3162371)) (node (node (lf 1155211) (lf 8633895965198249279512) (lf 1155211) (lf 1155211)) (node (lf 11879702695) (lf 1053965466160939104) (lf 11879702695) (lf 11879702695)) (lf 122610110881991) (lf 3375405)) (node (node (lf 46732801155093) (lf 1053936877918912556) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015642742935) (lf 1103486373450989606) (lf 105015642742935) (lf 105015642742935)) (lf 123710025162911) (lf 3424613)) (node (node (lf 2080595991) (lf 864791190724673590) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 828753600296828940) (lf 15235375299) (lf 15235375299)) (lf 62129856929895) (lf 981879282806915083))) (node (node (node (lf 1335431) (lf 119856096542810) (lf 1335431) (lf 1335431)) (node (lf 1515685) (lf 119854821228628) (lf 1515685) (lf 1515685)) (node (lf 14966972615) (lf 972881985465417790) (lf 14966972615) (lf 14966972615)) (lf 3211529)) (node (node (lf 385031) (lf 83570400591896) (lf 385031) (lf 385031)) (node (lf 11216124835161333678096) (lf 1103475376321282056) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 1777753) (lf 3522869)) (node (node (lf 84022336846697872777953286) (lf 1053936878858616876) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819194011) (lf 134704134553680) (lf 12819194011) (lf 12819194011)) (lf 141302345490641) (lf 3482023)) (node (node (lf 1581215) (lf 963870383869182006) (lf 1581215) (lf 1581215)) (node (lf 14430101703) (lf 828755799856988180) (lf 14430101703) (lf 14430101703)) (lf 202317723713584) (lf 981883683873701940))) (node (node (node (lf 4630683653) (lf 9329115236) (lf 4630683653) (lf 4630683653)) (node (lf 11745452195) (lf 981902373222563926) (lf 11745452195) (lf 11745452195)) (lf 5839167571) (lf 3326223)) (node (node (lf 1695919) (lf 8634085116382599184408) (lf 1695919) (lf 1695919)) (node (lf 12148170915) (lf 1103478675124649996) (lf 12148170915) (lf 12148170915)) (lf 14564384921) (lf 3162439)) (node (node (lf 1261056275853262868) (lf 1008905279020630068) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 106115691372719) (lf 7305649318299359805448) (lf 106115691372719) (lf 106115691372719)) (lf 15772442787) (lf 3416479)) (node (node (lf 6644097059) (lf 100063612026934) (lf 6644097059) (lf 6644097059)) (node (lf 1777801) (lf 7674593214670058078230) (lf 1777801) (lf 1777801)) (lf 1859763) (lf 105562176651328))) (node (node (node (lf 1368199) (lf 7895981166252251250712) (lf 1368199) (lf 1368199)) (node (lf 1062946280693907620) (lf 1008926170815397978) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 5973385285) (lf 3195163)) (node (node (lf 1543675923) (lf 810742498980167724) (lf 1543675923) (lf 1543675923)) (node (lf 1098979476296319140) (lf 1103472078994309146) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 794709) (lf 3391829)) (node (node (lf 1270031589404983306) (lf 981883682867068980) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 17248559289) (lf 6272559594774731063308) (lf 17248559289) (lf 17248559289)) (lf 1630361895557480490) (lf 963853892201398296)) (node (node (lf 55528894341157) (lf 963875880890449984) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027415749) (lf 8191291199919214952470) (lf 14027415749) (lf 14027415749)) (lf 16577642678) (lf 123154362794068)))) (node (node (node (node (lf 286731) (lf 117656804704342) (lf 286731) (lf 286731)) (node (lf 12282290339) (lf 981902372551442516) (lf 12282290339) (lf 12282290339)) (node (lf 6375989323) (lf 999900283486847014) (lf 6375989323) (lf 6375989323)) (lf 3227907)) (node (node (lf 1155085) (lf 8043645190834743672856) (lf 1155085) (lf 1155085)) (node (lf 12819226795) (lf 128650377511012) (lf 12819226795) (lf 12819226795)) (lf 135804250415255) (lf 3522861)) (node (node (lf 83418980840614172431630340) (lf 8265105209906579554348) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076626847213796245654) (lf 1103512761730449446) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 8265145767599913156766) (lf 3408231)) (node (node (lf 6375596055) (lf 963870381587464246) (lf 6375596055) (lf 6375596055)) (node (lf 1459221259480481796) (lf 855785093665898508) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 62129856897071) (lf 94567060521004))) (node (node (node (lf 1335443) (lf 123152148201483) (lf 1335443) (lf 1335443)) (node (lf 1450121) (lf 123152819290196) (lf 1450121) (lf 1450121)) (node (lf 1513262256791076880) (lf 972888582535184458) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 3326217)) (node (node (lf 1187979) (lf 963853889852588056) (lf 1187979) (lf 1187979)) (node (lf 12953460911) (lf 1103489669972656136) (lf 12953460911) (lf 12953460911)) (lf 66526963769431) (lf 3350935)) (node (node (lf 84023517546408279781031942) (lf 8043600170231632674868) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12752076954) (lf 1103512763341062206) (lf 12752076954) (lf 12752076954)) (lf 17248821465) (lf 3424627)) (node (node (lf 1581209) (lf 981884781841825846) (lf 1581209) (lf 1581209)) (node (lf 14564335815) (lf 891813891221798932) (lf 14564335815) (lf 14564335815)) (lf 974899) (lf 1053941278180196404))) (node (node (node (lf 13221601413) (lf 9060679782) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 1008923972329013334) (lf 1417261) (lf 1417261)) (lf 5839151171) (lf 3277077)) (node (node (lf 3288473613) (lf 1053925882802765848) (lf 3288473613) (lf 3288473613)) (node (lf 12282388627) (lf 1103464382010146836) (lf 12282388627) (lf 12282388627)) (lf 6376087635) (lf 3293511)) (node (node (lf 84122774184073) (lf 98963563380788) (lf 84122774184073) (lf 84122774184073)) (node (lf 864796144030826654) (lf 891813890416492552) (lf 864796144030826654) (lf 864796144030826654)) (lf 195719848542244) (lf 3441023)) (node (node (lf 12013838499) (lf 963875879145603136) (lf 12013838499) (lf 12013838499)) (node (lf 12175328513094792527882) (lf 7969786155846221561878) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 2023543) (lf 1008911878707740736))) (node (node (node (lf 9739988966106397196292) (lf 6715425574329711493144) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1433647) (lf 119854284439642) (lf 1433647) (lf 1433647)) (lf 12544182333624451366932) (lf 3326235)) (node (node (lf 1812127763) (lf 8264961094718503436332) (lf 1812127763) (lf 1812127763)) (node (lf 1499191) (lf 1103473179177041956) (lf 1499191) (lf 1499191)) (lf 6510338135) (lf 3211609)) (node (node (lf 14698143899) (lf 1008905280094470196) (lf 14698143899) (lf 14698143899)) (node (lf 5033730115) (lf 7231790286609372577804) (lf 5033730115) (lf 5033730115)) (lf 131407411962027) (lf 83572212662296)) (node (node (lf 10773348927598900822020) (lf 8634058116775067467840) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15906463885) (lf 828753601236353050) (lf 15906463885) (lf 15906463885)) (lf 25233924184) (lf 9060532308)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119856096378970) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368229) (lf 1053959967663112276) (lf 1368229) (lf 1368229)) (node (lf 7449862223) (lf 8191246172719034187814) (lf 7449862223) (lf 7449862223)) (lf 3350935)) (node (node (lf 1187981) (lf 864774698855563288) (lf 1187981) (lf 1187981)) (node (lf 16040583343) (lf 8053981286) (lf 16040583343) (lf 16040583343)) (lf 122609976533143) (lf 3260721)) (node (node (lf 12147957909) (lf 8265123224305089069100) (lf 12147957909) (lf 12147957909)) (node (lf 101717107974297) (lf 1103490772168654896) (lf 101717107974297) (lf 101717107974297)) (lf 1004422578034032798) (lf 3441003)) (node (node (lf 1564831) (lf 100062403919926) (lf 1564831) (lf 1564831)) (node (lf 1630279) (lf 828744804740546580) (lf 1630279) (lf 1630279)) (lf 16040935630) (lf 94567060668460))) (node (node (node (lf 872488965) (lf 123154362990688) (lf 872488965) (lf 872488965)) (node (lf 10994466657705893576714) (lf 7517012052) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1712335) (lf 8781541999571487998020) (lf 1712335) (lf 1712335)) (lf 3260685)) (node (node (lf 1302667) (lf 963853891194765336) (lf 1302667) (lf 1302667)) (node (lf 12953460881) (lf 1103500665089097736) (lf 12953460881) (lf 12953460881)) (lf 53332287332377) (lf 3473729)) (node (node (lf 7895918115861830975622) (lf 819754096281436212) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35738356211743) (lf 828743704423596040) (lf 35738356211743) (lf 35738356211743)) (lf 6913040483) (lf 3408249)) (node (node (lf 1843393) (lf 8634085132875273601078) (lf 1843393) (lf 1843393)) (node (lf 14564253833) (lf 999900282278887444) (lf 14564253833) (lf 14564253833)) (lf 2023669) (lf 1008906381149601846))) (node (node (node (lf 7231862348606289805445) (lf 128650914381835) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941055082509) (lf 1053959967663243350) (lf 26941055082509) (lf 26941055082509)) (lf 14698602707) (lf 3227927)) (node (node (lf 5436219409) (lf 83570400739352) (lf 5436219409) (lf 5436219409)) (node (lf 29140480991253) (lf 134702523645972) (lf 29140480991253) (lf 29140480991253)) (lf 12765570287405265141786) (lf 3244363)) (node (node (lf 119307280507017) (lf 8634040095779488186420) (lf 119307280507017) (lf 119307280507017)) (node (lf 175926223028272) (lf 7969885227341442498568) (lf 175926223028272) (lf 175926223028272)) (lf 61029808136231) (lf 83571943604235)) (node (node (lf 15235080355) (lf 105559962058816) (lf 15235080355) (lf 15235080355)) (node (lf 15772278987) (lf 999900282413105174) (lf 15772278987) (lf 15772278987)) (lf 8121147447) (lf 1053947873035026439))) (node (node (node (lf 1122437) (lf 8043591147639215128600) (lf 1122437) (lf 1122437)) (node (lf 7449485359) (lf 119854821326938) (lf 7449485359) (lf 7449485359)) (lf 48934106488855) (lf 3227943)) (node (node (lf 10403111059) (lf 864785692092792876) (lf 10403111059) (lf 10403111059)) (node (lf 11437512780695877238806) (lf 1103486373316771876) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 6376087583) (lf 3391835)) (node (node (lf 14698143899) (lf 98963563511860) (lf 14698143899) (lf 14698143899)) (node (lf 13356277955) (lf 7969660049559096819724) (lf 13356277955) (lf 13356277955)) (lf 1071986469458690218) (lf 83571944325144)) (node (node (lf 11611185285) (lf 1008911876493148224) (lf 11611185285) (lf 11611185285)) (node (lf 15906414733) (lf 972878685588357156) (lf 15906414733) (lf 15906414733)) (lf 17181868268) (lf 128649974677515)))) (node (node (node (node (lf 1335429) (lf 119855828041818) (lf 1335429) (lf 1335429)) (node (lf 1368201) (lf 119853479051348) (lf 1368201) (lf 1368201)) (node (lf 16040730831) (lf 855785096081817648) (lf 16040730831) (lf 16040730831)) (lf 3514795)) (node (node (lf 1417357) (lf 1008889885857841176) (lf 1417357) (lf 1417357)) (node (lf 62125695672337) (lf 1103464381204840456) (lf 62125695672337) (lf 62125695672337)) (lf 9076798002144061571222) (lf 3375413)) (node (node (lf 47830433718291) (lf 981879284283686956) (lf 47830433718291) (lf 47830433718291)) (node (lf 106115288703129) (lf 134702926594110) (lf 106115288703129) (lf 106115288703129)) (lf 6510288977) (lf 3375473)) (node (node (lf 14966579355) (lf 8043744286519220420662) (lf 14966579355) (lf 14966579355)) (node (lf 12027736546106338197510) (lf 828752501322055700) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16040706222) (lf 98961684070407))) (node (node (node (lf 1409392645) (lf 128649974808587) (lf 1409392645) (lf 1409392645)) (node (lf 11745468587) (lf 8053899348) (lf 11745468587) (lf 11745468587)) (lf 1712273) (lf 3211535)) (node (node (lf 1433735) (lf 981868289167409176) (lf 1433735) (lf 1433735)) (node (lf 3557187619) (lf 1103464381473275916) (lf 3557187619) (lf 3557187619)) (lf 12691792317210438565912) (lf 3178821)) (node (node (lf 13745439023113) (lf 8633941016587685855284) (lf 13745439023113) (lf 13745439023113)) (node (lf 11732417495893667069982) (lf 7231799291609604079624) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 6913024067) (lf 3506553)) (node (node (lf 2617548835) (lf 1053942375477182518) (lf 2617548835) (lf 2617548835)) (node (lf 1613961) (lf 7674539171474529533974) (lf 1613961) (lf 1613961)) (lf 2023651) (lf 1053942377423388726))) (node (node (node (lf 319495) (lf 6641602569237720039448) (lf 319495) (lf 319495)) (node (lf 1351106279510409228) (lf 117655798153302) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 14698569875) (lf 3408153)) (node (node (lf 1450129) (lf 83570937692184) (lf 1450129) (lf 1450129)) (node (lf 169328347742228) (lf 1103478675795738646) (lf 169328347742228) (lf 169328347742228)) (lf 122060489179290) (lf 3211601)) (node (node (lf 14563877013) (lf 981883681524891700) (lf 14563877013) (lf 14563877013)) (node (lf 12953575601) (lf 5534689831825006821388) (lf 12953575601) (lf 12953575601)) (lf 61030076604459) (lf 774702707851493400)) (node (node (lf 1351717) (lf 8265105220901695832128) (lf 1351717) (lf 1351717)) (node (lf 129206509461699) (lf 8781532967083465801750) (lf 129206509461699) (lf 129206509461699)) (lf 7986798679) (lf 105562176946240))) (node (node (node (lf 106507) (lf 810731503327019032) (lf 106507) (lf 106507)) (node (lf 4228243495) (lf 123152148234336) (lf 4228243495) (lf 4228243495)) (lf 103367511432038939215151174) (lf 3162411)) (node (node (lf 1220629) (lf 981879282807242796) (lf 1220629) (lf 1220629)) (node (lf 105015777091735) (lf 1103512761596231716) (lf 105015777091735) (lf 105015777091735)) (lf 123710025195735) (lf 3490145)) (node (node (lf 10403094669) (lf 98964100481076) (lf 10403094669) (lf 10403094669)) (node (lf 13624729795) (lf 7674521151578461880332) (lf 13624729795) (lf 13624729795)) (lf 1941739) (lf 94563637493767)) (node (node (lf 1368103) (lf 105559962189888) (lf 1368103) (lf 1368103)) (node (lf 129755929673868) (lf 828755801064947750) (lf 129755929673868) (lf 129755929673868)) (lf 210014640521278) (lf 7516880907))))) (node (node (node (node (node (lf 286725) (lf 981902375571374166) (lf 286725) (lf 286725)) (node (lf 10847144912192639614982) (lf 105561170165824) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6376005711) (lf 909828290939273254) (lf 6376005711) (lf 6376005711)) (lf 3187075)) (node (node (lf 1269899) (lf 819738703118647320) (lf 1269899) (lf 1269899)) (node (lf 12819243183) (lf 123153356292192) (lf 12819243183) (lf 12819243183)) (lf 135804653084887) (lf 3391789)) (node (node (lf 46732801122309) (lf 94565516869676) (lf 46732801122309) (lf 46732801122309)) (node (lf 7010591510958326464662) (lf 1103492970520854566) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 122610245099727) (lf 3457381)) (node (node (lf 4228112411) (lf 864791190858891318) (lf 4228112411) (lf 4228112411)) (node (lf 8338874188302428700867) (lf 7305658327697637818380) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 7584211051) (lf 1008900883591462956))) (node (node (node (lf 1204363) (lf 123154362826848) (lf 1204363) (lf 1204363)) (node (lf 1351817) (lf 123152013983828) (lf 1351817) (lf 1351817)) (node (lf 16040714439) (lf 972885284000301124) (lf 16040714439) (lf 16040714439)) (lf 3227913)) (node (node (lf 647199) (lf 83570937462808) (lf 647199) (lf 647199)) (node (lf 11216124835161333661712) (lf 1103478674856214536) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 53332287348821) (lf 3359031)) (node (node (lf 84023517438318590189256710) (lf 94566053969964) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12013887643) (lf 134704671424600) (lf 12013887643) (lf 12013887643)) (lf 15101321425) (lf 3539313)) (node (node (lf 1843359) (lf 8265123229802647207990) (lf 1843359) (lf 1843359)) (node (lf 963883583311200390) (lf 828759098391920660) (lf 963883583311200390) (lf 963883583311200390)) (lf 1657386792661942320) (lf 981883684142137396))) (node (node (node (lf 4630814725) (lf 128651921014886) (lf 4630814725) (lf 4630814725)) (node (lf 15772016811) (lf 981902374564741206) (lf 15772016811) (lf 15772016811)) (lf 6107603027) (lf 3178773)) (node (node (lf 7600842271574581133446) (lf 1008889886931681304) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12148170899) (lf 134702523580428) (lf 12148170899) (lf 12148170899)) (lf 15101272217) (lf 3211591)) (node (node (lf 1261056275853262856) (lf 98962758074420) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 106115691372703) (lf 828753600028393480) (lf 106115691372703) (lf 106115691372703)) (lf 128658095751330) (lf 3359103)) (node (node (lf 3422904355) (lf 1053942375879884854) (lf 3422904355) (lf 3422904355)) (node (lf 972891882010476680) (lf 7969741119849947774998) (lf 972891882010476680) (lf 972891882010476680)) (lf 1728691) (lf 105558753935371))) (node (node (node (lf 1630343) (lf 8264916047727113371672) (lf 1630343) (lf 1630343)) (node (lf 1062946280693907596) (lf 1008926171352268890) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 5973385237) (lf 3244315)) (node (node (lf 1812111379) (lf 819749695819005996) (lf 1812111379) (lf 1812111379)) (node (lf 1098979476296319124) (lf 1103473178505953306) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 1826911) (lf 3359063)) (node (node (lf 10404368998033136959498) (lf 1008905279289163828) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 17248559281) (lf 6493920523659648335884) (lf 17248559281) (lf 17248559281)) (lf 131407546245347) (lf 981868290710913048)) (node (node (lf 55528357404677) (lf 963875881427320896) (lf 55528357404677) (lf 55528357404677)) (node (lf 15906513099) (lf 8781587010278994346006) (lf 15906513099) (lf 15906513099)) (lf 206716307161176) (lf 9060515924)))) (node (node (node (node (lf 286739) (lf 117654589980683) (lf 286739) (lf 286739)) (node (lf 12282355879) (lf 1008923970718318676) (lf 12282355879) (lf 12282355879)) (node (lf 7449731147) (lf 1071957877524906022) (lf 7449731147) (lf 7449731147)) (lf 3260675)) (node (node (lf 9887652990688889487364) (lf 8265006119719660945432) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16040452267) (lf 128650914381924) (lf 16040452267) (lf 16040452267)) (lf 122609976631495) (lf 3178801)) (node (node (lf 10182981059645083369476) (lf 963864884968865836) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9076653869361651826838) (lf 134702523826218) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1008928926708973726) (lf 3457383)) (node (node (lf 6375858207) (lf 981884780365381686) (lf 6375858207) (lf 6375858207)) (node (lf 11953940565910645915652) (lf 972878683977744396) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 7449960551) (lf 1053936879865249836))) (node (node (node (lf 1597587) (lf 1053965467167572064) (lf 1597587) (lf 1597587)) (node (lf 1515657) (lf 123153356161108) (lf 1515657) (lf 1515657)) (node (lf 1513271052884099088) (lf 972891881070067792) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 3178765)) (node (node (lf 1187975) (lf 963853889986805784) (lf 1187975) (lf 1187975)) (node (lf 12953460909) (lf 1103490769484300296) (lf 12953460909) (lf 12953460909)) (lf 53332287348761) (lf 3375425)) (node (node (lf 100615582834835) (lf 8264961099116549947444) (lf 100615582834835) (lf 100615582834835)) (node (lf 11946770586) (lf 1103512765085892696) (lf 11946770586) (lf 11946770586)) (lf 17248821457) (lf 3539315)) (node (node (lf 1843353) (lf 981884782378696758) (lf 1843353) (lf 1843353)) (node (lf 1712327) (lf 909828289731313684) (lf 1712327) (lf 1712327)) (lf 811059) (lf 98965107179572))) (node (node (node (lf 11074183301) (lf 8053899275) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131685) (lf 117654590095446) (lf 26941055131685) (lf 26941055131685)) (lf 5839151123) (lf 3326229)) (node (node (lf 5435957261) (lf 83570400722968) (lf 5435957261) (lf 5435957261)) (node (lf 1466531) (lf 1103472078591655956) (lf 1466531) (lf 1466531)) (lf 6376087627) (lf 3342663)) (node (node (lf 10268893321) (lf 98964100251700) (lf 10268893321) (lf 10268893321)) (node (lf 1581121) (lf 936849886690279432) (lf 1581121) (lf 1581121)) (lf 1603336999258325028) (lf 3473791)) (node (node (lf 15235063971) (lf 981890277923520576) (lf 15235063971) (lf 15235063971)) (node (lf 12175328519692063694858) (lf 891813891356016662) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 991351) (lf 105559827677195))) (node (node (node (lf 1188959098322862084) (lf 7084360455804573614104) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3288719403) (lf 119854821310554) (lf 3288719403) (lf 3288719403)) (lf 1761367) (lf 3195173)) (node (node (lf 10134659219) (lf 819749696892747820) (lf 10134659219) (lf 10134659219)) (node (lf 34638307680295) (lf 1103475378200330276) (lf 34638307680295) (lf 34638307680295)) (lf 53332690001951) (lf 3227993)) (node (node (lf 1269907) (lf 1008905280631341108) (lf 1269907) (lf 1269907)) (node (lf 5570601027) (lf 7305577262904345001996) (lf 5570601027) (lf 5570601027)) (lf 131407411765419) (lf 83571944243224)) (node (node (lf 11611185315) (lf 981890279399964736) (lf 11611185315) (lf 11611185315)) (node (lf 15906513093) (lf 972878684917268506) (lf 15906513093) (lf 15906513093)) (lf 2105589) (lf 6845792267)))) (node (node (node (node (lf 1106053) (lf 119855827959898) (lf 1106053) (lf 1106053)) (node (lf 12416589991) (lf 117655261069396) (lf 12416589991) (lf 12416589991)) (node (lf 14027448523) (lf 8781541983078813581350) (lf 14027448523) (lf 14027448523)) (lf 3416479)) (node (node (lf 11611021453) (lf 864774699392434200) (lf 11611021453) (lf 11611021453)) (node (lf 1450033) (lf 128650914431082) (lf 1450033) (lf 1450033)) (lf 135804653068439) (lf 3309873)) (node (node (lf 12147925125) (lf 981879283478380588) (lf 12147925125) (lf 12147925125)) (node (lf 12953526455) (lf 1103496269726875696) (lf 12953526455) (lf 12953526455)) (lf 1843297) (lf 3457387)) (node (node (lf 1826975) (lf 1053942375477051446) (lf 1826975) (lf 1826975)) (node (lf 56630687883331) (lf 7969669061156398088212) (lf 56630687883331) (lf 56630687883331)) (lf 16040935598) (lf 94566053412875))) (node (node (node (lf 1409359877) (lf 123154631426144) (lf 1409359877) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 8053882964) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15101206735) (lf 8781587036667273412678) (lf 15101206735) (lf 15101206735)) (lf 3293453)) (node (node (lf 1433739) (lf 8265123213309972791320) (lf 1433739) (lf 1433739)) (node (lf 864788446912544912) (lf 1103503963624030216) (lf 864788446912544912) (lf 864788446912544912)) (lf 66526426865689) (lf 3506497)) (node (node (lf 7896026205551489900678) (lf 864790090139303988) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4362592311) (lf 6051207670890045292552) (lf 4362592311) (lf 4362592311)) (lf 7181475939) (lf 3424633)) (node (node (lf 15101075609) (lf 1008906379606097974) (lf 15101075609) (lf 15101075609)) (node (lf 1630345) (lf 1071957876316946452) (lf 1630345) (lf 1630345)) (lf 2007267) (lf 100064618643510))) (node (node (node (lf 1105927) (lf 128652189565034) (lf 1105927) (lf 1105927)) (node (lf 1351106279510458404) (lf 117655798071382) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 14430134467) (lf 3277079)) (node (node (lf 9731940489) (lf 83570937610264) (lf 9731940489) (lf 9731940489)) (node (lf 169328347856932) (lf 1103486372243030036) (lf 169328347856932) (lf 169328347856932)) (lf 122610245001371) (lf 3260747)) (node (node (lf 119309428007063) (lf 963869283820683316) (lf 119309428007063) (lf 119309428007063)) (node (lf 175926223028272) (lf 8191246156226359771144) (lf 175926223028272) (lf 175926223028272)) (lf 13208400242012121219142) (lf 105562176487435)) (node (node (lf 12013887651) (lf 1053947873035190336) (lf 12013887651) (lf 12013887651)) (node (lf 14698504387) (lf 1071957876451164182) (lf 14698504387) (lf 14698504387)) (lf 974951) (lf 1053947873035026443))) (node (node (node (lf 1187977) (lf 8264952076524132401176) (lf 1187977) (lf 1187977)) (node (lf 3154468903) (lf 1053962167089184858) (lf 3154468903) (lf 3154468903)) (lf 52232641470535) (lf 3260711)) (node (node (lf 12013723795) (lf 8043645201829859950636) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 1103492970386636836) (lf 101717107957927) (lf 101717107957927)) (lf 6376054863) (lf 3244383)) (node (node (lf 14698111123) (lf 98963563528244) (lf 14698111123) (lf 14698111123)) (node (lf 13624713411) (lf 8191020978444014092300) (lf 13624713411) (lf 13624713411)) (lf 1071986469458493610) (lf 83571944390680)) (node (node (lf 12148056197) (lf 8634085138372831739968) (lf 12148056197) (lf 12148056197)) (node (lf 129756332376260) (lf 999900283352629284) (lf 129756332376260) (lf 129756332376260)) (lf 7449862207) (lf 128652189450324)))) (node (node (node (node (lf 1597573) (lf 119856096477274) (lf 1597573) (lf 1597573)) (node (lf 12416589989) (lf 119853613269076) (lf 12416589989) (lf 12416589989)) (node (lf 13893198023) (lf 972878686393663536) (lf 13893198023) (lf 13893198023)) (lf 3547567)) (node (node (lf 253969) (lf 83569595285528) (lf 253969) (lf 253969)) (node (lf 62126769446929) (lf 1103466580228128776) (lf 62126769446929) (lf 62126769446929)) (lf 9076770979996205891734) (lf 3391797)) (node (node (lf 30238650343447) (lf 981879284820557868) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416622745) (lf 134703329247300) (lf 12416622745) (lf 12416622745)) (lf 1585320401457315920) (lf 3408241)) (node (node (lf 12819095703) (lf 8265105215404137693238) (lf 12819095703) (lf 12819095703)) (node (lf 12027736550504384708614) (lf 828753600833699860) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 131407344681134) (lf 98965106884660))) (node (node (node (lf 2483134469) (lf 9060614244) (lf 2483134469) (lf 2483134469)) (node (lf 129204361732267) (lf 128650377510996) (lf 129204361732267) (lf 129204361732267)) (lf 15101206673) (lf 3244303)) (node (node (lf 1695879) (lf 981868289704280088) (lf 1695879) (lf 1695879)) (node (lf 11289650596080848748562) (lf 1103466580496564236) (lf 11289650596080848748562) (lf 11289650596080848748562)) (lf 12691900403601495457816) (lf 3195205)) (node (node (lf 48929945346069) (lf 864790092555223092) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953575607) (lf 7969669054559328321544) (lf 12953575607) (lf 12953575607)) (lf 6913024035) (lf 3539321)) (node (node (lf 2885984291) (lf 100063075139638) (lf 2885984291) (lf 2885984291)) (node (lf 1777873) (lf 828752501456273430) (lf 1777873) (lf 1777873)) (lf 2023635) (lf 100064618741814))) (node (node (node (lf 581639) (lf 6715389545532692463640) (lf 581639) (lf 581639)) (node (lf 97318390292645) (lf 1008926170010091610) (lf 97318390292645) (lf 97318390292645)) (lf 5973385299) (lf 3490073)) (node (node (lf 1712273) (lf 810742496564248620) (lf 1712273) (lf 1712273)) (node (lf 101716973740181) (lf 134702523662358) (lf 101716973740181) (lf 101716973740181)) (lf 120410617757850) (lf 3244369)) (node (node (lf 14564139161) (lf 981883681659109428) (lf 14564139161) (lf 14564139161)) (node (lf 141300197744817) (lf 5682263784414951669772) (lf 141300197744817) (lf 141300197744817)) (lf 1630363545429098570) (lf 810731504870522904)) (node (node (lf 29140078338083) (lf 963875880085143616) (lf 29140078338083) (lf 29140078338083)) (node (lf 129207314800843) (lf 7674737329858134196246) (lf 129207314800843) (lf 129207314800843)) (lf 7986798647) (lf 105561169854475))) (node (node (node (lf 221195) (lf 819738700702728216) (lf 221195) (lf 221195)) (node (lf 7449468967) (lf 1053965465221365856) (lf 7449468967) (lf 7449468967)) (lf 103367511432038939215151126) (lf 3195179)) (node (node (lf 29138736029715) (lf 1008900880974118956) (lf 29138736029715) (lf 29138736029715)) (node (lf 135802505339063) (lf 1103475378334548006) (lf 135802505339063) (lf 135802505339063)) (lf 123710025195727) (lf 3514795)) (node (node (lf 1220749) (lf 864791189650931766) (lf 1220749) (lf 1220749)) (node (lf 14161600707) (lf 7969669056758351577100) (lf 14161600707) (lf 14161600707)) (lf 15906726061) (lf 94567060373548)) (node (node (lf 56628540137507) (lf 1053947873035321408) (lf 56628540137507) (lf 56628540137507)) (node (lf 129756332327052) (lf 828759099599880230) (lf 129756332327052) (lf 129756332327052)) (lf 210014103650366) (lf 8053751815))))))
set_option maxRecDepth 524288 in
private def p23100 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x82a104c05d041104b602d812c824f016c093412980b604a2095c05b0255049602d81248797020c1e543cf81060f3a048c07d012108e6040823887a3020c1e8470582a2340232fc7390cbd1bfe39c87048d0f1d14343460d8e621832377c7310ddd192e398864a8da31d0466e46058e82181235dc7410da11ae635d86b88d4b1aec352468d8d761a32330c6bb0cc11bf637f86fc8e1f1c9438b470b8e4a1c3a383c7250e0d183e3a4860e8df31d2438846f38e921c2a356c6ad0de51b8e35686e28d871ab436146f18e361be235fc71b0de10afe3a182be8c131d0c304469b8e861afa337c7430cdd16ce39785b28c1f1ca42d942bf8d360afa00ac60f0029183630680148c13182400a46058c0a0052645c05d1915327e076805b193d319e0448c6685d3172c174421180ca0842125c089049504ce0318132826f018c09b413980c604e209ac06302690b9e2e582e685d7172c17542e58b960b9262ac5cb18a930f60328c3c9a2b018c0c98151026532760c9806302963272689c54300611a2e392868a9a230fcc2874d0f80c6064c0a781328d231604132467f8d2219fa5dcc52717710e9e03383a69a1b065c28a4d0b8a22144c37dc45509bd1aae37d86aa9a13062c33c4d0789da242a36cc6ad0db1341631786638e82198a681c07d019a095401f808e9a0301940c98301026519060c980c6840b017410240ab8c8202aa67fc0e10832031a67ec41b018d33ee15680c68c9b1c6c3264cdf82f60fea61fc523093d18ee0558cdf0c751c9e362862286ab0d5435c86bb0e4e30fa67cc72719ef1aec35c835899eb19943634c5980b23162679c319061133be04583fa8c2b18540554c8b84ee322a369c7430da532960448283018d1b260558ca5024d18fe055863b0c7e1d0439886230d9233bc1cd43e381160f8a674c18700fe33a2678c5a1085d33be004806e99db03740634ceb85e219e2674c0ed05e232e2673c6270d0131661528c5919153396201805906e20e72649cc930155338e06c80c68c8b19140554ce1815618ec3a0862300dd337e3a086db085d337631d80aa991b3234102472b8e8a1cac2d9406b80b201aa656c6270d2501ce02c807280d700e40354c9b806a023a33cc059195a1bec33c8203001e001c64d4cad80b218ac32c8cac8c2b18541044cdb8caa199a305c0150156182c30446838df61a0a66cc0630342122409a46c18e621b0266bc1cb04cd1b3e35686ce8c7b18f40554611815618440b24cd58ea20d62669c0590196023c0368cd18c4e18ca11ac0810469333e37186ad0c7118de34186fb0c6d1d4639b86b28deb1d1437a47378e721cda321c64301551ba637486ff0ea11b963a286e4999b02741354ccb98f20b5a664c5d909da17f2663c5cf0bd1331625b89968e8f1d243a38c7e998710740634cc18852144265fc063033e0bf4099467d8e8219f265ec521093d32ee0e08555041519d639886748c4f1cc43134cb980b602ac652812c996f037c29581b8994731e42f44c7b887606e234fcc7b0bd1185e30b81dd0d3e0b5a318c7430c6132866238700992b15342d98c950e0119c63a1867e8c2b328c33a46138d9e02ac30a86448c0f19c433c86070c26188c3668ca0996b18fc0554ca1994201ba659c7310d9132c633c86fb0d9932be1b8847b074132b60358005024932ae04782a10c621a463a186909953022c653c417018d19563988654994b1954651c7310c7d1a5e3098696994300241ce46518e821942644c06b0156322431146698e3619a264bcc970ce1327e0c281248daf1d0433846658e861992362c7410d89059e0b380ab0c231994305c7430c79002e0b386650cd2182c308863d0dae02ac00583ca9927324c3214c9d81de04ca32bc6570e3619da64dc12500d632663288c978e82188a324c7430c9132563a487289927080c648c6130cf1323e3a587138e8a1c4a646c6790156184c3214c8b8382080a347c2a101561a3c644c7410c751c8e3a785a50c37186c3914c878b9e18842fd4c4989c6247a354c5cf1891187e48b84e31201075630f86a883a7074c0ea85c88c4318843a34c85812a0ffa641c38907fd32062e885e698ff173c2fe4c7d8bd631ee16c8c798e6a31de3a2869e98eb172c63a46198e6e186435983508c43188439985ea98eb0b041734c738b9e17aa638c5db0bf91a9e3a486a698df1d1c3a4869c98db0aec16c472d82420bca32fc72d0b65187630e865e8dcf1d243734c6b86560cb4167824a8d431ce43504c69853e0d62633c28b0495114e223845318cb0e2c00a86bd0e821812631c57d07b60fda630c32b065e02240e5828d0495317e24a848f01f53176045841f06fa0f8a62dc5cb06360b9262cc6710e821a3a62bc71b0cad315616182e4839f02e405f8030839b07340e785c8977710a40634bb98836314a5cccbbb173211d45dc4c53832e1432297c0dd056d00062028009000211c428d839b0a4b10b436287410db51286144859c893712842df849a8a1f14bc2fa450b8a4a17d2061c50f0186142a628c1970a4e106c2884c4f8b0231362dc85f4989717a42a687038e6a11063a28702887310e422080c6989317a42fd8733188f1d243a34c458ba612c42f54a4b988a28b42548a4a988b12b42598a16988717542f54c418bd616b416b4c3f853616a261ec1d10516084212bc29b04ad) (q (ReplayFast.packedGroup 6 0x358600980071ac121462be88509cbf188c362839a9cbb01ac31182010da134ae15d8d2a9abf0dac6af4e5b99d20b5a72cc82d1b3132b665682a29caf02ec72ac0af0371394e05f80bb00ce018c2898e530a212d5e34d838a9683019c031806116b62d0423a8b569ca7115424f4e51866e1f42727c80909ca1f82726c33718e2392e1a886b90ea5392663b82d89c8f0b241884e4582421ee2721c06500c60b041864e418ed238fe27287629c7b1ed471dc4e50f6138e613886148c0f181c1024db785920caa680c1990916055409a466b837a18d613f820484a310b40b2cd010dbd0016128863502ca00140078db68c6b19ac33486830c6a08d4003808e9c6f134c0b44db784de36da71ac18501da04b2719c35b065138c622b8e2f870a17220a5c14b026935761e98d5c9c5b35ec2f64e2b898214c46df84389c53018c09a8027018d389e39a84410a9538962f185c89c4716bc16d4e218a6e152a18ac31518e9387e70f87070a9a16ac2d785e918f20b6a70fc6a30e760b6c2d685e89c3b06546d64e1b87b60ff270cc5f107aa0fea41dc5870a6e20ec2af4e178b0e153c29b87010df2157a70ac5850a76157a709c581013a099a708c33706a5383e5fe8c070aba303a390c6ff0e41383629b854d105b20b43844e0b98ee0b6a131c1f304c53826045808709b9182e1b8860a9c0b022c042857d1c0915ee2ce857a9c0f041463e4e0588760fea701c5d5189538062a68dff8e0e1a8a6fec085010e06026fdc0b9016a022c0438df30a2613726fcc1e518951cb62f0872c9bef14dc2a64df58baa0bcc2f581d50e7d37ce04580870df537c632f874c9bdf326409241d783ae07642e44ded810209bc3214deb8a46144a6f4c05d037a18126f3c083081a1b426f2c27d031e32d26f1c141025537862eb85fa9bbf03746eec195018d376e0cb80c698830d4c35886b318ee1cdc6204dd99b96290253aca7509c628f23a3c7470e65375e2a88dd58e0617a26dfc0631b7d374e22a8d848a9f14dc2a74dd19b5a031c043832e9b9f0c8c1618195044a0ba40bc8849065d373627189ec9b97138c53c4dc99ace15826e3c5a51b8b186c39d4dc39af6310a6e0cb7502822d726dfc067093536f606f80d916e536ee12782349b73134c1e54db784a2023c31b82349b6b06546d9c287069936c631a80909b5f0614076816499a333440474d21808a34826d6c089051a031a6d5c57d0ae936a6068806c9b4f182431246c980b61b226d2c0530061166e05980b10b3519fe13782a10cfe08d211bc26f037e093c11b4da3833203d409c4da18ac2367e19982330651367635086b29b370cfc16483289b3314d42a64d978ab21bcc3804c958a6a32526c6c11505cd35b622a84da909f161c2fd47bb8f76213a424c28d069920ee2a586ff0e291c6638c868d04ad20b635282d690330f6c6aa47bb8f76203e39a8cc68f7720ec38987bb10911fbe161832e8f7720b43dd87ee89ab13c426a47bb8e2635b4271881907b61eec1c48d8c8f7720ec2e784e31032355440784a90bce1ccc62384410a9614cc2b985830f7617ea6cac2c305d1364e04e8173030136462f1830a9b1f0aec19b82f29b1b10ec6314d8b82e636261ed84de909335ac42447d384860cba2b1c5870ac51eee1998173065616ec16485f50f76180419b87d29b0f0f6c26c4d8582e6136a6c1c69b0db935a66b482d89b030e242a54d698b5a17aa416cd69105935fe2e98d7d8bd635ee3a883529af306cc0d380c69aef0a6c12c4d7586660d4a6b9c2430ae935c612183289adf072c1254d6d8afa212441d8d6b810602046b14d6989ca1fba6b3c7370e29359639b85ea9ac714dc2b24ce3810a338a6b0c39d0e4e01ba67ec19701be33f26afc03b073a1c9c0364d0f81ea343a6aec5071ab7115426c4d598b020ff26abc18b05e204926aac45509fa13626a9c62300dd324e03f805d04fa061c6494d5183260d740dc4d4f807201ba689c5451a250e0614382b686ff0e041bf85c89a9b1b3c1cd4d4b810209e43084d4986ce17d26a3c03501213516031819f018d350e29381b89a5b00d46964d41834204ca69fc289056d34f62be85789a7734dc1a6464180c6190269cc18702c934de164832e9a6b0d0c0634d3383462eea698c36b073534be2148d1e97770a545dd4d2d8e8a01b2695c2d718ee1ac41a84d298cae082a693c4df0a29349601681fa9a4704440f880309a4311a40854d1f852a167268ec64d0029346e1ba83a69a33070433e82389a2f11bc1d34d018c4e01ba398c6db0e6133fe2e5832299d3183c34e4ce7869e06e266ec36b0739334e2be85f4997715fc1334cb199ce01ba657c6b906a50dee1bd83790b9132ae0c486d099370a541a64c8d84e21d06066803f04aa1d02187c30f026931661718749809e04623a2c6250c620242187c5e306110c1e18385c1061d1d0e658839c8017020c005474180fa32aa30ac05d1919114e02e861488a31144229473984e23162303c05f0c0d1cc6069842c8e5f09f4674472980be32ea392c40d195d1c6e03e8cd28e2f019c67f471180fa326a037c05900dd01c602c807080db0164036416580fe0592101c05d0405024e03e8092846f020411b416980fe05a21cfc05f073d0e7602f839c811f01f404743cd81060f321cdc05f07350e8602f83a0840f0174103420b80ba) (ReplayFast.packedGroup 6 0xcb27d5c16f1f0d0b3e16782d100613ea62ea85d313013a1e74387949f4f060406c81b891d30a6c4744f1f9e3e0ff27d2c19d01813e8e2c38e729f4314ec2c78da11bc1392e72585fa9f3f161c39a87330e26311c2b184cf1ce53e762788e729f37371c6634f4f8b12168a060c0c1034631aa793c98f05363c9c7a74f99849e16927c2c2331f09096604682589e57161c2af85ab0bf51a2614d86890d66095c1198f2b06513d0619f8d9b0bc63d0270fc1e5105a11ac70f4f959f2a3e5e27284e114413e567b48a2a9243248453f8f9383ca3e462e78f549a570a6c0f28d2a9e433c8416e4f559eaa331a416c1e51bae398c2d6882c948b13ac5224f8f923e3cf44d74f8d82fa0cb27c5c9af066e27c27c4c4f109d629327c3c32f06560a341254f8586660cb2524c4f114913e0e2e283289f031c0c2f34f539ea6153a7bfc2c906920ca27bec98f09c226427bdc8fd09c223fa7bcc23d1c253dde30c85e89eeb079419b8d2a9ee737e447f4f719baa388278ccf19139d3dbe51284e1145d3ce650e84e1144d32066408f389edb3ce46478f669ed7138c4f84f6989c613945314f678b1e175c2fc4e7b857639ea7b2c4e509c6299a7b1c4e309ca256a6b3cd670abd3d8637987329ebf14d4700ce011c5d3d760f28f5b8a6a17446254f598576177c3074f57896625a2777c32b0bd60ccc77787329eab1cd463b82d70b5e312a7a9cdff05b93d4647f81e50a6e3b5a7a7ce4b1e1d3d3627289fa9e97139454246a38a6e0aec2ed8e2f0d461a74383860f08c2153a7a4c1e51e473c8c6214f4783ca332e15d8ccb0bd53d1627289f29e8717ac39a844118ee153c23582dc9d673acc6b14f3782e63cda0d5c095035606027a0c1d1062e3ae279fc5d10bd13cf60f28e2f85760b5a1c1c3831c5d3cee25484b314913ce629d858f0abd3cde62684da9e6b108c0634f3385920cfc1954f3183ba312a797cdff05b5151e2c78a82870b0e142a34f2d885614c2795c33306a105de22e817709b53ca663f8caf995e1d4a793c337131d3c9622389ea9e470aec6654ef59dea17aa790cc790bd93c7e1f1841707fd29162768a449acb173c6b24f1d862e0c1a37fc7150dfe388278dc3371b85007e017801f023129a62c78a689e3313844e8443d887a031a78bce6d052e10ac7584f1588ae00c2789c29706b13c4666a85e69e1f176c19b85fa9e1b065419541ab8356046273cc53b0ba239e2785cf011dbb3b743a64f098b12321a499c33712653c1e66585ec9d77173c75d87149e0b1c4c781c71f0b453c062eb85890bf13bfe504858914093bf62c48a389df71a8416e4ef98b0e163c51d4ef789d613b45064ea19d420d6277ace750e693bce01882d11de311642e44eef988e3322776c4e314bd3bae29b8c4a9dd3161c6334ee7855e09aa772c587190d3b8e02983fe9dc30e4c1ff46218c42332273fce7f18853b7e2b185870e1e1d3c2fd4edd8e6e331a76dc5891bc13b660c880c69903359c6404ed78b9e312a76acd670ac53b4e25688989da30ac4135425181a60942002c2730009348e0fb8d229a97061c6a546138822184a749c5d71d25379602e8de48e73034439c44818ba6120206bc08501ad365e2bf8d969aa303746a84e9b80ba3a6a71bc1891c6d3b3e06780909bbf0a1c6ef4deb832e37aa26ac44b09a934b60678d2c8e5309e411a427b84f61ca2392c05f0e491c6e01a871a8797100c1e54e6f833a39ba6f6c52d1bd9052e0c9814a9a0303d46804ecd85260842765c33718e13b260d18c9a9d8f0b0c1944315822a0c52025c04b03f53b162aa86069d8705cc26e4ec182e6136c2e3832e9d7f10a414780c69d7b079412d4ebb8e6e17a275cc2c906113ade38f85a49d6b131424d4eb39ace17aa758c5a91b8a17b2757c0d10c0d373e1ad8dce9d5b0b0c1954d6188460a3c2b785988c0f35843034481895211142404eab865e097c6304bbb8e42169206bc06101ae2eea735c1bd04fa080a633c5cf1cd50f2e1b683ca83a307446334e6f884239ba65fc0f5197d36a62be854307b215ca2cbc0371b5107260e482108b2b165406285969b2f090c1324d838a6a36642c48d9683db06f410181ed0cde19ca257c041019e10141b584af1a621b1c659869b0dbe0e2c25a842c895f010406784ab095e0e2c6c1842c9d5312ac25784b1145d184e03f805f08e206243098d309c4f174429a8e270bd13a9e75387e5095a1f82753c4b30952202273cce790bd118d62aa86349d4b02fc05e859c9cd718842fc4ded86ca39aa290c52109961432341c2350d0637b2751c18d08f6049a1abc3571d431d442f64e9f85360d6274ec18b1ced3a6e04081c10c113a662f883fe9d2f1cec2f64e95837a080a749c5890aad3a462c483371bc13a3e3f184e510253a362e985ea8e2309343884e8b8c0217d230ac1c10c293a260f282dd1bfe15423fdc7c505361fea743c85905361f72742c2ed06991d1e3a38cc6968b08945a24e838baa328c6364e8182e636da723c5e31c8d39fe39a8c7718d939f62718766838b07140e1860e9cf7179c73cc60f0e6539de13e8cea9ceb31dc16e4e6b817602bc7354e738b9e17e2738c3db0ae539be26b85109cdb160404e83fe9c7306f471c4e6b82be06e2734c3710795399e3ca87af03ca210a732c5350a95398e0f285509cc302ec057813b0371))) (q (ReplayFast.packedGroup 6 0x4002310c8051f89110e0d581d90182110c7e28f971882173c80e8d070c422462488c4e5143d242e47e88eb1216111473d46218b1e319a221c1d90b9e03040b98ff71e660cac19784430c42244425684b31d66263450a81e50a6e396a488c33313f628844888cc91aca1d32510c233066605cc2838c7293f70ccc2e781e509ca406c50a84ed0e8d18860b98f33046613944948941129613b429b8561129917fe2f585078e6a1ccc3898c471ac631fc1e484e709b906ae2ff89fb03b2030400e8fc51ffa173c0f281ab09663bac51041ab83ca173c80d8f96803b169c0b98dd306563e1c28485070692007401281ab1ba117fe0ec85cf0bfe18847fe81e51dd63e5a620c4ad09662832310c1d902e60cac1998c4109ca3acc2e7862111f53ace25684b311f531062e781e509ca310425685191e522732620cc412036275a2ffc0c11f8a03040b9832f04660cac19984e51296250427685ff0b1e25224fdc1d913f63acc35782db9ffa079427282db1efa273c28c8c6e9d67076441b84e505b612b47a946af82e61abc6e949fb818220dc7b18942906f05cc7f9832a8bc3079415d85e0900b00a40b98c611f0e0cbc0e88fba8d5f142442440c189ca0302351c5d30baa267232fc1f103ee00c2060c0c118b60c6c2a3d00518c103060608f97018207642e78547062a138444d84b90bd61cd43998713188e3e8450f454785b612e4270902085b713848008f1b139d03060ec81730656318462a835b02e63184174811518aa03044eb88a309723c6c1898996818305cc63082e9022a315419782330b9e0b6c060831310910b6e0b98dd309ba40541e48eb283b340bc32f88050d5e2a14491896f03b2079416486a3137107660ec86af100a25bc32f8f651246079441b8a8502e63ccc1978c611f0e26e40e882bb0bb63eec16d8a4c83b3197c7b286af13f6169c5428537100a25bc491883702e640c4195832f18c23e1c4dc8333069608cc0e8801d03b206ac7de83d31d86139c2a385fe9f7705cc19781d906560d0c6e9850703623ef2647c1730b8e0b247fb8d8509be37cc2848fd5017a02c480681b8900b197c64788051ec9323e32f8f65058605cc6308c5506263fd2402c2c31ff11abe272865f945e1abc647894f0cbe266c80f8f328cbf29047dd853702e6197c195832d0b8e08cc6c284e70ac2290a32fc173100220141998343068206c406383d31aba137c50c84430cbe1d346644c8f945e40cc7dd45618b0e3f5c6478560a0670b0c3578ff982e6318462d46af945e3eec51786af129e276c5208537100224240b9903113360b242d38cf706560cbc7fc8333069608cc0d58dad07a63b0c27385ff0b1e28f2818c1e51e7a0aec2ed8c6f0d3a183c27384431b091abe7dd82c313b629040b98ead065e0ccc11983530d621abc3898c471ac633241e486fb143140be54084e5146d40b6667842ca0573f9445b5029888e39ea813c6bb0c5d4096271891a9d2f1c1c74b50238a6e380a80cd0190bd91a0e1378682a0433f9444d49a789c6269a73dc5d51cf53d4e2708a0c9e873d0c23284671ea5407e0b98fbaa03b079480dc5e720331c0c6fb5017896e12a4455501589723b4a7f6ceeb13ad3eae0d880c68de302ac37884fa94cb29942718a2c9cb70aec72d42db8a6e111430787010d3a153c23582da8b4f00b47d5425d8a6e1d2c3a784410d0e1c4c30d854f04ba157c7f685a6a0272454808c4e311fd33a627189d08bc317846748e2ea01f178415d8ce8a01b05cc1eb8ff9059d402e2728a32a0130aec803c10505b1197e15d85e10cbd40160bc82e69a4b013c69245ff9cc6323c2ff47538ea617e27f6c08d07120f247f650038d723a7a800c4e51ef93ffe2708ffd89ca23f2683c4eb1a0d31be7658c6f1c5d3fee27584ed1151398e29b85608d1b0a6c726425b83ca398c12d868d0e113fe6089809b03013fde0b984df1b0a0f4c06085129feb05cc1618ead1fe706544244ff194da138c51a4a1d89ca28727bdc4e51ef53f062728fc09bff38bc6ff8df69fdf0aec706c1e51c1933e667c85a886ab0a6c1aa4fed88560fe26cec3531b3a0b627f5c4e512953f162728fc499ef33dc7c34a1d89c2287221ec43508790dfe1bf83a69fd331741fd46b58c361ad2286c4290a19231625b8fe511893f9e1618fe5863e363218ec31d1b193f8e22b85c89fc3161c7cd4fdf82fa0ba27eeca23053623f27edc04d03013c9e51188fd139e161c7934fd98b0e3c3a424c32f10920caa786c29b0b4933de00e802d1e191d4e67b87529b43041416e471d85060ca22d5c71f0e3a1c4c62385f90bfe16ac6d04f2b8e3e1c743898c470ac6367c7954fd78b0e176c2fc4fd5869a31aa7e9c58705363e6a7e8c73b0e1615627e7c5870b453f3614d8f769b9337242f44fcb89c613944d34f6f9eca3dba7e4c5d50ba22652786c1191e1927a627284e313d1030605a80c09f8f10842894fb79f6e3d8c7e2c4e11285008604380211f5d3f0e0118fae9f8313845114fbf859e0ca27dec02503b609140634fbb89c22892014c08700523e1a7dcc0df19093ede7b189448fc7139427087e29a132f4c6058b51183e2ecc612827d05e204f40688d089f6b0aec73c4fb3917e138c4534fa5816a3e927d8c53b0b0a15824a8c4ed09d62542786cf0d1f4d3ebe195832d01120b3a7d6c0870112) (q (ReplayFast.packedGroup 6 0x171c06081731b0a137c280808b07ae04e47ea80bd201a0b3c19180330136148c2938b8f185e2f4c5f78ecf1a0a36ba16dc9091482266c4ed82db0a6e40c2225c93f129e25ec4be8959126a14dc2c384450bb2112a0ecc4e3148e11140ec42db94322424520899b05b6289248ac96509c6253a485c019023237f241bc9d7147e24144a5899705363dd2414c4e312c1112e6f88f0e85b7112c16d41d789fa374a00ec01d03ad201649381e512f9007600e86a3836a030232fc4411e05007600e87f71b961fdc00e8c49003a1fdc32f86899ed6138c3fb801d14f625940f28965018206bc45f8689020a3bea32fcc49018210ec351802989c6178c2e585a70052208418982e705ca318432f817d1c620dec1fc46a39ed6138c7c589af14f6176c35147f7803a276c5128a4312121fcc52045b383ca176c79e8c6f05761a9426685b28fe70a6c38cc5870b5616921aac29b066e39341aa84e71e591ba618982e483af03040da81d71482138c2838a7883af075c283825d89c607464f8891f148e29ec14d85d90b0e07444b281e504ba17ec199832904661c6473141d1948e176448f89f10b4e1a8c1998f8b06560ca418a816b03a204d418983068d47161c2ffc29b1c95075e50c890913b6290c2ec8507144a075c27882ff03ba07944a78fe505ca229c18986e91335141e060817306560cbc14681a70a0d16ae2c385ab099e3caa1a8c17306a20cac2f0c3490696141e01480c102e63e1c0d98025018e0f4c27f8ec286a303040b981a710910b6e29b85e083b326bc8078f8e83af111c2258a188183076406081d7104e20a45408a271e7612dc27188c114be05cc22a84df201a0b6a0ecc0c103ae209c4148a81144e138c2e78a5f02e607642e382b90586137c4b3900d1c0e230216dc8050039076606081d71502173c53f85eb0e6a1ccc3898c471f4229f20ebc0c1201603040ec81d705b612e427285c7143a1fa43f38837113d0b6e16d84e503b2030450e8dd30b9e139c2f58a350e66311c7d142db83ae171c0608ff71439075e0eb81d90182139450e880505b628442768ee91469075e06081d7191e28720ebc3510182287400ec17308aa1abc00e8f87065e178c2e581d686a3076427280c105b6287450881730b9e3bba16dcf3b095a2842060c2db01820b0c1a885ff12d50d463f981d905b60d442e786a30a0e079480846a38b9e14dc7a18f7286a31fcc35181d905b6030416482b906a207948118991063b1194233831c86a303042e3817309be3fdc6f985c10d4612946c28e5303b20b6c80683508fe70b6c06082c3128a3d8c16d80c1058607643518945096e21dc0d68c8e8d47076416d80c105921fcc35185370fee079479189a713211fde47f88ed20522452351c7f303b20b6c06082c90b8e05cc6c284df09ce0f2435181e51e463ba44db46a391da175435147f385b6030416189451ec6076416d80c10586171c6c284e71dd225b22a7c9ab1e92246a16dc2db0182171c0ec854f097212cc45187f70fe63e5c41bc173201a137a2a7c0c10592076416d85cf0a9e13944cb8f471209153e06082c305b63faa18ec1e51e5e153a16dc83705b6076418e84b909663e4c0d68862918b07947aa431d906e0c740ec80c105923dec0f28f23200120de462831d82e603042e384df07920c746e984e71be607642e08837094a12e42598e53201a3db4450483782e6171c26f83c90b9e1a8e2f587350e661c4c6238d631f0a31fa18ec31d0182171c7fb81d90a6e0b243518eb309c2242a351c4e10d4631044fd431d8182171c7fb883685b70c740ec80c10592248427082da92430c74462c0c1106f0b0c7e2431d991e030217fc587053609742fc40c185fe030418e85ff9242076218ec31d0a6e076417f80c10b9e23147b9431d8bfe0c740ec80c1100a06b4683431d81820bfc0ec831d0b9e20dc462c4e30a0d20de06082ff1ea20762283ca1b122a07947a1431d85fe0b4c0b98c6106560cbc67b88370692074418c80790a5e08c217fc0c105fe25ac515831d1ff2138c531431d81820bfc4b58a2b03b223144fb8a2b0b9e17ac39f8f690d7205cc6ba832a85ff076406082ff128a141c18e84a912a620147b14a2182e60caa283c0c105fe25140ec85070952254c7b1801d803a1aba283c2ff0182251418ec1d90b9e17ac7b1817306560cbc19982330a0d0bfe0ec80c10bfe0bfc18e8d07100a0c6c17281dd1bee1c0462386f91f4228a425b84e3116d0d4647f84b710cd0bfe06082ff06a20b940ee8df70e02311c37c8a2086a3076406082ff099614dc2e79011062633a46638c4b0e6a1ccc39f84e31efa1c4c62386b9066e3b2c1a884cf049e159217fc5ff03b2030417f82e51b1a31840b98d6485ff17fc2e581d901820bfc09d811505d231840b9902a85ff341c17f8d65943612dc45b42ff82e61154357832b1f0e0cbc17f81d69a0f405c50784b1113917fe2ff81d90b9e03042f587350e661c4c6238a219f42287e2718a288bff07642ff85cf018217ac39a87330e26311c7d08a608bff173c0b9832b065e0ccc11985fe8dd317640908ecb0dd211fa060c4e10181188676e8fa2888708cc3898e6283573a5c2a640c18356110c40281d9018212e425981ad113503060d584431e8207642e780c10356110c310880513f63ff2347c27301aa1a3a4fdc1e51996) (ReplayFast.packedGroup 6 0x151e27383508a0f02741fd44f5822a0baa279c5c70611117e50784f1143511467fd88b709e222aa1fcc16d09bd0f5e4a784e512dd0d4676e8e7285ff0cdc643425d868234d20f0c3d713b5076634684a90d1a12dc4454029818206d401441d194b6213a014c1d90a0e07442d5801d03b2074401481e104ba141c1a8882884bb078425b8507062a138c45d41e1947e275c3748cc683a3076400e8507018200a40e885a70a6e241c47e894311ea1df42e781e107f2237c27a84f3198e312c7cd81e31f3e0a7c34141e18b9e14dc164843b198e312c7b886a90e6a07741c483330e26078417441d18a0e0b2406081d104ba248425b82ff06a21fcc0d7887486a3119441642ff896e06bc228425d896e141c18a845f096e114414d84651c4211042c38eb683a3141c0e8825d05fe3e4c4a642ff85921fcc7c9893683a30b24189835480530764283802918922422014c2ff003a076401481d10a0e0b2434442ff83b2074416487f683a300740ec8507018207446ec81af05b5074600e81d905fe141c16480c103a20d440d7831c87f3188448343518b4e14dc12e83510fe60fe44a643518a6e24dc4ec89cd03ca173c2c384f10a9a32842fc425d939e288c7ee8fe083a3076428382c904ba0744271890884bb076412e801c85ff141c164831500520c742a382db86a212a425b88b084bb0b6c16482ff04ba141e164850685b70b2418a82db0052151e2a384a9096e22a445987f31115151e2a3868d0fe6285c3a9c4b111491a364e684b11111151e44d84b114190bfe17f850703a10bfe4a789db148628640f285d909e20bfa014c02912120b6c624402985b600a46ec43558a8e0b92014c2c906aa1fdc060843b05b60b24014435585b60c5416481d106aa16ce52188dd095629721aac58709c60d521ebc9e70956225a1aac9db14320a6c2ec84f10ea50b6e16481730bc23ab20ecc1d9003a24d416d83d706aa16ae812890486ab169c4a188f506aa239a1ebc0c103ae06bc1eb42db926a076400e80c1035e0b6a1aac3370d510b6e16d835487f3079476b4355906e173c25b88c510f50b6e06084a505b6075c21d83f90b4e0d521fcc5c70b820b44492890b00ce31741d182cf01360fe22d3c5cf089711947b843558b4e03040eb8f2703ae069c424813302f616ac273852906aa25fc4cc892903ca173c17f43558a6e112c1aa85b3129916ae298849b0be23fa22b0c3370e8d117e27188bc88a3138c446444b8baa14dc4e789d91fda15842d585871f310f9e013890a87af0b6c18ec31d095212dc432431d91f612c443142db863a0b6c29b8351942a12c445142db85b625044c681e51c050c7625484b7116221cc7f7888085b7174c2588df910e1076600e893508a214dc0ec88f9124e239447983370576176c427874b0e56117c48441d9818207640eb868c83b307641eb81d9063a0d442e385bb0aca0f9c2fa41d988a214dc48a81d905b50f5e060817307ae21242e385291b090f5e0d380c0863b129406085311f4a06bc18e88bf07ae138c16d431d88a205cc42482b908960c7416d49438b0e241a49ac0c10586153c173822505d10fe61c983f89227242448984ab10d522fe5128a47095622fa492c49f1a82126238cc989112604844f14461846611822b2c17309bd153e0d38179109114062eb8a5688a32724505833708a10f5e49f897d11ca256449a83d712c911861e4856488a324944bd89c9152e34ac505444383ba08c20f0c0331cc60f241198f8d07f100ce29b855e803b03040da801d08860b0c16481e10066153c22884e30a011146271894a83c3078422182c905860ae400e845108c2138c38c44619c1a138c29b88eb0baa39ec2308f708f3b138c4d647198a6e24b42ea8c431ee21cd4230872a88a300cc22141e782422f4a0f0c443003a0ae416182c90e3200cc4d381e1120d00ce06081d7006507864a18e0d0a6e1e843ce89290baa310c80d8f710e6a079c0f084510e55250e4a18f49131d1c6649b88f51e9225fa2a7c54f12c114064828f49132d110e00e85010a0e110c38c89ef13f624864db81e50b9e3d0a38cca3f120e25342e7901c8887141c00e85010e32248422189aa94b7367c7314921934e252c7c989048e33248427189d70e3223d24fdc4e314ed27be271891c936f138c4b149ab89c6258470f891a8a0300742838500934f31cc39d861b0e6a1c4c29b8ee90b0e16942af84cf1fb9140628084e31242269c53b85cf0bd61cd43998713188e3e8453949a789c6110c48d8c7305361cec30d85a50b1229c2490c9ed13de110e2c38c8718e60ccc39a844306511ba6801873e8a03140451f89d7120a0a6c639873b0c363bf42d245018a6e140447e89071dd2161c63984cf1acd140629b8501035607743744719939e27642d585cf0b0e31cc80d89210b49140629b89a70e32288c4cc8c43066e1cd439985010e26311c76584cf1ac6093c0d54719853626ac38c898e93570a6c66a8c42934f273c4ec897f0b5617542c385a518e63fb4490c24f1f3d18661c48e268a031864621401d803a1a8c060850103ae0b24161868d8d1a248427189f1123e26bc53d8f8b1a55248627189648d1b2424520894f1336276c51285370b65140606081b505920b0c15c844b05b600cc0ec8537124a296c53c89c9152e282c1ebc4f10d1900ce16482c305a2)))) (q (q (ReplayFast.packedGroup 6 0x2eec6cc468f880e063c3474a7d8b12152c3808c470de63b6c2ac8a67866607f41844a639db632846cc49e78a6e1c1c38789e70a99157e782855e94b709c475749f393e613944e94a47865616ec19680890bea15f42c08c6a944733f420c84989357091c11e80c091bf064404380df194d214606a8cf0906b0164670469981aa0a8c21786e30d3120ce0b488df00d920be2088d30903b022414580c69027102c1b8839a90130614093436186c217d23e6c36b08d20e2a3d4cc0b05e230923a1c0d100dd15867368e8689db393c3d4874309da057c26487428a2718a403644ed894a011c7468733188e02fc05d85130ac2129402380bf0176144c7468733188e019c032806309da33246158c0d06661f3418387b88ac30194276856119911d0e3a180bf0176144c023806700ca018c3d485cf0f6a31cc3998c471c9e13b46648b411872306c5f48b99105e09f423c87cd01ca062c09e8125038a34a23dacea70f511da60b985c706551d0e05f80bb0a26011c01180170232393c27689ab02b630c22b0c7b51819121e02387430ed212cc2438ea70f8a011c3a18769096612942f18dbf09ce15843d84769890e1d0c2e080bf017626ac3b488110a22178c35747698ed220423a1c7430f511f963f280468e87011c2708e8f10121d0c24385cd0bd61ccc6238813103a1f4478087d8903b17342f5873f0d720d4c032806306660c641834813808e38ec40985cd0bd61ccc6238eca840308042ac4813808e121c3f2c4e50f891d0e2438e5689d7104c0de8742890f121c3f284eb008e1ea463384e1102e162440e4487890e1ea402384ad0fca204a417c06500c6306c1788be88fcb02fc24380bb0a261f92415c1e51b31209e1f681809027138440344eb890e13ac404c4e70fcb16fc6c247e38ab616623e6c55518cd1ed603182f117a913ae02384ed09d6201a243c047090e06b471f4487808e1ea42438dbf09ce17342da806300c2008c00b813b0972046448585eb0e660d9462385f509ca1fb47808f6710a11ea6023878789ca20023b4c80109c6374c410475b89ca1e7a243c0470fc6121c6e9454989ca011e0338063106a011c404882b106615243d4875b0bc61ed415d8589198e0d4439a84e718ee3ad43b490070fc915262a485c10a92171c41a8833105617442f48733188e011c404806700c61e1a2a4c5490f9a20d441585d10bd21cd42208c5b104e07746cc4549906a20cc41585d10bd21ccc62380471012152474887b48eb720d4419882b0ba217a43998c47008e202403380630fca1d6c3c3c4a309ce3c023adc047101211543ad45498bc615223adc4e31025162e6e285e88a930c4c7214047808e20aa0eac06700ca301423d8c0c808f011c3da88350ba617a439a84410e2620cc4138d9903ba11ac3d481e503aa1e1a235c31318a9075641a8589105d011e0ea88350ba604843b48047063e17a43d48735057631dc41382d91c4e11ac3f240478a9220d42e9806500c208c414b883500ce019403085e90e6a1cec220861b1066209c6cc85a51c4e16a42c5804704a22d1c2aa8b4c8a9320d42e981dd0bd21cd42208d99104d07563ad84a503aa20d42e985e70e6a1cec39984410c361b9c51187e5088a120423f84110a9220cc41588270aaa36642d18a25807209422a4c4a5106a018c0308b3b06320c7c11283bb0f6a1ea459b8b3d104e152473d4a238eb6286e23784c8941b00e46f48d5293df1014128475b906a019c031875b17c211bc753475b906a11bc75389ef141a0c7c3d483190f6a0aec19087cd0276075441a85d30eb6018c0308b3f199637d419a8f11105603441cc8958941b27bc0ea88350ed212c40318769017602bc0dc835b069e0c6c18b836317b21ea43da8bcd05de09f45068b97020a1f9250ac4111bc9283607e817f028a2dfc32e87411c1527be41a846f00c63a9c5e941d580ca018c5e089ef106a174c2378319063e1ed43d482bb05ea075439f8ea70bd527be0318065106a11bc3b484b109922f1a417c6a906660b2419482330486398c41749e79cc607741198264939f26b41218f82935b15fc6b949ab88de3a9c40084a71069269e2eb8d82931f02746ac40d78346035a4b7c57d1c35052e077814a92b3017472e494384ee34623a1c5550e8618d249ac03b00d90ace15982ab018d249e06f8cc2924b16042fa49219af617a248ac079026213140b0490b97662d4409e8bd2920b307c5fa8b8f191a302a47ec47b185123e620684d31cd10b2e16585aa91e716fc2e080fa8043021c04480b5016e34ec0104005819a001246fc6650c4914062e78500918b0bc45eb48bf80a2046222fcf8908be299a22bc03102de3eba1c3c457070d22f62f18fe2917713f46b648b7810e0224197482d811620b2458c1a3065522ae37d84dd1153106c28948a388aa389244dc283051215d2446c1990269222e60e8b8d04aa2fca43ac0411d9d219616182e6906f066407a8132905b0ddc01847f781ca049a3f9c30d0612067c09a45018bb214023bece531b7d1ba67e384de8b3f0a542cf43158bb6363a187c31505820c3c183416d82da136a346cf4d13b51a260738d4a8d070c342e4c0f90b9116ae2f18ef0858f044401842c5858a0b1c01842cb859616aa310c2f90b9117e624684830b9116ae166803088bf13b452341e19dee117a0ecc1d903c1) (q (ReplayFast.packedGroup 6 0x2da2251cc3f0945124e71a8cdb1b5d123e25b84b9144d074e247849303a5248e433892295c31b8c2174a7d84e620d20b2c0d302ca2d02517c10d153528ae667842e91db0cbc0cd83288fe324bc47681e5136114462888dfb018d1dc63b884b70fe128a63b684b70fd128562ce85768c17102c30549158112021c69b457b817202dc04580890af51fbe04480870fdd1c963928cf51c6d241e0f984f491333e04710483b87fe0fec1c483c9107520ae1ea83f690130a542ba47ff8846347a3fec5cb12fa329c52147f98b7622da3f5c42309b11c36072818d024d1bce1d2849e89af135c62946ef86b63b22376c0d301a22c5a375c1bd03860b5a25dc1bd040d12862ea8ca31c5d12660b98f32821b119c08642f380e21c9c409410d894a172c0868941129e251c4a684a112910436376810d0be60bcc44f88a711423e4c7ad84bb10c50bce17985170dda1294375810d199616d42f785b9027e050c25c8a190dde2b7c55483b7077a087403b822717ae2c8424c8b1f16062bcc1b4836b09d634cc59546ef946e1bb41798517021a17cc11782251542079466689228ddb0bcc28b810d0be60a5c37684b9146e290c51e85350dde248c15789db06b233e4358842b0882152c04e8c828ddf07946cc84410e3e14742d446ed821a227c45388a1052e3e4c79f88630e7e0abc35c835911110bce25286eb021a0bcc5178a2714521bb414b8f3f0e6a1cfc22086b906b22744157882b10cd1bb625286eb05e60434517889d1452289c79f8f930e6a2cdc2208a270be60274709826b03ba37dc1218a2a8dd733243f044bb83ba3332179c10d094a0bcc44c889f114e229445084a18a6a202466342f385e6284c0868a1914223e4c18e8f3f0e7e1ae42508297055e0d640ec44a1942228647ad81dd021a3e4c18e85f319990dce68281b30d7d0bce09f82f306e6173c66387330d4e12844ca8d8f15c112866638733188e128451a89931d2206d44e944a1998e040407f84a50a6a20243fc87fd12290dce08080ff100628dc52184bb147a266c3ff86eb06e618140f181ff134d0dce29a85d70b121c342a587010de63d641b9855685e7040407f85b50b7612844018a37148612ec51e87ff0b121bb437785d70a6a0bcc304870d14fa152c18b87010e12276c62386f30d7231a41a98f010aae28542ac470d8a6a175c1b5836f1d261c34220872b05aa3662179ca37057a0bca250c4a50b6a17bc2dc8cc70e66311c2508a31146a3c042738499075e14c2250c4a51996040407f85b70be63e4c48387bb12061fac48a853714723e440ee82430aea09942bc842309412b860da89d49243090c6cd4915998e1cd422087330b9e152c62582d503c6183c1b78c64920f331c39d870b0b9e16dc2f985351012241c4908395074a155c2c18ef9122924866638733188e16dc2da85f30b721264273850306a23d9c2c18915947e15d411f8d7890131ccc623873b0e1616d42dc8e931e020e5427384988d7f17bc67b80c6821b06b4086467784e2081228cc151153912fe1128aa885e7078c72c41e9880e0942086c0790276129407e85b50b7206bc28c8ca1021a127c0a88b21155200dc03886230d8a204c59182f307d20f1c31180fd03d20fac179ce6f030107a63628813164504362338677006e19dc07e8519122a04ec2e580710c4a18a4324866f0d7e12fc7e485e90e6a1cfc22086b905e625244a68937021a251c6cc8e9f001e07a2179c07901fa14646508495122a04ec33b80710c521afc25f8fc9035e17a439986a70c4a192431186511a32202407281290d2a0bca404c3af0a3a2b8234ac18b0fed0bce15d82f301ca042a33bc07901fa129428c8ca1092a058448a813b153a0ebc10d8225045603945598aa315422a9c06a867718ae1afc6ab8809025212fc5558a9f12420c9433f8aa48cef03540de82710b9619dc34a820305e22aac7648ab90b4228d44a681e5054534664c88a2f1452289c4e884bd1242389c37586bf066a011432886290fee01c454e4ca18a32129403c813b0b6a16e424c849d02a232845548b29075e00dc0388b250c52146c35f84bc994311a41d58b1e8a33119c0d78ca11a3228645098f3f0e66311c28c8f009a33119c5074d0781a624d253ec53514f924862ea89209a0b16d42dc81970326127267bc5031c5533c651484b9114133be2e58323163d230e25984b71185231e25984b7118d33a60998ce1805a084248ac3191229332e07e8dfc999316d42dc806300ce127a656c5f319dd22b625b88ac994f041446e47cd808a1f32650ca4b14b9323e29d85851b91279e14b89e685970b2c01848b187b63b0a0cec19d116132361fa85f498df00d441a4c6b8012034c037862d0dc610244284a578ce618c4681492781120a3c49348d794ae235c2558a3c89e716fc2794c6188263b1262ec0cb00dd162e2c585a8989303b40934c4181da05a2615c6e3085930761b8840b07392fa601a806c97b303e409c4b81834204da361c08100fe2e0233fc1bf049e19fa31cc6c30c712f5e06d819303712f560c98fa6911b03d44464bcd809204625ddc41f06fa0e9a5ccc05b00ba0bd25cbc19f026d2e360828e4896ff0344656806e9683100c2174b3d80a607ea433cb3710ce12cc43149239212248c25a886a966f12e425b88fe92270c744894a818b461c842a54a7f8b12) (ReplayFast.packedGroup 6 0x2d9c1428b6305062d940e08b37014a08a45b3828516c6017405580f516be01fc05183e3092e18f4207c72f075f0ebc5b943e381ea2d7c052822916ce0a0c5b2828516c6070405580c50146038c01786710cca08e40b4855b0aba132c1f18b70845308a45b18a271666016407a8b5f014a0a445b5828b16ca36bc07184971a9508a66d780ab01ea2d7c03f822916ee10542078b3304460edc5b742239b5e155471c8222881f02ac02e80f516be01fc0518cb51966190c648819b081e2dbc2aa863508a6004c00382ed07423224237813b026d103e05580f516be01fc051883500763722114c2290812104c5b983cf875e2dba114cdaf0156017407a8b5f00fe028c65a80a5018a00bc1e78cc916dd02ae05280c5016203d45af80a3005e008c013809f0312061c5bb8b6b1a66289c1488b7916662d8c1e78c6116dd029607a8b5f005e02941148b6f015606245bb83cf892a0e9a055c22916de02ac5b880f516be01fc07b80a31776122c62f83af076e2dd45bb8b730e622cca114c66916f2009c011819b014a031c1148b63014603245138c61166502ae3348b79081e009c011819b014a031c064822916c6017407a8b5f00fe03dc05180e30c0e2dbc1e78c5f01562dda1e7c66916f2103c1e480270046066c05280c7019208a45b180f516be03e405180e3079e349c5bb46078cd22de41148b630aaa181a334c0a50b39181e01380230336029406380c904522d8c051840b144e181c59943cf80ba01fc055c189015619a471b40a5814a289c59980d11acd02961e78b6b014a2da417e8c3e814b10041148b6300ba03d45af807f014602ac3218cb50cd2324465980a516f219b420f8b6f0aaa329c200839c8cdb03d45af807f014610041148b6300ba02ac33480a516f232d465980e316e238dc5bb842516de15541b8839c8b570dc41e640a581c610a421180a516ed166e6de80c68ad7008c013819b01921cbc063841d16e5125e07b80f5082a104c2078b7716de2dc462f8bba87a300bc00d8fc2879f03d419980f7065508a66758ce0814709b401680a30422028c10b8b6704e6336a07dc02f005a3b342b582cd0b563632052ce3716e1028e1368023004e066c5b1827f16f2028c063859b16c609dc5b2827d16d60c9401780270046006c16780a304fe2de4016819b157615b40528b7704521164779849701f508a669b845d0a2902965b1827716ca09fc5bc856f16e2156c13e8b6b064a2d7c05480e309a638dc33686d9079d028e5b1827f16f2108c5b8842716de0dc42148b77004609dc5b2827116ce09f45b580a9014a028c071802f0036009c167832516be134c71b86670cda1b641e8855b1d562d840de860d007208a26e8c18f187e0bf45b54c2b8a36101c3978c2a8e63016428d84070e5e1b443984dcb80760942105c27f08f615541054dbb8812104c2078b7316de2dc40458716850310241408cb499870a246614c9f82a632da0cdcc9f16e6066c203819716ed066e64f8b7303361cbe0698da483371cbc5b7819b1b3f0edc599419b8336314c5b1827d1b75066e3978b6f1b3e066c6e4c3ab16d9066e01d819a9b3f1cbc1d98b6e8e5f367c64f8b73080a314c5b18a270322065c0ca8b3316be2ddc5b580d308f61cba114c229166537161788e6a993f369464f8dbb832a2daa64fcc9f1b3f064c5ae4c9f993e0efc6cf4c9f98a62d8c1788c9f0cb232446298b6305e2060c73b8e6b01a22d841108b6699333264039419b9b3e314c5b1805d0306322403f8b5f0332066c6418b6a9b5f03446d24c9f832606445ae8c9f16bd336e66d8b6a9b4b289c5994d9f832637021d6c3ad16e5085e10b8b689b1f034c41a4d8d884e0e9a6c1c0dd0c8135ce201836d0799359e5b38d6584562da232bc26d050a0a1c5b18b6b03820bc4105c20b0cae38d22e4c0f70b91325e64b806e9ab32aec2018405080e2dc45b78b7703a62eea6a9c13316b935061378dba9a3311bc23d8d189a7712545bb4d37834615bc6934d3596d2084c5b0422384462d820a8c15116d134ae64b82089a1f1014674c40316de2eec5b84cd98406325c0394c9382a63362632c37b1b4906860d0813494fb06f413880d50852108c5bb8b710106101402f8c930d9a32cc6488cb5040606340c482ed16ba343c5af430580be2d9c06a803900de188c36286d7060a2d8c13881bd1946080c5bc82ed0852108c5bb8b711bce204c0c6818908de2d746d18b5e860b2d9c06a803900de188c362840118ca2de4214842316ee2dc4041881308de11ec2388b5d16ea054c674888d060a2d7c5b5818714f934a606d8dbd166600e467b4d1982722d72649c3710816204c1ce8c9316f2155410e8b62992711bc6948d1916ba064c6494d1988ea3462649c0db029e223409b8e2916be0bb41448295051e0a4c1e18b6716d62d945b18b7301aa07046494d2988522ddc2388d19878a2dd267bc0d300dd08a61148b6899eb093c1514ceb86022da21bfc37f16dd336e17d8b688c2b020430a4ccf864a2d7a666cca3194133262aa8413196619d41ce8ca7802618d2651c0d504fe3182650cb330447088c5b44c8396ba37046754c69987e2da2632cb6704ea03546308b6318ca084c5b44c6596ce101406a8b61007201bc31686e310a1314e10d8b68987f34540a880f516be061c6e78b6a966f18d45b74a27845e))) (q (ReplayFast.packedGroup 6 0x19d400380730242080a108c18b042e2daa0e0cc5316c6289c5998d6704e2328c5bc83950166016c0e0821116d60a54109821716ba35140438b5f03122ddc649859f04f6156c3408238842f06346978b768427314c5b181c1010210145138b331ace09c46d7805900b6066c3688cb50c7e188c33a846f00e6080c09d8121042508466298b63038202042028a271666359c1388daf00b2016c0cd82110da232d431f86230cea11bc039820302760bc4109c13516b908462028a271666359c6298b6304e236bc02d819b03162d7410882030cf61b5c311874300e6002409d813508de3532108c18b16ba0bb463441d3827601ca0b2cb691ba206345ae412b82ca0db467b85850c461aec1e64129897600e464b41259a762d7207dc40519b902ce5b78b6301f62d840598b791946369207dc27100be1cbc200805b033633345bc842308522dc45bb808306e203ec32186d1196a32443118cb3073634641768129194103ee02d819b031a2d7451381251666204c36686cf192218b40398129027609e2059c297018a066c53e8305166502c610b83b316ea1094032805903362aec5b380b3074e12540e98b5d1b8204b431186270ca203ec1148b5f010e02c406340fb8e5e0a44145829316d62d945bc818b01020a02059c37516da00ec1be8b71084a1cbc03781650b422de4149821e81630a24252805b03362d9c5b480b10276370418081328163016c058870516b902c6311867d04262dac32880b31576062c05882ed06060bdc095846f08ea0dfa058c0c9016203ec1088d591b79084e058821316c20bec1088c3d037635045b242899a6a0a1601c80c900dd09ee1388daf00b6066c313867500e6103c09d8dc104f30bb4099412396da00ec198816516e218b4371862b0d2e188c32884a504e236bc0cd8bbb075611bc5b68c2b16ee12545ae822316d60cc4152834f024609e47428de284f3029c14241238076188c36b862504e236bc02c828d052a2d945bc8081191610243688c6b02463a6a111cb5d0316320a10fc62d0dc6188c35d840307562db41b68851079a1f8c5bc41279aca2d9c0938b688417055c09a813309061234310412781be36bc20e820b04462d94311867d043e2d8c14981268447289c599806f00760ee45b6421f80b61b5c64582ed1a2a2d741788b6b052a16642ad89428417289c59980df083a066c044828f124e19040338b5d16de0efc5ba8dc108ea01cc3938813039335845b841278336019440e82150b322d945b0855b046d049602d819b08de11c409a815316e903ee02c8c3d03922d945b0808104f200e464440e181c2330a07bc42109ad02966298b6280b7016c0b78b5e814710146de405b80b603dc5b3405b824a2de4011802703360a242b58ced024a2de40528b5d030a01fc07d8b6f00b6028c2008423085219145b88b770d9e0dc423d839a81ef03dc6d7812701f62dbc011802703361004202859a81ef36bc0928b7918a62d8c052816311e62d740c280fb16de028c071819b018a0a541478b6b16ca03dc0938169082210142658b7716e614546608459197904966298b63014a2d740c280fb16de028c2aa8413043e082c5b38daf07c60bc40928b6a8417087c06280fb16de314c5b18555014a2d740c280e303360a0c1438b6516d6070432b82f1041611bc23a827b07c62ddc5ba86730e5e19945b9852102d1087e07d8b6f18a62d8c2aa80a516ba038c01180270336087c064872f018e2dcc20d841716ee1c945b8421f81f62dbc2098c5316c615540528b5d030a01fc02d80a30c86191464886cf07c6087c5b382230c6a2ccc009800707420484644421f814a2d746298b6316d203ec5b78413030a028c03f805b0c8632442aa821f0cd62d821f1c0fb16de104c0528b5d030a028c03f8c5316c615542294127814a2d7403f818501c6028c02d8610824b0a1c1468b6716ca36bc30a40fb875e00bc07d83a7014a2d7401180270e5e04945bb8485076e2ccc6e08127014e062c5b58ddf16ce0eac5b689350c5a1b8c21783318b4234bc5bc42858e5e10ba093c02f01f60e9c0928b77090a02941db8b331b821cbc2378b5d01c6326409341258e5e02945ae818d080e367c01780fb074e11bc0528b5d0146038c09281270d92315c0018512824b02941f140fb814a2d7405180e30802109420f841916ee2dc45b9818d01061cbc07d83e30d9103ee20c8b730e5e02945ae805b080210945bb818d0146107c5b880830da2188c07d812108e62dd41d483b516da24d459940fb814a2d7405180e301f61004212841f08322ddc5b88b73031a020c3978cb908e60ecc5ba40fb814a049462b8629144e2ccc24b8b6301f62d9c198812d9b5e01ca07dc02703362aec09682850e2e36ec07d8b72892f289c599812518ae18a432c8c910146103c24b8b67014204b224bc0a3025304a4037440f8e8604a60038202824b02945ae8125031a2ddc5138b33081e02945ae80e308de12146e08128881f00bc1d34125814a2d74071812507c7289c599833187663702096c0a516ba016c05180e3005e0cc4143828316d62d940c58081025a103c65a43318046009c0cd8cec81f7100c5bc8b7101f61662096c6551a2e04b2114c211074e0bb42378e3481ef199c33a81c101570bc410140a5814a02ac5bc828f052a03d407b833081570f8c33980a50452) (q (ReplayFast.packedGroup 6 0x116621d83f68837371c2f4417782ee139c3a38333129606d420d893d059224ca20dc4e31442258211dc5890d5105de21d8177005225ca0bbce6d083617c43d587ad07260e444a584e312c2141c0bb83d3006235e411d82a91c25106e0d7894b10f6116420d895488b325e40da893d12f6311439f86b91d3e238c2c08f371051114e1998e2c883f040c12841e78962079a20dc4e303ae258220cc29b0b121c8c7804417882e2a542c78a96882f161c2c48a92882b14ec2c7855882db14240b643e38b0e197c71043dd8af215cc1e7c28f0b3905462c48150875f31740658cd083b709240ed43ad82e63e1a1d3ccaf1db50e862c48f9a873f1014217438b80820e2c31c809086ff12b4746437d97e22fcc1788bbe86eb1224446433189122e02182c5871cc50c0e13e8d8e860310346dc42fb99ee101472f42f98106182a17bc0f31e290a562be8e7085270c7c27a42918afe090c1344289888231dc711854c850b29a453541f9822e07e213dc5ed028a187439e427983e611aa0fcc1f91b29084e7548213096e12e45074239811601941498f348453230c6784223811610846ed42139d52084c526421f88760ffa109cea9096a2862108cbd1176204f45a7419b8336232445384a711690706164830700ca0644107820d0432087410a8d91011606d40d8817b02f239bc06383690be23b9c060816f07ba00c402a83bb0382073648581cd172a050c59d41cd828204fc59a41c188a230c47d9819b8336405c44e419b89663b4a0b2c2750e81054629a8a80827316142d1412d87120f244c741239b0a048c2b2412b8a6e39ea093c2bb171a1cd46224123833a3f1a08fc57f048615e2059c57d0b020302058c5810a0d029e2e285bd06110296243877c8147101c0c786d080b70a546ee40138b2a16742118578801b021404d8456801302945b4800904e208ac5b34009801202cc0648a271666003402d8b6f002636f468784070812028c5bb8b7916c612141118b690dde2daa009c00d05da02c45b18013080e2ddc02d8b6f014e00245ae80b30192289c5998d0f0cf212146e040b1816636f4051c05b16de289c599840701622dda02dc0a3016500360528a271666049c5b081bd01660324006805b0c461b5c101811f0cfa35945b38d4116ca08140048b5d02460c944ac818516bd047e0938b61037a016c31186d70406003405980c9144e2ccc02c811f02461b4202dc05b024f08945b44123810201fc6678b6480b7016c5b0400d80122d745b5818b016603245138b331b7a314c5b182f1044600341dd8b6c80b734a405940139b7a02ca006c03b042e20d4311800d0dae080a004c0b301ba048c0048b6f092a2ddc2458b75144e2ccc5b3812716c602cc064827b0dbe004c5b984070a3610b2009c0df016500265b3812716c609c4091846f0012188c36286d700b607041028013073d016e091846f0012188c3628b67024e2d8c13886d700b62dcc202839b0026080c1768d1516d100265138b330166032402d819b0012074c0994009944e2ccc5b3812716c6048c23780b3019202bc056805b15760bb42f1800916ee1244142806f00e62d8401d8151039a31945b6400984e2289c59980b3082236f467b840f0012353433d412780b61c145b44125895a12cc4e6412380b6066c10840b381662dbc10f8123084a05945bb4123843e084c5b980b316de019c6298b631ace289c599819b02462d740c58185031a2dac5af8b771b5a021c6998b6516f21684092813b023e370439c852319cd04960598b6f1ace314c5b1821f02462d740c58b6b033606145af808700ce06345bb8d3316f2084c5b985a11b5a2d941388daf024a18ac34b8cf516d208945b041238246084c5b9812701662dbc0338d6718a62d8c1388a271666016c0cd8139026a0bb409d81250c461b5c645820304122d9400380891776346c0638b7116da0a3c0958b78824b289c599812d1acd048e0928b6b043e084c5b980b316de289c5998d6718a62d8c6d7822916ba06345bb848516ea370403983ab024508a61098b73024e02cc5b78c5316c6359c6d78a271666122c24a8b7516ee146c13d86df0859049610f80b316de062c0c78124843f084c5b9812701662dbc0338d6718a62d8c1388a27166636bc02d819b043e2d941148b6d0076085c41a86230106003436b8b710406107c1768dad16d60bc45b48d1516b908a605983ab16dd087e0938d6718a62d8c1388a27166636bc02c8081196a289c5998d6718a62d8c1098b730c4e085c5b680b316de0ea413d4217807633da109c0b3079d054602d819b027604cc17c8b68824f02cc5b783af04262ddc6b38c5316c609c46d78a271666049c0a8822316d602cc5b780670812100c5bc8b71011634ca109cd6718a62d8c1388daf144e2ccc093815104462dac0598b6f00ce066c2038415081a2dcc5bc8b71052a32a20a8c0b316de05445bb8407075905460598b6f090a0eb40598ce8824f02cc5b7805b0336054409a849516ee101c20a812716e508460a88134823f0bb402d819b0276047c6a941c982a604d20e0c555024d02ce0598b730382049e0938b788383289c5998d6718a62d8c1388daf18c102ce1ca8d6718a62d8c1388a27166636bc0cd8ca3016610145bc81c116ca022414780c700c62d74108821301060722109c0590da232d441a863f0c46) (ReplayFast.packedGroup 6 0xd4a2d6c0d11e2113be03686271bca0d4a255c06700c6018459d847b16990c0e2528e8d0e7e1ae439986e70ba611fc1a9841f0a460752108c06500c605843bb82110eca36fc273874706660cdc181441f80ca018c19982f106070c1c3b042118ba612a4746873f0d72019403180611e220d4c14b83331a11000616980210046005c00082110606139402381af0eca04642548bb28607008418142118042000410883038c0e1dda108cdbf09ce0b4c2728047035e019c0328023002e04645d68b9f0ede15541a8400185a60194011801709ca011c2638119173e10ec2918000804313dc05d806700c601840118017027600841818119039a398465b8523098208443d78811020a2e545d6847b176908460318061002e04ec0118119039a130429180650422107c0828001173d107e0318065095508460318061002e04ec0118119042207342608517094a019c2ea8c430e6a1ccc63b86e720121e8c222812108fe2f3c59d8b950822107a181c021027613dc05d806700ca018c0308023002e20043cf81190eb207347308cb7098208443f08c450e6a1cfc63b86b906a60ccc18387b118da048419a8101179e2cec5e08405060512ae3cc87a3060e31141998d7a874f1ea45e9434d85862882010c13b017602bc0dc886502f20084400834d102222ec2718820869b0084400886502fe13dc0328063069a04843e08307066621341d38858869b12ac05d813b015e06e428b806700c601845e78b3b17a62dec65b803513de2f42010c02105da02ec4328179017a0d347564021817602bc09d81b90b9613bc2608dbf0a5217d4492857d004113be05d80af027621940bf80fd037213dc032806309de0c1c72183330b9a35f425b84b10fc113be27787b30f6216b42f584450e6a1cfc37286b908da0e241af87791d3e1efa305c2f11b85114e032806308a60c1a303c1af0a91175e0ee8c548b5714d47e844f98876011a27bc7e50fb213dc3e484c10b5513de2eb87d90fba173c2f58733188e181c30585d70fb21f743ab87d109ee13e405f80bd00ca018c03085891e12167430a847b17922d0c1dd83bf04fa2f743088be68c2b019c0328061182e2d6413e83bb077e30d461b86118076363a305c5d70fb202fc05e806700c6182c3e885890b3a30ec23d8bea8c17175c3ec87dd0b9e17ac3998c470c0f3c043e845d78fba1f6425285ab0f9212a43e245ab9b7e139c3ee8f0b0fa1166e1c4846c80a301447ed41a384861f4c19685c50592068c64d89ac89df174c2ea87b282c30184031816089d33acc48684a911fd00be01780230b32348c23544bb810e3b6222ec9510bae256a207c5ef0a610ea650f8a60859701f40418b82842722f4165419b8426066a1c7c469008a0e3a1d2c45d08b600c21afc581043d09de20485a10861098606e835d056d097e0cb8530849717442c28f3f03a63d6c20d873b0cfe186c06a85a283a717446474183823e108c4d6416794962a1c52e84a7148501ae1218cba805712a43a9400381123afa000cbb1176a00041db8002801301fc6554003876600ac5d380dd166a034c203805d15aa2ecc28d842d144a1b7c36d8b9d0c4e01ac12882170a12000c5d580090da20fd4130827d04fe17d45d48bb706be34fa035c183031a063c0c48b9517522e6c143808701ea360c1d281d3026900ae59a80d3080e0174138802b0dbe1b6c31386750e8601cc10b840f000604ec5d582ed0da20ea40c48b9b106e0732015c407085a146c1d98bb280032ec4203805d175a00ac59a80d3000201ac5d3827119462edc1dd8bab06d600ec10b82fb04a2188c31384ef1bce166c5d78d61174901ae069840700ba037425d842d0a2e059c12f86c719661b3c369862d09d22e540c685ab0c8a3794136827704fe2ea45d28bb7032a0d7412581b9173a04ec03545ab800601ba274c0dd15aa064c0a98d5103722ea41b38de500fa020c0048baf07da17d20b3c51700ba11bc23d84ef09d22e540e481531aa2038c07a8ba9173609f403f81668977017436f86dd0db632cc369825f08de11ec5ca81c9004e03d45cd807f03121b44136827f1b062edc21188f9175d097e69883bb1755000659a80d3080e2ecc28d800104a100ae5d68bb1080e00ac65986df078a2ecc28d842d01aa08b45d3402b877a2eac01583c51765092e0e5825f049612ec2ad85ab175d175e2788952893b115424e45bd87be167a2d6c5ad0b7a221c25488808b7b12ac25b89a48b5b21fc4c684b11335167e27f84dc8b3702041378cb4873b30cc5fa8c2f18520e746054599862631d22bcc5ad1c9107d61a98751198d07be0f781f5006115ae1a986b10d6631dc39b8d68896b2a1c25a8a42890f121c72944158bae1052246ccd3091902ae13e80aa830f065c6a14005830e00122aec40b1cd114862028d308a2b064c64f41c98326072218fc31f120d144e0658be88a1300d462e4507829e2f5a015c471105d0066015801889eb01f436144d7810a32b2166c2cd0d050d56045900c80430b0c1aa401980320082209c18518910e760de86350cf61b3c2aa841301f6309c27a8b8f073a0dc426b44f5837a18d436b8623007e33dc5a88a57045a307a26bc3eb185912ee147856f1add125e1e183bd1cd9124614b842b0b51123649280c084f7048413d448381fa364a0bbc1771fd625aa0bbc17712f5))))) (q (q (q (ReplayFast.packedGroup 6 0xb546cc876a81770084000876f0a6a1daa007c0af01fa003a057c02100021d8c000802100ae1d942298129094a13dc3b785d10bd61cec30d87350dca111427184c908da1d9c1c4843b1cda318c3ae87730eea02862c28f0c80af0084000812909823902007c02100021dbc22982c302c20ba2000c0010252129422980af0982051439e861d0e6a31dc00780e90242040c3d883130f3e015c080814900720b7202bc0a109ee000409484a508a602bc26081450e7e1ae4081800f01d204843d883130f3e0d4c39a8c770dd602ac36b86230cf61b8c33983590eb21fb408e85d30e661b9c39d870b0a2e008405d806700c2015c3a18609089a0e5c29e847d196e2d4c06a84071d2610c2081c00f01d2047409084530ba6000409484a509ee02bc26081450e7e1ae439e861d0e6a1b9439980a1088a041c09e8105020608240e18251038a02ac33982bf04fa019c030872b0a6a154c0f68b4484a304a405784c109ee12942298d7b0289082627b8129094a114c05784c1028a1cfc35c835309ee04a42528453014202bc26081450e661cd4372873d0c3a1cfc35c80e9001e048408381050666082427187a4841300840008e810645041e2e98107029103a609484a508a613dc05784c1028a1cd463b87e101d21e8c08284e305b215ac40382b906662882083c107088a09f40e2846d04060d6401d81e98dae188c3a141c3901a0c4c72241458bd63a342e8880c81d3028400784530252129400084f70626182c3d940af8176008472a40a1804202ec05781b902520efc094800f014205140e181e9027a145c032852318322e8c0bf80e9171107a603280610a462d2a0e1c129001e0284260851708a612940c6847b101a1f842e885eb0e6a1b940e180fd020a1e8c6ca81dd1eb6202a0e1c4e309f61bdc6598d310736112423641458a2e019c032806118222d2409e8ba102fe2e1c074c03504a102860338065014203a420284070a463052074c06700ca304420885231831028601080bb196d003e2298129094a02842e885eb0e7a1874032806300c2003c59c80671786008405d80af028a06e465b80370a2e27bc5e240a180ca018c030800f1672019c5e18129094a008405d80af09021cf40dc8cb70c3a145c5e28145080a00dc128400f88ee028405481e901d2114c09484a50042000424087350e7a31dc30e8145006e01bc31186250dae1924104820505da003c0de81c3064638bc6fa82c3021e0ccc51084e3102d12062298129094a008405d80af1d1a203426081b888ef008405d80af037203a40f484f708a604a425284c1101a1fb474685d30e661b9c2408a5b1e2107a607484530252129401080bb015e051c33081b90e7e1304746880c81d3114c09484a50ba217ac39e861d004202ec057806700c605140a3803701d206e465b85230a2e07a2074c12901760084057800108a612942e885eb0e7a18740a38145006e154c0dc8523196e1ccc39a806300ae0eec2558be517b610441b5822b179609c43a180d10c461b140048d31177a11dc0bd81c50e562df4074807d0c0912ae05d8021015e114c09484a50ba217ac39e861d028e051401b81b90a2e27ba0f4cbdf03d22f8a229c00100421ddc4008453020a1ebc07e844288a704a4252802109ee02ec3c3804709821ddc4008811088a32dc22987c10242051432e861d0dca1adc23683890ac20d62229c1290f0e011c29180011bda00844008023002e0c4c08c84e3104205cc79b88271d85110e1128d9482c307747ad876a825313dc000816110960084112876f109a110c2158453101a174c62284b10b161cec39e8299053e186c37e85a3025212ac263412980ce018c030812916aa11ec59f412980ce019403184ed18262f845fd8121025113b6032806318c211ec5e344c780ce01940308b5b1836318461c44ab8856139c28f84f888a736fc273806500c6114a221c16108860194031880d1b7e139c229c7470666394472387b88887110c2e985e90e7e1ae4229800104560584112878d1b2e211a221c5d302c2019c03083c707123dc441c416182c213dc0338061108614d442c84ab0f2a3a1c22144ab80020894243c22b02b9110e2298cf90d6210ac2208d81078d05862e88443107e00042f4873f0d7208ac22981610f11114e74f84f682c305840004443804202ec057806700c2186463d83c6814b0294276402180020c64010441f8ba2161420d437f8b063c32181cdd71071008600082250c0e200418180210baa17a466a84f68607181c10887fb0efd084614b815c82c308940aec09d0b0209aa04fc09f00d900860d78e3c800300840008763000213dc10881af02c20c0c0ae837f10ca1e7a1bfc0470fc20dfc39f86b91d4e01940308359052e114c3d884431e450c0e10881af008e00040b087e106fe1cfc35c873d0dfa3a9c27b802100ce0194031806118522f4c5a88c0b08f6147c0698e9d06a505860d7806700c6131475a8161022a121a108c8010003008400082110f5e1ddc2a484c7022a0582108c001004213dc27286070ebe084419982c3144239f2108c0470422041c3b24211898236fc273874683ab05e47564107895235fa000c02109ee00042a4810701fa01940318211094a131c26087770eca174c74684450e7e1ae418184e7095616b420f81d51781107e3aa806700c613bc2088bcf083e) (q (ReplayFast.packedGroup 6 0x118605f8461131d18f60bb85ed0e6a31dc2208f211cfe0b640ee89bd138e16bc00e854b07123c5c0ae448783e6121c62a40978b02025c76840bd998e02f439d40558726026c02a4145828a0a4a31cc8e71fa625fa2a0cfcb1ef911362c38f0c824f049c4ba4205936213944c940ff81fe081217ac8cd1fb22242102c6a702421cb417a81bd04fa081433986090a82113430742ff8b0e0bfa31bca8d151618d62c782fe805700ac50b84b71165049e4df8a35119e049c528419d8c6a06744c84635896612b44c64629925e12cc4944621896612a44a9461984e22dfa29eca450a790fe67568ec702d626ac063419d8952267a0bac17507f213742e3819c8c17182c4c946158ba218522b0cf571291123e4d984b313290b9e2478560858b0b140fb81f105cd185e4da84e5132d0bae04d8ee0858b0b94175811705890b9e00b82c505cd18562e985d51341184619b884e84f7159413d86ae8c17138c4d446079ffe404a2fdc8c7145a12e445244f989f228ea2f5c0f3117d172600b8598898b13143794125824a277425489d089db13b44568a108b83274c27189ea8963170450984b11141170625b84a9115d16b627089108b1735d47404561918212cc44f455392d213944a4454993ea13944ea453d9492297a0b6c45502d9147e1a4834b018d144616082fd026a03bc17344fd89fa21c4258894089fb12a425b8872898f131c4b344fb89ca253227cc4e314e513de65785fa89df276427289f889db12c4254889e89d70ccc74044c789ca251a166c2cd0fe512ee12e83028957077405f449d98da05da248c33703e908460ee8210890313f424e447d89c61bc205ec587017911de0c9813688af124473644539c5e11260ee8438887b1ae421ccf1302b90d5680c817680070ad41aa40018002000a218c0010975084e000821283df00040f742238002088a17bc00105ed0036000800c8823000465440e18002038202dc00100b50e9600086be872f00047d5437d800214421b9c00106e50d560008cfa86430004493430380023efa159c00105650ba600088de85ab000451142cf8002115a163c00110590976000825c858b000416242bf800210e213dc00106a9095e000843c84a70004167425180023872120c001194908260008dde83f3000467141ed800235e20e2c00119f9070e0008d32818f00040634031800200c20b0c063135905264928cd3005105160ee8df68253000404e8e6d131e237c0c0411d8466041e14b8e1282070774773410183ba0a4a074c68b0e0e095c2a682330a6615d205fc581013a09a205ec61b13ce169205dc2431f06047a057c7690ac902962e3856480cf019c1928d88811f10a468540678afa0f6c697857680cb06ec6d340638002344a011c1f90045018674f86b51e19011e2bf85f4804700047608d8504820e92010c03f04a606fc04786370e51005e0008117058d003e2e48134800300841108047002e0004007802300c6046418d806700ca316c2e385c107720eec0308ea50739018e000802106c602fc00081b5008e0eec0524047804208ac010804704423152030c00100ce018c252849f036a1ed2023c061077e008411084a500020abc032806306ba06d4183804701d2399c05e85e70e6a31dc080875b00420004157800f057602ec0f280af0efd04063cc87b703ca1de2074c06300ca0004010835d060e0df408087c080c3005c00780230232008400082af052e019c0318061078e073421587750eba1dac3af876f0b5207943908d98817f0884175405786d613aa012c4b104f5008601083bf004a00040da80a4804b00040da80470f0e011c03080010636019411881dd00ae02fc2f387350882139401240bf808e12e4259800f0ec500963f38d990fd90086010802480af173472180bc804b01840128057000201942a4831b04621f9c3f681dd1eb502f62ea85d10f71009601280bf0f3d009602b80bd000201940318061004a0c5c78e8231066607747c8883f047620e2012c02500ca0184074823103ba04063db8f5b0f7103a6000834f044a1edc3df87b91b2e092c3de40258002009418b87b1017f000427281b5008d00960328061002e00940fd8230817b015c05e85d50bd21cd463b82bb017e03a430b815c81d30aec000806500c2005c01281fb04620c8405d8f3d0efe12dc3ae40bf80c2019c1e383890baa17a439a8c7708820aec0008065002e009405f81fb04620c8405d8f3d1cca1e3205dc0bb0fcd02fe033806502ba02c470981dd044a35841818c291816155461940bd80ae17542f4873518ee11041dd80bd0fce1fb479e8d990efe07740ae40bd8baa17a439a8c77057600040328061002e009473681fb04620c8405780bba00e1daa057c001069e3cf43c9878d09c61e0c1258c630f1d015e02b8843015e07740ae8e66815f015c00080af062e1f044268f5f0f5d02be05f80bd00ca018c030823103ba2164421884d1b321c0462380bb0f8216740578eda8177000403280630175015e000806500c6018418d823103ba2164421884d00ae1f0405dcf1d0666298a02bc84d10b201840328001063608c40ee80bf017a018c02b859d015f162446289a680af000418d806500c208c40ee8a62804306d4000400f835a00060108129094a114c000876f0ba217ac39a844100ae1d940578763088a003c3af80bb0e56) (ReplayFast.packedGroup 6 0x3e844ea4263911212cc44740ff81fe17542f48733188e098c17a40ff8baa03fc01184b70bd21ccc62382630c2228d2131c5d504dd03fe07f85d5198e1cd43898263112103ae02185e90e6a1c4c29b8d6b1ee2078c39580eb06de3474690427790e212cc43b426f8bd21cd438982638a6e3dc43228c4a81ff008c25b824d0baa1f1c3e189d90bd2161c39d8f9b06a21aa430d80fe804b39b416380b08047009401189891386271c2f6873b0c361cd422089bd1b3239940ee838904961984478424b88ae057211ac4491f21079e31c89988047009401181e7046a092c2f6873b0c36075c131863909c6113447542638f3a2662125c97f09c6075c4c1423583ce0302100c5ed0e6a110410280a11bee07fe27287f083cf079c01180250cba075c30541e7804a04ae2f6812b0e69071e2e88f7682571c4c2208657040903fe34785a2804b03fc01285d50bce1ccc6238023025603040f381ff03ae138c7488a70825704ac0e380fe83ff075c4fd41e7947e3a4451c41c783e617542f3843d0e7d04e61b582fa825703fc01285d50bce1cfc35c873518ee09da07fc02514121f5c3ea85d50bce1ccc623873b0c36008c2378a0513ae03fc28b8eff1db63c047a78f9b06720cec06a840708f903fe27289f6804b03fc01281c70255009600e8139004a071e17f8636827303fc012812b825627f42ea85e70e66311c39d870b0b1e10546f0833305de0d347928e78825717542f3873518ee2244804893a81ff03fc095813901fe0072095c01d13a503fe07f812b004a04e631a8a30825707cc2ea89d30a6e179c39a84410e26049e3338e2081ff17542f387350e7e31dc35c80ff1c2204864e988f51e7a24da07fc5d50bce1cfc35c873518ee03fc0128453128d03fe2ea85e70e6a1c4c220865713a500962ea8592804703fc0118025138618544de801d03e6057414b89c70b12106a011c0250046048430a85e70e66311c00e8a891d222a32090c01d13fd008e01280ff0c2a179c0118733188e048452a8e9114b1048601280ff0c2a179c0118733188e04844698e9111b1048607f8121024e07cc0ae847704562f4a093c4c90b0202741dd821e80471ccc373861513ae1c644f1844508fe139c0118dcc81ff00940bb80ff0c7e05dc2ea85e70e6a31dc00e8a332012233207fc02502ee03fc4cb8885020a18f207fc0250bda1cfc35c873502ee0aec32f84491e0d028649489931f26239a012c1c7004a03fc30a85e70e76186c00e89bf11de02844dd40ff81fe18542f387350e2600940f980bf023a08cc4df8fb1137503fe01281c70bda1cd4372871301fe2204495898d13460414271857918fa3bd44ce85af0b620ae40ee846d14420e24199846111d23dda07fc5d3004a03fc43688830bda1cd4389811d1f26217a07fc0ff088a174c0e385ed0e7e1ae40128127005226fc74f88ee824f17b439a87130dca0274272811d126226c4082859b06bd047680d85370c8a226207fc5d3004a24a44c985ed0e6a1c4c80d853711323e4c0ee838908c2239a012c1c7004a310c39d861b01fe2944527811d05a903fe62187350e2617540954025838e310c39d861b01fe0094093844518861cd438985d50272232c095d01b0a6e04aa09ccc430e76186c73c82b90272233c05081d3083e21a4119829703e6098c7ef832e827314ec62187350e26175480d812b91320e24320801c824f228445280a103a6107c4318233052e1522012c0ff004a03f4221886481ff071c07f8445024e079c621873b0c3604ac09c842b03fd04ae43c812b119507fe621873b0c361cd4389853b0142385473d83c9016221720f3c8d51f6a21f2093c0ff0646071c621873518ee40240f383bb077e049c0ff865912e1049e32c812681ff071c621873b0e161cd43898c770baa03fc45088a510e214ec10085851c2a107c15d8e2f18da39ec2ac8557053e06f4021844f08f20be419a8df481ff310c39986a70baa092c0ff87bb01fe25220ffc12118861cf430e873b0c361c2c2ea853b040202840e98585027215640ff82350d0200940a38627006e33da125c121062a25320e3c24b130225fc2228fa90bce1cec30d870b130e14ec1cc8e791316074c2c2841f027209bc0e3855901aa080c33d86e309ca10b2125cfa90bce1cec30d870b0e6a1c4c1ca8517049627844f2853b0b0a385420f81390aae100c40980d50a49092e1ca8fa9049619ac4fe424b8bce1ccc37387350e2619a4090866d03a63854119824b13a6111423f84e71d82133c4f5466d940219ae44c838908761966736801c8a9307cc34843958a920e544ef824b13c90e5629d84c91f52179c39d861b0e161cd4220866903ce08bc27785850272155c21583950cb20f1a334c895049622420f3c47703cd19661c48e2113e5164e32c85e68b2314dc33443998a7616441cc8556840314ec2c982008cd31914710466787121182330c5891e190b5648780a114a104760e9811d083d03fe39a8c770e6638bc07f8c6c84ef114c0bb40c5818a0b52011ce090045098606a8276830f0a1c13040df81be061a165c07f05950be602f82f885ab02e416a437389820dca258c4b111ad0c0e7d683028cbf275c5c688928cbb17b432cc7350e26110432bc5371c4219566fb8645871219060ee84608c7f26f47c988f085eb0bd446740ff80861a9c15d8b9901fd))) (q (ReplayFast.packedGroup 6 0x17a413785411f6e1cfc35c873518ee114c74184671e31015603a807904de173c13b8cc70e6a31dc0ce802307b61bec0b88dfb1baa07c409481dd00aa018a0cec2b7033a3cf4274407584de180c1608925013a093409d807901c201d2160c27704de044e011808f9b16170c04740558226015214acf5b1f22154a13bc6071f263eda137c017000508e62be83d5083a0fda094c57d0685000e0da80030472160404e82af1dce384c0ee8cc70e6a11046fb81771cea03f42e789ab02520e246eb4239835a0f9c0c3c1b1034a0abc709823f018e0f5421a80b08267007c45f8f1e81c30eec1df8e6c80eb2ad438d8aca8007000c351400d9b5236ac1248030800706d42be81ad07ce09dc00185b70a8615141b082cf07260032001c1ad07ce06c40d2817d00060d6c0c387ff0529000e0d683e7034a06c40be857d058201d41b382ad0006038452383d519bd01d60d681a5026606c42be829507b20f5411c8d6109760cb404d817900ea0e4c1378d08852b15f469e8249064230f41fb8b3d05290b060d2857d06ca334c2dd8e3306560c846b08cde852b08c41de83c307ed00362a285430b8a15f4194800d0ae20ff213bc9231f2609dc25b84b9128905f62be8dab0ae626ac0be408f87b60a54458817302ea023a08fc11f059d04ce41b83d10265047e1248302817708f4063406787b6047c05d85c300cd0a2666985b90b6e0a546c385830a8d0a16312807084f30c742768f9309f9067e0cf8511172d019e03388b084531324593420d84663af20fbc57f048604aa0f8c5511b32158466387351f260a24234890283b708340ed402b8bc600aa0e9c23303a507561dc83bb0a6106ae4db894c82fb0f5406341178b8615ca017c2bf07f5005e16f846b03ee07c41898c7504f20b0c3f780170b9600bc162811700520eb419a41178afa334c0318da907b20f7420e817f1c31005e243801682231f4c0be8290805706ac195401785be005c1bb81111fce00ac16082e5022e0b9c51481d4822f172c00b82df0582044408b8fe706ee00ac17281f103ba0a141148f5b09f108a600b82df02223f9c160837705ca077401585e305ee1dc411481d583aa0b1217bca6314ce269a142c8a3070a356c6aa84e70bf602844338419045100ae2eb802a822f044416f82c106ee005c2e587ef18aa07740f881f71fce00ac0f98543058900ae27681d9122600ac17b84b082230b7c160837705ca07c40ee8599022e044400b85cb0fde172418d801d075a31cc39d861b1fe2170430f82851e190c6e031831b0b9e179c39a873b0c360e447f885c10c3e0dfc6d44391888215441c48cd307b215f430183f7086e0f721c3c5cf1f990e0e21483dc86f717442ea848e86ef0c4c16f436f8b5a0ea21a6cfc114c90d0e6ae83db07b90d060f68602862b00ac2d942df85be110c1a042df86820b7c18a41cf8a8a018c0e78089024107561d184c103a90d061618865062b005c2a7831486770e442be83d908b10c6e0b9845b07c2137a18ac0170b96180c2464285850a138c518858914690bee23782fa839f1654031856d0ace02dc0e741d58876075217bc29b14fd0b8621d857d07fd07561c8827a802f06b400b40b38a8602ca00bc1b50636219400b833f03a90a4e061831484f7089c1e341f38af6084a0e7c5430242073c2ce40b387b234f200bc27b0fde07c400b829305c207cc2e581d5068217941bd83830166095c1fb41f384f607cc3f781f1002e07dc17b80c106760f842b2433b84f607cc3f781f1002e0304088829302660e8c19d849b198236a219dc0c10a860e8c1dd83d9070d0ce62728a82866b29bc2718a36863f1ba426d431588be30c217fc4b511b90a4e0b583431d5909ee18d8c5484df0efc1ff4263993a128a100c99b09ca26e20ffcf33067e06ae4468306828b302c0a08bc08257004c2ba41218aea15dc0458062823b06f452b8676822b178c2618131090104067b085e881d705cc2cf81ec80a705747098e6d0162072c044805306ee0b3a050c263097212dc4e84023824203ac30b8121014203ac08082050b4e14dc01182931f923cc2080c02301d602841028537020206aa050c0eb022a04741028629014207fc7c8411d822a03ac100411581d6008c095854104f60672075c121018203ac2ea80230bd21cd463b8115035e364c7ca411581fa045424e40eb824203ac06040ff8112021413440eb81d6008c2ea85e90e7e1ae439a8c77035e114c137831f098d03ae01181af004603ac2ea85e90e6a11040a289f281d704840608023035e008c2ea813b0bd21cd438980eb1e8a112c08e40eb926e0aec2ea85e90e661a9c5cc873518ee24dc4e989d10d3e38bc07580fe85f314dc32a8f7084f7115413d42f593d23c62177cf39143a3bb2163c0d300d90ade3108941095a25120f3c0ad016e0ada090c1af004503fe2ea85e70e6a1c4c63b811d09ca0482011c02301fe079c662888483cf03fc0f384911125079e01184b701fe12444eb40ff81fe079c44181e701fe008c2d3887e83cf008c25b80ff198e1cd438984410b9e264c29b8f711bee077433381e681ff008c07f82c701820bbc2ea85e90e6a110417a846509c638840eb88b885eb03fc1638029113d0bbe01184ed01fe00a2163c491058d0b5635c8e10858f008c25b80ff0baa17a43998c470e6a1c4c63b81210586) (q (ReplayFast.packedGroup 6 0x302c023846f021f017c1de822718062fc41b5804508d21484363869b0c9218241c781e3021d011e60580f30276141c0bd8bed0252301458181d9077a08b46018bff062a0a7c2d08299181e062c3098c0d0a52011c2ca4129876e03cc094817f173d04a65a381430766302a089c3bd180503ce0798c03077a044a092c5fb05fd048e0678a2b0121044e5a38b85006a33dc31286311d9d03ce5c280f3168e085c312863110e9040e0e48bc081e72e141e283b7181612bc60240c9802e046205ed02d10e902be06d80d9170a2d1c06480af0a1102c62378520815f00d43a240a18a6e027441d842b0259023e04780a1049a0782050c36f002e3edc7b7808f1eba0bba047c01701423dbc04781f305de02742c08fb702063e42050c0a10932023a050c0a1011e3dbc13782ee814337ec04780a104de37ec0f9808f02e606c405781ad034a066c6ae82b31ef2031a057c2011bf607cc04e808f036206040d68c9d017a02bc1558f78815f088c0e280b0814340bc10285cf01420b9c2f38733188e07cc6c98173011e06c464e80bd09ce31c4199832d015e08f411140bd811e06940d881f30b02136c26e8d6d0b7231341e984c91a920d841b280c7074e0a2c70940a1835a023a04bc1730486068a047c1f3022602f427280971ede1a34050899b002e0f5c0478d9302462902050c09701e607ca04bc0bd03e6005c089809d0396025c0ee8f911eb615842f6870303e9025e08984e5001a072c2c080ff017e057414b8283026213bc04b80a10bda3ac439a842b088239b4058838907b638844eb40a1814204a40924131817e057414182970b0203fc0ff8cf9012e07dc0b385fb0253178c098812883ef13ac1ab41cb85ea3edc1a68f910422092205ec1f3022602f400682010d1a3dbc0898017011e364c1eb8a85024703f46ff8c6d03ba31dc0ae86b11e2502f60f980bd01e71a340e581fa817b07cc0898581122a0b2400b81f7048603cc0ee815d0c06313c05e8e810246357410440bd869a02f47ca40f39f2203cc4a285a702ed07de05f832f03ba05cc7c88fb683eb15440fb80f2822727cc817811305de3a0419981f4822740bc08982ee84af005c4a3424999f207fe28e8ea083973dbc0b98d931d020b2407e833306960cbc1a986b118ee0b740ee81ca83f7005c1eb41f38c0e078604780c08397057404b824107a622ac05841a383463b020e0c1c103c229d419981cb140e3a0419b89c483c329d40e58a07012a075c20b850109ed00962c0825705d600920edc257016107060e08a82839728f40da83388383139451e418b83b20184489417d86da0c04813809082eb17442d58f3e8007272c00189be81c30304015c57d1e6600ac6cd8247036205ec218843507f500ae0708f33059222dc01586011cde17bc6cd8d610ae20c5c00b8921067e12640ba81ad001e07040bd85f902fa248c445818b0bee2fdc61082551721062e5fc8c2304aa2e4a0becc33186217dc61241759e6605ac16488b7005618046cd8d610ae20ad40be40e19b360924799802b0bde15c42b482c9116e005c12381ad001e0ba401f81f280570c5c19f8369035a086419f82c9005603820a3c2bb066e367208dc2711d2903ce7c8835481e3117c137853c81af072c00b81fa814f023c04ac57d07b6362c45881750b72170c285809480ef08fc134406990c221bc7c98890801f06d418b82ed0316066c264800f179a03cc07780f117a62fbc10e8307068e0c7c0618c31076e23f4249400f831608b418b84c903362ecc593818b00d2076c0e6800f03360c5c2648347014e01dc1a280c7069e089c1e183b7120a0e7406b87ea814f030c0f08c30801f2c9c0e68307014e046c4468193063e003c06182930b9a30c42f384510e7a18740a341db843a062e18b81ff04320cfc0c541cd8b7e076a0c5c31703160c1c4468f3283170c5c1078289033613246128c1f16a22f4c0688273031607340d8817917de0694063817f00fe10046378b8e839b2f4c5a882ed039a2ecc2cb80e51bdd0a2618b888d0296064c09a80f9063e030c0cd84c918622ecc0f0c45108ba04140f0402d805a006c0fd427987be136213bc1b50335087e0828a3483ef0e244b741ef9e962902096c3e3025a157a074c0e91e19018e1648d710fa60d240fb854302de018c0f78099052107c6446831e83b7170c2e382cc82db0b246b8412982da115409440e98b0603a20cec2c903b505c6044808504cd04a626280c681c30cfc75c403f81363b8a006c00d013a09bc0b88022801b00fc21d80e1002e09bc011803f02521294702857d05d6069c19d819d0a62094c0068848833b00fc09482790a0a140c13780231c0a0672094c03f034e09bc00b80e1064604a459380231c0a10ec19d857d0bea003442482eb04a5003621d833b0afa05ec0b7821f1c320e4c006419d84a600340b78848825309bc00b803f087603841918517004615f429685230bea2c94594840707760f146778dcb155102562be83fb0ae634f404a8000824305bc19740e1835e00fa006c063001a347c08f4055870615ca01fc01704de0b0404e8023007e0f6c4b783b9016100fe01f82c106f604a201fc26f05820154191803f03ba0a5201fc09d049a038424b8bf5171e2d4401f83ae80eb05bc090405580ea0154137802306f604a4301828882e301ac11082908253) (ReplayFast.packedGroup 6 0x303400a8043032602c40138bd91b46137c6058471181a11bc06140278086064c057846f001e30146058471181a00540dc8b4701222e7c01b80b1180e0dc402f8083000a04bc013803d170a02140bd8bed01ce22a460483c701a60de40368065006100f6021819311520042013c00f168e02445cf8037000a00f40488c05181611c4606800f168e2e7c01b846f0162301c205800502f62fb426f80e717723024069806d0c4a18b432486e30216129c21640159606149c2948011008a0f1a007c46f0086064c60280911606053c09b813518ea009c0078507078a302c2388c0d0a52037c00a8011008b32345c240159816010c0c9813501c602c46038c0506e2017c0418091173e001460180451a4211a4326827b114e21c400a8bf103c613b2021cc051782027c02184750261010e60280b1180e2f0404386530da6157404f822717e2010c2688bec8087017c0588c07010602445cf80e506e2010c3048091173e010c3248631000a05ec0848b8503be024a043c0b1180e30145e083710816027c0488b9f01ca017c04180051d46104c34a8c0d17da30041138bf10086021c1e686d50c1a06fc1928bfc810f02bc04381c301620c94707409f978230140588c0701222e7c0028b47006e032404f8812819303245a38bc1180a11bc23d8475181a302c291819701222e7c01b80b1180e30141b8840b000a03cc60480d300da188c31686c50d761b8c60e855d079a032c21740f3980a02c460380051772132c1f8855d170a1b543138512819302445cf8b47006e2f0407280b1180e30142058005180603cc0648c0d08de11d4605852301de30245dc84cb0aba1b54313807081df065c0588c070816001468380d30c4618b46af86bb0dc635cc1e58b4101971614265850d181d03260228d31013f1b2c3678c570c5a027c3fb40b181922e141f480b11812032c1d98c04819700140778c0302262d1c683862d0dc6188c362862701a6016406580b101f603dc5e080bd03262fb403f8129031230342108dea8253101404580af196a09b40638423181e16341cf40f7880a02c40658103000a03bc6018113168e341c31186510c4e034c02c80af1d46303429180f704462fb4136807f030a32d2081c091173e038c0728102819703bc60180050196188c6838113168d032e23780ef180602c436286510a42301424280cb1819044e1e280b08193024405880ef173e00441e08b471806011406440f39d4611ec32d86cf1a6103be1f580ef170902f607a81c8816302c45c280bd01e62fb40898c0d031202445cf80e701622e14605800508d23484323864f0cc61ab40b483e91812146c27884bc822702c45c283ed160617d4294808e81e702c40bd8b84817b0fac60140b1816202f2077c3e5002102c61e18010807b03145c2401181222e7c01e8005002203145a34011877a302460188750c66192c65980051a5a2d1c0488b9f007a03bc605801108c602c408480f3076a3012079c8750c661b04659862f00fa017c1b5852101f60e3430285dd03c60af464a40b181222e7c07280e717822fb40aa8d01111a02c4602401190ea18cc32580cf007a0e2c008810a81df21d4319864b019e11a46908011071503b62028122819702445cf800508de122c3868bc0812302440bf8b848123024405ecb47006a0322048c113011e0244067843b1811024604785170122302c06583c1076a302460284050179032e0028b471a5a14ac604409181222f040658047168d032e02080c9800a0312048c0c908de11d42398c05181a05e4212804117da061407680910c5e198c0b484cb1a1903260208db1000a315c209817917d9031628980cb0e89012621480c6808f03bc024814d0191008600280c308a23032005c45f001a14f2002c047181210ec057813b008e30240058b8501e62d1c09481450326302c0a18b9f00422ffc64e80ef037205e41a78bed018a3004187800517fa0c84607874902ca2fc2062c0f3168e04a46058143173e02bc09d8145032605e45f681b9193a002c5c280350196011c6048b03068a0d8420888ab180e3144606817d07de300a010c047181210ec0798b47025205146058143173e052c64e85e301de064c0058b850196011c604813b015e354460084f3061e03141208bfd00421d245f8412d802e003c09b4129808e0efc60440f3808e0f0c604400b808e30240bf8b9f01e60fa41f88c0718060db40058b4707820ec46058c0508161f3435e86c51d520e6a005c04718120fa460383f301e605ec5f6817f173e039c09d8b03027a050c5e08c0b0a2a062c0b383611a9230346008bff081a134c13980d1001503ce0238c0916063442023c129180a101402f80f3027602bc0bf817b173e2fb40738047168e034c09e8143006e2f046058193025a06e40c5813f18060dac0b38c0d033630040cf8a1b0735067e03f86c71966199465a828102d209b460784d303f2108c603419b832600dc17d8085027604dc0cf800e82cf064c0b3418b8276064c0c48c0d02cf324c24480f903e2030a09fcb4700fe2c0c1fa83611a9230045ff82731b1d04b6079817f173e011c5a38517006e04a44f78c04808f03cc0bf8b9f025a011c5e0813f02630f14605412d836a03cc0bf8b9f02f62fb4073807f025230141e28c0b1d52043a023c3c501e605fc5cf817b17da039c03f8129180a)))) (q (q (ReplayFast.packedGroup 6 0x3743768013187a2c445798b0f01f6004459580158ab61652009c1fd0016083c5888af31a9e18b4371802b0026093c587808f0a2e098459583cf080210b2009cd4f0c5a1b8c312866f0c461b1401c800b162203fc01c800b162216dc2f985a11656004c1e78d61084e2c8c5908ce5002a05d429f81ea80572bcc6a7862d0dc6188c35d86c50072002c588820f0b6e17bc2f9812f0ab604ac01580ff0b422cac1e78d61084e10a408a8b2316422ca46b98813163e11bc0ea845e8057172c126802b01860a6c02140c38b96030c50140ff96fe02a4217404b8be6172c59e804b07fd03ee01c85cb0b42024413a8b7f0e8607943168a350dc6139413040f187d6307455840e38876023a06ec21b1551015e5568aaf1542015c55140c383ca24fa038c2711a561d0a005c7f90186002c09d80ff0b6a16ec115807904320884554800515e606f401c80710c461b5c06e8b1d19e602ac56f8da30655037606e85b7041236d41c082ed03063a542ca827f1655030e00581b7035216d41ae8363027603fc2dd85b9163a034c5548219044233cc0028af3037a00e403886230dae02ac56f8da3063e030c0788b2881a7053c1db83c502b22b7c5908b2708ea020a005c0dd01fe0a5c116813104560864110800b1552001457981b901a62c9c09a831509620e8401940d380720ecc1df83bb0a4604a45908b25163e2ca423d80d306d62b7c07d80e3039104d62f785f30282050c56f814b019504c607f83630261002e07f85b50b7616e40ca8197032606441858b2909b6069c0054131836a09dc11441158b7209e207fc11501fe023a097c595082e2caa08ac5bb050e1c7207fc221025e03fc2608d05022a14ba097c5cb055a06b404783e706e504a61df83bb07662c845928139163d045615882a90749044e5518aaf0aaa2ae207fc5f301fe079a087c23f113632ea00ec0c50039042638a874d03a1033606682550541040e47d89411f262842051c555000902564ea89d90b12276c04a82ed13b21f0c66386a90e760ccc30d82c9014623d46b8832903a6275a051cf0b031e0e847a78273053a101c051833c8203162429a82ed198e005478583a11eb61aa439d811b0e16186c33a8e931e9e101406a80f8812b276c00689d28063078404a803081e73b944ff40a38d5603ca03dc07b014503ee03d8a0c81f301ec6f240f780f618ea07ac07b0da103ce03d86428107020c59340ef83ca3802076c0350c31037e4b180bb923a3e4c5364083821a2b52040cc5905c6349203fc0f50332055c105888d09162c52019c08f006606d444b40339f66234446e808f03ae22d42ec8033014e236a019c0330e1e1d3c7ec884f09d6221a03dc0bb00f6203a03ec57d07aa08e42b9407b80fe01ec03e808104860274709822b171501fe343807d0102020c03f80830d0e03b405d807d0102037c75e8d77002e008206fc4e30f0a029c03d40838d0e03b403e80810f1635dc420407f8f023af406f407b810602ec0778853017603b41a7807f00fa020466387350d0e35dc3c8858100f620c430184e1103605cc04e8abf0be901ee05d80ed0102331c39a807d0d0e35dc3c8807b01e5020e41e8083108103b601380ec81e7206c27187f481db03b4079877b01763e4c3e740838176020c0408ed5198d03ce07987db0106020407b87350e661c4c62385630fae05b41998edb0f7503de66380ba81e71f3c00680ba81df3aec6b540df802e1e8205dc0df01761a1437c808f0106020442d8563012a215205dc0bb0f2e009c3ef807d010235dc42d40bb811e037c03dc09d00f605cc0d982cb09ea069c1e980ba81db005c3cd40df9046138c40140d195b22b4c2d08ada8113022404580b701722852067ccd704d5032e56a85f48093065c02440c9802e0242062c0bd09da031466387350e2611042e782f90051031616d80bd835e023a058cdf702ed02be17e8dce814b005c19140a1806a031204fc0cf1a8d01de2bf8076813315140ce4093830a3102048c02112f9021e3f783f880db01040764065807207a408d405f8bbe162419b85fe809b21ac4728105121101160f28a6e80872014548403382e6161c182803304660f24052832e804b08f4012403d8b0e160405040318bc23a02010c94d12ea00844ab84a90ba63a3439a84410e2600c40bb82f9003900c627d896d012a06aa013c1b5011d00864ba84fb12da25340068021096e21f408a89b6804313ec4b689770356355440c83c9190205da00dc43f190900562e881010ab100460688237007232c2007c09904cd001600780050756300a002c091173e00445a38037000a0a140488b9f002a302c2348011168e02c4603836d006e2d5a00ac3b3001d00461db800f80220f0c5a38091173e00dc00780b1180e301400282f28023003c60280b1180e02445cf80051812204c367862d00222d1c01b82c6802302c4603800f180a02445cf8011170a05ec5f680e71812020c1e2810f1815003e2378043032602c46038091173e00140078b47006e00540e48153020602f407c8bed0042148c2958c0d1812062426980d3106500560078b4708de010c6028c0b08e2303400a801b034206bc0218193180a00f44548b85181201340778c02802b30146058471181a003c237804303262c0c00a8027035a04dc44681cd00430c7c010402788de003c6028c0b08e2) (q (ReplayFast.packedGroup 6 0x160b9860a800700f401440018006001c023800300f2001425280010b6a16e411783b7043a2cac590849f0011001e0018079000a0004003846f045e0edc10e8b2b1642002605184b0800f000c00284a5045e020a002c003078a000c1178b268003000411780028003023c21d8b2500162c442c180030bde17cc2e583b7078a0ef4590825f164e14c458f80db01a600042738b0f06a200cc2578ac702fe089c0658af304ca093c0264003817a00ac071801300062c240028041044a00b457c40038056000c2d080050016038c02086ed00b2004c112803500de188c31586d70d2e001c5868afd04e206f403282ed014a1fe41a7835b019a2cb4025807b1b8a03445988ae3032e04b4198846f021a2cba003c00b0dda01bc31286310c46198c0038aed0012340c01d400995da332c6818ac301b205ec57380e700122bfc00a801080130a3c6b08049160e38dc585400780161bb4037862300b209c40038009005a2b0456780d9010a1b5c331817b15ca039c01b8aef051e35840248af715f606246f34037991634e41768dcf15e900b603282ed004e0292004c06f0c4a18c404f400780de189431886230dae027c0bf8ac1037a019417680a506b6012a002c0030016038c02086ed0056004c2da85bb0b9608c405e8b25000a16841388b2b006e002431186250ca218c40038b291a5e0c2401c874902fe00b43888ac6807317bc2f980cb007211dc198846f0105001e2038006807300142da85bb15be0c34072813d1aae2c740ca8c9a8013038c020800b0dda17bc2f98008806f002c2f785f306d234bc5948407000e188c004c50900de2b1c01b817f0195001e02c85ef0be6002407a8aeb031a05e456f80cb111a00dc23781290105000e00580e300821bb401580130b96010c01c834f062e0d6c001804f049a001c5828273054a1a4c313850900de00dc01d40078b9609c415286930c4e19d46a7850900de001c01b804b159e2b5c01682f11a2a2b32027c00b0dda0a9c34986270cea353c284806f000e00dc01d804b044a2b3a025cc9d02fe2af40558ac880772b0c0bf8ad08073010c00580e300821bb40158013009600ec01a806f0c322dfc3168b0901522b8201ac037006a00e4567817f158100ee00586ed0b96093402780551522201401d405584e2172c0488cc71f261cd439f8a35140231dc35c86eb1c2201946d08cd8809f172c048800b0dda2c245768d4f03ca18b451a86e309ca10ca025c225008500ee2e580911522012c01d874300e2188c07786d70a7219da01dc03700763a22025ca910b96024429a8d9901de1c244e586a506321ff416e40438b96024400580e300821bb40158013046207740028271008604ec03986230c561b5c34b82a3049a013c54881c1009614d40dd80ef19b1013e2508203198e31e437540438b9602442f785f30086032c01b87fd0c323e4c10f88ce8087172c0278119005a05fc12680ed158d010602a8a9b0082056c554404181c62acc0208ab90812015a020c0e31566004c0218aad00b6015454d8041156e2aa42da85bb00ba0ecc55a8315024a12540da8d2f062233fa02ec0e31566010c556805b00aa2a6c557806d02fe2a6202bcaa900aa2a6c02d802b00262a8c13880e31566035434c842f049a1b7c37080810cea1a5c55082a502360d3c1768cfe8083101c0bf8a990082048a02ac05b0056004c551827100ba038c55980d500aa129403f87fd0126101c02b8c87031e03da02bcaa900aa010c00980568127016c03f87fd1552015425280430026319c02bc3b3044a015a03fc07f00ab038c02a840f011d01fe0af8aa880ab016c0218aad01c616dc2f98ab5078e11a40868a4308de03145dd805480b7010c07185f307ee038c02185f307fe016c55783b317762ad423780ae80b717cc02180e307fe00ac55985a11572358455284230116004c551805d01aa101406c817f00b62a6c555817b0d122a7a021c4bf01c6135c015801307760eac55a8aaf0086044c03f8093018611bc23a80a1062a2a7414d8193025a0762061cab5015f04340bf8a9a8143002c2f9846f08ea11c44898a9d156e03640c9800104c9024e55a800b00262a84551802b0b6a17cc2dc826b1532095452b89231226046c23782ed04c628ba03fc01300160eac55783bb04622ad403f810d02b62a6a03fcab508ea1462021c01307562abc5518aa1037a00ac33b811d0cf62a6436780f08057038c0058b17154e1bb401586230dae004c58085f30b96010c03f8b1102b600cc0498af1037a023c0da8cff02fe0bb413582071cd6071c034409380160894588407f81c6002c58b8aa700262c04376804300fe002c0508ac480ff002c0718b17154e004c58086ed017a010c019800b15a600dc01586250c92188c33186510c4e01fc56e80e5021602bc049841302f62ba2049c00b163211bc264817b0a462ba458d84f1012502be254810c80ff002c5888ad3015e223403f846f021a2c62057c00b16222b4c3318ae901ce02bc69c8b12808700ac31286310c4e188c02c800b02762c440218ad3028604f458c8add00fe02bc589827d00f62c6c1988523062e2f5203fc00b0b6e32fc03f83751626101407c8b1a8087002c0bf8d47158900ae0058d4f0a1201bc0398af1158a00dc09d8ad316220274040401381c6004c10d8b248027086c10a800b01c6) (ReplayFast.packedGroup 6 0xf4c0d98250804b138c0124005800a0112015c005038100a6002894e804f00145054025800a2902011c005139100860028856803b00144cd401b800a242200ac0051485004e00281b503dd004600280290089002e26d8008800b02f4013800b0022227c0028033017a002c00885cf0eda001466380630e761ccc466861b188e00d446740118022004c2718009096e041401380050016019c0b980231b6e0ccc2b580f31401004e663800b146a1fa40138095000a1cec39f861b05aa264c031801314660ccc7f08fcf052e10ac0294013801608ec5184005804e0014663800b13a61cfc35c89011d3e28d2002c08f036a023c0d780110016004c00282bb002a119c02340138022023c00d8105198e1cfc35c8017036a06bc034858b0025006e663873518ee004416c82b909c600c40044011811e002c12b8037002e00840bb85870d520ccc0da802309c6010a006c2c91b363dfc47682bf0c05002e05e801105a60034663873f0d721cd40058581013a0f9c164801d01fa39d40ee8111017e057411e80251b6e0d2c104801b03b60f4c009402582de05cc099401d85a60f9c04e8cc70e7e1ae42c081811b26002400e84e3003500760b5816f013a160470980cf0049006e14b803f06b20252008c017198e1cd42208011016207743898177001614dc093401180220324663873b0c361cd4220800b000e02742c080890c06006c0ee815d00ee0a5c2d4842b1c3207b200dc09d0b0215342a885330712043c03e81ec8023005c66387350882002c2c082af02e205740ee81870161002e013808f005200740068cc70e6a1104008857d122a006c015800a802315f400882c9122a0e242a8854b03ba14cc04c8041013606cc01d8e190015007600c801d001a029c00b8009198e1ccc623801d09c6040c7ce85831b5200741648cc70e66311c271804b18fe0ccc19482470afa040c39a86f50092058c0b584d50792047c04d802e809713c4081404985920cac1998cc70e66311c63f84f109c6040a023c5cf0d3d011619a804503ae023a022ca53008a280c2ec902f008e0ccc19b8e811381011e0b98845008e139c7608d850b8e0cac14680490b7a07b2024cec307923b041198a8f1dbe2a42023c045140632bc2fe4045836a40ba021ce81001100060008e8a80830004109403f8002352201dc0010a1d00e600085f4800b00144df4037814e004a019c023012e004a00ac023006600544c98f1b012900ce4418f1b11210056639873518ee4024053860a8027138c004401180020522004c015002600240088cc70e6a1c4c220801702ee00cc2c8895c802b004c0048011198e1cd438984410b9e005453b82f914d9005600485cf004e004c0088023198e1cfc35c8737002a00dc11a8a6a806f002466380130b9e1ccc623873b0c3600d67f08fcf109e0a5c215833300a500564f589ed0b0e0b2408440138022004c00a80350012009c7c989eb1fa629aa01ac009004e008c6638733188e1cd4389891b05923e8448c4015802a004a019c0b112b9004e009801712c5004e05d80088023002400b801101be004440f8063002229b4006800880230024008800d004e002400880331f26004c47b87cb00c5004e004801100663e4c663873f05aa004c47581011231004e0048cc70e7e1ae40098438806700246638733188e005c0138939006624b4748895e8067005400b87a700c50056013801712720024663873b0c362384330895e802320540048cc70e7e00540318010802b0024663873f0d72009c01a89ea802707742be80130012005c663873b0e7e1ae400a80331f2200d674f89168067186c4ae80e911c1005600b8015005b15f40448062802b002400689a909422572009c009002e009c4f58f91127100464d4802705aa27aa004ca7b001229ba005c2c90a3e0ca4195824702d6031a004c011001217c40058c770d0e20940098fb900560054016891f0066023404d803513e2180c6bb833b0466094c08f88ed0a3e326a01ac001001217c44128e8b04ba047c04380b3041a2592019c825001200b448f85f100563ee417083fd0c0603842b7825d135e3b1c79e8964805b02741af806b06ce180a00ac0090be20044009802b1f72209400a891f013a0d7c4e7825d0c0500560088da9001217c4009802b1f72002c63b8825049a005408f809b05c2180c0708087135e25940228e2e805710d44154015801217c40098fb9104a147c12e89af13e2017c0e04013801611041c48e65038100460018a7880171c7c41280090be2002c0098011011a026c04e83eb123e00a400a80b31a7a094c09081ce802b0e24119825b002e2592008c013002a00242f88825107629e40158e190022091c06381a50681004600485f10026005441d8a791c320fec0158291123e0f6441280111e1a27c41c984ba805700240d881b30c0500561c4842b02a20702009c24b123e00a400880090be220942d18f0d085627c474c8c8507ee026c1ec83d504ba047a005c0090be21c7c005803f0856168c008c5890381002e3a5871f104a002c01480d70166047c1998edb0381002e00485f1104a027401e8a79048601ac059829704a616943e9858300e90026000814914dd001e0008924800b23bc4c2829b000a005c498800706660cb4119832b0572173c2f4869f0e6a03f434382590301001e4c2838711dd))) (q (ReplayFast.packedGroup 4 0x2a006c005000e000c2e3832f1f0e09140f64007804e00ca002c0390006030400380050052002401a8429022d001e4d5832f065a171440440058c0606941cb4003811e06d400f816b02de000c1928005002600b42bf80191b66326c0074005803e023c0da8003064a05ac0028db31c25001600b808f006e000c1a48005003e023c0da832502d600642c0809d000e02fc006802f03ba0ffc1e483891c2d000e00e8d71003e00942718013000a000c00a401d803e009404781b505920c9c0108447012a007426681071c99008604782c30046007c19382c9057200940da800500421d3401d8013139e160c27180951e1e007201dc537017e077416b869d09c6183c2ed801c80430b0c011801f064e0ae435084ab05ad007e04781b5003200142c0809d002e00ec0c081af003e0ffc1fd838900a222fc1e4825300421f4c11980130dfe358a019c0330011003e0078160801300940044037806e138c00a4037800e02742c08025030206bc294803b001617ac736400989ba002201ac4df001100ce1e9800880630f6c004402987be0022013c4ff001100960b98008804702440118067002600f400240238012138c014402185a20482009c0110042008c00980250012005c0bb80270906051a010c021004a00240b982c91d020cbc1a4808f01d6) (q (ReplayFast.packedGroup 1 0x18404a4005804a001404580ad016a02dc05c8019001200041be4005800a001c005800d0b8e0cac197828d03d9003601880348017001401c800d0a52) (ReplayFast.packedGroup 0 0xc00284e30001000e001857d002100060158003003600542c4808f0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23100 : (runProg 6 (evenMask 217) (s23100,get4 s23100 0) p23100).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1.H4 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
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
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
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
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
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
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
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
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h63 h64 h78 h80 h84 h93 h100 h102 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s23100 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4582 u106 106) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z935,(R (R Z5640 u114 114) u120 120),Z935,Z935⟩,⟨Z1977,(R Z7588 u28 28),Z1977,Z1977⟩,(R u126 Z3306 126)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4804,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5841 u114 114) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2213,Z3521⟩,⟨⟨Z454,(R (R Z5271 u106 106) u114 114),Z454,Z454⟩,⟨Z1375,Z6406,Z1375,Z1375⟩,Z2431,Z3775⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),Z5434,(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨(R u65 Z1701 65),Z6920,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u126 (R u102 Z2818 102) 126),(R Z4215 u106 106)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4642 u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5764 u106 106),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u71 Z2018 71),(R Z7694 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3341⟩,⟨⟨(R u7 Z306 7),(R (R Z4863 u106 106) u115 115),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1203 u20 20),Z5974,(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2240,Z3566⟩,⟨⟨Z503,Z5294,Z503,Z503⟩,⟨(R u84 Z1437 84),(R Z6542 u28 28),(R u84 Z1437 84),(R u84 Z1437 84)⟩,Z2485,Z3828⟩,⟨⟨(R u71 Z749 71),(R Z5476 u115 115),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1791,Z7100,Z1791,Z1791⟩,Z2888,(R Z4275 u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4683 u114 114) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1054 93),(R (R Z5784 u106 106) u124 124),(R u93 Z1054 93),(R u93 Z1054 93)⟩,(R u100 Z2074 100),Z3386⟩,⟨⟨(R u71 Z330 71),(R Z4883 u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1265 121),Z6046,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u100 Z2273 100),Z3635⟩,⟨⟨Z555,(R Z5373 u106 106),Z555,Z555⟩,⟨(R u93 Z1581 93),Z6761,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u57 Z2524 57),Z3866⟩,⟨⟨(R u1 Z823 1),(R (R Z5497 u114 114) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1862 100),(R Z7217 u28 28),(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R u121 Z2957 121),(R Z4362 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4771,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1114,(R Z5818 u115 115),Z1114,Z1114⟩,(R u46 Z2141 46),Z3439⟩,⟨⟨(R u71 Z370 71),Z5200,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1322,Z6214,Z1322,Z1322⟩,(R u62 (R u46 Z2351 46) 62),Z3694⟩,⟨⟨Z596,Z5393,Z596,Z596⟩,⟨(R u80 Z1642 80),Z6887,(R u80 Z1642 80),(R u80 Z1642 80)⟩,(R (R Z2741 u54 54) u61 61),Z3990⟩,⟨⟨Z871,(R Z5620 u115 115),Z871,Z871⟩,⟨Z1914,Z7274,Z1914,Z1914⟩,(R u57 Z3034 57),(R Z4554 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4594,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z942 u20 20),(R Z5647 u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1987 7),(R Z7592 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3319⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4828 u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z5853 u114 114) u115 115),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2222,Z3530⟩,⟨⟨(R Z461 u14 14),(R (R Z5275 u106 106) u124 124),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1389,Z6430,Z1389,Z1389⟩,Z2440,Z3783⟩,⟨⟨(R u7 Z720 7),Z5439,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1712,Z6968,Z1712,Z1712⟩,(R u63 Z2830 63),(R Z4230 u114 114)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4652 u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1013 84),(R (R Z5769 u106 106) u115 115),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u71 Z2023 71),(R Z7750 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3355⟩,⟨⟨(R u7 Z316 7),Z4868,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1209 84),(R Z5990 u28 28),(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2245,Z3579⟩,⟨⟨Z517,(R Z5317 u106 106),Z517,Z517⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z6558 u28 28),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,(R u80 Z2490 80),Z3833⟩,⟨⟨(R u80 Z790 80),(R Z5482 u114 114),(R u80 Z790 80),(R u80 Z790 80)⟩,⟨(R u100 Z1846 100),(R Z7128 u28 28),(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),Z4286⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4695 u115 115),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1067 93),(R Z5796 u114 114),(R u93 Z1067 93),(R u93 Z1067 93)⟩,(R u57 Z2091 57),Z3413⟩,⟨⟨Z334,(R Z4887 u124 124),Z334,Z334⟩,⟨(R u121 (R u93 Z1274 93) 121),Z6066,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,(R (R Z2291 u106 106) u124 124),Z3645⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R Z5377 u106 106) u115 115),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u93 Z1590 93),Z6811,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2570,Z3881⟩,⟨⟨(R u65 Z840 65),(R Z5504 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,Z7226,Z1871,Z1871⟩,(R (R u121 Z2964 121) u125 125),Z4434⟩⟩,⟨⟨⟨Z141,(R Z4778 u114 114),Z141,Z141⟩,⟨(R Z1127 u94 94),(R (R Z5823 u114 114) u115 115),(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2151,Z3446⟩,⟨⟨(R u1 Z395 1),Z5213,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1339 u94 94),Z6250,(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2402,Z3722⟩,⟨⟨(R Z625 u29 29),(R Z5398 u115 115),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R Z1654 u94 94),(R Z6891 u28 28),(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2755,Z4022⟩,⟨⟨(R Z885 u20 20),Z5625,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u102 Z1954 102),Z7287,(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z4568 u106 106) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4614 u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z969 u115 115),(R (R Z5755 u106 106) u114 114),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u7 Z1995 7),Z7613,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3324⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z4832 u114 114),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u71 Z1172 71),(R (R (R Z5860 u114 114) u120 120) u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2228,Z3546⟩,⟨⟨(R u78 Z472 78),Z5281,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1393,(R Z6494 u28 28),Z1393,Z1393⟩,(R Z2451 u127 127),Z3801⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5466 u106 106),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u102 (R u100 Z1739 100) 102),(R Z6998 u28 28),(R u102 (R u100 Z1739 100) 102),(R u102 (R u100 Z1739 100) 102)⟩,Z2837,Z4239⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4659,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1017 84),(R (R (R Z5774 u106 106) u114 114) u115 115),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z2055 u36 36),(R Z7763 u28 28),(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z3373⟩,⟨⟨(R u71 Z321 71),Z4872,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1220 84),Z6006,(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2252,Z3615⟩,⟨⟨Z529,(R Z5321 u114 114),Z529,Z529⟩,⟨(R (R u93 Z1499 93) u125 125),Z6706,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R Z2501 u110 110),Z3854⟩,⟨⟨(R u80 (R u78 Z798 78) 80),(R Z5488 u114 114),(R u80 (R u78 Z798 78) 80),(R u80 (R u78 Z798 78) 80)⟩,⟨(R u100 Z1851 100),(R Z7132 u28 28),(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u57 Z2947 57),(R Z4330 u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4710 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1079,(R (R Z5804 u114 114) u120 120),Z1079,Z1079⟩,(R u57 Z2100 57),Z3422⟩,⟨⟨(R u7 Z340 7),(R (R Z4892 u114 114) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z6118,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,(R u46 Z2304 46),Z3661⟩,⟨⟨(R u80 Z578 80),Z5382,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6844 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3885⟩,⟨⟨(R u65 Z849 65),(R Z5610 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1897,(R Z7252 u28 28),Z1897,Z1897⟩,(R u57 Z3020 57),(R Z4450 u115 115)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4789 u106 106),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u7 Z1135 7),(R Z5828 u115 115),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2194,Z3498⟩,⟨⟨(R u65 Z418 65),Z5218,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1358,Z6358,Z1358,Z1358⟩,(R u63 Z2413 63),Z3729⟩,⟨⟨(R u78 Z632 78),(R (R Z5403 u114 114) u115 115),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u1 Z1672 1),Z6895,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2764,(R Z4032 u115 115)⟩,⟨⟨(R u84 Z892 84),(R Z5630 u124 124),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u102 Z1963 102),(R Z7491 u28 28),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u126 Z3201 126),(R (R Z4572 u106 106) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4631 u115 115),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5759 u106 106) u124 124),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u71 Z2010 71),Z7624,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3333⟩,⟨⟨(R u78 Z290 78),(R Z4859 u106 106),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1191,Z5954,Z1191,Z1191⟩,Z2236,Z3551⟩,⟨⟨(R Z490 u106 106),(R Z5287 u115 115),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u84 Z1428 84),Z6518,(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R u46 Z2455 46),Z3809⟩,⟨⟨(R u71 Z742 71),(R (R Z5470 u106 106) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1782,Z7050,Z1782,Z1782⟩,(R (R Z2874 u115 115) u120 120),Z4254⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4674 u114 114) u115 115),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1049 u29 29),(R (R Z5779 u106 106) u115 115),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u100 Z2061 100),Z7827,(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z3380⟩,⟨⟨(R u71 Z326 71),(R Z4877 u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1235,Z6026,Z1235,Z1235⟩,Z2261,Z3619⟩,⟨⟨Z545,Z5344,Z545,Z545⟩,⟨(R u63 Z1571 63),Z6751,(R u63 Z1571 63),(R u63 Z1571 63)⟩,(R u57 Z2516 57),Z3861⟩,⟨⟨(R u80 Z809 80),(R Z5492 u124 124),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z7155,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,(R u121 Z2952 121),(R Z4350 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4722 u120 120) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5811 u120 120),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R u121 Z2125 121),Z3428⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4898 u120 120),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6150,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R (R Z2342 u110 110) u125 125),Z3670⟩,⟨⟨(R u80 Z583 80),(R Z5388 u124 124),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z6868,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,(R Z2635 u52 52),(R Z3935 u106 106)⟩,⟨⟨(R u65 Z856 65),(R (R Z5614 u106 106) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1903 102),Z7261,(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R u63 (R u57 Z3030 57) 63),(R Z4458 u120 120)⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R Z4794 u115 115),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u7 Z1143 7),(R Z5833 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2204,Z3505⟩,⟨⟨(R u65 Z428 65),(R Z5245 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1370,Z6382,Z1370,Z1370⟩,(R u63 Z2420 63),Z3754⟩,⟨⟨(R u80 (R u78 Z679 78) 80),(R Z5412 u120 120),(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨(R u65 Z1694 65),Z6900,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2770 u125 125),Z4194⟩,⟨⟨Z907,(R Z5635 u120 120),Z907,Z907⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z7530 u28 28),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z4577 u106 106) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4583 u106 106) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z938 u20 20),(R (R Z5641 u114 114) u124 124),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1981 7),(R Z7589 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4807 u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z5845 u115 115) u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2219,Z3524⟩,⟨⟨Z455,(R (R Z5272 u106 106) u115 115),Z455,Z455⟩,⟨Z1376,(R Z6410 u28 28),Z1376,Z1376⟩,Z2432,Z3776⟩,⟨⟨Z705,Z5435,Z705,Z705⟩,⟨(R u65 Z1703 65),Z6926,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2825,Z4222⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4643 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1010 84),(R (R Z5765 u106 106) u120 120),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u71 Z2019 71),(R Z7696 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3351⟩,⟨⟨(R u7 Z309 7),(R Z4864 u106 106),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1205 u20 20),Z5978,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2241,Z3568⟩,⟨⟨Z505,(R Z5296 u124 124),Z505,Z505⟩,⟨(R Z1443 u124 124),(R Z6546 u28 28),(R Z1443 u124 124),(R Z1443 u124 124)⟩,(R u80 Z2487 80),Z3829⟩,⟨⟨(R u71 Z751 71),(R Z5478 u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1793 100),Z7104,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),Z4278⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4686 u114 114) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1058 93),(R (R (R Z5786 u106 106) u120 120) u124 124),(R u93 Z1058 93),(R u93 Z1058 93)⟩,Z2083,Z3388⟩,⟨⟨(R u71 Z331 71),(R Z4884 u115 115),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z6050,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,Z2275,Z3641⟩,⟨⟨Z561,(R Z5374 u106 106),Z561,Z561⟩,⟨(R u93 Z1582 93),Z6763,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u121 Z2550 121),Z3868⟩,⟨⟨(R u1 Z825 1),(R Z5499 u115 115),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z7220,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,(R u121 Z2961 121),(R Z4429 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4774 u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1123 u94 94),Z5819,(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2145,Z3441⟩,⟨⟨Z387,Z5204,Z387,Z387⟩,⟨Z1328,Z6230,Z1328,Z1328⟩,(R u62 (R u46 Z2354 46) 62),Z3696⟩,⟨⟨Z599,(R Z5394 u120 120),Z599,Z599⟩,⟨(R u80 Z1649 80),Z6888,(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R (R Z2743 u54 54) u61 61),(R Z4010 u106 106)⟩,⟨⟨Z873,Z5621,Z873,Z873⟩,⟨Z1923,Z7275,Z1923,Z1923⟩,(R u121 Z3060 121),(R Z4558 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4598 u114 114),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z943,(R Z5648 u124 124),Z943,Z943⟩,⟨(R u7 Z1990 7),(R Z7593 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3320⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4829,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5854 u114 114) u115 115) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2224,Z3531⟩,⟨⟨(R Z462 u14 14),Z5277,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1390,Z6438,Z1390,Z1390⟩,(R Z2448 u127 127),Z3784⟩,⟨⟨(R u7 Z722 7),(R Z5440 u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z6972 u28 28),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,Z2831,(R Z4231 u114 114)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4654 u115 115),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5770 u106 106),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z2030,(R Z7751 u28 28),Z2030,Z2030⟩,Z3357⟩,⟨⟨(R u7 Z317 7),Z4869,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1210,Z5994,Z1210,Z1210⟩,Z2246,Z3611⟩,⟨⟨Z518,Z5318,Z518,Z518⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z6566 u28 28),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,(R u80 Z2498 80),Z3835⟩,⟨⟨(R u80 (R u78 Z795 78) 80),Z5484,(R u80 (R u78 Z795 78) 80),(R u80 (R u78 Z795 78) 80)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z7129 u28 28),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,(R u57 Z2939 57),Z4298⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4698 u115 115) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1072,(R Z5799 u120 120),Z1072,Z1072⟩,(R u57 Z2095 57),Z3415⟩,⟨⟨(R u7 Z335 7),(R (R Z4889 u114 114) u115 115),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1276 121),Z6086,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2295,Z3647⟩,⟨⟨(R u80 Z573 80),(R Z5378 u106 106),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u93 Z1591 93),Z6815,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3882⟩,⟨⟨(R u65 Z843 65),(R (R Z5506 u120 120) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1893 u38 38),Z7243,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u126 (R u121 Z2998 121) 126),Z4440⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4782 u124 124),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1128 u94 94),(R Z5824 u114 114),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u46 Z2154 46),Z3447⟩,⟨⟨(R u1 Z396 1),Z5214,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1340 u94 94),(R Z6254 u28 28),(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R u63 Z2404 63),Z3725⟩,⟨⟨(R u93 (R u78 Z628 78) 93),Z5399,(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,⟨(R u1 Z1663 1),Z6892,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2757,(R Z4026 u114 114)⟩,⟨⟨(R Z887 u20 20),(R Z5626 u114 114),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 Z1957 102),Z7289,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z4569 u106 106) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4622,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z998 84),(R (R Z5756 u106 106) u115 115),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1996 7),Z7614,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3326⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z4834,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨(R u71 Z1174 71),(R (R Z5864 u115 115) u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2232,Z3547⟩,⟨⟨(R u78 Z477 78),(R Z5283 u124 124),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u84 Z1422 84),Z6498,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R Z2452 u127 127),Z3803⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5467 u106 106) u114 114),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z7000 u28 28),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,Z2838,(R Z4242 u120 120)⟩⟩,⟨⟨⟨Z35,(R Z4662 u120 120),Z35,Z35⟩,⟨Z1023,(R (R Z5775 u106 106) u114 114),Z1023,Z1023⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z7765 u28 28),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,Z3375⟩,⟨⟨(R u71 Z322 71),(R Z4873 u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1222,Z6010,Z1222,Z1222⟩,Z2254,Z3616⟩,⟨⟨Z540,Z5323,Z540,Z540⟩,⟨Z1553,Z6713,Z1553,Z1553⟩,Z2507,Z3858⟩,⟨⟨(R u80 (R u78 Z799 78) 80),(R Z5489 u115 115),(R u80 (R u78 Z799 78) 80),(R u80 (R u78 Z799 78) 80)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z7133 u28 28),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4334⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4711 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1082,(R (R Z5805 u114 114) u124 124),Z1082,Z1082⟩,(R u57 Z2102 57),Z3424⟩,⟨⟨(R u7 Z341 7),(R Z4894 u115 115),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1288,Z6126,Z1288,Z1288⟩,Z2310,Z3663⟩,⟨⟨(R u80 Z579 80),Z5383,(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z6864,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,Z2629,Z3886⟩,⟨⟨(R u65 Z851 65),(R (R Z5611 u106 106) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1899 102),(R Z7253 u28 28),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u57 Z3021 57),(R Z4451 u115 115)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4790,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u7 Z1137 7),(R (R Z5829 u115 115) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2196,Z3500⟩,⟨⟨(R u65 Z422 65),(R Z5220 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1364 u28 28),(R Z6362 u28 28),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u63 Z2415 63),Z3732⟩,⟨⟨(R u93 (R u78 Z635 78) 93),(R Z5404 u114 114),(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨(R u1 Z1674 1),Z6896,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R Z2766 u125 125),Z4034⟩,⟨⟨(R u84 Z901 84),(R Z5632 u114 114),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u102 Z1966 102),(R Z7522 u28 28),(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u126 Z3204 126),(R Z4574 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4635,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5761 u106 106),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u71 Z2012 71),Z7627,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3335⟩,⟨⟨(R u102 (R u78 Z291 78) 102),(R Z4860 u106 106),(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨Z1197,Z5958,Z1197,Z1197⟩,Z2237,Z3555⟩,⟨⟨Z493,Z5288,Z493,Z493⟩,⟨(R u84 Z1431 84),Z6522,(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2459,Z3823⟩,⟨⟨(R u71 Z745 71),(R (R Z5471 u106 106) u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1787 u36 36),(R Z7058 u28 28),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R (R Z2875 u120 120) u127 127),Z4263⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4675 u114 114) u115 115),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1050,(R (R (R Z5780 u106 106) u115 115) u120 120),Z1050,Z1050⟩,⟨(R u102 (R u100 Z2067 100) 102),Z7829,(R u102 (R u100 Z2067 100) 102),(R u102 (R u100 Z2067 100) 102)⟩,Z3382⟩,⟨⟨(R u71 Z327 71),Z4879,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1239 57),Z6030,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2263 u36 36),Z3620⟩,⟨⟨Z546,(R Z5346 u114 114),Z546,Z546⟩,⟨(R u63 Z1572 63),(R Z6754 u28 28),(R u63 Z1572 63),(R u63 Z1572 63)⟩,(R u57 Z2518 57),Z3862⟩,⟨⟨Z811,(R (R Z5494 u114 114) u115 115),Z811,Z811⟩,⟨(R u116 (R u100 Z1858 100) 116),Z7167,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,(R u121 Z2953 121),(R Z4351 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4723 u120 120) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5812 u124 124),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u121 Z2126 121),Z3430⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4899 u124 124),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R Z1312 u28 28) u58 58),Z6166,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R (R Z2344 u110 110) u125 125),Z3689⟩,⟨⟨(R u80 Z584 80),Z5390,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R u80 Z1638 80),Z6878,(R u80 Z1638 80),(R u80 Z1638 80)⟩,Z2719,Z3947⟩,⟨⟨Z859,(R (R Z5615 u106 106) u124 124),Z859,Z859⟩,⟨(R u102 Z1905 102),Z7267,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u63 (R u57 Z3031 57) 63),(R Z4459 u120 120)⟩⟩,⟨⟨⟨Z194,Z4795,Z194,Z194⟩,⟨(R u7 Z1145 7),(R (R Z5835 u120 120) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2207,Z3506⟩,⟨⟨Z436,(R Z5268 u106 106),Z436,Z436⟩,⟨Z1372,Z6390,Z1372,Z1372⟩,Z2423,Z3756⟩,⟨⟨(R u80 (R u78 Z680 78) 80),(R Z5413 u124 124),(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨(R u65 Z1695 65),(R Z6907 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2771 u125 125),Z4203⟩,⟨⟨(R Z915 u114 114),(R Z5636 u124 124),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R (R u102 Z1974 102) u110 110),Z7548,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z4578 u106 106) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4584 u106 106) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z940 u20 20),(R Z5643 u115 115),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1984 7),(R Z7590 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3317⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4809,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5848 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2220,Z3527⟩,⟨⟨Z456,(R Z5273 u106 106),Z456,Z456⟩,⟨Z1384,Z6414,Z1384,Z1384⟩,Z2434,Z3778⟩,⟨⟨(R u7 Z716 7),(R Z5437 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),(R Z6961 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2826,Z4223⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4644 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5766 u106 106) u124 124),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u71 Z2021 71),(R Z7737 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3352⟩,⟨⟨(R u7 Z312 7),(R (R Z4865 u106 106) u120 120),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1207 u20 20),Z5982,(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2242,Z3570⟩,⟨⟨Z514,(R Z5308 u124 124),Z514,Z514⟩,⟨(R u93 Z1487 93),(R Z6550 u28 28),(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2488,Z3830⟩,⟨⟨(R u80 (R u78 Z787 78) 80),(R Z5479 u124 124),(R u80 (R u78 Z787 78) 80),(R u80 (R u78 Z787 78) 80)⟩,⟨(R u100 Z1796 100),(R Z7108 u28 28),(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),Z4282⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4688 u114 114) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1060 93),(R Z5790 u114 114),(R u93 Z1060 93),(R u93 Z1060 93)⟩,(R u57 Z2086 57),Z3390⟩,⟨⟨(R u71 Z332 71),Z4885,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1270 121),Z6058,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u100 Z2277 100),Z3642⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z5375 u106 106),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1584,Z6799,Z1584,Z1584⟩,(R u121 Z2551 121),Z3875⟩,⟨⟨(R u1 Z827 1),(R (R Z5501 u115 115) u124 124),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z7222,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,(R u121 Z2962 121),(R Z4430 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4775,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1124 u94 94),(R Z5820 u120 120),(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u46 Z2147 46),Z3443⟩,⟨⟨(R u1 Z389 1),(R Z5206 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1336 u94 94),Z6238,(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R u62 (R u46 Z2360 46) 62),Z3708⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z5395 u124 124),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u80 Z1651 80),Z6889,(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R (R Z2744 u54 54) u61 61),Z4014⟩,⟨⟨Z882,(R Z5622 u120 120),Z882,Z882⟩,⟨(R u102 Z1951 102),Z7284,(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R (R (R Z3069 u115 115) u124 124) u127 127),(R Z4562 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4602 u115 115),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z945 84),(R Z5753 u106 106),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1992 7),(R Z7594 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3321⟩,⟨⟨Z247,Z4830,Z247,Z247⟩,⟨(R u71 Z1169 71),(R (R Z5857 u114 114) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2225,Z3534⟩,⟨⟨Z464,Z5278,Z464,Z464⟩,⟨Z1391,Z6446,Z1391,Z1391⟩,Z2449,Z3786⟩,⟨⟨(R u7 Z723 7),(R Z5464 u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6992 u28 28),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,Z2832,(R Z4234 u115 115)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4655 u115 115),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5771 u106 106) u120 120),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z7755 u28 28),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,Z3359⟩,⟨⟨(R u71 Z318 71),(R Z4870 u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1213 84),Z5998,(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2248,Z3613⟩,⟨⟨Z519,Z5319,Z519,Z519⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z6598,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,(R u80 Z2499 80),Z3837⟩,⟨⟨(R u80 (R u78 Z796 78) 80),(R Z5485 u120 120),(R u80 (R u78 Z796 78) 80),(R u80 (R u78 Z796 78) 80)⟩,⟨(R u100 Z1849 100),(R Z7130 u28 28),(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R u57 Z2941 57),Z4300⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4702 u115 115) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1076,(R Z5800 u124 124),Z1076,Z1076⟩,(R u57 Z2097 57),Z3417⟩,⟨⟨(R u7 Z337 7),(R Z4890 u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1277 121),Z6102,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u46 Z2296 46),Z3649⟩,⟨⟨Z574,(R (R Z5379 u106 106) u120 120),Z574,Z574⟩,⟨(R Z1604 u127 127),(R Z6841 u28 28),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3883⟩,⟨⟨(R u65 Z845 65),(R Z5608 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1894 u38 38),Z7244,(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z3018,Z4442⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4784,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1129,(R (R Z5825 u114 114) u120 120),Z1129,Z1129⟩,(R Z2160 u58 58),Z3449⟩,⟨⟨(R u1 Z398 1),Z5215,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1341,Z6350,Z1341,Z1341⟩,(R u63 Z2407 63),Z3726⟩,⟨⟨(R u78 Z629 78),(R Z5400 u120 120),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u1 Z1666 1),Z6893,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2758,(R Z4028 u114 114)⟩,⟨⟨(R Z888 u20 20),Z5628,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u102 Z1960 102),(R Z7322 u28 28),(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z4570 u106 106) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4628 u114 114),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5757 u106 106),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u7 Z1997 7),Z7615,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3328⟩,⟨⟨(R u102 (R u78 Z288 78) 102),(R Z4835 u120 120),(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨(R u71 Z1175 71),(R (R (R Z5866 u115 115) u120 120) u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2233,Z3548⟩,⟨⟨(R u78 Z478 78),Z5285,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1423,Z6506,Z1423,Z1423⟩,(R Z2453 u127 127),Z3805⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5468 u106 106) u115 115),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1765,(R Z7043 u28 28),Z1765,Z1765⟩,(R (R (R Z2872 u115 115) u120 120) u127 127),(R Z4246 u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4666 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1044 u29 29),(R (R (R Z5776 u106 106) u114 114) u120 120),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u102 (R u100 Z2057 100) 102),Z7802,(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,Z3376⟩,⟨⟨(R u71 Z324 71),(R Z4874 u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1225 84),Z6014,(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2255,Z3617⟩,⟨⟨Z541,(R Z5325 u124 124),Z541,Z541⟩,⟨Z1559,(R Z6738 u28 28),Z1559,Z1559⟩,(R u57 Z2509 57),Z3859⟩,⟨⟨(R u80 (R u78 Z800 78) 80),Z5490,(R u80 (R u78 Z800 78) 80),(R u80 (R u78 Z800 78) 80)⟩,⟨(R u100 Z1853 100),(R Z7134 u28 28),(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u121 Z2949 121),Z4342⟩⟩,⟨⟨⟨Z87,(R Z4715 u124 124),Z87,Z87⟩,⟨Z1088,(R Z5807 u115 115),Z1088,Z1088⟩,(R u121 Z2121 121),Z3425⟩,⟨⟨(R u7 Z344 7),(R (R Z4895 u115 115) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1296,(R Z6130 u28 28),Z1296,Z1296⟩,(R Z2321 u61 61),Z3665⟩,⟨⟨Z581,Z5386,Z581,Z581⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z6865,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,Z2632,Z3895⟩,⟨⟨(R u65 Z853 65),(R (R Z5612 u106 106) u115 115),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z1900 102),(R Z7254 u28 28),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u57 Z3022 57),Z4453⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4791,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u7 Z1139 7),(R (R Z5830 u115 115) u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2198,Z3501⟩,⟨⟨(R u65 Z424 65),(R Z5237 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1365 u28 28),Z6366,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u63 Z2417 63),Z3735⟩,⟨⟨(R u93 Z641 93),(R (R Z5405 u114 114) u120 120),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u65 Z1689 65),Z6897,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2767 u125 125),(R Z4038 u120 120)⟩,⟨⟨(R u84 Z902 84),(R Z5633 u115 115),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u102 Z1969 102),(R Z7527 u28 28),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R Z4575 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4638 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5762 u106 106) u114 114),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u71 Z2013 71),(R Z7688 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3337⟩,⟨⟨(R u102 (R u78 Z293 78) 102),(R Z4861 u106 106),(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨Z1198,Z5962,Z1198,Z1198⟩,Z2238,Z3563⟩,⟨⟨Z497,(R Z5289 u120 120),Z497,Z497⟩,⟨Z1432,(R Z6534 u28 28),Z1432,Z1432⟩,(R u46 Z2465 46),Z3826⟩,⟨⟨(R u71 Z746 71),Z5473,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1788 u36 36),(R Z7085 u28 28),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R (R Z2876 u115 115) u120 120) u127 127),(R Z4273 u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4679 u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1051 93),(R (R (R Z5781 u106 106) u115 115) u124 124),(R u93 Z1051 93),(R u93 Z1051 93)⟩,(R u102 (R u100 Z2069 100) 102),Z3384⟩,⟨⟨(R u71 Z328 71),(R Z4880 u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1244 57),Z6034,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R Z2264 u36 36),Z3632⟩,⟨⟨Z548,Z5348,Z548,Z548⟩,⟨(R Z1574 u29 29),Z6756,(R Z1574 u29 29),(R Z1574 u29 29)⟩,(R u57 Z2521 57),Z3863⟩,⟨⟨(R u1 Z814 1),(R Z5495 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z7183,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,(R u121 Z2955 121),Z4354⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4768,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5814 u120 120) u124 124),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R u121 Z2128 121),Z3433⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4901 u120 120) u124 124),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6190,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R (R Z2345 u110 110) u125 125),Z3690⟩,⟨⟨(R u80 Z585 80),(R Z5391 u114 114),(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R u80 Z1640 80),Z6884,(R u80 Z1640 80),(R u80 Z1640 80)⟩,Z2735,Z3982⟩,⟨⟨Z864,Z5618,Z864,Z864⟩,⟨Z1909,Z7271,Z1909,Z1909⟩,(R u57 Z3032 57),(R Z4462 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4796 u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5838 u114 114) u115 115),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2210,Z3517⟩,⟨⟨Z440,(R Z5269 u106 106),Z440,Z440⟩,⟨Z1373,Z6398,Z1373,Z1373⟩,Z2428,Z3762⟩,⟨⟨(R u78 Z683 78),(R (R Z5415 u120 120) u124 124),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1698 65),Z6912,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 (R u102 Z2806 102) 126),(R Z4213 u106 106)⟩,⟨⟨Z917,(R (R Z5638 u114 114) u115 115),Z917,Z917⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z7568 u28 28),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z4579 u106 106) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4590,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z941 u20 20),(R (R Z5645 u115 115) u124 124),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u7 Z1986 7),(R Z7591 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3318⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4811 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5850 u120 120) u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2221,Z3528⟩,⟨⟨Z460,(R (R Z5274 u106 106) u120 120),Z460,Z460⟩,⟨Z1388,Z6426,Z1388,Z1388⟩,Z2438,Z3780⟩,⟨⟨(R u7 Z719 7),(R Z5438 u115 115),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1706,Z6964,Z1706,Z1706⟩,(R u63 Z2827 63),Z4226⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4650 u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5768 u106 106) u114 114),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u71 Z2022 71),(R Z7744 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3353⟩,⟨⟨(R u7 Z315 7),(R (R Z4866 u106 106) u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1208 u20 20),Z5986,(R Z1208 u20 20),(R Z1208 u20 20)⟩,Z2243,Z3572⟩,⟨⟨Z515,(R (R Z5310 u120 120) u124 124),Z515,Z515⟩,⟨(R u93 Z1490 93),(R Z6554 u28 28),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u80 Z2489 80),Z3832⟩,⟨⟨(R u80 (R u78 Z788 78) 80),Z5481,(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,⟨(R Z1817 u115 115),(R Z7118 u28 28),(R Z1817 u115 115),(R Z1817 u115 115)⟩,(R (R Z2902 u54 54) u64 64),Z4284⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4694 u115 115),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1064 93),(R Z5794 u124 124),(R u93 Z1064 93),(R u93 Z1064 93)⟩,(R u57 Z2089 57),Z3412⟩,⟨⟨(R u71 Z333 71),(R Z4886 u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1271 121),(R Z6062 u28 28),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u100 Z2286 100),Z3644⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R Z5376 u106 106) u114 114),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1585,(R Z6808 u28 28),Z1585,Z1585⟩,(R (R Z2556 u114 114) u115 115),Z3880⟩,⟨⟨(R u1 Z828 1),(R Z5503 u120 120),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1866 100),Z7223,(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R u121 Z2963 121),(R Z4431 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4777,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1126 u94 94),(R Z5821 u124 124),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u46 Z2149 46),Z3445⟩,⟨⟨(R u1 Z392 1),(R Z5212 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1337 u94 94),Z6242,(R Z1337 u94 94),(R Z1337 u94 94)⟩,Z2401,Z3716⟩,⟨⟨(R Z621 u14 14),(R Z5397 u114 114),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u80 Z1652 80),Z6890,(R u80 Z1652 80),(R u80 Z1652 80)⟩,Z2746,Z4018⟩,⟨⟨Z883,(R Z5623 u124 124),Z883,Z883⟩,⟨(R u102 Z1953 102),Z7286,(R u102 Z1953 102),(R u102 Z1953 102)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z4566 u106 106) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4603 u115 115),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z948 84),(R Z5754 u106 106),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1993 7),(R Z7596 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3323⟩,⟨⟨(R Z268 u14 14),Z4831,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u71 Z1171 71),(R (R Z5858 u114 114) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2226,Z3545⟩,⟨⟨(R Z465 u14 14),(R Z5279 u114 114),(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1392,(R Z6454 u28 28),Z1392,Z1392⟩,(R Z2450 u127 127),Z3789⟩,⟨⟨(R u7 Z725 7),(R Z5465 u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1736 u36 36),(R Z6997 u28 28),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u63 Z2836 63),Z4238⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4658,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5772 u106 106) u124 124),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z7759 u28 28),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,Z3372⟩,⟨⟨(R u71 Z319 71),(R Z4871 u115 115),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1219 84),Z6002,(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2249,Z3614⟩,⟨⟨Z522,Z5320,Z522,Z522⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z6698,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,(R u80 Z2500 80),Z3841⟩,⟨⟨(R u80 (R u78 Z797 78) 80),(R Z5486 u124 124),(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z7131 u28 28),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,(R u57 Z2946 57),(R Z4306 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4703 u115 115) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1077,(R (R Z5802 u114 114) u115 115),Z1077,Z1077⟩,(R u57 Z2099 57),Z3420⟩,⟨⟨(R u7 Z338 7),(R (R Z4891 u114 114) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z6114,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,(R u46 Z2297 46),Z3651⟩,⟨⟨(R u80 Z577 80),(R (R Z5380 u106 106) u124 124),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1606,(R Z6843 u28 28),Z1606,Z1606⟩,(R (R Z2585 u54 54) u58 58),Z3884⟩,⟨⟨(R u65 Z847 65),(R Z5609 u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1895 u38 38),(R Z7250 u28 28),(R Z1895 u38 38),(R Z1895 u38 38)⟩,(R u63 (R u57 Z3019 57) 63),(R Z4447 u114 114)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4786,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u7 Z1132 7),(R (R Z5826 u114 114) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2189,Z3489⟩,⟨⟨(R u65 Z415 65),(R Z5216 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1352,Z6354,Z1352,Z1352⟩,Z2408,Z3727⟩,⟨⟨(R u93 (R u78 Z631 78) 93),(R Z5401 u124 124),(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨(R u1 Z1668 1),Z6894,(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2761,(R Z4030 u115 115)⟩,⟨⟨(R u84 Z891 84),(R Z5629 u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u102 Z1962 102),(R Z7358 u28 28),(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u126 Z3200 126),(R (R Z4571 u106 106) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4630 u115 115),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1001 84),(R (R Z5758 u106 106) u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u71 Z2007 71),Z7617,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3331⟩,⟨⟨(R u102 Z289 102),(R Z4836 u124 124),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1182,(R (R Z5869 u120 120) u124 124),Z1182,Z1182⟩,Z2234,Z3550⟩,⟨⟨(R u78 Z483 78),(R Z5286 u114 114),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u84 Z1425 84),Z6514,(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2454,Z3806⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5469 u106 106),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1779,Z7049,Z1779,Z1779⟩,(R (R (R Z2873 u115 115) u120 120) u127 127),(R Z4247 u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4668 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1046,(R (R (R Z5777 u106 106) u114 114) u124 124),Z1046,Z1046⟩,⟨(R u102 Z2058 102),Z7826,(R u102 Z2058 102),(R u102 Z2058 102)⟩,Z3378⟩,⟨⟨(R u71 Z325 71),Z4876,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1232 u120 120),Z6018,(R Z1232 u120 120),(R Z1232 u120 120)⟩,Z2258,Z3618⟩,⟨⟨Z544,(R Z5342 u106 106),Z544,Z544⟩,⟨(R u63 Z1560 63),Z6750,(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R u57 Z2512 57),Z3860⟩,⟨⟨(R u80 Z803 80),(R Z5491 u120 120),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z7136 u28 28),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,(R u121 Z2951 121),(R Z4346 u114 114)⟩⟩,⟨⟨⟨Z88,(R Z4716 u124 124),Z88,Z88⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5809 u115 115) u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u121 Z2123 121),Z3427⟩,⟨⟨(R u71 Z361 71),(R (R Z4896 u115 115) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6134,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,Z2336,Z3666⟩,⟨⟨Z582,(R Z5387 u120 120),Z582,Z582⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z6866,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,(R Z2634 u52 52),Z3923⟩,⟨⟨(R u65 Z854 65),(R Z5613 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1902 102),(R Z7256 u28 28),(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R u63 (R u57 Z3029 57) 63),Z4455⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4792,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u7 Z1141 7),(R Z5832 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2200,Z3503⟩,⟨⟨(R u65 Z427 65),Z5239,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1369,Z6378,Z1369,Z1369⟩,(R u63 Z2418 63),Z3753⟩,⟨⟨(R u93 Z644 93),(R (R Z5409 u115 115) u120 120),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u65 Z1692 65),Z6898,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2769 u125 125),(R Z4042 u124 124)⟩,⟨⟨(R u84 Z904 84),Z5634,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z7528 u28 28),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,(R u63 Z3231 63),(R Z4576 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4640 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1007 84),(R (R Z5763 u106 106) u115 115),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u71 Z2016 71),(R Z7693 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3339⟩,⟨⟨(R u7 Z304 7),(R (R Z4862 u106 106) u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1202,Z5966,Z1202,Z1202⟩,Z2239,Z3564⟩,⟨⟨Z499,(R Z5290 u124 124),Z499,Z499⟩,⟨(R u84 Z1434 84),(R Z6538 u28 28),(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R (R Z2479 u16 16) u64 64),Z3827⟩,⟨⟨(R u71 Z748 71),Z5474,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1789 u36 36),(R Z7097 u28 28),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R (R Z2877 u115 115) u127 127),(R Z4274 u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4682 u114 114) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1053,(R (R Z5783 u106 106) u120 120),Z1053,Z1053⟩,(R u102 Z2071 102),Z3385⟩,⟨⟨(R u71 Z329 71),(R Z4881 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1256 u29 29),Z6038,(R Z1256 u29 29),(R Z1256 u29 29)⟩,(R Z2266 u36 36),Z3633⟩,⟨⟨Z550,(R Z5350 u124 124),Z550,Z550⟩,⟨(R u93 Z1580 93),Z6760,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u57 Z2522 57),Z3864⟩,⟨⟨(R u1 Z817 1),(R (R Z5496 u114 114) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R Z7205 u28 28),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,(R u121 Z2956 121),(R Z4358 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4769,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1103,(R Z5817 u114 114),Z1103,Z1103⟩,(R u46 Z2137 46),Z3437⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z5198 u106 106),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1317,(R Z6194 u28 28),Z1317,Z1317⟩,(R (R Z2346 u110 110) u125 125),Z3691⟩,⟨⟨(R u80 Z591 80),(R Z5392 u115 115),(R u80 Z591 80),(R u80 Z591 80)⟩,⟨Z1641,Z6885,Z1641,Z1641⟩,(R (R Z2740 u54 54) u61 61),Z3986⟩,⟨⟨Z869,(R Z5619 u114 114),Z869,Z869⟩,⟨Z1911,Z7273,Z1911,Z1911⟩,(R u57 Z3033 57),(R Z4463 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4803 u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5839 u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2212,Z3519⟩,⟨⟨Z443,(R Z5270 u106 106),Z443,Z443⟩,⟨Z1374,Z6402,Z1374,Z1374⟩,Z2429,Z3763⟩,⟨⟨(R u80 (R u78 Z689 78) 80),(R Z5433 u106 106),(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨(R u65 Z1700 65),Z6913,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u126 Z2807 126),(R Z4214 u106 106)⟩,⟨⟨Z932,(R Z5639 u114 114),Z932,Z932⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z7578 u28 28),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z4581 u106 106) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23100 ok23100)
