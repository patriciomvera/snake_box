import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H4_R1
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
private def s30654 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7895909108658213191704) (lf 90117) (lf 90117)) (node (lf 12013838499) (lf 7453250292487068925960) (lf 12013838499) (lf 12013838499)) (node (lf 5033746499) (lf 6494001601647080685604) (lf 5033746499) (lf 5033746499)) (lf 16040706222)) (node (node (lf 385031) (lf 8043744272225569259548) (lf 385031) (lf 385031)) (node (lf 7046766601) (lf 7010483400919983849484) (lf 7046766601) (lf 7046766601)) (node (lf 129207314768067) (lf 7453376411968333201450) (lf 129207314768067) (lf 129207314768067)) (lf 3244301)) (node (node (lf 47832447000599) (lf 954875283268862004) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228243495) (lf 8560027921910960783380) (lf 4228243495) (lf 4228243495)) (node (lf 119311441748167) (lf 8781650096957661364312) (lf 119311441748167) (lf 119311441748167)) (lf 3522881)) (node (node (lf 6862900449933387776138) (lf 125358956118106) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 135802505322647) (lf 7231844337501482516506) (lf 135802505322647) (lf 135802505322647)) (lf 15772442787) (lf 3473791))) (node (node (node (lf 1597587) (lf 6863008534118911098904) (lf 1597587) (lf 1597587)) (node (lf 95119098552483) (lf 7969876220142187741192) (lf 95119098552483) (lf 95119098552483)) (node (lf 125907840311491) (lf 8781442902787499622436) (lf 125907840311491) (lf 125907840311491)) (lf 2023635)) (node (node (lf 1695919) (lf 7822239234749645635624) (lf 1695919) (lf 1695919)) (node (lf 1400875) (lf 7969759128750899150860) (lf 1400875) (lf 1400875)) (node (lf 14966972615) (lf 8191237171017337569328) (lf 14966972615) (lf 14966972615)) (lf 3227927)) (node (node (lf 7896026205551422750854) (lf 7822257256844736544822) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 401453) (lf 5903651740395191353366) (lf 401453) (lf 401453)) (lf 9076798001593970114710) (lf 3359067)) (node (node (lf 86322065875085) (lf 1071984262515638376) (lf 86322065875085) (lf 86322065875085)) (node (lf 33539064422427) (lf 8781505947684724785178) (lf 33539064422427) (lf 33539064422427)) (lf 57731273482279) (lf 1053928084040663068))) (node (node (node (lf 1237127) (lf 6346436651858344083484) (lf 1237127) (lf 1237127)) (node (lf 56628540153895) (lf 5903624713299868942348) (lf 56628540153895) (lf 56628540153895)) (node (lf 117661570228358) (lf 7453340380972290916390) (lf 117661570228358) (lf 117661570228358)) (lf 2023639)) (node (node (lf 14161191059) (lf 117659019165736) (lf 14161191059) (lf 14161191059)) (node (lf 6862972516324592599178) (lf 7969885229540465754124) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698569923) (lf 8191237178713918963774) (lf 14698569923) (lf 14698569923)) (lf 3277089)) (node (node (lf 5972893705) (lf 125356540198966) (lf 5972893705) (lf 5972893705)) (node (lf 12148170915) (lf 7010510428015306260502) (lf 12148170915) (lf 12148170915)) (lf 12765570287405265141786) (lf 3457383)) (node (node (lf 6375596055) (lf 7453160220494521352200) (lf 6375596055) (lf 6375596055)) (node (lf 499771) (lf 7969741125347505913888) (lf 499771) (lf 499771)) (lf 860261) (lf 12080734260))) (node (node (node (lf 1269899) (lf 918833290499489820) (lf 1269899) (lf 1269899)) (node (lf 2751782949) (lf 7010438364923710062604) (lf 2751782949) (lf 2751782949)) (node (lf 7046995977) (lf 8560262118987189125158) (lf 7046995977) (lf 7046995977)) (lf 210014640521278)) (node (node (lf 86321931657363) (lf 100067101294636) (lf 86321931657363) (lf 86321931657363)) (node (lf 97318390292645) (lf 7231817312605183361044) (lf 97318390292645) (lf 97318390292645)) (node (lf 118761551708356) (lf 7969885260326791331908) (lf 118761551708356) (lf 118761551708356)) (lf 3440941)) (node (node (lf 1269787) (lf 15302492260) (lf 1269787) (lf 1269787)) (node (lf 99517749035156) (lf 8560145016600784257046) (lf 99517749035156) (lf 99517749035156)) (lf 122610245099679) (lf 3539315)) (node (node (lf 88521223381137) (lf 8560009900915381501960) (lf 88521223381137) (lf 88521223381137)) (node (lf 105015911309487) (lf 8781505950983259668512) (lf 105015911309487) (lf 105015911309487)) (lf 131407411765419) (lf 14362001419)))) (node (node (node (node (lf 286731) (lf 6641584554839210524696) (lf 286731) (lf 286731)) (node (lf 15235080355) (lf 7453277314084833198088) (lf 15235080355) (lf 15235080355)) (node (lf 15235326147) (lf 7010528450110397169700) (lf 15235326147) (lf 15235326147)) (lf 909361)) (node (node (lf 1187975) (lf 10469818396) (lf 1187975) (lf 1187975)) (node (lf 97318121824393) (lf 7969714092754625363980) (lf 97318121824393) (lf 97318121824393)) (node (lf 8634058123378647646346) (lf 8560199070791429079082) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 3211535)) (node (node (lf 84023517546408279848181766) (lf 116560312827956) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11879702695) (lf 7305703368091958116372) (lf 11879702695) (lf 11879702695)) (lf 135804250415303) (lf 3195211)) (node (node (lf 8043618172539877081226) (lf 128658162139236) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1107986125593821334) (lf 7453223280784909303834) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 13134604255219359170596) (lf 756688302966505483))) (node (node (node (lf 1409359877) (lf 963882480644571160) (lf 1409359877) (lf 1409359877)) (node (lf 125905692565667) (lf 8560181037701221892104) (lf 125905692565667) (lf 125905692565667)) (node (lf 125358017388738) (lf 8191210142822503530532) (lf 125358017388738) (lf 125358017388738)) (lf 1728691)) (node (node (lf 11879456909) (lf 7822257249148155150376) (lf 11879456909) (lf 11879456909)) (node (lf 90068884532267570048622602) (lf 7010555458514021908492) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5839167571) (lf 8560181059691454447664) (lf 5839167571) (lf 5839167571)) (lf 3162395)) (node (node (lf 48929945346069) (lf 837769593094619190) (lf 48929945346069) (lf 48929945346069)) (node (lf 797232803100295312) (lf 7010483406417541988374) (lf 797232803100295312) (lf 797232803100295312)) (lf 5973385241) (lf 3318163)) (node (node (lf 87971467575436) (lf 7453115184498247565320) (lf 87971467575436) (lf 87971467575436)) (node (lf 11584834534455804051482) (lf 8191264180520473935898) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 57731273252903) (lf 981877087072370728))) (node (node (node (lf 9740061028098481635332) (lf 7822176177757792567324) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 88859811120685952419553286) (lf 6493920523659648335884) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7047012421) (lf 8781505954281794551846) (lf 7047012421) (lf 7047012421)) (lf 2023641)) (node (node (lf 12013756563) (lf 981877084589342760) (lf 12013756563) (lf 12013756563)) (node (lf 8633913991695749628042) (lf 8191264172823892541452) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 48933972369429) (lf 7969885257028256448574) (lf 48933972369429) (lf 48933972369429)) (lf 3162407)) (node (node (lf 88520954929289) (lf 954875283671515194) (lf 88520954929289) (lf 88520954929289)) (node (lf 12282388627) (lf 8560036930209727168534) (lf 12282388627) (lf 12282388627)) (lf 122060489244826) (lf 3457387)) (node (node (lf 12819112095) (lf 5903651732698609958920) (lf 12819112095) (lf 12819112095)) (node (lf 499765) (lf 7010555469509138186272) (lf 499765) (lf 499765)) (lf 15638241449) (lf 12214255627))) (node (node (node (lf 9887652997285959254020) (lf 8633886960198017777692) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 57727649128487) (lf 8781325796003048243212) (lf 57727649128487) (lf 57727649128487)) (node (lf 1663051) (lf 7453277332776530870314) (lf 1663051) (lf 1663051)) (lf 3195139)) (node (node (lf 117108525670547) (lf 13691617324) (lf 117108525670547) (lf 117108525670547)) (node (lf 96768634470564) (lf 8559982885914686996500) (lf 96768634470564) (lf 96768634470564)) (node (lf 118761551593620) (lf 8560262135479863541828) (lf 118761551593620) (lf 118761551593620)) (lf 3424565)) (node (node (lf 85231410240267290920763402) (lf 1053967670821339236) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3691405335) (lf 7969885235038023893014) (lf 3691405335) (lf 3691405335)) (lf 122610177917086) (lf 3219847)) (node (node (lf 88521290514576) (lf 7231862342004387381256) (lf 88521290514576) (lf 88521290514576)) (node (lf 105015844192414) (lf 8560172043696106668064) (lf 105015844192414) (lf 105015844192414)) (lf 130857655943338) (lf 15301640199)))) (node (node (node (node (lf 1138823) (lf 6641602569237720039448) (lf 1138823) (lf 1138823)) (node (lf 1351717) (lf 7231979435594699227144) (lf 1351717) (lf 1351717)) (node (lf 14161633475) (lf 8560054952304818077732) (lf 14161633475) (lf 14161633475)) (lf 958563)) (node (node (lf 1302667) (lf 6715389554328785485864) (lf 1302667) (lf 1302667)) (node (lf 128104984289445) (lf 7969732107153134878732) (lf 128104984289445) (lf 128104984289445)) (node (lf 112713499443340) (lf 7305766433879904206896) (lf 112713499443340) (lf 112713499443340)) (lf 3326223)) (node (node (lf 118208171548823) (lf 8412679166894570913844) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819226795) (lf 7453340371076686266388) (lf 12819226795) (lf 12819226795)) (lf 135804653068487) (lf 3375445)) (node (node (lf 51129505521691) (lf 909804098395127820) (lf 51129505521691) (lf 51129505521691)) (node (lf 450601) (lf 7010528444612839030810) (lf 450601) (lf 450601)) (lf 128108474425509) (lf 10201653272))) (node (node (node (lf 2483134469) (lf 8634031073187070640152) (lf 2483134469) (lf 2483134469)) (node (lf 125906229469349) (lf 8781559980984648679432) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 8781695104366632828964) (lf 1630279) (lf 1630279)) (lf 958517)) (node (node (lf 792721505079361672) (lf 981896880227827752) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 102816082665643) (lf 8560081960708442816524) (lf 102816082665643) (lf 102816082665643)) (node (lf 6107586627) (lf 8781560002974881234992) (lf 6107586627) (lf 6107586627)) (lf 3293467)) (node (node (lf 5972893719) (lf 8043735279319965663286) (lf 5972893719) (lf 5972893719)) (node (lf 97318457376912) (lf 7969714098252183502870) (lf 97318457376912) (lf 97318457376912)) (lf 14564368537) (lf 3391845)) (node (node (lf 2214846491) (lf 7010429355525432049672) (lf 2214846491) (lf 2214846491)) (node (lf 105015911276699) (lf 7305649331493499338784) (lf 105015911276699) (lf 105015911276699)) (lf 108203214782563847118798886) (lf 1026913083346157608))) (node (node (node (lf 92368641532038) (lf 6641602571436743295004) (lf 92368641532038) (lf 92368641532038)) (node (lf 100617059360931) (lf 7453151215494289850380) (lf 100617059360931) (lf 100617059360931)) (node (lf 581641) (lf 7969885243834116915238) (lf 581641) (lf 581641)) (lf 958557)) (node (node (lf 46732801122323) (lf 128654135607336) (lf 46732801122323) (lf 46732801122323)) (node (lf 26941055131661) (lf 5903633724897170210836) (lf 26941055131661) (lf 26941055131661)) (node (lf 102762974726248130400632900) (lf 7969903271426765963326) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3309863)) (node (node (lf 119307817394325) (lf 119859250413626) (lf 119307817394325) (lf 119307817394325)) (node (lf 1482805) (lf 7010555464011580047382) (lf 1482805) (lf 1482805)) (lf 6241869909) (lf 3408241)) (node (node (lf 14966579355) (lf 6125039683181291503624) (lf 14966579355) (lf 14966579355)) (node (lf 4094074909) (lf 8191147090228696973344) (lf 4094074909) (lf 4094074909)) (lf 61030076801067) (lf 1053944574500093963))) (node (node (node (lf 112710479126669) (lf 8412535038512355262492) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288670245) (lf 7231817308207136849932) (lf 3288670245) (lf 3288670245)) (node (lf 113813212455107) (lf 7231979454286396899370) (lf 113813212455107) (lf 113813212455107)) (lf 3482023)) (node (node (lf 117110136316053) (lf 125355869110316) (lf 117110136316053) (lf 117110136316053)) (node (lf 1433647) (lf 7231844334202947633172) (lf 1433647) (lf 1433647)) (node (lf 52232775720983) (lf 8191327255104513048646) (lf 52232775720983) (lf 52232775720983)) (lf 3391803)) (node (node (lf 102815008792731) (lf 14227914836) (lf 102815008792731) (lf 102815008792731)) (node (lf 7986405415) (lf 8560199059796312801302) (lf 7986405415) (lf 7986405415)) (lf 6913040483) (lf 3441021)) (node (node (lf 2617548835) (lf 6494001586253917896712) (lf 2617548835) (lf 2617548835)) (node (lf 4228358193) (lf 7969903254934091546656) (lf 4228358193) (lf 4228358193)) (lf 7449960551) (lf 835591)))) (node (node (node (node (lf 1204363) (lf 7896017195049270280216) (lf 1204363) (lf 1204363)) (node (lf 55528894341157) (lf 8191210127429340741640) (lf 55528894341157) (lf 55528894341157)) (node (lf 5704818755) (lf 7453277329477995986980) (lf 5704818755) (lf 5704818755)) (lf 811059)) (node (node (lf 1433735) (lf 6715425583125804515368) (lf 1433735) (lf 1433735)) (node (lf 1044931881915957412) (lf 8191102043237306908684) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 13758922892) (lf 8560145030894435418160) (lf 13758922892) (lf 13758922892)) (lf 3277077)) (node (node (lf 6715326495144419672198) (lf 125356405981236) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16040583343) (lf 7969903248337021779988) (lf 16040583343) (lf 16040583343)) (lf 8191327264458147414166) (lf 3490133)) (node (node (lf 85837127663780156267462668) (lf 909820591069544490) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 434201) (lf 7969786158045244817434) (lf 434201) (lf 434201)) (lf 127558718603428) (lf 810733704162213916))) (node (node (node (lf 188423) (lf 125354526933016) (lf 188423) (lf 188423)) (node (lf 1026919682362613922) (lf 8560289124092278980616) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 118211393151171) (lf 7969786164642314584102) (lf 118211393151171) (lf 118211393151171)) (lf 974903)) (node (node (lf 1812127763) (lf 8043735271623384268840) (lf 1812127763) (lf 1812127763)) (node (lf 129205167038635) (lf 7969849200743446724620) (lf 129205167038635) (lf 129205167038635)) (node (lf 14295916691) (lf 8781650074967428808752) (lf 14295916691) (lf 14295916691)) (lf 3522845)) (node (node (lf 48929945329673) (lf 117659958689846) (lf 48929945329673) (lf 48929945329673)) (node (lf 3959857203) (lf 6493992586751244533782) (lf 3959857203) (lf 3959857203)) (lf 52232909840411) (lf 3539301)) (node (node (lf 2080595991) (lf 6124994647185017716744) (lf 2080595991) (lf 2080595991)) (node (lf 104466155454618) (lf 8781388857392947822624) (lf 104466155454618) (lf 104466155454618)) (lf 7047274597) (lf 11543085067))) (node (node (node (lf 221195) (lf 8412490002516081475612) (lf 221195) (lf 221195)) (node (lf 819750800968704134) (lf 8781316788803793485836) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 729157) (lf 8191264187117543702566) (lf 729157) (lf 729157)) (lf 7986864191)) (node (node (lf 46732801187861) (lf 8043591158634331406380) (lf 46732801187861) (lf 46732801187861)) (node (lf 11068316686594672508964) (lf 7453160227091591118868) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 102762974726248130400518164) (lf 8191327250706466537534) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3260715)) (node (node (lf 972865490711134356) (lf 116561923588180) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 93091568025196665124454420) (lf 7305766419586253045782) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 6376087639) (lf 3539313)) (node (node (lf 1318945) (lf 7305631303900850290696) (lf 1318945) (lf 1318945)) (node (lf 4228309023) (lf 7453340377673756033056) (lf 4228309023) (lf 4228309023)) (lf 1630363545428901930) (lf 963886877818667092))) (node (node (node (lf 918820095555379338) (lf 13691486236) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 57727112224777) (lf 8191048000041778364428) (lf 57727112224777) (lf 57727112224777)) (node (lf 129206375243971) (lf 8560145027595900534826) (lf 129206375243971) (lf 129206375243971)) (lf 3260681)) (node (node (lf 954862087250813074) (lf 8043600170231632674868) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 7449485359) (lf 8560009907512451268628) (lf 7449485359) (lf 7449485359)) (node (lf 103367511432038939215151174) (lf 8781650087062056714310) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3350935)) (node (node (lf 120409073885339) (lf 125358687682646) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015642841239) (lf 8781695096670051434518) (lf 105015642841239) (lf 105015642841239)) (lf 15772459235) (lf 3359103)) (node (node (lf 6644097059) (lf 7453232278088559411208) (lf 6644097059) (lf 6644097059)) (node (lf 499761) (lf 8560262115688654241824) (lf 499761) (lf 499761)) (lf 16040935630) (lf 15704580202))))) (node (node (node (node (node (lf 155653) (lf 85772107743256) (lf 155653) (lf 155653)) (node (lf 15235063971) (lf 7010555456314998652936) (lf 15235063971) (lf 15235063971)) (node (lf 13356277955) (lf 7453232293481722200100) (lf 13356277955) (lf 13356277955)) (lf 131407344681134)) (node (node (lf 385055) (lf 117658213859356) (lf 385055) (lf 385055)) (node (lf 97318121824421) (lf 7231844329804901122060) (lf 97318121824421) (lf 97318121824421)) (node (lf 8043708269824413548682) (lf 7969885246033140170794) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3260685)) (node (node (lf 84022336846697872777953286) (lf 963882482523619380) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7449468967) (lf 7010510426915794632724) (lf 7449468967) (lf 7449468967)) (node (lf 119311441748119) (lf 8781695132953935151192) (lf 119311441748119) (lf 119311441748119)) (lf 3547567)) (node (node (lf 8043492070650799079562) (lf 14630568026) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 855784546461073558) (lf 7305631313796454940698) (lf 855784546461073558) (lf 855784546461073558)) (lf 1053967672365564066) (lf 3506559))) (node (node (node (lf 1597603) (lf 918834389742698520) (lf 1597603) (lf 1597603)) (node (lf 99517145063587) (lf 8560172030501967134728) (lf 99517145063587) (lf 99517145063587)) (node (lf 125908377182403) (lf 7231979450987862016036) (lf 125908377182403) (lf 125908377182403)) (lf 2023603)) (node (node (lf 7600842271574581133446) (lf 8043600163634562908200) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 32438747504683) (lf 8191120057635816423436) (lf 32438747504683) (lf 32438747504683)) (node (lf 16040714439) (lf 7453376415266868084784) (lf 16040714439) (lf 16040714439)) (lf 3277079)) (node (node (lf 1253401) (lf 7896044233139708969014) (lf 1253401) (lf 1253401)) (node (lf 401449) (lf 7010456384819777716246) (lf 401449) (lf 401449)) (lf 1777753) (lf 3391835)) (node (node (lf 88521223348365) (lf 5460866824533992112136) (lf 88521223348365) (lf 88521223348365)) (node (lf 34638576050203) (lf 7453376403172240179226) (lf 34638576050203) (lf 34638576050203)) (lf 61029942616135) (lf 774711497837576203))) (node (node (node (lf 1368199) (lf 6715371533333206204444) (lf 1368199) (lf 1368199)) (node (lf 88858040197222780681601030) (lf 6051198665889813790732) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 963883583311200390) (lf 7969849215037097885734) (lf 963883583311200390) (lf 963883583311200390)) (lf 2023607)) (node (node (lf 10403111059) (lf 963862686079828008) (lf 10403111059) (lf 10403111059)) (node (lf 8633859947400709554314) (lf 8191246158425383026700) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14698569875) (lf 8560172060188781084734) (lf 14698569875) (lf 14698569875)) (lf 3195173)) (node (node (lf 88520954929301) (lf 12214648886) (lf 88520954929301) (lf 88520954929301)) (node (lf 12148170899) (lf 7305658333195195957270) (lf 12148170899) (lf 12148170899)) (lf 122610245001371) (lf 3359083)) (node (node (lf 6375858207) (lf 7969669054559328321544) (lf 6375858207) (lf 6375858207)) (node (lf 4094124085) (lf 8560036935707285307424) (lf 4094124085) (lf 4094124085)) (lf 7047258153) (lf 1026919680415924276))) (node (node (node (lf 1400971) (lf 8043591149838238384156) (lf 1400971) (lf 1400971)) (node (lf 22542605918217) (lf 7305586270103599759372) (lf 22542605918217) (lf 22542605918217)) (node (lf 860249) (lf 8781623047872106397734) (lf 860249) (lf 860249)) (lf 210014103650366)) (node (node (lf 99516071190675) (lf 918836590108164140) (lf 99516071190675) (lf 99516071190675)) (node (lf 95119232770189) (lf 7305604288900155785236) (lf 95119232770189) (lf 95119232770189)) (node (lf 118761551708308) (lf 8560181070686570725444) (lf 118761551708308) (lf 118761551708308)) (lf 3457325)) (node (node (lf 32437673631771) (lf 1671270) (lf 32437673631771) (lf 32437673631771)) (node (lf 12148048020) (lf 8781505945485701529622) (lf 12148048020) (lf 12148048020)) (lf 122610177982670) (lf 3252619)) (node (node (lf 725166411895472272) (lf 6125057697579801018376) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 105015911309471) (lf 7305793446681575456800) (lf 105015911309471) (lf 105015911309471)) (lf 129207851638955) (lf 14630838362)))) (node (node (node (node (lf 286739) (lf 6715371531134182948888) (lf 286739) (lf 286739)) (node (lf 12013887651) (lf 7969786148149640167432) (lf 12013887651) (lf 12013887651)) (node (lf 13624729795) (lf 7305676355290286866468) (lf 13624729795) (lf 13624729795)) (lf 860209)) (node (node (lf 1302673) (lf 128653330300956) (lf 1302673) (lf 1302673)) (node (lf 128104984289447) (lf 7010501415318493364236) (lf 128104984289447) (lf 128104984289447)) (node (lf 8634058124478159274122) (lf 8781559999676346351658) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3244303)) (node (node (lf 84023517546408279781031942) (lf 8412670159695316156468) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819243183) (lf 7453277320681902964756) (lf 12819243183) (lf 12819243183)) (lf 119311441649815) (lf 3244363)) (node (node (lf 1286173) (lf 15704342630) (lf 1286173) (lf 1286173)) (node (lf 1107989974220062870) (lf 7010510430214329516058) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 13134604253569890156580) (lf 810731505138958360))) (node (node (node (lf 2483101701) (lf 13691453464) (lf 2483101701) (lf 2483101701)) (node (lf 125906229436579) (lf 8781541966586139164680) (lf 125906229436579) (lf 125906229436579)) (node (lf 125358554259650) (lf 7969885242734605287460) (lf 125358554259650) (lf 125358554259650)) (lf 135255098540210)) (node (node (lf 10805715081) (lf 8043618178033072422952) (lf 10805715081) (lf 10805715081)) (node (lf 90068884532266470469812234) (lf 7305703363693911605260) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6107603027) (lf 7969903263730184568880) (lf 6107603027) (lf 6107603027)) (lf 3195163)) (node (node (lf 18143619768329) (lf 954875283403079734) (lf 18143619768329) (lf 18143619768329)) (node (lf 97318457409704) (lf 7231844335302459260950) (lf 97318457409704) (lf 97318457409704)) (lf 14564384981) (lf 3342687)) (node (node (lf 86321998758028) (lf 5534689829625983565832) (lf 86321998758028) (lf 86321998758028)) (node (lf 11584834534455803985946) (lf 8560199061995336056858) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 61029808365607) (lf 11275395112))) (node (node (node (lf 92919001391241) (lf 8043537106642709839900) (lf 92919001391241) (lf 92919001391241)) (node (lf 88859811120685952352403462) (lf 7010429357724455305228) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4765294601) (lf 7453367402570055188518) (lf 4765294601) (lf 4765294601)) (lf 16577798361)) (node (node (lf 14161240211) (lf 8634058103580927934504) (lf 14161240211) (lf 14161240211)) (node (lf 1417261) (lf 8781559983183671934988) (lf 1417261) (lf 1417261)) (node (lf 51132995625029) (lf 8191246185913173721150) (lf 51132995625029) (lf 51132995625029)) (lf 3211559)) (node (node (lf 119307817394327) (lf 13691732026) (lf 119307817394327) (lf 119307817394327)) (node (lf 12550824099) (lf 8781397859094644441110) (lf 12550824099) (lf 12550824099)) (lf 122060489179290) (lf 3539307)) (node (node (lf 14966595743) (lf 7010456377123196321800) (lf 14966595743) (lf 14966595743)) (node (lf 499757) (lf 7305703374689027883040) (lf 499757) (lf 499757)) (lf 15638233256) (lf 12214951990))) (node (node (node (lf 1206980094170578948) (lf 6863008536317934354460) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 2751782921) (lf 6125012663782550487052) (lf 2751782921) (lf 2751782921)) (node (lf 1486246156182241290) (lf 7969786166841337839658) (lf 1486246156182241290) (lf 1486246156182241290)) (lf 3227907)) (node (node (lf 117110136283283) (lf 116559775957036) (lf 117110136283283) (lf 117110136283283)) (node (lf 96768634470540) (lf 6125039689778361270292) (lf 96768634470540) (lf 96768634470540)) (node (lf 1761367) (lf 8781623064364780814404) (lf 1761367) (lf 1761367)) (lf 3522869)) (node (node (lf 85232590831888008332066826) (lf 117661971955796) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4228309031) (lf 8191246163922941165590) (lf 4228309031) (lf 4228309031)) (lf 122609909481630) (lf 3375485)) (node (node (lf 88521290481808) (lf 7969732104954111623176) (lf 88521290481808) (lf 88521290481808)) (node (lf 105015844126878) (lf 7453376406470775062560) (lf 105015844126878) (lf 105015844126878)) (lf 129207784521898) (lf 15301927012)))) (node (node (node (node (lf 1204359) (lf 7822194189957278826520) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 7305766411889671651336) (lf 29140078370853) (lf 29140078370853)) (node (lf 15235375299) (lf 7010555471708161441828) (lf 15235375299) (lf 15235375299)) (lf 974947)) (node (node (lf 1433739) (lf 7895981175048344272936) (lf 1433739) (lf 1433739)) (node (lf 128104447385737) (lf 8560027917512914272268) (lf 128104447385737) (lf 128104447385737)) (node (lf 112713499443340) (lf 7453340386469849055280) (lf 112713499443340) (lf 112713499443340)) (lf 3178773)) (node (node (lf 118209782161559) (lf 963869283149594676) (lf 118209782161559) (lf 118209782161559)) (node (lf 16040452267) (lf 7969849205141493235732) (lf 16040452267) (lf 16040452267)) (lf 122609976533143) (lf 3391829)) (node (node (lf 15944730714125) (lf 855766400424722454) (lf 15944730714125) (lf 15944730714125)) (node (lf 450585) (lf 7453250302382673575962) (lf 450585) (lf 450585)) (lf 125909316706469) (lf 10200743947))) (node (node (node (lf 2483200005) (lf 117657945423896) (lf 2483200005) (lf 2483200005)) (node (lf 125906229502117) (lf 8191327221019652587528) (lf 125906229502117) (lf 125906229502117)) (node (lf 6912794691) (lf 7453250308979743342630) (lf 6912794691) (lf 6912794691)) (lf 2023543)) (node (node (lf 1204243) (lf 13691584552) (lf 1204243) (lf 1204243)) (node (lf 129204361732267) (lf 7231979437793722482700) (lf 129204361732267) (lf 129204361732267)) (node (lf 14430150867) (lf 8560262124484747264048) (lf 14430150867) (lf 14430150867)) (lf 3326235)) (node (node (lf 2214797333) (lf 116560447045686) (lf 2214797333) (lf 2214797333)) (node (lf 97318323159184) (lf 8191075027137100775446) (lf 97318323159184) (lf 97318323159184)) (lf 119311374647448) (lf 3424613)) (node (node (lf 2214846487) (lf 7453151213295266594824) (lf 2214846487) (lf 2214846487)) (node (lf 105015911211163) (lf 7453223284083444187168) (lf 105015911211163) (lf 105015911211163)) (lf 108203214782563847118569510) (lf 810742494416699403))) (node (node (node (lf 92369178402950) (lf 6862963500321660567580) (lf 92369178402950) (lf 92369178402950)) (node (lf 6715398561535624495238) (lf 7969660049559096819724) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7047159879) (lf 8191246172719034187814) (lf 7047159879) (lf 7047159879)) (lf 761917)) (node (node (lf 29139004497941) (lf 1053934678895804456) (lf 29139004497941) (lf 29139004497941)) (node (lf 24741897609229) (lf 6051207677487115059220) (lf 24741897609229) (lf 24741897609229)) (node (lf 102762974726248130400632852) (lf 8191264200311683235902) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3162411)) (node (node (lf 119307280490633) (lf 125356808634426) (lf 119307280490633) (lf 119307280490633)) (node (lf 3557187621) (lf 7453277321781414592534) (lf 3557187621) (lf 3557187621)) (lf 6241869853) (lf 3441009)) (node (node (lf 12819095703) (lf 6493974564656153624584) (lf 12819095703) (lf 12819095703)) (node (lf 1564735) (lf 8781442900588476366880) (lf 1564735) (lf 1564735)) (lf 61030076604459) (lf 1671303))) (node (node (node (lf 112711552868493) (lf 7822257242551085383708) (lf 112711552868493) (lf 112711552868493)) (node (lf 26940786647049) (lf 7305604284502109274124) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410416455883) (lf 7453340383171314171946) (lf 120410416455883) (lf 120410416455883)) (lf 3178761)) (node (node (lf 117110136348821) (lf 11543560236) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288719403) (lf 7305631310497920057364) (lf 3288719403) (lf 3288719403)) (node (lf 48934106488855) (lf 8560262136579375169606) (lf 48934106488855) (lf 48934106488855)) (lf 3473723)) (node (node (lf 120407194837147) (lf 128657088397396) (lf 120407194837147) (lf 120407194837147)) (node (lf 7986405399) (lf 8191327228716233981974) (lf 7986405399) (lf 7986405399)) (lf 7181475939) (lf 3473789)) (node (node (lf 2885984291) (lf 7010510420318724866056) (lf 2885984291) (lf 2885984291)) (node (lf 516145) (lf 8191264183819008819232) (lf 516145) (lf 516145)) (lf 909419) (lf 1106022)))) (node (node (node (node (lf 1335435) (lf 8043591147639215128600) (lf 1335435) (lf 1335435)) (node (lf 55528357404677) (lf 8560145008904202862600) (lf 55528357404677) (lf 55528357404677)) (node (lf 6778691653) (lf 7969786163542802956324) (lf 6778691653) (lf 6778691653)) (lf 679987)) (node (node (lf 1695879) (lf 8043591156435308150824) (lf 1695879) (lf 1695879)) (node (lf 1044928033423917192) (lf 7010528436916257636364) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13893198023) (lf 8781505959779352690736) (lf 13893198023) (lf 13893198023)) (lf 3293461)) (node (node (lf 7895918115861830975622) (lf 12080431156) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1450033) (lf 8191327227616722354196) (lf 1450033) (lf 1450033)) (lf 9076798002144061571222) (lf 3359063)) (node (node (lf 85837127663781805736230924) (lf 999895882152001584) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 335897) (lf 7453340374375221149722) (lf 335897) (lf 335897)) (lf 1044961022799544484) (lf 954848892238331932))) (node (node (node (lf 319495) (lf 10201382936) (lf 319495) (lf 319495)) (node (lf 1026919682631049378) (lf 8781695088973470040072) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 963883583311200390) (lf 8560081975002093977638) (lf 963883583311200390) (lf 963883583311200390)) (lf 7986798679)) (node (node (lf 10134659219) (lf 116559507521576) (lf 10134659219) (lf 10134659219)) (node (lf 102816082649251) (lf 8191210129628363997196) (lf 102816082649251) (lf 102816082649251)) (node (lf 14698602707) (lf 7305793463174249873470) (lf 14698602707) (lf 14698602707)) (lf 3178785)) (node (node (lf 5972893717) (lf 8412679167994082541622) (lf 5972893717) (lf 5972893717)) (node (lf 3959873587) (lf 7453223278585886048278) (lf 3959873587) (lf 3959873587)) (lf 12765570287955625001034) (lf 3359079)) (node (node (lf 4228112411) (lf 7010438362724686807048) (lf 4228112411) (lf 4228112411)) (node (lf 104466155389082) (lf 7010510433512864399392) (lf 104466155389082) (lf 104466155389082)) (lf 57731273498665) (lf 112162266767412))) (node (node (node (lf 352267) (lf 774704904660156444) (lf 352267) (lf 352267)) (node (lf 819750800901554310) (lf 6051207673089068548108) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 860229) (lf 8560199068592405823526) (lf 860229) (lf 860229)) (lf 7449862207)) (node (node (lf 83417800140907063963435012) (lf 98967589650476) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11068316686594672508940) (lf 7969669061156398088212) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 119311307530437) (lf 8560262132181328658494) (lf 119311307530437) (lf 119311307530437)) (lf 3309867)) (node (node (lf 972861642219094152) (lf 1053958874728317012) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 99517816152213) (lf 7453340372176197894166) (lf 99517816152213) (lf 99517816152213)) (lf 6376054815) (lf 3359091)) (node (node (lf 2214830105) (lf 7453205256490795139080) (lf 2214830105) (lf 2214830105)) (node (lf 516151) (lf 7969849211738563002400) (lf 516151) (lf 516151)) (lf 1630361895557480490) (lf 14228185172))) (node (node (node (lf 918828891648401546) (lf 7896161312436369653788) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3288670217) (lf 8781343810401557757964) (lf 3288670217) (lf 3288670217)) (node (lf 129207314784459) (lf 8781505956480817807402) (lf 129207314784459) (lf 129207314784459)) (lf 3293449)) (node (node (lf 954862087519248530) (lf 100067638165556) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3154468903) (lf 7305649324896429572116) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215151126) (lf 8781695123058330501190) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3375425)) (node (node (lf 120407194820755) (lf 14362132566) (lf 120407194820755) (lf 120407194820755)) (node (lf 100617327796375) (lf 6125039693076896153626) (lf 100617327796375) (lf 100617327796375)) (lf 15369789635) (lf 3383707)) (node (node (lf 6644129827) (lf 7969741112153366380552) (lf 6644129827) (lf 6644129827)) (node (lf 401441) (lf 8781623044573571514400) (lf 401441) (lf 401441)) (lf 16040935598) (lf 15704342539))))) (node (node (node (node (node (lf 286725) (lf 702645111598841880) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 7231916385199915925512) (lf 11476983971) (lf 11476983971)) (node (lf 13624713411) (lf 8191102056431446442020) (lf 13624713411) (lf 13624713411)) (lf 909417)) (node (node (lf 1215997190170820614) (lf 119857237147676) (lf 1215997190170820614) (lf 1215997190170820614)) (node (lf 92919941079177) (lf 7305631306099873546252) (lf 92919941079177) (lf 92919941079177)) (node (lf 8634004080183119200394) (lf 7969903260431649685546) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3293453)) (node (node (lf 84023517438318590189256710) (lf 981896881033134132) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7449600047) (lf 7453232284685629177876) (lf 7449600047) (lf 7449600047)) (lf 122610110881991) (lf 3227975)) (node (node (lf 8043618172539944263818) (lf 128657491050586) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1107989974220161190) (lf 7453205266386399789082) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1876069) (lf 3539327))) (node (node (node (lf 873787397950750854) (lf 100065759117336) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 125905424130211) (lf 7969885227341442498568) (lf 125905424130211) (lf 125905424130211)) (node (lf 125908377247941) (lf 7453340379872779288612) (lf 125908377247941) (lf 125908377247941)) (lf 1859795)) (node (node (lf 9731940489) (lf 100066832859176) (lf 9731940489) (lf 9731940489)) (node (lf 58827831877675) (lf 8560054939110678544396) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040845519) (lf 7969885249331675054128) (lf 16040845519) (lf 16040845519)) (lf 3293463)) (node (node (lf 18143619768341) (lf 102266795671606) (lf 18143619768341) (lf 18143619768341)) (node (lf 97318524526761) (lf 7453178242589612261398) (lf 97318524526761) (lf 97318524526761)) (lf 5973401685) (lf 3490139)) (node (node (lf 720662262378037388) (lf 5682227753418909384712) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 32439015923739) (lf 7969885237237047148570) (lf 32439015923739) (lf 32439015923739)) (lf 61029942616103) (lf 774711504212951080))) (node (node (node (lf 1630343) (lf 6862945485923151052828) (lf 1630343) (lf 1630343)) (node (lf 88859811084653856798556166) (lf 6124985642184786214924) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 581701) (lf 8191210143922015158310) (lf 581701) (lf 581701)) (lf 16577650871)) (node (node (lf 12013723795) (lf 119858042454056) (lf 12013723795) (lf 12013723795)) (node (lf 8633913991695816810634) (lf 8781541968785162420236) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8043744303020015894674) (lf 8781532989073698357310) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3227941)) (node (node (lf 84122774184073) (lf 128655075131446) (lf 84122774184073) (lf 84122774184073)) (node (lf 12550856883) (lf 7453232285785140805654) (lf 12550856883) (lf 12550856883)) (lf 120410684874907) (lf 3391851)) (node (node (lf 10805829787) (lf 8191029983444245594120) (lf 10805829787) (lf 10805829787)) (node (lf 4094124077) (lf 7453250305681208459296) (lf 4094124077) (lf 4094124077)) (lf 7047258153) (lf 963870384875814966))) (node (node (node (lf 1663115) (lf 98966515908636) (lf 1663115) (lf 1663115)) (node (lf 3288670247) (lf 7453160222693544607756) (lf 3288670247) (lf 3288670247)) (node (lf 729097) (lf 7010555475006696325162) (lf 729097) (lf 729097)) (lf 3162371)) (node (node (lf 117108257235091) (lf 837764095536480300) (lf 117108257235091) (lf 117108257235091)) (node (lf 97318390243469) (lf 7453178241490100633620) (lf 97318390243469) (lf 97318390243469)) (node (lf 972894631594852500) (lf 8781541999571487998020) (lf 972894631594852500) (lf 972894631594852500)) (lf 3506477)) (node (node (lf 50031738724379) (lf 15705145450) (lf 50031738724379) (lf 50031738724379)) (node (lf 1499191) (lf 7305793441184017317910) (lf 1499191) (lf 1499191)) (lf 1004422578034032798) (lf 3449251)) (node (node (lf 725166411895472272) (lf 6272631650169745866760) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 860289795624386718) (lf 7453367399271520305184) (lf 860289795624386718) (lf 860289795624386718)) (lf 130857656139978) (lf 14630469643)))) (node (node (node (node (lf 548899) (lf 92369177608216) (lf 548899) (lf 548899)) (node (lf 15235113123) (lf 8560081958509419560968) (lf 15235113123) (lf 15235113123)) (node (lf 14161600707) (lf 7453250307880231714852) (lf 14161600707) (lf 14161600707)) (lf 202317522337840)) (node (node (lf 1433745) (lf 1053928081826037788) (lf 1433745) (lf 1433745)) (node (lf 128104447402121) (lf 7305649320498383061004) (lf 128104447402121) (lf 128104447402121)) (node (lf 112713566560397) (lf 8191327239711350259754) (lf 112713566560397) (lf 112713566560397)) (lf 3260687)) (node (node (lf 100615582834835) (lf 954862083894837300) (lf 100615582834835) (lf 100615582834835)) (node (lf 16040468655) (lf 7969786154746709934100) (lf 16040468655) (lf 16040468655)) (lf 135804250415255) (lf 3293515)) (node (node (lf 18143888236565) (lf 1053967664244637796) (lf 18143888236565) (lf 18143888236565)) (node (lf 450613) (lf 7453232287984164061210) (lf 450613) (lf 450613)) (lf 13134604255219358924836) (lf 819738698689216523))) (node (node (node (lf 4630585349) (lf 116558433779736) (lf 4630585349) (lf 4630585349)) (node (lf 99517413531813) (lf 7969903241739952013320) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026937276964839618) (lf 8191327236412815376420) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 958565)) (node (node (lf 11879456905) (lf 102265856147496) (lf 11879456905) (lf 11879456905)) (node (lf 90068884532267569981440010) (lf 7453277316283856453644) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5704933443) (lf 8191264192615101841456) (lf 5704933443) (lf 5704933443)) (lf 3244315)) (node (node (lf 2214797335) (lf 13691699254) (lf 2214797335) (lf 2214797335)) (node (lf 797232803100295312) (lf 7305631311597431685142) (lf 797232803100295312) (lf 797232803100295312)) (lf 119311441764505) (lf 3514795)) (node (node (lf 87971467526284) (lf 5682263782215928414216) (lf 87971467526284) (lf 87971467526284)) (node (lf 11584825526706189451290) (lf 8560262112390119358490) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 61029808136231) (lf 11274616843))) (node (node (node (lf 756688309946753158) (lf 92369446043676) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 100616656707747) (lf 7231790286609372577804) (lf 100616656707747) (lf 100616656707747)) (node (lf 729159) (lf 8560172046994641551398) (lf 729159) (lf 729159)) (lf 1908953)) (node (node (lf 7748434236364146507923) (lf 125355600674856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 26941055131685) (lf 8781623033578455236620) (lf 26941055131685) (lf 26941055131685)) (node (lf 51133264076821) (lf 8560181067388035842110) (lf 51133264076821) (lf 51133264076821)) (lf 3227943)) (node (node (lf 119307280507017) (lf 116560715481146) (lf 119307280507017) (lf 119307280507017)) (node (lf 12550824083) (lf 6494019608349008805910) (lf 12550824083) (lf 12550824083)) (lf 120410617757850) (lf 3285391)) (node (node (lf 10671579287) (lf 7453178234893030866952) (lf 10671579287) (lf 10671579287)) (node (lf 499741) (lf 7453277327278972731424) (lf 499741) (lf 499741)) (lf 1925227) (lf 963872580610506763))) (node (node (node (lf 1206988890263601156) (lf 7822239228152575868956) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 7046766631) (lf 6272586616372495335436) (lf 7046766631) (lf 7046766631)) (node (lf 1486246157188947978) (lf 8560081977201117233194) (lf 1486246157188947978) (lf 1486246157188947978)) (lf 3252619)) (node (node (lf 99516339658901) (lf 117659287601196) (lf 99516339658901) (lf 99516339658901)) (node (lf 95119165653132) (lf 6493974571253223391252) (lf 95119165653132) (lf 95119165653132)) (node (lf 48934106587159) (lf 8781695121958818873412) (lf 48934106587159) (lf 48934106587159)) (lf 3277113)) (node (node (lf 85232590957989897410068490) (lf 119860995244116) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4228309015) (lf 8560181045397803286550) (lf 4228309015) (lf 4228309015)) (lf 1004422578034032798) (lf 3391869)) (node (node (lf 88521156264080) (lf 8191093033839028895752) (lf 88521156264080) (lf 88521156264080)) (node (lf 105015575691422) (lf 7969885240535582031904) (lf 105015575691422) (lf 105015575691422)) (lf 1071985919098699946) (lf 15301640203)))) (node (node (node (node (lf 1335431) (lf 94568200896536) (lf 1335431) (lf 1335431)) (node (lf 55528357437477) (lf 7453340364479616499720) (lf 55528357437477) (lf 55528357437477)) (node (lf 8338874188302428700867) (lf 7231916400593078714404) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 974899)) (node (node (lf 1695883) (lf 8043555127638289121320) (lf 1695883) (lf 1695883)) (node (lf 128104984289417) (lf 7453232280287582666764) (lf 128104984289417) (lf 128104984289417)) (node (lf 13758972044) (lf 7969849220534656024624) (lf 13758972044) (lf 13758972044)) (lf 3195157)) (node (node (lf 118209782145171) (lf 119858847760436) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819226791) (lf 7305793440084505690132) (lf 12819226791) (lf 12819226791)) (lf 135804653068439) (lf 3424597)) (node (node (lf 51129237069837) (lf 855775196517744678) (lf 51129237069837) (lf 51129237069837)) (node (lf 3691323417) (lf 7010555466210603302938) (lf 3691323417) (lf 3691323417)) (lf 128108474179749) (lf 10201686040))) (node (node (node (lf 4630683653) (lf 119856968712216) (lf 4630683653) (lf 4630683653)) (node (lf 810742502202319010) (lf 8560262102494514708488) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 6912925767) (lf 7010555472807673069606) (lf 6912925767) (lf 6912925767)) (lf 974951)) (node (node (lf 1543675923) (lf 1026932876501614632) (lf 1543675923) (lf 1543675923)) (node (lf 102815948431523) (lf 7305766414088694906892) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698586323) (lf 8781623053369664536624) (lf 14698586323) (lf 14698586323)) (lf 3391773)) (node (node (lf 48930482233365) (lf 8412670160794827784246) (lf 48930482233365) (lf 48930482233365)) (node (lf 1466419) (lf 8560009908611962896406) (lf 1466419) (lf 1466419)) (lf 1794139) (lf 3457381)) (node (node (lf 4228128799) (lf 7969660047360073564168) (lf 4228128799) (lf 4228128799)) (node (lf 102816351084699) (lf 7969732118148251156512) (lf 102816351084699) (lf 102816351084699)) (lf 1908841) (lf 819749693805658123))) (node (node (node (lf 1138699) (lf 7822194192156302082076) (lf 1138699) (lf 1138699)) (node (lf 783718705347707014) (lf 8191020978444014092300) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5973270537) (lf 8560181054193896308774) (lf 5973270537) (lf 5973270537)) (lf 208914994659388)) (node (node (lf 46731190542357) (lf 6862999537914772619308) (lf 46731190542357) (lf 46731190542357)) (node (lf 26941055082509) (lf 7010438369321756573716) (lf 26941055082509) (lf 26941055082509)) (node (lf 102762974708232082422267924) (lf 8560199081786545356862) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3195179)) (node (node (lf 119307817394313) (lf 12483084346) (lf 119307817394313) (lf 119307817394313)) (node (lf 3557187605) (lf 7969786155846221561878) (lf 3557187605) (lf 3557187605)) (lf 6241820701) (lf 3457393)) (node (node (lf 14966579351) (lf 7010483398720960593928) (lf 14966579351) (lf 14966579351)) (node (lf 4228341815) (lf 7231979448788838760480) (lf 4228341815) (lf 4228341815)) (lf 1630363545429098570) (lf 1671179))) (node (node (node (lf 112711552966797) (lf 7896044218846057807900) (lf 112711552966797) (lf 112711552966797)) (node (lf 2751766537) (lf 7453178237092054122508) (lf 2751766537) (lf 2751766537)) (node (lf 129206509478091) (lf 7969849217236121141290) (lf 129206509478091) (lf 129206509478091)) (lf 3211529)) (node (node (lf 810733705035423890) (lf 128654404042796) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 3288719399) (lf 7453205263087864905748) (lf 3288719399) (lf 3288719399)) (node (lf 47834326425623) (lf 8781623065464292442182) (lf 47834326425623) (lf 47834326425623)) (lf 3506491)) (node (node (lf 102814874558611) (lf 1053958868151615572) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638307581975) (lf 8560262110191096102934) (lf 34638307581975) (lf 34638307581975)) (lf 7181492323) (lf 3506557)) (node (node (lf 2886000675) (lf 7231871349203642138632) (lf 2886000675) (lf 2886000675)) (node (lf 516129) (lf 8781559994178788212768) (lf 516129) (lf 516129)) (lf 909415) (lf 835595)))) (node (node (node (node (lf 1597579) (lf 98966247473176) (lf 1597579) (lf 1597579)) (node (lf 88253503491431971867082756) (lf 8781505937789120135176) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5704818693) (lf 8191147092427720228900) (lf 5704818693) (lf 5704818693)) (lf 13651122103079349665842)) (node (node (lf 1433759) (lf 98967321215016) (lf 1433759) (lf 1433759)) (node (lf 1044931881915957384) (lf 7305676342096147333132) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 14966972619) (lf 7305793455477668479024) (lf 14966972619) (lf 14966972619)) (lf 3162391)) (node (node (lf 7896026202252887867526) (lf 128654940913716) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3288703017) (lf 8781650059574266019860) (lf 3288703017) (lf 3288703017)) (lf 9076770979996205891734) (lf 3424599)) (node (node (lf 88521223397525) (lf 909831586185822270) (lf 88521223397525) (lf 88521223397525)) (node (lf 1405152774043533336) (lf 7969849208440028119066) (lf 1405152774043533336) (lf 1405152774043533336)) (lf 125909249589412) (lf 10469212171))) (node (node (node (lf 581639) (lf 128653061865496) (lf 581639) (lf 581639)) (node (lf 1026919682631073957) (lf 5534689831825006821388) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 113263053914246) (lf 7231979452087373643814) (lf 113263053914246) (lf 113263053914246)) (lf 7986798647)) (node (node (lf 10403094675) (lf 8634031081983163662376) (lf 10403094675) (lf 10403094675)) (node (lf 129205167055019) (lf 7453367388276404027404) (lf 129205167055019) (lf 129205167055019)) (node (lf 14430134467) (lf 7453367415764194721854) (lf 14430134467) (lf 14430134467)) (lf 3211553)) (node (node (lf 2214797321) (lf 963870382661222454) (lf 2214797321) (lf 2214797321)) (node (lf 12282405043) (lf 8191093041535610290198) (lf 12282405043) (lf 12282405043)) (lf 12765570287955625000986) (lf 3408231)) (node (node (lf 6375596059) (lf 7231799291609604079624) (lf 6375596059) (lf 6375596059)) (node (lf 102816283967642) (lf 7305658338692754096160) (lf 102816283967642) (lf 102816283967642)) (lf 860263) (lf 954862086377865268))) (node (node (node (lf 614411) (lf 8633850931400998748188) (lf 614411) (lf 614411)) (node (lf 1384489) (lf 6272568601973985820684) (lf 1384489) (lf 1384489)) (node (lf 565257) (lf 8781559997477323096102) (lf 565257) (lf 565257)) (lf 210014640652382)) (node (node (lf 83418980732527781374738436) (lf 8412526040109193527340) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11068316684945203691532) (lf 6125012668180596998164) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 117112149942421) (lf 8781623061066245931070) (lf 117112149942421) (lf 117112149942421)) (lf 3375405)) (node (node (lf 972865490711134344) (lf 14362968150) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12148162724) (lf 7969849206241004863510) (lf 12148162724) (lf 12148162724)) (lf 1576312102422495262) (lf 3391859)) (node (node (lf 1297054836638056472) (lf 7969714090555602108424) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 516127) (lf 8191210140623480274976) (lf 516127) (lf 516127)) (lf 131407411962059) (lf 14228217940))) (node (node (node (lf 918828892453707914) (lf 8043735265026314502172) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 7046832169) (lf 6125039685380314759180) (lf 7046832169) (lf 7046832169)) (node (lf 120410416439491) (lf 7453367404769078444074) (lf 120410416439491) (lf 120410416439491)) (lf 3178765)) (node (node (lf 954862087519273109) (lf 8043618184630142189620) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 4228243499) (lf 7453223277486374420500) (lf 4228243499) (lf 4228243499)) (node (lf 103367511405016791359471638) (lf 8781623067663315697738) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3408193)) (node (node (lf 120409073901723) (lf 128657222615126) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015642742935) (lf 6493974574551758274586) (lf 105015642742935) (lf 105015642742935)) (lf 15369789603) (lf 3408255)) (node (node (lf 11208532131) (lf 8191102041038283653128) (lf 11208532131) (lf 11208532131)) (node (lf 1441185969645944864) (lf 8560289137286418513952) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 131407344681134) (lf 15704612970))))) (node (node (node (node (node (lf 155659) (lf 6346436649659320827928) (lf 155659) (lf 155659)) (node (lf 12013854883) (lf 7305703361494888349704) (lf 12013854883) (lf 12013854883)) (node (lf 14161584323) (lf 8560036937906308562980) (lf 14161584323) (lf 14161584323)) (lf 7449944113)) (node (node (lf 1187979) (lf 125354795368476) (lf 1187979) (lf 1187979)) (node (lf 128104447402149) (lf 7453205258689818394636) (lf 128104447402149) (lf 128104447402149)) (node (lf 8634058124478226456714) (lf 8191264189316566958122) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3162383)) (node (node (lf 84023517546404981246148614) (lf 13691682868) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11879702699) (lf 7453250299084138692628) (lf 11879702699) (lf 11879702699)) (lf 122610110881943) (lf 3293511)) (node (node (lf 8043618171440365453450) (lf 15301656676) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1107989974220161174) (lf 7969714100451206758426) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 13134604255219359170628) (lf 702645114081869848))) (node (node (node (lf 872488965) (lf 8633895965198249279512) (lf 872488965) (lf 872488965)) (node (lf 99517413499043) (lf 8191246156226359771144) (lf 99517413499043) (lf 99517413499043)) (node (lf 116561924366530) (lf 7969849213937586257956) (lf 116561924366530) (lf 116561924366530)) (lf 1859763)) (node (node (lf 10805715085) (lf 8633895973994342301736) (lf 10805715085) (lf 10805715085)) (node (lf 90068884478223274941366282) (lf 8781415867995595816972) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728595) (lf 8191246178216592326704) (lf 1728595) (lf 1728595)) (lf 3326231)) (node (node (lf 1677910037) (lf 8412553067204515938358) (lf 1677910037) (lf 1677910037)) (node (lf 97318390276241) (lf 8559982887014198624278) (lf 97318390276241) (lf 97318390276241)) (lf 5973401625) (lf 3539291)) (node (node (lf 87971467575444) (lf 5903588682303826657288) (lf 87971467575444) (lf 87971467575444)) (node (lf 11584834534455804051498) (lf 7969903251635556663322) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 65427989127207) (lf 810740301231980584))) (node (node (node (lf 2751668233) (lf 918826693429624860) (lf 2751668233) (lf 2751668233)) (node (lf 88859811120682653817520134) (lf 6272559594774731063308) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973270597) (lf 8560145025396877279270) (lf 5973270597) (lf 5973270597)) (lf 2023657)) (node (node (lf 14161207443) (lf 8412697174696010661928) (lf 14161207443) (lf 14161207443)) (node (lf 8633913990596238000266) (lf 7969903243938975268876) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1744981) (lf 7453376422963449479230) (lf 1744981) (lf 1744981)) (lf 3309861)) (node (node (lf 119307280507029) (lf 1026920777444524086) (lf 119307280507029) (lf 119307280507029)) (node (lf 12282388643) (lf 7969741119849947774998) (lf 12282388643) (lf 12282388643)) (lf 122060489244874) (lf 3441003)) (node (node (lf 10805829783) (lf 8559964864919107715080) (lf 10805829783) (lf 10805829783)) (node (lf 4094124061) (lf 8781415878990712094752) (lf 4094124061) (lf 4094124061)) (lf 860201) (lf 12214919222))) (node (node (node (lf 1155085) (lf 810733701679185948) (lf 1155085) (lf 1155085)) (node (lf 26940786663433) (lf 7969669056758351577100) (lf 26940786663433) (lf 26940786663433)) (node (lf 860169) (lf 7305703380186586021930) (lf 860169) (lf 860169)) (lf 3187075)) (node (node (lf 99516339626131) (lf 8633913990591875072044) (lf 99516339626131) (lf 99516339626131)) (node (lf 792728653582860428) (lf 7969687075554907602964) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 117112082825364) (lf 8560199085085080240196) (lf 117112082825364) (lf 117112082825364)) (lf 3522861)) (node (node (lf 50031738740763) (lf 125358016610404) (lf 50031738740763) (lf 50031738740763)) (node (lf 3691405351) (lf 8560172038198548529174) (lf 3691405351) (lf 3691405351)) (lf 122610177982622) (lf 3187075)) (node (node (lf 88521290514584) (lf 6493992579054663139336) (lf 88521290514584) (lf 88521290514584)) (node (lf 105015844192430) (lf 7969876233336327274528) (lf 105015844192430) (lf 105015844192430)) (lf 130857656139946) (lf 14630871130)))) (node (node (node (node (lf 77978150488493595035746308) (lf 756688307127386136) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 8781442887394336833544) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235342531) (lf 7969759141945038684196) (lf 15235342531) (lf 15235342531)) (lf 974965)) (node (node (lf 1695889) (lf 6641602578033813061672) (lf 1695889) (lf 1695889)) (node (lf 97318121808009) (lf 7453223273088327909388) (lf 97318121808009) (lf 97318121808009)) (node (lf 13758972100) (lf 7231979457584931782704) (lf 13758972100) (lf 13758972100)) (lf 3293455)) (node (node (lf 100615985504407) (lf 117659824472116) (lf 100615985504407) (lf 100615985504407)) (node (lf 11745452199) (lf 7231979442191768993812) (lf 11745452199) (lf 11745452199)) (lf 122609976631495) (lf 3342667)) (node (node (lf 18143888236557) (lf 909801899371872264) (lf 18143888236557) (lf 18143888236557)) (node (lf 3691421737) (lf 7969741122048971030554) (lf 3691421737) (lf 3691421737)) (lf 128108474425541) (lf 954846693215076376))) (node (node (node (lf 1409392645) (lf 954846690732048408) (lf 1409392645) (lf 1409392645)) (node (lf 125905692598437) (lf 8191264170624869285896) (lf 125905692598437) (lf 125905692598437)) (node (lf 125358554316997) (lf 8781623046772594769956) (lf 125358554316997) (lf 125358554316997)) (lf 958549)) (node (node (lf 11879587985) (lf 954875282463555624) (lf 11879587985) (lf 11879587985)) (node (lf 96218878664867) (lf 7969786150348663422988) (lf 96218878664867) (lf 96218878664867)) (node (lf 6107619411) (lf 8560199074089963962416) (lf 6107619411) (lf 6107619411)) (lf 3277083)) (node (node (lf 1677910025) (lf 1026932877441138742) (lf 1677910025) (lf 1677910025)) (node (lf 97318457409680) (lf 7453205264187376533526) (lf 97318457409680) (lf 97318457409680)) (lf 14564384921) (lf 3375461)) (node (node (lf 1302559) (lf 5903624711100845686792) (lf 1302559) (lf 1302559)) (node (lf 105015911276715) (lf 6493992592248802672672) (lf 105015911276715) (lf 105015911276715)) (lf 108203214782563847118798918) (lf 11275427880))) (node (node (node (lf 83572548509830) (lf 8633832917002489233436) (lf 83572548509830) (lf 83572548509830)) (node (lf 100617059377319) (lf 7305577262904345001996) (lf 100617059377319) (lf 100617059377319)) (node (lf 860231) (lf 7453376409769309945894) (lf 860231) (lf 860231)) (lf 16510681304)) (node (node (lf 1220629) (lf 11275124776) (lf 1220629) (lf 1220629)) (node (lf 33538393350187) (lf 8781650055176219508748) (lf 33538393350187) (lf 33538393350187)) (node (lf 48933972254741) (lf 8781541996272953114686) (lf 48933972254741) (lf 48933972254741)) (lf 3260711)) (node (node (lf 88520954912905) (lf 117660227125306) (lf 88520954912905) (lf 88520954912905)) (node (lf 6863008549520194945170) (lf 7453250300183650320406) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 999919527894007962) (lf 3375473)) (node (node (lf 12819095707) (lf 7969687068957837836296) (lf 12819095707) (lf 12819095707)) (node (lf 4094074925) (lf 7969786161343779700768) (lf 4094074925) (lf 4094074925)) (lf 61030076801099) (lf 12483387450))) (node (node (node (lf 95118293082253) (lf 100066027552796) (lf 95118293082253) (lf 95118293082253)) (node (lf 57727112241161) (lf 7010456379322219577356) (lf 57727112241161) (lf 57727112241161)) (node (lf 12175328519691862294538) (lf 8781442906086034505770) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 3318163)) (node (node (lf 117108525703317) (lf 119858310889516) (lf 117108525703317) (lf 117108525703317)) (node (lf 96768634421388) (lf 7010483405318030360596) (lf 96768634421388) (lf 96768634421388)) (node (lf 52232775721031) (lf 7969903275824812474438) (lf 52232775721031) (lf 52232775721031)) (lf 3359035)) (node (node (lf 87421711769747) (lf 125358553464916) (lf 87421711769747) (lf 87421711769747)) (node (lf 3691307031) (lf 7969903249436533407766) (lf 3691307031) (lf 3691307031)) (lf 1859683) (lf 3416479)) (node (node (lf 1335331) (lf 8560027915313891016712) (lf 1335331) (lf 1335331)) (node (lf 860289795624386718) (lf 8560181050895361425440) (lf 860289795624386718) (lf 860289795624386718)) (lf 1957999) (lf 15301959780)))) (node (node (node (node (lf 1597575) (lf 6715425574329711493144) (lf 1597575) (lf 1597575)) (node (lf 55528894308389) (lf 7969849198544423469064) (lf 55528894308389) (lf 55528894308389)) (node (lf 1613893) (lf 7305703376888051138596) (lf 1613893) (lf 1613893)) (lf 811091)) (node (node (lf 1302663) (lf 94569274638376) (lf 1302663) (lf 1302663)) (node (lf 792726454291169416) (lf 7969741114352389636108) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 112713499443340) (lf 8191210149419573297200) (lf 112713499443340) (lf 112713499443340)) (lf 3227925)) (node (node (lf 118209782210711) (lf 981883681659109428) (lf 118209782210711) (lf 118209782210711)) (node (lf 16040452263) (lf 7969885233938512265236) (lf 16040452263) (lf 16040452263)) (lf 9076798002144061571270) (lf 3473749)) (node (node (lf 18143888187405) (lf 909818392046288934) (lf 18143888187405) (lf 18143888187405)) (node (lf 434217) (lf 7453277323980437848090) (lf 434217) (lf 434217)) (lf 127558718603460) (lf 1026904287253135384))) (node (node (node (lf 73735) (lf 8634058094784834912280) (lf 73735) (lf 73735)) (node (lf 1026915284316102818) (lf 8781623031379431981064) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 12027736550504384708614) (lf 7453277330577507614758) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 974935)) (node (node (lf 1812111379) (lf 7896161319033439420456) (lf 1812111379) (lf 1812111379)) (node (lf 129204227498147) (lf 7453340366678639755276) (lf 129204227498147) (lf 129204227498147)) (node (lf 14295916739) (lf 8560289146082511536176) (lf 14295916739) (lf 14295916739)) (lf 3490077)) (node (node (lf 1677893641) (lf 954863183406465078) (lf 1677893641) (lf 1677893641)) (node (lf 3691421747) (lf 6272631657866327261206) (lf 3691421747) (lf 3691421747)) (lf 52233044189259) (lf 3506533)) (node (node (lf 6375612447) (lf 5903633718300100444168) (lf 6375612447) (lf 6375612447)) (node (lf 104466155454634) (lf 8560027928508030550048) (lf 104466155454634) (lf 104466155454634)) (lf 7047274597) (lf 11543830572))) (node (node (node (lf 106507) (lf 94568469331996) (lf 106507) (lf 106507)) (node (lf 819747502366670982) (lf 8559955859918876213260) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 7047012361) (lf 7969903258232626429990) (lf 7047012361) (lf 7047012361)) (lf 7986864223)) (node (node (lf 46732801155093) (lf 7822230229749414133804) (lf 46732801155093) (lf 46732801155093)) (node (lf 33538393350157) (lf 7305586274501646270484) (lf 33538393350157) (lf 33538393350157)) (node (lf 102762974726246480931749908) (lf 8781560010671462629438) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3244331)) (node (node (lf 720660063086346376) (lf 14228750420) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3557072917) (lf 7231979443291280621590) (lf 3557072917) (lf 3557072917)) (lf 1826911) (lf 3482023)) (node (node (lf 14966841503) (lf 7231844327605877866504) (lf 14966841503) (lf 14966841503)) (node (lf 516155) (lf 7305766425083811184672) (lf 516155) (lf 516155)) (lf 1630363545429098538) (lf 1671307))) (node (node (node (lf 774704907479523466) (lf 8633913981795782049820) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 7046766629) (lf 7969687071156861091852) (lf 7046766629) (lf 7046766629)) (node (lf 120410282221763) (lf 8191210146121038413866) (lf 120410282221763) (lf 120410282221763)) (lf 3227913)) (node (node (lf 954848893111279762) (lf 1053936877919060012) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 4228259887) (lf 7969714097152671875092) (lf 4228259887) (lf 4228259887)) (node (lf 52232641372183) (lf 8560289158177139441734) (lf 52232641372183) (lf 52232641372183)) (lf 3522875)) (node (node (lf 120407060603027) (lf 119861129461846) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015642841255) (lf 8781623039076013375510) (lf 105015642841255) (lf 105015642841255)) (lf 6913024067) (lf 3539325)) (node (node (lf 3422871587) (lf 7305658325498614562824) (lf 3422871587) (lf 3422871587)) (node (lf 4228259873) (lf 8191327234213792120864) (lf 4228259873) (lf 4228259873)) (lf 7449960551) (lf 1138790)))) (node (node (node (node (lf 1335443) (lf 8633886957998994522136) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 7305793433487435923464) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111747289283) (lf 8560081973902582349860) (lf 117111747289283) (lf 117111747289283)) (lf 2023651)) (node (node (lf 1695903) (lf 6863008542915004121128) (lf 1695903) (lf 1695903)) (node (lf 1044931881915941000) (lf 7453250294686092181516) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 16040714443) (lf 7969876242132420296752) (lf 16040714443) (lf 16040714443)) (lf 3211543)) (node (node (lf 7896026205551489900678) (lf 1026919677932896308) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3288703017) (lf 8781695095570539806740) (lf 3288703017) (lf 3288703017)) (lf 9076798002144061472918) (lf 3490135)) (node (node (lf 88521223397517) (lf 999903578733396030) (lf 88521223397517) (lf 88521223397517)) (node (lf 1531963) (lf 8191210137324945391642) (lf 1531963) (lf 1531963)) (lf 127558718357668) (lf 10470121500))) (node (node (node (lf 1122439) (lf 1053925882802782232) (lf 1122439) (lf 1122439)) (node (lf 1368103) (lf 5682263784414951669772) (lf 1368103) (lf 1368103)) (node (lf 117661100425350) (lf 7305766428382346068006) (lf 117661100425350) (lf 117661100425350)) (lf 7986667575)) (node (node (lf 12013707411) (lf 8043744278822639026216) (lf 12013707411) (lf 12013707411)) (node (lf 129205167022243) (lf 7453376395475658784780) (lf 129205167022243) (lf 129205167022243)) (node (lf 14430134419) (lf 7969876249829001691198) (lf 14430134419) (lf 14430134419)) (lf 3244321)) (node (node (lf 5972959257) (lf 119858981978166) (lf 5972959257) (lf 5972959257)) (node (lf 12550840499) (lf 8560027923010472411158) (lf 12550840499) (lf 12550840499)) (lf 12765561280206010400794) (lf 3424615)) (node (node (lf 4228112407) (lf 7305586267904576503816) (lf 4228112407) (lf 4228112407)) (node (lf 855786745484361882) (lf 7453232291282698944544) (lf 855786745484361882) (lf 855786745484361882)) (lf 7047274537) (lf 12080701492))) (node (node (node (lf 1155211) (lf 6862999529118679597084) (lf 1155211) (lf 1155211)) (node (lf 26940786663461) (lf 6493929530858903093260) (lf 26940786663461) (lf 26940786663461)) (node (lf 5973254153) (lf 8191327237512327004198) (lf 5973254153) (lf 5973254153)) (lf 210014640652350)) (node (node (lf 83418980840616371656237074) (lf 6863008545114027376684) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 11068316686594672459788) (lf 7010456383720266088468) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 119311307415701) (lf 8781695118660283990078) (lf 119311307415701) (lf 119311307415701)) (lf 3391789)) (node (node (lf 972865490711117960) (lf 14631403610) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12148162708) (lf 8191210135125922136086) (lf 12148162708) (lf 12148162708)) (lf 122610245099727) (lf 3424627)) (node (node (lf 88521357631641) (lf 8191075019440519381000) (lf 88521357631641) (lf 88521357631641)) (node (lf 4228341815) (lf 8560145022098342395936) (lf 4228341815) (lf 4228341815)) (lf 131407411962027) (lf 14362402902))) (node (node (node (lf 385035) (lf 116558702215196) (lf 385035) (lf 385035)) (node (lf 57727649128457) (lf 6493974566855176880140) (lf 57727649128457) (lf 57727649128457)) (node (lf 129207314800843) (lf 8560172049193664806954) (lf 129207314800843) (lf 129207314800843)) (lf 3195149)) (node (node (lf 1237015) (lf 102266661453876) (lf 1237015) (lf 1237015)) (node (lf 7449468971) (lf 7969732111551181389844) (lf 7449468971) (lf 7449468971)) (node (lf 103367511432038939215052822) (lf 8560289168072744091736) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3440961)) (node (node (lf 120409073868947) (lf 1026938369630568534) (lf 120409073868947) (lf 120409073868947)) (node (lf 135802505322663) (lf 7010483408616565243930) (lf 135802505322663) (lf 135802505322663)) (lf 15772442819) (lf 3441023)) (node (node (lf 11476967587) (lf 8560036922513145774088) (lf 11476967587) (lf 11476967587)) (node (lf 1597507) (lf 8781695102167609573408) (lf 1597507) (lf 1597507)) (lf 131407344681134) (lf 6346382606463792283672))))))
set_option maxRecDepth 524288 in
private def p30654 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9946d186d10d9a1ca43b186a50dae040c15380b50596374e6e98ae49d2707d402d82f707460ab436b87630d9a00ec17b8e791d2309946d14e8f837600ec1ba8e2c887b004c010843c9d1301647444e8d80b6017c15482cb00ed37de2ac8df6888701142214e8b84ce3902744c16d1d0b1abc1564e838ad215ac711c4bb0a991abe71186ae9cef39dc7418e791d0a3a1e1f98c369d0b06ec1808e7d07e628247208b529cfb099473e4e839882324c50a8b5b05ea099c0978e81837236d61b78db49cff0fcc6344e7d84d6282273dc3f307ea2f3273cc36b06da2d1273bcb8d173627345cb8b250602099c1ba812f037e36d2387c6f90e1d39d63b386a89ce702d409281029ce300842154051807e0142737c0bd004939b608680cc9cd707f411b4e698daa0ab268ac0631a29092e01d824a9ccf02ac6e2468d8d1a021271dc03b1c7539961ed886a9cc70a540284e61808236b234cc14500991a2e3a686988d0f00dc04280370d0e1a2c3b387630ce61a84024810304ba0d941294e5f8316078a6ebcdd70109397617d8da28e131da43844e5b80c60c1c051448780ca121a125c36b049537660428dd90209122e032848a9cb3010c18480a29ca706ec02c8e529caf0dac6d14e5586ea36d2729c0b906ea37da728c2ad001605a2727c5ab1a2d393604783309c97009c0364e498cee1b5a6d5cdab01091a4634880849c8f00dc09581049c8b1a1c0424e439b4a0912720c12f1b691d763b7875d0c3938fe1eb889e9c7b00dc131802b009136d601b8ddf0e521b44121800b000a36d26efc0370cf61a946ef4dd79bae092271dc0b90372016c1d1837502d238b46ed86ac9c731ca436d4e3780820754283811a9c6b07fc1754e3383fe08d2718c6890109382670480da9c5f19dc3404e2d8172040a6cdc0431b3538ae0e78e2986160faa713c77d0de31dbc3784e259bb61afa711c74d0db1388601f80ad00a1387e1538e1d80d2386e36d87290d09386605482e50651385e02f80a905ca01da70ac08b012e01326cdc3091b35384e3be87238ede1c8a347c68f01091c4e3b787129c23073c1f74e0f814a19b601f866c9c1b0cec1ef83a89c17029c6e94e098d2a1da433a4e078292014a702c4a50ad1380e0528de89b7b0a9c36ac0851b7a1b52700c7670da537fe0fa85ad049537f60428dd71b4537ee3b186cc9bf31afc33bc7630ced37d601d82671be937de01c80851bb2042a377c77b0ddd37d601480488cff1da433f4d178c3a195468b875a82cf1a1c369808502ce0ab26f9c6610ef3195468b87789be334443974def80b600ec0fa8de3054e1b2c6f6c7690da9375e6eb86cc9bd700ec6f14de980be01da6f3c68b01091c163b187049bcb15a428b4de383ea09126f0c1a303c519b6091804e8ccf00e413d812f010a1a1c34586670cda19cc3508ddf8092000c0814ddd9bb202126eacdd50109376e3b186a09bb31a846ebc7630d1537563468d470205374e02f81a300ed1a763b3869c9ba300e46dd4dcf807200ac0958dcd809236860428da10ce5372e3a686ae9b930d941f34db19b621b226e3c1b90205371601f804e9b871d9c3644dc1807e01326dfc7690d5536f63b486889b5736ac347418580c206126ddc0850d0e199c35dc6bb03b936e605d81189b6f1a8c3a686ce9b6b040c0248db38d3a36c63b386729b5f1da434a4dad8292013a6d5c2430cdf19bc3684da9862a0e226d3c77d0e8b1dbc3a24da58da20214337868e831301840c44da383ea090a0c4c0c3031136863b386869b3f02341f74d9d80860c546cdc1fd04a5014e01f80529b33010c18a81fd04a9365e3c087558c1a19c633887549b2b008c11a4d9380c206221f4c4a10ad90f9e1f4809d07cd364610382090c55363e08983889b1b01c424c4d8b83c206b26c4c0ed1b0f0cf41af4d8583ae0fac6c1c0a10ad5360669c80249af712cc2958d7a9aff18e43304d7d81da35e26bdc0f309c535e619f835e9aef12cc2968d3b81de138a374c6551a761ba26bac33f01e20d7a3afc75f0c391c563b287148deb1c9439686f48e431dec390471b89f21c443bd871a9ae70ee41dd834b058535c63b286e89adf007c01085829adb0c441604d6b861e0b0a6b4c425091d359e23d848e9acb18bc29284a909a1358e01084269ac308040ff83bc9abf0ee41de806303fe0c441614d5d807e02b4147804c9ab700fc14980529ab30d6c05f80f48a3f102c28f4d5780ca126c205848a9aab050c6a9c0bb01e935466a6844f1449353e045808f0ad13536231844d1451352e022843c9a9300fc055814f009d351e3a686a29a8b011424d843c9a870cfc1ae4d41812a026c0124d3f8c5a163469ec6550e6634ee3b287709a730804101862a9a6f011424d843a9a6b19042b14d33894a028a698c61f0c4a146a697c0ab038e05240f24d2d815600fc0aa804e83db02ec07b41e783da022c0f34d2b866234a604e81e89a4f00fc056828f00a1349601f829300a1348e057832e9a43038c11380249a3f0c34300451f80ca126c24145198a3e188428c4d1d8396078a2b3c045080610f22b1c567013e158a68dc4bd097e18a41ae8d198456009268bc77b0ed5345618982c49a27081416047318ede1cc2688c77b0ef1343e06581829a1b12dc25c80249a170cec1ea8d0987820e9a683c205061e096a682c32105b1) (ReplayFast.packedGroup 6 0x135226cc62f09b1135e31784d689a718bc26942ad80b60ab2237c05d08dd134631784d08553016c1544749879634122c6c62d0b19161e31685868b1318b42c4469980821a623a1c7650ebd1cfe3b2873e8e3b1d9438e47338eca1cca396c76f0ed91b7e3b786de8d6b1dbc35a400f8ec6003a362c7630d891a5e3b186968e071d9c72246658ece1992380c7030e011bde38186f68dd71c0c37546e78e061b9a35cc7030d711c9639687248e3f1cb438f47198e5a1c6235bc72d0d6d1d063ab87488e771d5c3a047358eae1cd2335c77b0cd51cae3bd87428e531dec39d46f98df21caa363c7290d8d1bb63a686ec8d831d3436046698ed219a2361c7690d8519563bb86548ee31dd432a476d8eda19523b5c76b0ca91d863b986548eb71dc432a461d8ec21872335c75b0c39003e335800e8cd319a400746658cca003a36dc03b1cb91b6605c80391b8d1b4e0d88e5e8d9302946e046a980c635aa350c0631ad9120e032848280fb017c03e407b80be01ea129c04304a51216032848489130194244425b8086096a12bc04304ad0956021825484b3010c12c42c980c60b22160c06305810b0e03182c2858b018c162469580c6344a163c063058d04660208118823f010408f41218082048203cc05f00f10476020811c8237010408d468980c2343a0c1c061030506060308180830f01840c3443f808a10fa220c045088110ee2058d3682cf010c68340858346053c742403580ee2e34085815518ae048c05280b9037230cc02d8167059637a40c580350ec61ab41ec8168806b00fc05c81b900721a840428105006a13ac27884f3189631646278403094210ea0b3c0a5037200e461b82f300b6059c0c58689054e001404287631bcd1a2636b8763010a00cc601860b1a4a316a0b3c0a505e6016c0b384b19d1a0f661cf83e682cf00e436a410b814a3712042c127017206e401c86970d42036c1c68e2c80ef042c1ec8c4119261ac463981f51736016464982f51b722c4403b8ab705a200bc0c98e1e80ef2e6c6dc8b11016e31cc0fa805919260bd401d899d00be029c2198a1504ce00a40428123029637d466886730cea1d9c3b486650d921b4c34a800f1bc6368c15385770c7a0d9c16582cf00ee062c09cc0dd095a133468b40859b722c445cd8433142a00a464980b7038e31cc0fa805905ea00ec0208119023e007c06380c51d0a062c2a68085037a334c283851519a218ac09c8df50ce619d43b387690da6059c34a82a7106e036c16582cd0af20d4411d8c24810b00a413380b703ea016417a803b096204e4668850b010a331a258c02904ce02dc0fa805905ea00ec4ce8df50ce619d43b387690cca1aa43648695001e05a40b58de31b4603742bb84b1074a0e8431e85511a2d10ce0538e6087b3042c70e86d91d360f6474a84331ba6016417b83a303ea0ab434482671cad1b36563850b157d1a2617b89db0db626a2219c05905ee30cc4fc8bbf152a0e8c0c7802705a234721ecc3d91cfd02160428e430d121da43348433001d0f6617b805b1d422e344e68a75007607d413382d1054e1b5c3b186cd1b460f6474e4ea180b636e417b81bb07463a8c0fa82ad0dae1d8c7504ea59366064c4d44ea380b62a5458282d1016e064c15486af02d136e60e38041028636e236cce1d0db23a6e5cb8c37174731a402c83a3060207d45d14e5f80b202dc0c681688db31b6473f48278afe0092371c7570dc51b6670e88270db23a540fa805b05ee0e8c5d1c2ad0dae1d8c72f482780b60bdc70e810b1d3607d4413812302863a843b186d7055a0e8c4e68ae51bea36c45d14ea185ee397e3668ba380760dac73e8da2904f07d40e3805b05ee010408c811f003e02cc06280bb1cbe27345728ba31d3a0a9c1af82cb059a0dac09b8b89104e08ec74fc5790bd52e8e0e18ba90a26141c5d18455174d3a7601d805b0da9397e0538e5f1ca13a6e053805b05ee387408589f9171a00dc0dd83a31d36048c0a18b0504f600a405b80490ce61d9c35486d302d2062c7464e9b814e071c0f54e85814e078a70ec10b1c3a2e5c7428c369d3301040e3814902313a16634830103ea39ec02081c7029234bc08c818b0166394270ec10b1c3a3a140278dd29d0b013c74246db85a2063c36d4e97816602ec7288e919d22063c0c68a509d232a1c0c98af48db7016c1d182ad0db61ca43428e51000601a2742ce9503ea016c01d82f707460ab436b87630d9a0dac7484e578dae1d8c366803b05ee395a73bc2a70db61ca43428e5f00d1394602d81bb07463a140b44e1d809e1b661fb8bbe8d57016c36086bd0e9a1da436c86ab1ca1347670e82a8809f01040a480ab009d042e73b810b1882324c5cd8c7316b61a8c358c3fb17b11a8e0fa80b90372016417a803b0d462adc16882a70dae1d8c366836f1d211a8e0fa82f500760dbc1328da30d9e1d3436686a30ec6040c36b8127054e2c441658e0a82170fcc5cb8c3718d22d4c02c81bb074602e401d830103ea0dd41568e890dae1b6c3b187290d421ac4747810b02d2048c0ed855903162f3465680ab1a3936ae01d81f104be36aa749cd491609374e1fb8bc4809b0bdc7498b2506ea3a5c0fa805b0076029401f8123009a09746d186cd0ec61b5c15382cb025a049c6e98b849d2f0dd40df82f70da23a561fb8b848da307d402d803b014a)) (q (ReplayFast.packedGroup 6 0x7d417980df0d0a391c1c78a869c8f07d41798d6d071e26a26b6c1231ccd0e3e168838e8d0b037c09186850216276a4c7cba30dad1a16053804d01be048c5b744338b52331a1c7c2a70dae37ec1c9824281bf00d40fa82f3009a037c4c78a8713b60b4415386d71c7237ec342824306ca0e3c2198d4d165e35460e98bf5817604621c7ca871d220e3c57a498f83ea00ec179805b131e26a416882a70dae38e46fd868504860d945fa8db9138206e43474bf593523a941c789b2931f35240558dc502922dc4168898e96e33534532498f83ea0bcc1538e390d0a353456c8a65005e064c034438f805e01a206fc035009a037c1c789db014a3714219c14508650e3e0e480a70346078c0a781431a9a270206fc035009a037c4ed838f03ea0bcc1658757054e1b5c6fd8243131e0d946d185f517e9263e0e984339a9a2cba06fc035009a10cc06f44cd9b863804264c24316e20ab21fcc31907d5037e4d980b71a9a2704190898f039207d41798757054e1b5c1fc86971bf6373c121814b06ca0dc41b3838d145a35440c580df099a13246d18e4f14612dc61cf8dc896df07240f54433814e00d421982cd1ada05240aa8d4d167634945b7846316e1356600f80c506be08ea6a6c36f0b431b6c6db86d88867029c026803503ea0bcc3ab82a70dae1a5c6fd82430c7a35341b783f906ce0e3472380b71ab2037c2198dc50292349459d44339c8e029c2198e6116e110ce2d08e49086634b45b74e498c5e13342648d169c8f029c7308ad89a9b07240c58d4c9c8b02940284e43817206c4340867d1bb639d408181691c5b0d9470fc39f07c93876201842898b71194233845118ae316c62784df0b2a386e201842a9bff07cc0158df7854e377e7248048806b00d46ef4def806207cc6f1c0691c360a9a6efc3fb177d13b6165838f834e380a0cac2cb0316380a01ac04d006a2a5416881951bbe09740558d45160a064c05b802f00d21a0434b8ddb1c0e37045a281230db20e3c06d4195952a0b440ca8b05032600bc03486810cee13b44fc8997826e0122276ca95160a00bc0c980690d02376c34b80b71cce048c0a480db07432d141c686d8832b2a54168899705e635244fc80271bc6048c0a1815100922d1462b86730cea06e405c84b10d3a380433f836906e6041415482a700d213b41d081fb032a345a6f1c02705a207240f5808d1bc62d1405d811b03ce062c03486810cee01240a0845118ae142c6274de3804e04bc2588d6b86ca0fb2364cdb3009100d6179805b006a35ac12e827b13f237443644ddf84f627e26b5c03506ca01340e48d6b160a35646018dcf024602dc1b282f300b637444fc8029009219cc33a869d1b5e1b645a2804107020de4089810d0296315c091805f1aa2062c06e83bd098e133c6258dd7004a34e42628d850a95375e20484070c55374e0e481e89ba3048c1b28149168a00e40dc8ddd0db1373e0e48dc7814e07aa6b6c0a71b8935ae1798e0b010a34ac16589f90246050c5a281b91bbe1b6471c8d47054e19e40028048896301246d986d8806b00d44fc827b006a27e402681c909622c1469581511b8d12c60148137009235b4258818b1ad62d140a58dc788ca315a6d1c31907d912c63398e01014e0bcc2584d6d83923a140c58d6b168a046406283bd07cd35ae0148137009219d46d780b701b619cc34e81b9071a040a01ac04d039202145828433006a2d126acc2f3059a00cc6874d518392353605381e89a1f07cc1ab82a7043a1b1436b404d9a1e00ec0268c93172e31a417e83a3037601640fa8e689a8b02ac0a78dc09a3b064c358404d809a39fc639438b838e062c0c98b07028602ec68e4077831634ba026cd0f05ea013403b836503ea0e2c53a82d11a8a0a9a1c5c1f505ea0e2c6a2c6d71bf609941214ba39bf61b6a1c5c2ad054e0e8c1688ab6809b343c026838b19262e8c5cb46a382561b621c5c38b0d4534de6fa8b071a57068c742438b9a1e0bd4026807706ca07d41c58d2b142a099c36d86cb1bda0c841534d2b9a56099c1fb89da9a5707d417a83650db61b2c6f682ad07463a5268ecd591a27046c3228384871707d417a83651a26285413386db0d9619bc6f6867b054e0b2c705838b1621344e1b28e7d03ea0bd436d86cb0cde37b433d82ad054e0e8c16589cd1c162b941c5c1371be90136026838b1cf6324a1c5c04d1a1e01dc1b2838b178a0fdc639438b87163a545cd438b84ca0e2a358c0b70ee90e2e0fa82f50db61b2c6f682ad07461ac2026cd0f00ee0d940268c93172e31a417e83a303ea0ab436b8dfb0486097470383838706188c1c5404d809a1a8e1f98c72809b02947308d0f009a2d6c3518b9a9a1f3a1c620468780861a1a683c1c31bed34160de8dd0998f00ec72148378076375a3bdc1b31b9d1dde2058d448eeb0bf472847738602394a3b7c03d1bfd1db62da8d508ed302bc6954767836639ca3b2c0451cc51d8e0d98e468ebf015c725475785f637ba3a6c4651a99012601b80488b1718b42c5416980b205a2121c03b048501b602b806c8557016c15542a780b60a9a0b5c05902d505b602c816c80d3015c034446b80ba11aa21bc03d086d091e01d8246848b00ec122424980760922082c0390209041e01c8106821300e408441038072040a236c05d08d901ae02b806a86b318c41ac44d58c5e) (ReplayFast.packedGroup 6 0x2ec1b2838106f2046c71b85030a16321c3158c81037a115c3478c890cde090c0f8844b181a31f42c884df059f375c215416b824609945c9805905ea00ec6b68bc5036204cc09f812d160e32145a780bb03a6046c08c850b06ca320434788370cde16a41218c8903e2356c606408580ee02141fd8bc4810b01340e4803500ee09945c982f5010a28047408b4f02d62a7c01380490ce619d46e1867f1b5e0e3c0de8c87059e052c0a18c85160e02dc0c980db01ba01a41a88357099e0b2c6068c7d071a090c0f78235163208ea2d3c4a51c590b3e1328a01004e012433a8daf0cfe19cc6e182f51d022d3c167824303de002c0f88c0d0b4e2c1c05d811b1c6e144c64284551901169e50080270326036c0348351059608d411d829d0b2a117463e438f84ca280401380490ce60bd402c82d780761c0a167ca01004e012433a8daf06ca04646dc80b3160e064c724416b80ee00d417a8b9304ca02145008e81169e010402681c900be029c0b581bd190e07e43048c8a83f30c6469941f789423a520b5c2f504ca3a045a78059007605ac0a18e9b160d05ae17a81c900b200ec6d08d36810b01dc5c980ab03ee0212083c35700d2036c34b8680810b01dc0428a9f006a09945c9805905ea01341e98e670292053c5a78b0701720dbc36c8193005e041c6d5869f0d4a303433f8daf0cde01a406d824305960d440f78234820f00bc0c980b704ca01644cc82f506de1b646d5869f0d4a303433f8daf1b7e19bc149806901b603740b581690486092464482d706aa12ac1d381f90b4e1872042c0ab009a00d403b826517260bd4083808503ef06e406f40858392021458380b700b2266401d83d3059e090c124800503f207dc0f88c0d1c62379c6d78dbf1bb6040c5a781491c0e3a14149818b191205ac0b480db01ba169c1e183a709561872167c0ab0d9e351c08180de820f02ac1b780df9cc22d3a03bc03505ea07d406f82d1054e1b5c6fd807704ca0e4c36d4077806a07d417a80df05a20a9c36b8dfb0cee019c1c782650db60fec1b2836f170a2c946dc8ae5059e00bc4e680771bc5037e01a804d071e29d4132810702461b4406f813d02162732368c1230392029c6958ae5026e37144e6410787f6041a342c1451b89041e01a838f04ca29d40fa82f5009a2e140e481071c1634ac1658143054e2c9436b836f1745041e1c78a75170a00d4132804d020e27343428b89014e07240fa82f515ca37d43398dc31c021b6c153836506de0b2c592807b1c8e052c2328ba6820f1b4405381c9010a2b94743826503ea0bd405a836f03821b6c5d486cb0d9e37b46a382ad020e0e7c2758d848da3072413282f50da2021469589cd028636d459246d195ca016c17a803b0da2273474dcda11be93a5628984408da3029c3688e879cc22c92368c2f506de1b426fccdf903b939fe6ed8e7b86de1b626f7c2d31bdd39de2c8862a9ce70ce41d34de385a2378a01acb8d006a30ca731c5130885397e01182389cbb00a40d8805905f600ec6e6453b8e4a14ea72bc6ef0ed5394e011842881bf037c5c24e4b9a7208da712c4f103ba3894082461d8dee1872716c3190c0137de1118024871f0fec1c749919ac208d23afc36507c90e3e01a826501bd04e6201844281bf00d40fa82f3009a037c1c78139150e0b4401382a70dae19dc5f8804882730e3c06f803505e601340e48139011a1d7c0918abd0ce60124167802702862dc23afc1f505e637dc716875f0076016c4c84e2d83ea0bcc729875f85a21d7c70082a68ebf19f4168875e9bef07240fa82f31bee1b343398dc31c02090c153836505a236e45b846cd8092009c5b880bb08ca1144366811a9bef072417982cf17cb19cc55ec1f51c590b3e6fa8049004e294209cc38f01be00d40fa82f3009a04e4167812302862dc416880271bed0b3e0e481f500760bcc02d8e57059e26460a0812f158e29946dc80bb06ca38dc36d8d9f15910b3e0fa81c91cae1a145478b711b7202ec1c0837906ca046c36d866f0cf601240168abd1bae1194563850309be18ac2c9842a82730e3c06f803503ea00ec179805b17ca048c6a68e4b059e0b444c88a5116e202dc0148df5029619cc33a8677158e370c70086651b5e090c6f582ad0aee0dc41b38de702c604e2725c12303ea0bcc15386d70cee392a5f2c38f17c9395e179805b05a2009c73b4e53826e29425f2c04d039206ac0f1438f81be00d4179804d071e2f945f8c05b026e2bd4091803b028204bc5f88b2f03a602ec08c8e3706ca2fcc36d8d9f837a36925f2c38f01be00d40268be51b3d39463398e2d9b8638046e7c2431c5a0ab25f2cd4d165e02ec3428bb317ca051c2328bf097cb074c020805f0232046c1b2838106f21b6c337867b009200b45f28dd7004a11942288d3917e214045f546af82d21abc1564d9f871e037c01a81f505e6013457a8df50ce6370c7008243054e0ab41b282cb073e353459781d31b3e069c6f4438f81be00d40268dcf071d393e69c823a9b9f048c6e743d98946159a1c7c0a703920e3c0d181e8871f373c1ec866f0cf637d46a68ad902960e3a1eccdcf03ea0bcc12183651a9a392c3398e0107b20ab2725cdf51c96052c56c4e4b9bea0e3a724c38d01b5391e08c801f018a35641af8235091e2c662ca829c8d0b0bcc1668dfe871f119458c40df806a))) (q (q (ReplayFast.packedGroup 6 0xbec1868d2903462c1466b8b11016e2e8c5ad81491c0e357412e8433852a309466a80770b4a10cc3494ba382d63532154c0b70d2e376c03b82a9184a2e5e1478e06960b0bec0fa83a30eea38ec15680b70dae2b646fd8b051c0d227e12e86da82d300cc17d81f500b600ec44f80db02d228545a9c3a31cd105a617d81f516a605a25c6cb050d312d4e0c582fb03ea380c16582a70dae376c5a98bd9031a2c4434282a896a7062c70182cb00a207d417d82a70dae37ec582c25d155b0dac36d489f831600cc17d81f500b600ec35786d58daa2852357c03305f607d402d803b006a1abc55b86d5874606ec73446af85f607d470b8e0305960a9c36b8ddb1bf634bc1548e8f1cf22cec13086da855339ec5ad4169956e3a441d182ad0dae376c747868514c9036e0dd81b117b100ce01a8b8d006627e406d8a9502d20c2c35782a9011e11742288c4b0ace313a154c027055219d433f82a300d1041e73a81068d5f0c2c013818b031e064c5df8b05015e07240f18143168a0aa4339869d1ad61b62154c04904ba0cc20b4c03313f2036c54a802718662e3462082a902d20aae33e806a85532e3462081bb18660e8c17e803313f2036c54a8027006e016401a818b031e2efc05782ab00920974357832905961b5415446af815e34a2155cc4103760bf401b80591b41036e01989f9006a0aac12e80db061609d470c8c0281b7036c5df83f51881036e35782ab04ba00d401989f918662e345a981a3160a00a455680b702d21dd434981ef03e6036c6018351113d1abe1558035006627e40c586ae96a700cc4fc82ab006a1abe70b827518050aae01a803313f22e3461986af177e0aac5a9802b005a00a46018c4b18b62c125a9c1b1161737e4024475783a60fe20b4c3a305fa39d4700816900160ab2155c0a90316385c60181f3005637a402482cb0ce637fc34e8e0105fa0bfc1558c4118ba0e7c1fc81d3168a372435146af806a00cc6198b8d0eae1abc556cc4114130724369c30b0d351abe4fc86d303462c1405b802902d21abc356489f85ca08d20b4c3a3037605a23abc035015200cc6198b8d03161b4c6e98c408da727e470b8c03005602a417e83a31bbe3a32357c67700911a6e1f583ed07430d141de4107871e05a2019c03304ba388401a404d8bd6189c101857906be08e2019cb8d186601345df8107152a00d4042889f031e07cc01882d31bde01a40198681160a376c362814507420872083c035171a30cc0268bbf07ea3104083808485470b2c19741078d7a300c02f81b1015a00fc357810705fe31740198b05028a054c5a28c5701723894504403383e602dc019835700ee1a4c34d8e750d8e1b4c151821c8d7b0c2c30e41078d5e0c2c0f986bd160a05140838b448d7b06c405b80771b5e1af40ee46af80be06c4056803f00b2062c0c68e031c2e2c141658c03028a054c0f98b4518ae1abc17f8c5d0eae282662c81f983ae07e23abc0b9036213c4082869f0d4e37b437c82ab02ca1572357c0391b79065607b80fd017e0d72083c1b100b200e405c8d050d1a1abc62c8d47073e075c3af86d8809b00d46198b8d009a065454a87570292053c5a28b05032602e418580ad020e300c1478330820f00bc1698106913f349c601475783920c2c0568d5d03c6300c0c582d3006207cc034867d1c020e3c1554195861602b40ca80848c3b0a3c70c438f873e0faa0cac15518ae00fc0e4805f0146065417f8c5d094611346274195971a05245a280b9037200e40e480590d1a37443478dcb07ca38e41cf81951d1902160568dc4809b30cc5c6803518820e8c0268a95010a300c1478e07070639e41dd889e810b07cc68e8e92809b2e3462081bb18660e8c01a80850292053c5a28e79160a02e4081804d0d3e300c6df8e17032b062c0b4408598662e3462083a3006a3574601804d160a068c69783bb070639e4410404d83e60bf405b80330eea06546874035809a00d461b8b9718d200ec17d8059010a048c1c78a091cfa04f40a0812f026e2f346558b53161636e405d83651c6e1b6c6cf8cac871f048c61b838f04da09846578d5b18310e3e0918c3718d207d402c82fb1c1e2ab46b68bcd036204cc09f812d031e2c2c6558b531bde02ec0e98c190236356c285838f195d021601a8b9718d230dc0268085141239f46a68b530c3a1d5c5e64b19804e37323abc75708a2328a3abc1b103a6016417d803b1cba2c2c34780bb0cde1b6c1b284650242142c65546d18176048230ecc691a9a2d4c30e8aad004e012433986751b8619fc36d83651b722c2c0c9806a8c3b074c02081f505f600ec02f80a70c3a1b4465681f903ee32c42d68ca28da301640de8e310e0637b433982a700920b2c0148e0b1615187617d87571bd60b2c3378e0b0cf62c2c01480488867370c6f54085806a30dc63482fb172e02145e6843304ba01440528aad031e06c402c861c886700d40428c69186e2e5c6a68b53179a06c402c8433028a2c2c0c686d0933300746a546d185f6187601d8dba886730dc5cb8bcd0362016417d803b02162ab40c78dba871f10cc651438183ba01ac33f86bc810b02ac042816b84ba0142042c03518d230dc5cb8d4d009e2d4a03bc03306ae036a01ac04d006a00ec17a8077172601641328085024605ac500813d028204bc09b8bc5190a2d3c58381c91b72) (ReplayFast.packedGroup 6 0x2a7c06f8329020e0bb40268d450d322f142768b4f0d5639ea026cd5d17262a7c08382cb160e0134017884f00d2069434081491bb6058e73d8b4e820f064c0c78b071a8a2f1206fc0ad051e303406f8b4f02c600c40c981690d161a0c03540df851e303401881f1052a322402c803b01720dbc73d869f0d4a19a433783ff0486091c18185a91916320405bc4a31a9501de03b8e21140101de50080ad172601dc0d881b901be2f1203bca010d7a303405683a503a613240b1830b016e01dc08386928993062c6978bc5031a2c1c0a280bb01ea0464256c33d06b90e96500829519121af460681f1169e0dbc73d86a50cde090c12383030b52322c64084a31c590b5e01a80db140200cc16b82a384c20a8a16bc0db18e600d45008b9300660dac16b8c0d055235741478149029e0e0c02688a685af0dac18080ad007e07c412186cf1a8e3a3c5a783f51b5a2f12154c3f517890a8e6938c0c82d302dc03b41638d0a2c1a06dc033006a05a406d8163054629d4135802706160bec0fa80490ce6370c70086db055a0d941cf836f074a2c92151c16306160a8c0d7869a85470c2c15186731c7a2e242338e1905222eaa151c2fb00b60b5a0b1c26b02c606c40d7830b05f607d415182a9150e009c7288048873b128422142a9873a0a8e0b18a090152017c0de81b1061613b45f9816b094211445f5416384d6058c18582fb00b600ec151808b095a0aa4013802914a2119456381471b421b32154c1f505f61b4c156839f009219cc6e182a8895b0bec5b8802717ca0122151c1f505f61b4c153830b05450e960e983ee873b0c2c17d81c9157a19cc02480270c3a2dc20b1c26b05f6058c33981f5099905ae02081d30145058e1358e3d01520c2c0b182e5065d058e18586af03a610ca06dc16901b600cc0b18b9b04d629d401380490ce6370c556416397360e745cd82fb03ea09ac1b586db0d9619bc6f6867b054e012416580291c162b9206dc169006609ac06d40dd83aa046206dc16900660bec0fa8035099206ec06d8ab7004e012433986751c0219fc156816300d5036e0dd899d01b606f417d81f500b600ec0b58e0b162202dc01480490ce619d46e18e010cca36bc36d8deb055a15dc31e83a502c60374256875d0efa35fa369c2fb1d3913260198169071e132235dc30d065d1326233846519aa1934668438f85f607d402d803b16a505ae16582e51bfe30920b4c033006a05a40b589cd0d76132459281d306160bec0fa838f1ad61b6a264c4c90d7709846938b8889930bec0fa86bb035e13241c7c30b071e1b2a35dc2fb00b600ec1b78dfc89930dbc36d416b86160bec0fa805b007605ac04580ad015e276c0d88e31071f37b41c782ac85531d7c36d416b82d60aa430e89c085530c2c17d81f51cf60aa46a6416b899218740b546ab8d3a1aea0b5ca0905f61aac6f7816b0da51b562bc85968da7349c357cd4d16751aae0c78ba3165d132650484c90c3b074c36944c989922dc41308d27151d132627684c90d561af430e46ab85f6016c01d8e7f1bcd18761308b3a899313b417d81f500b600ec6f3868f1bf638e426444ed836206e4597443385f607d402d803b1bce1a3c6fd8e391b9d0aa612e869f065237b416582a682d300cc17d803502d202b405480af139a28544ed89a901b60e8c0c784ec82d300cc01a816917362734154839d87ea2e12154c2fb0552062c1ce8a750c3a37bc5928b9717110e760d18ae506d610cc59281491c0e357412e8b890db60d5c36786ed073910ce1b581a315ca062c0df80b502061a7c3528daf0cde01dc36d8b8904da34945d542a985f607d42198a750c3a2c940a48d5d17120b4c154461d85f607d41ba81bf0c3a2b946a2825d051e1b6c5c486cb05a637b4153461d85f6016c01d80b51ba910ce17d81f51c2e380c5c482cb05530984153836b131d05a601982fb006a05a415480db0866187417d8def0d56349c61246ab85f637bc0fa8d1d1c761abc40f81451aba0fd45d9443380ce0bec0fa818b031e3a444ed8bd907460ab436b8ddb0d8a3a3c5978e97028a1a646ae80f504ba2ecc1a8803105a60872154c2fb03ea016c01d84330daa0bec6f782a9184a0a3c7038af48d2f0c3419642a985f607d41d187751a3a38ec15680b30dae37ec15481491d3235741b28afd0db609746a2443380ce0bec0fa818b032610cc50a8ea507460ab436b8ddb1d1e27040e3814303c510ce2198b111a8a09746a68d2f16b510ce17d81f507460ab436b8ddb1bf63a3c69782a995b2351412e8e790db505a601982fb02d20aa406d84330c3b28544ed83a309db1aac0ee443388662adc1fa8a86886700cc01a8b050d0a227c17d81f5162202dc2198cd7061a187427682a68c3b1b5c34b80770c3a3092219c89f162202dc02882fb04ba0a3c2194b05913e2bd65d18b5a913f0bec0fa83a30eea38ec15680b70dae37ec3578b8d103f0fd457a46af87ea2cba154c169006607d41548a1513521dd471d80b7138226cc0e381431bc10aa60b4803305f607d41548ab707461dd471d82ad016602dc53286d71d32294434c8dfb06ca227a154c03f02d200cc17d81f500b600ec01a805f174e1abc0d18b0516220aa436b82a705962f345ad81c70292028c6ae8363184a379c1ab81bd103e334c25285e8979b35345d4c25d06512e9e01a81690066)) (q (ReplayFast.packedGroup 6 0x134a3c5c06500c21f3a3c3c7870f321e2c06c878e8f33035406987bc8f0f1e1c3cc80d70f351f3e25a854c8f3f009c02443e59aaa341c3e780190122048404983e5012a024c03280631a1e18042f487fd0f3e05943f347fd80ca018c0308b9117362e842e987fc9aab0f5c3e74d4d8e821bca3aac7550ec134de3b08d338e6a161a366c6cd0bad32c63bc865e98fb0f1463e4adf845a0bb2540ca8115bd2c4e589819315712a066588aef03262a0256fcadf16fd34ae70480489a3b2e745ed818f1571343e03280611c45341e02f80611a0a36e40d54d0580be01840d44cd780be01840d54cd38e861dfa668c6710ec11bb6376875a95b32b642684adf95be065c5374cb1831a063c5254caf83262a22656c30f040a0952655cdb30205328e18481fd05060952645c1130966146c28e84e1080632262508d4a990f17dc396877d189d31f6152876b0dde0e9a63dc20b041a18aa639c34b18d318ac10683bc98bb016c179868e98b707f4143825498b302e45f2426384c607c410e4c57839e0ecc0c04c4f8c6a197a625c4a30881310618382e1186707fc1604a0d986628341358c3a986f02ac6e04c3384fa099413d89fe8a2312f4288840f0c55300e0208c02984b12ec3ab458b8ae6162a60ccbf3014601841de4c0d9c2614f2601c0450a3101a6717806897e7018c18880a297e302d405c8a3e97d703246c94be5807237625ecc08f011a17fa5e6c2f303e60b341534bc5811e01425dfc1cd018604825d9c505175712842204ba98366377408446a187661a825d3c5d717470f4c15083b6866702a403d432b866602341954b97854a17cc63d4b9380ea06b25c6c4a51a3d21161e48845078223fa422c6430c462d4c1ae83c1079a21ac1e58853045a0e444224873879a21ca5c4c36d168d2e162b8858896e316c4394872e96b70f6c6bf4b5381da0d7a5a7c4bb0a912d1605e8180967717cc32f4b2f86220fb2592c4b509c11dd61e08774962312943004b078b0e2c16399874695fb01d41774af5880a109a572c6270b392b6638c8770958f12d42714abd867e0ef2547c7130e62161c30b84d08a8315642a04a87896a139a517c23306c1285603a8a0982f206aa4fcc42509cd276e3228520939b0cf442749c18c8a0e1a4d9c6250b2e101c21349a98966138a4cec179131f11ec2a6489f884a1672427c64502260e1a413c2b9077917662f985d8903f15e42f2477587ae0eaa3afc47b0a8d1d5e0bc85488e0f15f401246ed8e2a134a36dc31107d51b5e11684ac8da715f42bd80248d9b1cac3b546c1896a151a334c5510cd11af607983608d630c8416d46af81b20662352c2b90bcd1a662bc85988d270ae41db468b85721a1619f83b6875b0ce41d6468383fe0b0a33fc0f306c5176e2b985da8cd312ac29f461d86220ecc708400980761c1c382866f1bce002412244ed805e00e427687670aef1a7433e44ed832e01a2266cacb0b5a2afa1d2c1cd018606021c5c0c9067e060206fc0ad01bd0aa63158d39004a15ec11d42a382320484283815e830b02f40e2819d030101de11e823706820d7a01ac181030a032c2a34033806a00cc03b82a314020aa409e8bc485530a8c5008123025e0e2c5a740db8946105203bc03300ee036c154813d17090aa606d8077074a00cc1548033074a01dc06d813d009a2f621c7c581104d0aa617d826b027a2fc206dc3a5006600d406d82a914122e6a154c0af024607ac057809d0552071c59242a985f607d401d805b037e0dd426640db806a02bc019812316de00d401983a500ee036c0e3804d0551036e05780da855304bc5ad40db824607aa026c26b009901de1d2803300ee0aa44e689db071e036a266ce310d1e37b433782a70db60b2c5d4438f83620bec01d805b02460e3c50a812d138202ec0e9811906ca1a3c337839b0db50e3e0d8838e81b7276c09989b2809b0bec0264077874a00cc0918035015e01dc6a489cd03d60bec0fa805b035e07240e381cb142a270451783a301720dd46838e8880ef02bc0fa8123099a273403b818b16de036a03bc0af024613b417d839b00ed13b60e481e2899b02bc33643a580660aa44fc83a5027a2efa264c40f081a18aa1d2c03302460aa44fc812f168a00d41c5c1c705af02bc0f542a9806a00cc151c123010906966eb842682c712cc270410783920faa06fc29500a101360fa804c81b7285435889b280ef07d450a804d87460dac4c782ac8067036c01a8033009a01dc5c9826b01be2a7c013804902c619d433f8069059619e43608107178a06c40ee416986160cba083c30b1a45037e0b180df160e0c2c5c9810703462f140b48e3d181a119c70c8291191105a60d88df882c7037c583826b1726062c0838a9f004e063c0248bc50ce602bc0e481e30d3a050c0b1410781be2c1c1358b9300b200ec0548e171bd2303416581f1005638f433986750cee1a743618e7b043a2d3c1a881d31aaa2f140d88de70606322c6d1875706f20ef206fcb9304d600a402486730d3a39ec30e8b4e80ef013406d8b93006600d4639830104d60dac03b8c0d1d022d3c06f8b07020e2a7c01380490cea19fc035818f178a0e2c6dc4107860209ac1b58077181a0b9470582a881bf0c0413581bb00b200ec0148dcc80ef07c471e8db10485013606d8033006a280416b82a3061628040568b9300ee) (ReplayFast.packedGroup 6 0x3cfe25e80249e7b18e41ed865e9e77077c0514f3983c203e279bc669019e05840d5409b8136122a3c1c7830cb9217e1e4885e9e6b190428b46f58dea19a2799c7190e6d3cc624f83131e593cbe10681ff0b313cb616480230915219e1e688669e57073406181829e53127c2ff4f278ae216dc69b4f258b9208bc2cf4cf98ab233e2791c6350bea1972790c29d05c20a6a67cc43519f13c7e2fa89749e3b14944874f1b804a0d343a6c4bf0c55143e287874c9e3315644bd4f1781760e2278ac4bf022a276a789c38d12813b2e765815c9e23005404c82c89e1f02740f54f0d886a16ba785c1ff0b393c2620d8d649e0f344477e4f05871a2512781c38907d93c062ec85f31dff1d043c0865e9dfb17d46274efb838a028a5d4c03917513be6291864e9def106c2c54ef58b8237ba434c3cd10d13bce102830f05912bb657683f315dd3bc605e80fa9d2b0f7c7068e270cbd217e1e683c110bd0a8e0e281e883ab07541514e8184d63a026acc0bb1ab12dc62db8b709b6b18d474a47bd84d636d23d3c7bd0f4d322e2968c8a9d170bd474549978052265a036c03100d938660de8e1884c700ac1314eb3839615aa2a0c4af0a811dbe17f876e80d70744759402f805e01aa700c1c71c012e162db8b849ddf0c5c12d476780721d9a3b2c0ad0ec90eb61e183ac9d0b14ac7424695861e1a52770cee100f53bb62438485004610443ab82c69dd710a42704ee9858602842424ee782f2152a772c1791dc7152431483bc875b016402d83ac9dc3023404782c30046121276fc4a51dbb0c4c05142dd84320b7276dc1791d793b661a283849daf18dc32e45bb8b7608545c24ed586120962769c01f04713b460fe82569d9f18a41c44ecd867e0ee26cdc2831b353b2e08f86d102bd32be24f83130bc217f25c3c1f104c2090a439c3c110e52c4e5898b9c94ef29dc6578b869d932b444e18127136926ae5688131027704ec4d54ec79d8e19145d54ec7894213246a5476d88a23a82287c50f0ed93b1605683309d0f0ef41708d5e8e9b143c3a68a348a1f11447434069804e01a21f4c50f07d13b0e2c68da19b4218326dbcdb702113b0605280789d7f07fc11b4ebd896a152275dc1d116891aa610286a89d730c041b5883680d301a40244eb7819615146c94eb5827a0122759c49d0a8615a2758c57f08f2179271dc4051c220cf471d4eaf83a60fb22fdc1fd04b517e62fc80a10bf52dc62b88b850bea2dc256dc61f0c4a0a2c6c8830904a91b164da812f15b51a061e483371a2d087e34086c5043d3a662288e98870300bc1c04e5183e23942756c4350fe53aae29a85649d5308d42ce4ea7898a18aa53bc197031a29da752c1c109ee0412751c41b0a4a3382750c45d08ce338a72ac1bf1ca901ae0cb806a8703065c1c04e9d8c4a139a74dc9d7088a276274cc041007e11144de4b0b82562c2a036c2d500d93a5e24680789a170a946854e958bea16ba749c0450082189430f85209d2317d41ed8c4e9d1f18a431185209d1b07d46634c8b8c8a322a728c25f1ca1391e0bc8e469d1311445f14e8788ca119c6794e7f8c4a187c28e4e7d8ae2161a72ac3011ca931662a38182970731645c18193150931660cb818d14e527e625989f8939311ec2f249af86ea0c045d449ad80ea12624d3c1b918b126964d289af1346063c4d649a5934a269c0c989c8934b065c0c689a4947308642c647c58f8a193451c80970112048c0f58e7f1cfa04b40228041007e271c22789be9cff0114020846708a22db40958bee9cfb011401f89e1089e276251cca390f8a026c04b856b0a5e1e4251cc045007e28e467b8467144d28e6228844f14711f163e28045007e39f45198b6b88a233c2268c4a909a11f1602280411cfa146473a87c508ca39fa3e2c7c5089a2daa72ec6431cb93a163208045008212cc28e4e7f808a010401f8a33138a13cc5134e7d8136025c02280410ad615a432084bb0a3926de09889b69cf304b44d54d5d936e049c4d74ad1827a04dc0978ad098a70f6c6ae4b6b808a010c0208b6b06de314a73ac099012e010c02083830c860e241a283ea9cd30b841944ae584662b941ae4e5d8086010419e83889ca30bd46634db5825e36d2724c6250c52083a723c345077138f60f88303048938ee27080f89c6f35046a54e2f813e023c0a581ea9c4b10142414e198a7205b2709c03903821a3a708c4bd1c1f104c3154e098112021c703c405004938060a1811a95ff127c2ee841309092bee3b087410ba92b4e57d8aff09e62b4a6ffc04304aa006c0514dfd896637e6322862a9beb12dc2144def883637ae2b985869bc712ec2a387770a4137860e48bf29bbf369c32e4a8f88362a3a6eec07b0351376623d84969ba32bd42cb4dcf8af20acc2f34dc98c8a145a6ddc475092936ce2f98b078ae62c1c2ea4db1868603ac1b04daf8be6162c2b9872f0e5617526d6c5f10aea17526d5c07505d53686399875296c7017c031823305d92d2e5b1836b1695367e032805f092935b603280630c3e17aa6b5c06500c2152a6aecb5f06de3112683c5590fcd304e688865e97430f7c5cb4b9b8c2e0d8c06784d697231c642684aa983b206a2545c42909cd1ff62f7865e8f9f189c1ae47bd85a60b3455447a795160b44609479b8f36084c10c87b08f371e9c10a87c28f3315cc2c4478f8956)))) (q (q (q (ReplayFast.packedGroup 6 0x2e9c62742a98fa60aa46b4895e9ddb0e3449f47d39f723bb42f984250fa61f5c7cd842309663f2c29589a901d23f443208025069618aa7e8c57d1c6d3ee677682a91ad23ee276bc5591dad3f3e79e892c9f7317cc7708f9b92ba15644ae86370cba1e0433888e9064218342da838d073224b44158f858c8614c43274f7d8b2e3df42cf4eed855235a44b24ee1896614ac2704d738946110a154c0650552127403585691acb02740eb8d7285530d44154410182020aa47ce897108d23e8c1e98f4c99f310946b285970c9a13842748499034233e26b8c5b50c190aa615481008c2b185449f4d658c4a3ee2154cedb1aae11a415488ef1f9623b47cd88f28c2b17cc2ec86ff0baa0a841e986170776058429f43598bb21bfc15083d31f0a1852154cedb1aae11a47e582a906b23e8c58ec38d12850d661ed8359127d0aa61548edb1aae3f2c2348f4d07a60f847948357073217cc7d1898312f620ec2ac80ef16392cf61a28eec8a7717cc31b865e85533b6c154853b01de27e61c68399104918561ed893f0a8224e229dc469071a24fc49689f906b324e47cd894285530d14321853b1dda0d141e7846907a60aa46b883590c3218542f98ee090bb10943a3c53116790aa61e78747055236b407786fb873220ea29dc643068a0f3c776832108d20f4c29d83fd0dfa1bec3a28d110dff17cc2ea86e18c26197a29dc0cf064207640d381ad02c2019c16f86dd0e421cac6d689830266150441d8d7712f50aa619086e10dfe1d2416f82a100ce0edc0d683d303b20ff2080c53b055204044b9885d0c6223d444589890aaa0864374c75b0e662e144c5461b8b6a193a29dc2a9020225cc4c4841b11ea14ec2db898a8a7708641e78a391a7e1ce47cb86e71dca0a843a442a98a760aa420b810110ba18c44b988f51116155406c875b0dd21c5426c8d650c36148c4be82130c82234479bc5c90c9d14ee08082a9080a3cdc31888f5079e14ea79bc48904163b9229dc973082e11a42468f7f130a3e5c255875b0ed61c543908f3709ad0aa629d8fcf10ba0404032897311161554318872d0ea23db44c585f511ea1fe4190838d0c1a25142da83450c86165c2cf862505513f3e080853b1ef33b947bf820a8a77040429d4f4d868a190c776453b9aae18c42348973130a23d47cb84ab079e14ec3ad876b12fa1c54390866902c233e432085170a4614bc26980d7107933e631286291abe1672375c2191a7d040667c81011db6217447a8989043217047a6841714721cbc39c87290dd60e6441e8531158e033c1ac8619066e25147bc8f3513152ebe19081db175d33e60808edb096a33e42a44f4d896a3b6c2a484b51e993cd621a8db499f312d44b284251e9904060808cf9082e23d44c482190b820c84653cec3194317d44c541019aae18c4234898511ea0f3c6538f3512fa040429d85531115040667c8989194e26146ab8f3512fa156427388f5043203a4077883d1942122c011841304763e844a2811d02013286050808f1941329e4c28d57096e12cc245897d0142023c2ac8ca191ea0cbc1908ca1088a329a67cccf9084a3f3620284889f9712cc79a4cf999f2259229dc4af0ee2156429d4cf9931626146ab85f90bea33e42708fb91f9319342cb4cf9931612cc67c897c9f731094273809b0c4e15f42098fb7091602f404f8fb903053f1e08c8520967b03bc274485d87a20f3c42e410182022cf27e2c05102b93f0e10c8217112d3cd62958f349f8335c430c83589ddb3bb41db4fbf87da35ca7dec0a91bd13eee1e588da9f7301940128405093206842734fb7877a0ee418882c29f6b21942a989149f670d146fe4fb18ab225e27d7c627076d3ea625a8fa89f5b15f411285989f570ad41764fa989c23e9e20284289f4b0d141f083b69f4717dc6d68da7189d3e6e2ac8f9a9f430d14321862a9e173c2c1614f9f92da154c43f4f9d871a24ca7cdcdad1b4e3e425c8cdef17221cda7ccc3cd079621427cac5551f293c2e2be8f0a9f2f15444c24f958aa222127c9c40508553e462fb86350cb93e3e2558ad89f1b0d5468b4f8b87961dc27c4c55112293e1e2a8895e9f0b05841dd4f838c8218aa7b7cf6f0e6d3e0632183849e1b17dc78647078e0e16627bfcf6d08e605e477285490c4a18a46af83b90b3a0c4424682c303523ce400a8de09efb189c6af4f6b8c5e3dac49c4ad98c5e2b627bdc3d31be53ce603881a91e7206aa7bcc97d107a12ec781c6450226146a77bc2191ded3bb63548ed89dd317dc48d4e0f8822383a770c65f1b4e1752105cee91dc21aa40328eed02f230940d480a1013e11f46a08549035635cc10586211c023c0a7bbc6210a913ba600f80211dd13dd64ab855510f13dce1ed89328c37186c1ac4f7180f20baa30dc61b09ad3dbe38c84d89edb130c0bf85489ed712a43764f698816126c2424f679992111465f4f65876e073c0c14f638ae63d8669e858895f715cc57d4f5f94de29ec32d8a789ebb10440658d4109153d6e047848a9eb3076c41c4b05960a2e127abc6370ab237ca7aac0e500493d4e04f83ec9cdf019427084e3080a39ba434c3c910d13d46010848a9e9f371414e4f4d89c2139c29880bd01e93d2e04f81189e930c1c1644f47803e008416480a109153cb604e809f1e593d160e783ea9e87008407c409b802e026a7a0c3c90ed5) (ReplayFast.packedGroup 6 0xd342a6849d090a15ac202900101f214bc32785c91d513d760238ef982f21f6a774c4bd1a313a4e063811c9ae308c46a14c2187a60a843424ba3893a121a597c2310b35283e25e862a8eab11a404dc417091d011e04d85b500220aa4023891d1212236c7dd8ee90c5e3e242c8c3210ea9011e04d833f008e191c1ae835f0b2208ac2ca8d5f034218ac7ae8496808f259404d85c91afa014c19585f90be623a4459882b0642011c50747db867e357c6a1409b80220aa43ed8d9f01361084597891d1212236c3df89151f7618bc7c48ba31fa61dac396865502c21c8439587510dce19a42349010965f3f9c19f8685077a073c0ba8d430456308468c47db80220aa4785890712ae23a44af833f165e18bc25583cb0fb625743b581610ab23346390853c990f14942948832965f0cfc15487db02e205d467c8e93165e321c00a8c219cba3082643c4271a32166a597c4bd165d308619f8cf9004a3e6c04c83ed0d092cbe3208e930c5500461a88010932303e4800410182f204023f3c32311291f6e7f987da8fbb17cc79e409b81363fec2cb4657877a2cbc1dc45cf83923f12253c3210c190aee0bc82a9068a0aea080c62909863f7a008c0110792040431884a70b9e195c396877d055217cc7e78ff3068a1f6e6af8fb71ffe166a32bc2a91e163fcc7c345cf8b6a173c39687510be6183419088e88b9f0aa42f985b51e163de42ab88e912c60c846cb8f90894f2594008c3c90c6204042e786570e5a1df43a882a90fb600447bf8557094e3e442f9865d0c72250a008c1010fba3df47fe8ba308420d1404b809907da00423eec1010c620f242e786570e5a1d443ed875b0e2a1954373877d1fe617244c885f30b3a403c20b84210956135c00880cf07a606ac627848d19a223ca3edc2a90fb623ac5d185f3064235c232bc8f50ff20c845d185b50e5a262c3a885f50c19173e08082a90b9e195c3ee8f7f0aae1f145d187e70fb92e8e6cf8ff88fcf1f142e48d9f0f6e1f8e1908323112d1ede3db86290a9a13ee23b8fd2894f3fcc1a286431f420ef41dc84a709760a8435483d3071217cc07f86630efa1dfc3a2871d0bae184c2ba897b0a4a13ea3eec5510fce1f8c8078ff88caf173c08082a90fb61f7447583210be6195a3dbc5f31ffa2e9c6b8465785523fe42e48ff1065626442fc8c208b9f040415489731f2e3c1447a83211fe60d147d08ffd09763284805853f8a4a25f2080c17902c218c415483c902023c2c3b5872b12ca255c29f83450c62321c4b1453f87923bb431887710e4a1cb43be84ab0cd214f44968fcf0cae173a080c3c902f218c45d181010a7e1cb43be85f30f6e3be479e893e9df317cc1e486310ee21c9432a86e70e5a1df43a8816100c219a42348f3d0f8e23847fd8cd1864233423dbc3450a7e0f24318876b0e561dc4392875b0e2a1954373872d0ea2058403085f3201a12ac33484692012404432187b71ff6165c20b8ef91f1d40462f98c87064233443f98ffaa01316d42e4864d0c1a123c24a84170342067c72284d702be035c406831d1029173e2e786808a7f05e41e4816100c218c44c288f50ff212ac7fd83210e5a19543b887510dce1c9429f84691942334630685b5092a1664033821105bd04065d183c90c620aa4475897302020c842f98cd120112e8e0bc8ba30aa23e5c2f98eed201b05e480786431df24032807c5c9072e2312806c06102f21f8c7fd88ef0642402c2cb8599201a108438b8fd50ce2089430685c711894036321834502f21f8c0ba806105523e8425385970b32105c21084d51faa131406b81fd1b1e20d2805c5c90c9a0cac2fc8cb497470aa4475897302020c842f990090e9e344479e8933068a2e8c5d3500985521f6c0ba80610c1a16d4247842120123f525d3c7510e9e1d14688865d0cc6184c5d34ba3868a0aa44b985f30fb605e44b6817500c214dc2ac896b1d263e8425e8fd5174618342da90098e0e08942e388ba97471d443a787451a2217645d186fea00f17cc31c865ca00b1cb43be865ca007127424242bb85760ef27bcc1791ef2152a7c3cdd113661532643cc870bee15d45d34f0b9f0e255a15dcfb700460aec2138f0aa003069c0d580a700f53ffe01184269ffb3fcc6af85989ff715f42bd8fd49ff33fcc2cb8599084235847ea4ff7884216727fac34b076d040603581009d2705d40b8817900c215f42bd8d411d263f527f9c6270afa3eda7f8c8eb042622ea008c3b9077600441a58f9a9fbf03e47ef4fef93563b227f6c0911ac93dfe7bf8ee69fd712742b54fe989522b62008c06100223f6a7f3cf2f1f353f967e983b69fc3005410782bb01453e6e7f08fd499f3018400d8fb68137026c24742a99fc633e421282a899f333e425a878b1db605e42a68d65093a3e6a67cccf91fc70cfc6b4c0f306bd33e667c82a98552241a67cccf91ad13a4e2b48e929fc302641614fdf9b8e0ee47eec1c9034d3f6e1dc83bb00c63f4a7ecc06100c60eea7ebc087012207ac6824fd59fa600940ba8fb69fa70d2c1a680249fa315f41074f4b9aae121c7a585209b8f069c6e381aa85530aa425a81790a9a3b6c24e8d350f1635947cdcee10ad534d6212840509090aa61548f9b0846158c25985571a6a1f1429584e301d23ee40128d41012215a27dcc34b0afa18aa7cdc2a91dc2158a3e9c5750bee)) (q (ReplayFast.packedGroup 6 0x40629b849105ba04042a088e91dc2105c6bb89070432162c4fc83990e5e0d14688872b0fa620ea2a0c8e90c5a13ec78587610e6a255c77b89068a6f124416e81011af623a4785833f0c8218b41e5875b0e2a0d741af8211019e3d8c2da864f0a46257c3c78956892314dc16e810109f6124446d88ef0a8223ac6bb83991029150631685512021124629b82dd0c8204042b984911aee12cc2958ee11fae138c20b8f9b034217cc32785b51bd61cbc39585d508d21252248c61509f619043408321092215442f989090432150459e83d3189e25c2248c62d0ec21cd424882191dea2422340c6810aa21aa2340c62d0ed634443ed84908c2b13ec320891504320c842f98eed0a822cf41e98c4f130514ee295864e8a6f0b740808d7d1af614ec30a88ef11d620542a8853685770d7c15d864e8c2b1a046bd833f06ba084424885510be60c842a0861512e1124631684910be62bea340c33f064217cc1ae82110a82260c30acb050fa514ee3298743202e0f2c47785378956170420d8529172113162e18323066f36843cc42dd82020b7427d8337098a3d341e98537120e3c2c29d88e912ba086431b85590cc21df4398858b082e1d1c1cc882a8a770cdc080895e8a6f18b44af8f5712b9131616e833706b331a4483433785ba13ec08085730c5a131419b83451e9a0f4c29d83590d0214dc4768637095e1564330877d0e621d741a985c10f3114de10c83210be6150433185370ab218546d7468191b6243c2ac83210be62e9c2e0860c8a7713ec316876b0ec20d6468887350a763d5c47682190b16185620b87471dfd14ee29d890e89f70f247dd4359922a23bc7b483c904320c842f98540866f15cc31683590ca613ec46d88ef11da23842f984af1e7a0cdc3bf44fb86423bb42f984fb0432150479e8ed7127115062b9877d0e621b7c3a2858b05be3dec2ea44fb91f63cf43c086710c1a16dc48d43598ae618b41ac88db11de23b427d88e086b318b41e58f8b0ed61c94688872b1a2e0d6227dc637095e1a02262c2dd020215cc31685410796131419a83450d5226447c5876b09f61c94688872b043212441c686148a83236c47788eb11da0f242ac8c250aa218dc7bc44c582020b741e58d650c863d3426283d302c23dcc7ce855112d624247b5821906421df439886df0e46162c16f8f7b0a813e764b68f690efa1cc477a4f73879618b47c5876b0e4a34447b48f6b095619a429e8559121e08642484f6b8a7625aa7b4c53b12ed359631683cb0d5226447c5876b0e4a34443958eed1ed205846b24f69877a0a848064eed9dda245277fc3991065369e1cc89089acb19a468bc4910fb708643ee88fa85bb0cfc6b482dd067e35f4080862d1e1623a41e587db0c860d741088f630b6a176a3edc1011afa0b7431687da99f315644ae47db9e160f2c3b086e30e5a1bf4610882b07960e4c09f81331ed624ca16ec33f1ad2040467c87db05ba058447788eb11c223b42f98f3d095615442ac8c0c99f30cfc6be80110c863d341f184c506ba05d408d83891cd632e614385db8a66193a16ec1011afa1f6c0b88cb90d0a0a8467c82dd0bb615447b945db87b624fa16ec5db0aa225ac2ac82dc9973158c1f68319061633e42ed855112d6156465c4cf987960cfc3168f8b0ec21dac39287411a220d74108849106b131a61c6892c984b236c47788e111da0f242a884ab066e1d6a4c8cf890aa23bb2354cf9d1211176e49f8393106913ee48a88fb121e3eec48484ab1a2d04060808047984a155c3e284bb02f21904634834d068a0cfc2af85611d06343c7df808d09f604640238f9b132113ee25d81790c8231a4687852f09f63da428e900100f6050c0d4404783d6011a080c101096a3fca080ceff06a205e47f9820b0c4a18a42618cf907720ef47db8d5f07a60a843548f3902023f842398ee70aae0b762f98da6820305e47f98629077a0a841dc83d319f23bfc1a881010792077c6b281a90a96019c23485db0e961b9c16e8fa311e53bfe0bc8ff30c520ee41de83d305423f7c6be890f0c6e17cc77f4fdf82f23f7c7f95017879620523a1c3cb11d50cde19b863f0e85405629589a8932319047b4851d0a5626427f6cdf10f31369e7f68da70cc523761e588dca02714bc32750118ec21cd477a500f8646170c306449188d20c841e5862d0caa1b9c16f80670ec21cd42c5841709213e6e32084b31dc23a147cd8c689ef7019c20b846909213de67bd8f4c98430c841fe8c211ef21d22806c5f31fd9402e2f98662a01303bc7fec53109c53fee12d8296997317cc1908cb89dff3bfc7f64ff987320e341cb880a9fdb15cc2eb420b82f23fcc310862909860ef4354900104163fb42b58657011e01ec1c48e01035131a66348fb69fbf18a46af84c3096a350c7ef420b82f2082c2a54ff382f21d5c2a68fed1fd53fc669e8dea9fcf1b9c39c4101896a04027e7c1790a9a1d5c2398fed0ad53e6e20f8fd29f0f11cc2a54f7f81e606b27bec49d0ac924be1c6892e9ef308446a14d178c7e345a262cfb7077a007c2624f5d8992110a262c023098a31ea3e0c62d1ec51ede799858c8577033c29184d28553146c28e84a10ad1011e07c81a68023011c0bc801105523d7448e88db0f7e1f047bc82bb0aae0c843db4ea9811e15aa15dc1791fe60aa47bc8fed0576195c31486230696) (ReplayFast.packedGroup 6 0x10ac74287dea0c739d41c987c6a0c339d43e34e5d8d4a0ae47d747bf872e0e443df8e5d0f8d2dc631a8b709d170dbc7454f87824a3e1a7cfc075092d3e567ca8f9e9f330f247cc4f318bc23cc2700c0bb1c0138ee2088e3a935f00ec4d74dd5807237527c3c1b31f0d269e02c89a6a0bf051c7ce505d8c5a1cb282dcd6301ed4166116835ca0af0d0c1af505584221632829c3cb06420ff2828c22d1a85413e04e809f0bfd1f3e11887cea09b017c0328496a0970454824c51d1912146a823cd690e9941160868388a087093c7a2504182263c0c31489c0a07f029403d503d9a5a06b25d1cba3207732541fd8bdaa073167c2cc857b084d3e3e2a88f8ea06f15f4112824d068e083a81ac6270c3e0e1a819c24d041d40c608783ea90430f5c410502f83ae0faa816c4b50972364a815c6db0392073c0d4502984aa0e0a813c57d04521662812c0c103553c3e0468f0ea04707146c950218692364a687cd0f1e76009280fc02502ea3f6a80ec4bd0829406e1a2820a941f191450750199d9a405e0e48656a02308d4806c1fd04150b6615282d891ab0f0446a4ff3884a12627f5c423096e139a7f3c1c91dae07aa703c06100c60ef2604c7a718ca2a6c16a8c089b1701947034c6b81da362a607c1d707712a865508c6b155e0b4c60d4aa1981e0b3416a8aa0981f2a441688c0e91bf0f6c1eb88de9fbf0f5c1d44329810e024c1944fd58af610842cb4fcf81ce05dc0d5469b82ee1a6a6fcc4bb1bf13ece0508fb29f7f0c1c18685e69f77073408d4fb3811e0ca27d1c1ff058d1b163628137024e270a7cec1cd018604627cdc1cf1b253e2e05082c09f0f02d40824e73878639ca7bdc31105913de607984e70c520d7a7a5c389070a074c08d4ee99e961d347744f738226082c4e08f6b862a09527b4cfeb0a993d8e0b781a7038e03327abc4f7134d3d36240881e9e970cf46fc4e81825e3a02689cd1307053cee26181771e76400c2a64f3b8a8e152424281771a813ce62b081730a913b2668c8d8f1d913bfe6c78b529df31cac2eb4ef78806363a71fc3db1c7d3bd60ea81569ddb325461382cd18e93b8e1c480c70c553b5e046808b07d53b26073835e8e9b19143a647cf8f9e1662719c0e7004936be2bc85eb1c6616626c7c34106860092684c4231a1135a61a38d688a1b027c6a545038a1a140c3154d698692009264ccc991436099c6234d65862e095268bc19f0342057a684c0f31a110eae1eb83c10cc2389c1d54d099b620d841a0802499a3191425f83490c55329e686802501d2138a612c1131e06146425e8d4a984301d424a4c1987ae23fa609c11307053036076836297a318a41c2492387ae0f6c4914ba79b8a0a5a5d1c3f307ea2f3a5c8c3d71a1120d641a8b3d8ab220ca582cb0507e60fec5ee4b05992e0fd45e849db822e276a506ca0d050209f413689f091333fe444c8393101126ae32189aa95f702fc060862a9553023c04f81ea93570d241c2499183c23cea4c2c1a902a206aa40dc1cb03a206a240cc3d71df91a6e26185488cbb15e415c85e70cba05e477183bb0632075c34d465d8af20ae42f385eb093e2aa42418411080a165c4c2859d046608bc28f85ef1322188c32686011a3e38b4270808d013a0bac1dd8f0b00a215a40b0819f0342145c0af8bbf103619744d58ec91ff220624d5c9ab1065206e0af8afb1d923fe440d4afb935620d2554c579057217ac03285e700ea36ac23c82ed061a08bc1148331011202bc0128175035126461de83b702e2368a4c2c2b9068a38b41db46eb8eae3b9c2608484879f0f3c375497d937a11445b248e98a3a037428b48bf849a39223fcc4dd09311fae046808b07d91f6e201843e8f3315cc2ea478f895222fa3a7c30b07d91d0e6fb835c8e4b12f470884148e4717cc30646e999a21daa36fcfe705bd197631b8559095e303432e46a987b61a063bc8efc8c2b154449f454197463d2a29bc1790771124620f84e685b7008c11b42bb819e105c274420b8c8a363a080ce090931011e1cb88cc80230044080898911e21fbc3f58321008e260416d8941068a17cc105896f05763ecc77084091faa261c10686350b7a0edc30683d305bb304c3a742bb820200441a28d69123226242f9864311e20c844bc8559174e18342da83990c9e14c441c420b802204044c485f30c860d144788321079618bc2a884ab0e5a1d6c3a887150c1a16d415d891904160e64327852f1071082e2a8862f0202004410589788577190c15d42db8202004416e8d7d072620e2023c011020223c419083cb131205e4023897909220d147a683bd07a617cc31b82a10cbe1df43c286df0e020b6c1fe806715511246080801112823be416ec38d1231082e7a683d31ead0406105810111ea0b7448e8219064212444b985371dc2105c2e08ca68a6f040447a82dd123a082c24889730642261410c83cf12fa18dc2ac838d128a3d341e986610efa1e1436f870105be0ff4033839903b220f407781ac892308641e7862d1f2e1ba2105c20b0202011c4be817911ea0b7448e8219079e1fe41908fcf0c6e18a425a84c3077a0ee4150831107a63ce416c838d0dba251468883e30cc230642ab8f868417011c10542dd867e35a40808ef9130a23d41e58d7d107a0cfc31689731f2e12ac39687610eb61bf4371871518420d7c067813f09a5))) (q (q (ReplayFast.packedGroup 6 0x384e7098a45051a2f12709c49b094200fc05581c921fa296470990ff81be2922709c30301563494528805d14aa099452181f1047e02ac6e281491cc228f4121866f1c2543f618c80b7094600740514e61815629141b78e61147943ee3048a589e2b28f41be8a4a86ef02b44d180af14823c54522812b036600ac02d808f011a43ec52790e504aa096c12e836500921dec33982fd0d3a292c084837706fe13ac7ae50fb815a3eca78ac1b305f61ef22d3c021003e0c5412d80b70b4e3c5222bc45714ad43e60eb85e10a9a15b287bcbc51a9543d601f80ad0145370e1b2837d1b8628f2879c45d149943c61fa8a40a1df375c01250ed835e06cc0d88a3d147e053428380c3023543ae1d98ed6a1d3436c520844f219d439e0a68a52a1cb023c0118d4aa1c7433452050e183fa0a1412a508f81be423c52450df8156014286ed08f052a292286dc451089a268c869cd2d14a5423e8698fb388a2268a746c08b0661370e09686d8800b09245238063000a268c1fd8a49061602b46e18a3f00b220dc663836f03e228f4521816b051e0b847d94dc38616092452383b31e89092602d8e8c800b00ec09e80050492016c02c8365148e187451f40058e06331c33980051d69092612488371b86000484750d984be435e521844f14ae11444d18d250156432a86ac3f31495434e2268a531a5a432a229c1d308a6047c28390d1889a294a229c451134605340a48a531482114c867ca5701be43361fd8a48a1970fec5204b398cb6292a289c51314bf196c52a4a5b80de06b24dbc4e31a762d12494c44508a22882493c0f71b0d235e1ed83d7124d21561ed83d71251142628485010c552046408825890a321444ee812f166121460a089b69027204c16982cd14bd204e52d82d1167120462fd829e8fff35a44e040d58222056a069c7ff01a6215406b885081a7034c06a88d68fff204c3ff80d910212cae09e812f165543260958108a18f02d46ea50c5877a073c1db50c1a1822032861c3d707b62492860c1db109939e62b490a701453576064818095a32b4473c8d5ca17f11442228a22a17b14bc2b150bb804610aa85cc0f319ad2b9e0768cd695bf017c0318ade94ef29dc57350b7884a413285ac11b070d3be616c82a51df21b72859c0930122018c03090ab07da0eea750c5b508ae3a82858c6430c9d2df6049808700be018c53fc33105d5064e53f819316f942be04980911c0e0faa29ec4af0a7942b62de87f694fb064c53e4b838126021c1974add97062b72855c3451c0d42a603280630bd5429e03280610a960254048806500c23a0a55ec06300c22af2852c7770929428e1168c0c9d3b109474e889e9e230bb41778f111cb5428601084c120ef153483b85469b67126424a841708d236ca84fd09d056a3f9284ec02502fe3f6a84dc41f08ee125a84cc06300ca3a7a84bc2ed212b02a403c50938afa08a444f5091913a246410a88da9f87397c21546bf9f8623c410988cc83bb376c06c86bf03b909160f882f50489423e3398048a11b15c469b508b815206b27f6cfed1675422619382eea08f094c103835c9d7712d427183c58a9a3aec2a342d9878a0b62786c2b507793b9e11785989877117464f4c0f884a1382603d04700492f4623d8ee6970307446074af78b7a3c32535c6450226147238dc4d109521c6a3bcc3df06760e9a37fc11302b518460d881b7036a2e7a0c6c197031a29aa307c62117a109f618982c884ef09dc3a085d50dfe18443bc42778f021d84307865e84db2bdc13e827704da300257bcaf704c209c461d4af7983e09946034aeb8c5e15543964a8395d6064c0c68a8295d729c40cb8b8095bb2b74527421f843e2912573ca5315ce063c57b4ae395c2063c5784add95e6063c571421f95ba063c575403180620b5410f806ca0f700ac83d413f825a04f409f89c2a10f007c07a5085803a10a2841cc7b0581420629a8182a0ff1024214507d836a2c8a83dc2730091031e0638120a0f311a42a3507783a2060273cc13303b22b4473c5075804a108c11d507380b6016453650718b2608ea837c02108510d3e0118021069e375a04cc36f01310c3e102830f04a541b605d8e150231371e6e381c7034d3eee0618fbaa0d702ac0f5506981163712833c28900a141961868e4d1a3d418e56d8ca30b3941860858296a01b02ec08e4ead8226057274cc0f106c53a1631385989ceb363c01280e306bd334e19e900d1ee5300e0798d86882718942a4854d0826400a5a4ccd30cc1274631486230a3526e668684e08fe70f4c11f83848fbf1cec3c047c7846212b23e2c4810a8d1efe77e8df117090af615e82b100211eae0e281808f4b018c02f82e70f491d9e0fe8252841b0b14160820d0bc915de01785770ecd1e462bc85e6848309042d943c3868a0e221d4c33907860ea204cc36d187d0226313861f0711010619c866a802f005c3e28557012e0224021803f008202643ef8c030a5e1e44097812d03d62742020c017008a010c020803f13722d0c22b87f31691026600b87c50132025c022804309ee39d43e3836d07da30fa00bd06106de1eac8318791002e011401f850f0a5e3ab43ef47ab9cea1f1c04c8097008a01041b583ed16b1005e3df87ab008a010401f80170b921fcc4df845d08ca2d945b4853108551fce3df87ab0fe6172400b8e99086a) (ReplayFast.packedGroup 6 0xbfc70c8a47076628fa1bbc509001e0dfc1a4802106ee02dc52c4377801e0be41bb8a488a13003c1788105803e096a03fc00f05e2007c03f8a5905f22924082825307d30a2c1448a5705f7119c4d14105801e01fc52c82ff148e3bcc1828a4b076628fc010801900263f4c1cf80b300020d941be8a3d019a130c17d8a4f07d2355c52a8a511c321ab46ed86d91b8604bc08242fb80420064009800f00fe296417f8a471de63f4c1828a4b07660df406684c305f2292417882fb14a2122c04790cb06610bee01080190026003c03f8a5905fe291c7798fd3060a292c1d9837d019a007c6868469092a11146b18a4c80ff01fc25181f1949e0206228850880ff0bc4301400f85e229141818a59001e17fc52282fb148e0c04525807f0766008400c80131fa6003c1818a59003e00042ef808114aa07c425f8f1b0a2a03320f8d0f9098615b2040ca4505f6291c1818a590bc229442e68301149601fc1d98a3f073e020c05980210a723864359870f0df211bc2ae840109d635cc527407f948a00041808a4b05f61b6c523400f948a0c0452582f100020fac1818a59093e29442518a4f0802129452a801305f6291c17a8a490602292c040807f0166008400c839f1fa60ecc51f85391c321ab4359870f08de17347438a4303e2003c0158509a1d2268a103c66d040e08242848a530046352c047846521fa268a336c023087d17ee2288a4e86ef11745268dd708a2119c2328a4f14ae294c56d8509087d0a061828de684f3119452941f98946000418690f5215a1d9452b412b889a293a003c10921fd00160028a570eca32aa002cc890806116c52640018256268c7098a41000229540eb90f6800304ac4d1808b0cda04ac4d18e13148200040038a3c800304ac4d18e13148200145278001148a027c0fc81cf14960c041ba84410eee13ac528805d175107e60008a45147e001452781af013e39ec35386f908821ddc2758a510a721572095c005149e027c86740059f66001451e808b21a205346e24005800229140d782791482001427b8a5503ae07445258a3f17e20c041ba80591baa048c09590691345001613c8a4103f2292c0e78a3f000a04b44d340058002291417a8a4903f2292c22889a3000229146938a4304c20dbc00241f988a207e213cc001148a07140e581c9147e295452584f70ee507e686e89a2802b31ec1644001802a00045208e13038e09e44d1400180020ddc09e801580020a0434e85fb14920a2400a8a4b21e2071c8478e60820b290470989a2802b0a0434e86a3000206bc0e981cf147a2fc40fc810514b2005477745fb87f60fcc52081c914950a06000867305021a5c4d1428180020a042fd8a490506290c01580488bf71a8c04e907b0bf6290a351c0010d9e268c35182871d4b119c52b46a38d9e268c1b28281148600ac02486730d3a1a8c52583650d3a43c4730c1c7038a28f436c8a3e8d4707240e981cf14821a8c51e4cab9c26438a3bdc441149d1b3e00086979c26433452040018002071c520800783a643da000c77b147a00040034687825e268a003c7631482072452581c5147e0a041038205148e0efc1d188ac8003268c140812b000229643b181fd148600ac02486730d3a001c34b8a4a800f06bc0e7801517e20412000c9a3025606bc88080070002000c0158dd514860be417f90c914921a1c523400782560a0488081af0d9e01240038caa8d9f1b3c01b8281035e44042588dcd147e0c140e78a4a85030974045805105011dee0458050850302744d1828114ae316c87942818502268a3b1c09d04a91a5e1fb869714911b3e09e8a41038e09e60978a3c83f3097413c81c9148207e40958377a19a268a13cca4b1cc2268c0978a4b04f229040e58a5e84f3292c3b18a5705161dea0fcc1cf147e016486689a304f20ddc0fc8ea486ef075c52a81cf147e01645f881af013e02744d182791eae0ddc527427985f209e4367510186ca027412c469781161a5c65682eca1931d8c52b809d18b51d8e4d1828114960db43b18a59134606bc8808a43005612c40248a3f0ce6074434e8a55219213ac27b8c4b149d1a8e3518a3e8ec71d8c51f81d114be292a880ca4b19461dea752c1fd14851d8e52582790ec5366e3a684428ef70fdc5244763817201640d7836d1ba909e604f808b012e268c17f830505f2291c5258a491bc2074c0e781d7148228f45f88a5502561a1c521802b04f20124339869d0ec63a942758a4f0272118452646879b360f8c620437780b2269c34384eb005a04e452641f983921dec5204015840a291c0fe8a4309d6008c00d80151ae6293c27b8a55094a07e41bb8eb3016143de1fa8a4aa1e709d452150cf8ace43ca865c6050c121b3e52b828b1491091e14690f68213384c86540059c26290400285a9219d00160f88e13148204b40d9803f048e1b3c6a38109020600141fd84f717e20c0c5248a5500c2296405681f8a19b0a248665067815a419a86ece1321e1423e1b68a3c9cc30a248474e139cc2384c86e8a4e9c2702ac7098a4521fb0a340284e139c26292c87e90dea1bb437486f4e619cc2295a869d0db149d398623190d29c27384c73050fd852a423e1f98a489cc339848478a4e9cc300fc0558de1148e349452190df052a292417d81f104ba08fc0e48e6104861b2c6f68bcd21fa29642e9877714a1)) (q (ReplayFast.packedGroup 6 0x303a13cc52d135109ce20b905484cf08442c5424b87964172103c1d70ad507e6073900083eb0ae42f541f1804a160415f81b788f617aa0b6c6270c3e0e1209dc5f10aea3be2040c6c50262050409d401387b62082006c00d18da0b4c60f400d85aa0b4460840078bf2180424f85ea800b023412c40018002023c00280071345002e1ba8242801307f4877400788ba29342288567149d000600289a3001200040408a4f000e00342508a55036e07045208a3d0016081c13c400d801602043bd400b800e020452780051346002c51e81c10025002e0408a4f000a268c2858278800f07d452380630102293c022800703e2291417a8005134600dc000800b1bce0174528849b0019002e0fa8a4700c602045278045000e0004005800d81460c4c87d400b9bf600144d18037000e07c452282f50102293c24d8a5100ba38c46df8267014207d4523800103f2292c1f686db06ca0e7c1d98243147e002c006816c83eb0204527800703e2291417a80051346099c01b800103ea317471c845d149a100c3bb80b71a96294452c80a10ba60ab41eb84331495081e0a5811a83e307c418a8a4b03f30fcc00341f1800a268c75281f1000e00144d180370012000462d824b14862954015827303f2296410382f904b611941b282f314a61ddc528805d0cce0bec6e641f98002128c0fc4007800e2922007c3071cd1001e00289a30bf600144d18007148a0bf425084a314aa2964181845d149a100c21f846514a6142c0078a3c85fb001486789a285f7048c17e8a3c84931b1c33d41f9808a26640514007800e295c1458309194632b4176832c8257364412a400785f60016002800682130c341984005800a29640fc8caa807743840468050800b0014003d0e9149d001601d8bc5000a295459c800714ae42b4000860714920c2c87a403b821229241448a45000e295c01d8303025500ee0038a570212292401d812b94b207e42278a4e8077001c52b90ad00020424524824921ea0a24522803b051e290c12e8e131482169471e8dfb060a379c0db8a5521da12840958a52860b295c52285a50fe909260848a490512291412e800714ae384c52082f1061a0c2c1838a591496291c2d281b504910bf6285811a85e707040e18f1484972ecc13c4105881e1792081c5790b39020e2528eb280ff0c5412d400f83821ef2004c1f10042352c0078365001228f400f80a104b60dbc522400f887a128452a8009147a0704059800f0936294402e8dd50246023c6e28686802729542828278801b128424d8a550a722942004c009002629641868a49062e2914132831914960c4c5238aad0012004c52c8317148a00ec0618a3f001a01640078da48027020c365800900fe29241848a450616292c1838a470026293c1b5876e8107030c51f800900fe29241858a4b060e291c1d18309148a07d400680a1001e02cc0108ded1b7e0ab40b685cd0ba614d42458a5080ff002403f8a45062a435203fc00d001202840618a3f00b2008408285ad1ca2435a009c009014210f2006c0090142030c51f8021037a06c452a8a411c26268c73185fa8013020c004843d149d00261798a590206000403f8a4b0026291401d80c3147e016400780b30b5a436c52081b10d1a092c41b8009198e372c52a8365001a10dc2ac8e1f02d90bce04186008497016441b836508a5040e0418021020604166a58a4e8207006400080830026291486c8a4921ea09ac4d14083802629140418a470076030c51f8059001e020452784a10936128c52a8a5114b206f429c85d30d221c3c2364083818628fc04181bd0362295452084a121a5020e041849b149e023c228844d1346439c6e24083818628fc02c800f0026291401d868d1b96023c03f8a4b0166007c528808305920e7c70c8a550942293c22889a308a604346e2408394a20164007803b0d221c3c2e6846d0a7229542508a4f080211aa03fc013148a00ec0618a3f00b2031400780b3003e0f4c0dd80830206372c08284a3094a127c3488a4f14aa294438785391c3210041d1807f08dd041630080828207030c51f81bb0026291401d8059001e1a3203fc5cd00fe291a041ca59018628fc0dd8013148a00ec02c800f0d1e379c3378705010613ac2898a4f0b5a10dc006824a8107297c0098a450076030c51f8059001e06ec347866f00420e7452785ad06d63ae45c390d904d6290c5248d27134501fe1dc82c880270004082810d06fa292c1f983f514920b5c520400f85e2007c007825b06920d940418a590026293c03f85cd001e0bc400f825504ba0fa452482f305ee291c52585df0bc20df41bf862b14a228f40658401147e040c4d18e131482370c34f870908d5040e09784b10056290c62d84568107004c527800f05e2007c17c8a4904aa0a2414584571345004e03f800f010629440818a59060a004c52541038042007c77785dd06921452009c01905e2004c000808314a2126c05187eb0106294424d807f05fe291c2f180210692366a041c00f01060bc4059801f0a120d9417e8a4b06fa0ddc51e855d14b20bfc17c8a4714923104521825520ce09744d1812f00561b24081455d8042169c6b942fd869201fc010830505fa296452385df0a2b1d346b94377873e14241b2800f010602cc1be8a3d06ee268c7098a41025a040c34f8dbf087a128c2508a5914aa) (q (ReplayFast.packedGroup 6 0x5c7e94e7b802e3f6a383c0170e0d39be00b8e6e9bc3005c6f04e5b802e396a690c0171a41346600b8d189a37005c68d40a3802e028a012c0170049343600b8d0c8d4b0e3c3524035806a152a736c56f139139a603a82ec9ccb0f4c60941f1883e07c2303c017131e05fc23d83b30c0d398e15c8faf03e939861a582bf076d38f62528e829c77033c6bc47c5802e32ac3e2802483e3005c214898f02fe07c2719c62b071f005c1c74e3181c61d0e00b87429c3f005c1118df70afe331a70cc1e91d9510ce00b8432892f0ad403a8e19080e104424b4e19802e407c01283b320491d5e00b8ee50eae0ad46554e13a04606b20f1c1c5033a078a6fdc41f09c137c600b8e329bcf007c15a90229bbf02bc18383309b9702ec08d4af78aea2bda59ac9c7027a2cd2699c12f025a27825acc4a90dd91af60798b590d79301613a826b18091c7e20d85710e3e3c22624c53509052d6631484e68b53337c62485a9199d13ce2798b5e8e2f1c5c2db85711a6514de19f8536813302645ac4a3b99f6114451d4a1b999a114450d49e784ca279a4decb2b137a275e09689d6968702645ac836b1685370e4e486250ebd36fe2f380109b7b13cc5ae4db78ae216dc2c34da9857e0ef21ddc2b9104e0eec313834503ae368c3524da58c5a3c9a5c5c4b50d112c8e5c5836f164527162f285eb0626420a4d1c31113891db63b689a31451335644b839711b531e629786411e6d2fc666f8cd50ba631e235fc6bf21212216442855911051816302860b196924560308efa850b2fc448a403b850a00ea6d0cce9088a33ca6cdc1931501365e678844f19fd36562318d5797de0fec6544d5397f60fec65a4a7580ae017453a437786ee0edc6c94bd399360fd45e947a18be61e82698c091157a0faa13bc5f304ed33b6322851d1cfe18a45074c079a1a139a507ca0f180d339e02c8f5689e713cc27b84f1199113ce66584f319b1334e19e838696a30fd41fd8b50998f18ac655c4c309820092651c1450176385408d4c8784ea3ad25e1cbff17de16b45e14c7f8af21c3a636c1f5093e1a92590c43515b906e62c082b70bcd06c60d881b9036606fc5bf41b1964206c40dd8b28964341f45904c5d825e049c4d84c5b95aa04dc4dd4c4185720baa576c22d06c5064e1fa83d307e6064c5764247851a091c0118051011a0952005c1bf06ea36dc0054c1180c63b7a4acc9590836259a5f9c943086a24e25f8c559121d2f162bf85811ea92ece6768c7f0ba6339a52bca571a612ea66bc8d8707cd269e1f38fd30cad025e6ae89a7012e26646c74b4d80b6015c54e4b398c5212dc25c8df70d792cde27784f116b12cce6f4849496330adc2c0903296170d247364adb87222272558cd4b0a411b0e3168ff085e714ac179421d8d860872556cd69004a16046fe4aa59a96276a52fc3eb2081296601080fa94af322473f4a5585f60c543de4a4d812635a45264a5387ae3992528c2210049293e6b180fa949b19146d487fe9497023476b9028949315e4523c5c91dcd29161458ef305cd290e2f1862a94830c941938e78907b222c0ed883c947f141c1d28b4e947b0e943bb851887530f5c1d449c58c4618a400a49a78192061a3b2c5b70ec9002e180800a9347113c85f499988ee4282494c52f0dfd1abe00f8f3a8b171554357403f807e162a45ac1451aa522be101907090a7051483641cd80ae41ca0c4c1cd03111f3e2e487ce90a3191471d483786963f82410c3491dc51abe1e886ae90270f047ef468f887612522a1c5e50bd6128c76e437d8a860df201cc039037e1a3a3fec1cf17e51ef63108ece8087010c22689288087010c22c8465143d010e0218ce08f07187c31385048b7f0c5412c42418b7e090213ec1ff04f918fe320864e848318fc21a82408ddb18bc37640c7818e1b4427146e98aa60594374471f9e66161a219c225086513e631b84a909f21c7c3c1477b896a392a3b9c07f02ce0eda3b7c4770842125a21ec057006e2c6218fc31f08791d962b88f230e9b1f7c6da470f8bd61794382c3130c011be6643882d0a4e25aa36fc05b1b79175e2eb881314b91b3e28e80bb11d11b2632090128d8f17d477e87df0b611b161878259062a0eda359c2bf041d1ab626f8d6301f11a9e1c38389062a04aa351c1cf07d91a7e783872e8c0717d4301469d867a3ba234bcd951ad24042348c33b0eb91a3666984ac8d0f1cfc6da467b9cd612b2339c56f0c261ff42f3466d836e18944c746678be6377a303c38f0bd5180e6cb86628bff0f2c1e08852808b011477b45fb8302061c0e885468b4f169c45a45dd9e8610aa2ebc06710262cdc16a8b4c8b9b007c07b45bb83662c2a2d9c01f00461c1c21545a7883622ba2cdd0071be237aa2c5c0ab1bc11626043809103d115b60608f3e8abb175c6a683a68a2b1b4c119859c8a2702f40c14509814e01e2282c4c9087d12c626184c11a3111be01182c1058e0c4c75844578b0206da229c01f046d10f62e185f51b4216ea21bc6df0b1110ce369859a88030ae417643e99b1e0d821d1c33d13820454012439d867a082a1bfc02101e900360068ab115260b34552437d83a23df21bbc34520410c1605085e709150bf617e8b33025e277a17ec13d025a271217dc6210c520e1a17cc4350b65010e494845d144900260218008827f04fc42842f38966) (ReplayFast.packedGroup 6 0x92498cafd1b5626b461081ff00c610146c58ea50d363d1a436c3f30c19204e436892112620594409488b92e6155444544e7a16e03c427345158e621c4c26bc5870c2e135a00bc4252126005a1f4cb6304660fa407185150842438a1f4c23306c20fa43138ff687d308cc5b183e894b70e2c879452d83c2296a0b1c52d02c5142628482ee930325bc2a88980a1b33a9488480249fd7391406f82ee981f03bc70391171dc5227e85b90931a1a303a273c425113e124486c84e6945f2d8c5178feb1b1d445e1a582b5077a43142894d199faa346438351159b1e0d7a889c555105944461e683c910c901de8858076a1ff43fc33f510f8b2a26b2886cafd1bbe39a2885cf792172108c7434f4985da3d24177510982ea301c4d35107935a362c61040778cfe03cc03b50fd9d2225d2820d04101ed238e1e083cb11c54246184825a90d70f341e0886aa0c3343415a8e488d7b08c435e4e9d85d20bbc0b39060818b047408f80c51ec5227e44f90b721223a72816c32111ed3cd62b88f349e6f10fc20684e09c6343f47cc4d09867e38c2643cabd1e6d010631880408eaf35ac3ab45b3803616ca35ecd0921721af259cc02b190d29d685c8b388d5f008435749a380b229d21d7c3af1345124625b84909fb318b43ad4dcd806e3732428c02110a120de00d8836936f40b44db4ecf9fb23b3a28acb630a293b767ec8edc9d733f6475c4af78c762bda743ce8721c53d667ac888690eb0f0443a4d09a1723422473c3cb0782239a43bc3cd078221da844c0732111440e177910305d944167348afd22070c941644ceb993e18246755101864a0a62216cdd70859252620d8948a1ff09cc7bc4d31812634c27cbcfd31bee0d8a4a8d0c921fe3e5c1528950a1ff25cc152894c8c2b185449950db9b1e436a87ec01111a923761e488dca1b739d400f87428d7b03cc35e90db09cd0cce17283328dd312bc2ac86e89c6338c46bc50fb9d96074c0ae50f992e2155444448678792219a87bcb8b0779368e0af80bb02b92dee0e78da2857b3b343428171057a028a53ec16705d11b7e2e986de82fb05f4472854b0c522e02472c17d0a992046408829c843f0f2c1e088e4831b087c0c68a7d16f541f6312907d0da53c6678c8982a1eb0f341e5884090b70f341e5885aa1e72d141af50f1a1c6088c86a50ef9e7212ec34d8fc6a1db008425e88e8a1d3303487383610ada1b3a873c629068623a2871cd8f06b943860eb81d30a3143566c78df106bd23561e483cb11a9434686889328d470cfc6a190d50d46357a86ac33f1a861a0c1db4f579eae25ba717d0d51175069e0108e7480df05d475281ab077a069c066806f1c5e378286ecafd2071436e1158d0ca1b312e468c4ea188460d047e94a1f9d42113c22d8a1e84f314b42598dfb1dc609e286bcd8f1fa60d7a2b0c4b30a8e153480985611ab91bb62aa86eca1ab155442650d39c7e197a868c55510dd433e177810b053d43360fe8254a197023c19750c991d6154447750bf861a0a72847ccad211d428657d80f6a0f33f7448446a78c4e1a9a7c8c4bf209536b67c890791b59427e1a287d2a13b089401250798aae41e2848c57b0afa3f4a847c25506120ba2841cad9120141f607484e699a315e46685075822a1a9a6e7c2551aca373a839c10f07c60e0a838c1070705412e322904aa0db22240ed883aa0d3073c1fc47078b3e1084383506782b6437c0ac505d8afa3b8a82ac57b14ad4116047809f03d141066b78afa90b30f2c1e688588ddb0f4406c86eca06701f40585029924e40966b78cd0a04300442bf8a0e82570bec095501f896614827d8cfb113013ce625d8f38841b08342f443c5896a0f12754c08b1d5121d61e68874a02712d4315501190e61cb2803cd0d09c6138420f8ee29fe315ac0e8854c9fcb08e41744fe1859e123a2ffc3cd0bfd25462a8895082d705ac0ae4fdf896a393a7eec55510c93f6e05e81869fa703ac0124fb3869241127d7c8211e953e4e126822305353df66b4862a9eaf15544434d21867a361c690835c9eab30847c989ac95d70f345754f3f867e0d746af8d791e7702f407b4f37867e209c0ba86a48a6f05e419f85370eae075c32b4f338902179277dc07503513be677c80751df516ee01585ba9e3731ec1634d378c5a34da78acd0d09c53c1e0788d86864f0c9419380a29a5302346944eff838e047a77dcac709c612e4709ce13035537d66fa84e885cf0cc41734ef989d237d4271434f869e10a277bcfa90d813bbe17482ed01520cc2042c29b010a0a626e3cfbb1b8d3ba67ce8dc6980f073c7ee4017802e301a608c0171821245600b891499db005c6764cc7802e331a655c0171955283e00b8a0e978b005c5e24aad802e2ab26c0c0171b012ce600b8b3894a3005c5284a41802e2902771c0171ea9293600b8a4c934f005c4d34543802e150a34bc0170d2d1ff600b87fc87d3005c1f444b1802e12c228ac0170a2916ce00b85b28747005c1d1456d802e15b276fc01721dd1ffe00b87fe9dbb005c84f4ecf802e4272369c0170da539e600b8e789d93005c83a49b9802e26e275cc0171fc93ad600b8efe9ceb005c73a4d0f802e343a752c017203d264600b89909b17005c6c54e87802e3b2234ec0170d39329e00b8ca69b1f005c6c74d09802e34226b4c0171ad137de00b8df69cff)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd0c31381e7031e10e408e8563027e193c41a8e9d0516314c41246339b8a042c05682ee88731b3c20581bd88721c3a0c7c0dd20b208b43268085219e0d04192825a81bb063c31988e506be037407b80bd004207b411882231d16079c4be8b610cae0ee43b9808b013e2e042b0899f1b8a352c37c813f03792d8607b80bd018200841068b9f15631904367497d81ee030405e898f004214cc3208ab1041a14846a78de90931239619f8d8f08de44ca319c0dd031e08c4111897d11ca2d8437c86331b1e009421f835f017a2e7e37c823104463a2c11880431b8a0a4c7548d971b42193c7bb8be88c6701f40f3802101ee0d7c6bc8ba90c5218cc5d6913a96c3063c11880dd12fa2394111864120da363c012835f097e02f4558820d0d9d25f60c7823100fa03741118e8b0a6619045cf906d1b1e00941af84bf017a2bec2b7897d1563195c04f8b81156125f6118807d0422079c1f3897d1b8a0a4c0478d4b174244d45b0844f17ad44d642a85b911ad25f62ff8f7503ce25b46a587770142023c19788110b6a25f47b0c62d1ec125b61f38af112da004a106cd4b016e1ddc050820ca0db008407b8d790afe088c6ac8dc51f1702348974d5983ce2b444154b9f8a66079c7ce81ed1ab2142c19f835b0232022c6e28ae0933f269c28690e091cb07b46ac86290c46189c19f8d8f023a44e4873463395a2349c5d140dd831e088c86b857f0042343411880dd0c660cfc31588e51b8a022c75487c503052396010857f1a1a267c24088e50f8a15ac25285e4933f008408e81e70306027404f8f8b0c023ac441546338462088c3198dc5011a15fc8974633900a008408e81e70c661244568807d227520160108bac8c6717fc1f38021023a15fc10881e706b644d431581870ac618cc7c58013106a2e7c5ee899f1eb237cc3df819110093e2e2b182fd027e2fa43258b348b77004c7c540dd831e088c86b857f1a1a037419f8f828ac30274045832e8307060c32b42c19f3a35441dc40dda1ae00840f3906d06be1244311807d01ba158489d8ad11b8a0234045808f058215a42dd45618afe12042b0513b80260f9c0f38187226f2a0440140dda1ae0d7c0108d0d01ba3f2c022850b09c9064e0c98a5295c30f9c5708a5315e141b686b857f1a1a0d6c7c1501f87ce079c0098bdf1eb21efc836418f86c6063c0ca4ffb942e112c6644f8b8ac620d466c4ea1865e3fea0c7c35d06c6063c7508102831f0d741a08627031e02346a1912e96a330a40968b5098532f243048be096c317047ac460b8c162f222f6cb61025a2f7a2ddc6270c46407c20586010bd9063e1ae8363017e350c1a08fd3226a061c1f381e704ba37146f48f8b002644dc8068563106a2e7c55d8a1918522d7c5ee818f0b7544de1b1835d0c4618a405f852b11d201147704f8b86c60d741a08fd3226e37141ae83631a860d047e9913503ce40342b1813f05fa2fa43268b34989711047c58c4aa26f0d7431386230c52350c89b91398816271289bc35d0c4614ac873513589020f12899c62721aa363a898c999214e0092897c2c1000d2eb62409076964f2eb40988b26a25b42a4507512b8afe33a46a08600a1ab11e42f54f699ed215227f6c8390b6e20ea5f4cf190b6e3ec2238c47108fa15025d0c82b174204b45f7844517d12e865b3844516d92c8e264851c93af438c11390d492e7106c499897312e218f47f649899282254c4c48ba111e125f6249896092af106c4ab496d92fa275a0b2c93312da21fc0b28b22a10b300424a505b9912352c842851a8a2f145c2904a238eda288c28749a5885e1db20c6c9a504d6063228bc1470a2d30ee6dc9057023127d6502826513e9281661d846508b2281261dcc3b141515062a080210911288e26f905a9443288c2318a2095e32bc4893c45d224d2bc6508845119752b8656e89a508962a0c0008af1031e2b82712ce250e1d44a622e845119392bc6578844b15e542e66368e2c9447288422c84651445421604f8bf4996742e40798cb2946b10bc8428e5301e63c52510ca2108b6117451a5127888a284a5fccbf9025a2dd2892c065080a435a625c43b1895275e74d89d7025a11144df4cf999f2257a3d0c18f0f41448e032847921b53a2e217842b080a3ac4010857f0bd60c4c16080f71af1312e62585ec837b44640de89cf144a282c4e18a3305ea339a0dec451174a2da46788ca5037a3a2a4fac46508b227d2131cebf19d10926124826293fb09844fe4007800e179a890c313058133a62f385e900ca0e3a510cce908ce288288fc9eb08a230aa88ec465089a27da88dd11b04ca09ac505511b93f609ec61c4b8997120dbc1b58b5c97132e24621511993f611446284d339896105259acd331669382e3c187db0b2d1ba61e386e898ab382c5504c019b161014115842a943f114462a402984f609d41358c00804f00a40138000940f28142228a068edb287c3b6497d825e11744be49d793ae25f288ac5bd0b82261a659c41f222918163028d030c1232ca784c627082937be20d8f6f1bdd07b60f6835e8a7f14fc4b947b788361edc7845109804203da517cae509be28ba30bc62f0ec21cd420d85870c2e2b62879c6d31ad237f23ccc84b0aa221223aac7310e8a37ac3aa8798a16f154c43c48899112154c4c15093909a154c4624ff7868a26646b44b6382ee) (ReplayFast.packedGroup 6 0x266485390da90271f3c03e88130bf20f9c438887f9f462622438c7cf00fa204c2fc883d87ce0d7431486231e362622409c09707ca14bc3e788130422088c42d81958bfe18b43ad8733170a21540ca481380fa17fc316876b1a22195437b80970bda0f94291836306ba038c0a98335068244c40c385b50c2e1e9e40987dd21f90f963e7807d0bda17fc1f383e504223e8c2fc89891eea18b43ad87330a4e2e142b9898a87cb1f3c2f6807d1eea17fc1f3835d0c52188c78d83e50c9e17e44c485b510e117ee46b88550c5a23a21f2c35d06820d8c04b819182a619340c3c29f21220a6a03ec09700fa20f41ae86290c46189c2fd407d812e1e9c04b807d030e25f43e785ed085e008c2bf8c4b10fe064410887cf0bda3dd41f2896090ff01f43e785ed1eea17fc1ae86230c9e16d44b088718c5a1d6c39989571cfa258a0c3c641030e1e9e44682231cea018c00c8093225642a20c3c023004215fc25e912f0f4e271404e80a10816379203ec97d0f9e17b42178f75012e14bc438888d044601f473a8019012a110c853818690e3025c297897d0f9e17b42178f75004600842bf807d10fe312c0c381918902130420a418784220f9c0c383e515e2054c0aa814d052600ec5408191013221c21f2c5ff032b065430983e490ff25f42f680970a5e0d8c1ae81530c461f3c21783e710fe2bc24bec5ed1eea1f3c2ff894991ae18b489a885511d334f4098488d86c60d740718627068242a4012487f8afe10ec20689c490b744c44cc80191ce920f61119123106215fc6cf8e74906317ac89085e48f4f41dc032848121b5182e6c589c48bf7448c4e245ed812e175e078835f0c523ff21f2c1d50c5a37cc0ca85711e310f165fc8be917ee04b45b941d58f7e216a0cac62d1ec21cb45f4877d1be635fc31b86351279064e5fe83fb196d0646227818f888a330a0a0c1c7187504c62b88587083625241ea892a825f04c45ae812f142d04c609881411375047650b845119910376369859c812f025c0438abd1a6237141f281e70f2a355421c4097812e08b45768195012e41641168629067e0d0457680dd1fa604746fd8e9d064a425416482ec823b025c576905906823f4c116833f0c660f9c1a181e709be14ac08e896d08160f142b1818f106a004c660845d1431063e517852b20b20cfc0f38343023a19344be409781ba063c79f818f01ba025c0c8836306be188c0c982930c9d064e6c783430c4618a4118821107ce079c327829103262e8c37c90e7008a102c2fd848f00fa1e9a0c9c5ff07ce079c09f8f9d03aa04642a4808b1f2a37a42eb8193150214a443f41938326235a2ebc3e703ce2e8a0c8c1911b8a02b40ca829307ce079c327864109cb1be45d1419187ce079c0c8813f00261f3c2fc80f71ade2bec32086f917b633742f9883c812f063c06e87cf09ca0d8c1af82110686025c6e2810b015a0a4c04585d714b617b484284988bdb17fc0f38f75032718b43b0873507ce149c5c2857310aa2a0444640979b1e0d0c3138629044608443e785230bfe0f9c0f385ed012e44c47ca81931bd2385c046808b17b204645688811002616d430586170f8220c20c9c1e70f4e064c56847a787ce079c0099136832714cc2858119013a413c2b088110b6a3e542ff83e703ce2b840c984171a7e182e7ac8c288bdb1f3c299842f1ab2190451f45d787ce079c7ac88d70c162f7a293c5c11ec113960c780dd0f9e03dc29986411ade42820c8c5cd03da2fd41ad85d6831f03740c7833f1a8635e43518223046203ac7e9809d014234340c181911bf62c9477b8edf0c8215aa0c8c1910c92383a0c8c6c10a5615aa0c7c0dd031e084411182311a1a435c01084e51b8a349c149803b0116046452d85ed17b2023c04585ff07ce079c32786411d5211042708f69082e064480f8463174506461f3852711ae294c42a91351a7e2f0c0c88b268bdb13946e2808b14b6063c11190d70042046406e803b0526349c0858d0d04620f9c0f385ed0a563aa47b4913b0326149a2f6c021011604645ec808f04220f9c0f384df0a563aa42208f690bda004c80f883508b633022f6c3e70a4e215489a83f51785149e2f68be9170113960c7822321ae008468681e70a4e1e9c1af849109ca2b1c311807d2276100c56888e902391e9e1118d0d03ce0d6c3d3813f173d1e9e010811d0c8213245584527831e088c86b80211a1a079c29387a709222b4403e913b150e362c83b47a78c92137c0c7835b0446149c86b81e7099225b2293d0d7004214ac08e418f87ce03740f3836306ba36c4314862306823e5c78d818f173e1e9c6e2810b015a022c5ec811909c2100c4748b5111be2a8429389228f4f1e9c09f4b9f89c2107c41547a797ea175e04e808b1d41063e1ae80dd1b62063c6e2808b0232042c31486231e36022c1c580ad07ce079c5ec808b0a563aa47b485d716a2205441a87a718ed175e1f381e70026237c42a85d7025a17d45e98bc7059a2ee25c0cb5f025a2f7251fca3f0a16150420a4b61811a096a0c7c36306ba063c26f834103ce2d8414b825b0a560284220896c96c3063c26f81e712da14ac220899f8142432a0c7c52b2019037606e822d15da063c0ca497d87ce2cd489a8439887204f409689ba88732ca409789d4831f037482c833f0c520d0457690d7100a08b4311863307ce)) (q (ReplayFast.packedGroup 6 0x14541168aed2146033c319813112c625942fb85ec8263235c0ca8855002604c4294872f0d46344439583328a2b01f406f806b082a100c7bc81050f9e16d4206843108b6258c4b285751b6a1f7c77e445b91ae2154098872f1a221cac199845a843f239c2f8821e88b7237c1e585fa866725946d68f0a831f16942d18c3e80d71f3c03e806b0a82063c2038021085e03cc33f8aed200235ec8048515035a40fc03d8333011a20420c7c54100d6116c01180df00fa3de40a0905906ba0b1c11883e7031e235c0ca913508362ecc4b2454180fa1f3c2a0864d14691506035814106ba19341498042828318a4784406b8f9e01f42028f79004605040358471845a428c319818680d70f9c0c7876d11ae065442a91350836338c21a892302ca40fc3d38d2d035a06a4324806b20be378a0a0c07d080a3de422d814120b208b457690a30c4618cc2388533008511c620884050a8211c479c90ef17ea290414b8a45034625b20a0c07d080a3de4208845b00460f9c163864d0c062bc41498c0d0e4a0502301c07d1ef2237c0218295052640fc3928aa088b7037c2bf85e50e6601f42028f7909021db422d822d214618ca22dc60307ce1e9c0c7c18f089e116c65d418f831e33323d3cf0b11be0f2c4a447338afe1014011807d0c9a010c1498c0d1b8a18cc7c5472586c6303455886f88d47235c0ca885508363dbc098465580fa0a4c6068dc50a66022c6a78fc681bf01f406f864ba1e2186e5738fd681bf037c03e85f9081e1054251870e8c0708c408145e18c46271220ac065081643c206fc41501be01f42fc87cf0bc232cc21580230042102488388308bc341347cf90f109af15fc23790d4882b037c03e806521e211e42fc40df8f9e037c03e84d716a603b43148627201210bc20a8cd71d69135e3e780df00fa17e42f09059045a135c33f842e8bc3150c3e780df00fa1784217906f00f603cc53a8d7b200214540d645e18a86371406f807d01b6010a2a1c08d011e180228acaa920463acc2a340db8bf23de429984d706ba0d7c11180e709b242a406d90f089b317e41c785df012644aa26bc6290c4e105485490f08323064418b90be83231804865881081bf037c03e90a301da01948788021093e18042fc808d090201ec70940df81be08b424f8d1f1d39037e03e806521e210147bc849f07ce037c29986011a3e023404e81eb09c9037e57f807d00ca43c406f819086e3010c14981648323101406d40df80fa0194878862301be439c2028f7907ce060e37c814180860594733865481bf037c03e806521e2127c30085f9013a120470240df80fa019487884051ef214cc311807d00ca43c420880210a423e740a081190116377204bc44d08ca28aa03ec37101be01f455e80971a1241440c884d700420cfc0c184c10a8e15ac05084a51d621a8a26bc07d012e0dc455e8d0920a2027404f86a30afe1c3a0c8c07d157a025c68480df0c8206421b8c0df00fa2af404b8d090042414419f912308ee1a8c04e818283230cfc7078dd7091d05960b2846308b2113467141658322368206fc09700fa414455e8d09004635e46b88d75067e1dcc06f8165081e1ddc264864108820284047809f0a861a8a0b2c42f134a054c0a2864f0c8205941b88da10a4a25720b2c42f02ca0dc6231819188b6113c67041659b4211646268b6706de24aa06fcd431ae22af4684833f0526037c26486410c961104047809f1c31037e6ba842f0c9a010a06dc6410e4901f63e7809700fa08b474c90590682188c2f0908910e2216c06d80df0c9e41645768adf0b6a05942fc83410c4618a411683e709b206440a78145052a0ba4164809d055214fc2f984d6832305941f381910a7e158c70c809f0882449c30d8fb10f4e1b0c29288748323059406783410c4618a41f387330a2e14742ab8111224e15a405082c904b60ba488e831b0322180c4c3419183220dc43d385150efa19823d3c62d10e61b0c793897489b313640a78655852a2e8a26cc7330239059606783410c4618a446b819510aa106c26c816503221ccc28e81450ca91cce0228777091d195628b851d022215a41b580a104b644720c8c86b0d8625120b2c8d7032a106c6f788771b49037e03e90590322025a06dc09700fa178456f90db15da41641a0822d10b63f6c74c88710c46033c313862907ce448c86a8eb1056617bc06d870f02ce105c70d809f208a129428b86d10caa193c0ae80df09b240ec0b2862f0a4a25ec399897882cb05944a644d991ae065442a84d90c5a1494399c8751e4d1956067852302a6061c14b85b5063613641f3861b1f6218b43068751151e404230dca1908a2332a26cc8d7032a215438b84d88bc301f41169059068217842ffc3e50592023404e80a100f23c422f6ca1d08ba33122f0c09700fa08b41f290590c46189c74c8adf21b60acc21785ed0c9e036c2f2840b00863b0414a82ee81b7189c31485e101b618022f6d05903230d04576822d0321135e5f083fb19350f9684b82e8866b1f0469f841b12b506561eb83db124101f63e7807d032a17e41f3887f1079065604b85ed07ca21c43e7807d0bfe18b43ad873310260cd41088223170a216c4b881950836190430d8d3e866b17fc316876b1a22195437b875b0e2a1ccc1b1835d019e038c19a86230682193c89885b50f4e106c26b48719f2a) (ReplayFast.packedGroup 6 0x238c1168fd7141e43c4141c40f0ed908c601d86751b8908b678582110b6a0a1c19a838507a6261c3858f0b0d01083632181d599723d2a0c9c105032601242fd833d1b0e12b40738223225a3f5c1c74193820a064c02486d70f8e36246c384ad01ce088c2f6838f085e14cc62583708327041433f80f31ef229d435e8223045a0d7c89286a30bc104161068abd067e350c6bc9059044608c40c98cab009204143228a0f03aa357c2c184c90f7e3cec2978a6a83ab083419f80491a862af41118105141e19140c98e1f02fe0ef42f18e22832708346bc833f20b2350c118822304222af41618193009244b42b7857f071e435c08a89c107a61c340ea8f7509b21df477e852712cd07560ea88588327083419f8d790092190c0c98d43044641641618abd1a12192c2648231085a0dc40a9814707120a1c3b64193841a350c6bc8223067e4164161864b0092158c321823103da144c0f3803b05060a1c0c98be905fa3fb2325cabd01d634341c78fa1009118ce31b863512fd180e126824f0c65083608280490f9e0834325820d00921f3c3df90290209144e024833d03da0e22106c5910f7e01240828645067a1b5c2fd91090a26180c07b81ed049e03044e0902f041a14823dfc10500920cf43e78dfd20fe3b82082c7bf00921f3c3218591067a10bc3d380e30a26088c3e0864f0526041402147c18a26088c02485910f7e1e9c07187cf085e0cf43218153028e0e2414381050ed91e9e3d384ac8f7f01243218591067a03ac0788f4b049a144c01d8287020a288a3d3c643067a07b41c482870a6642c2399d12f01423892394c29d0ac238a46894725849a093c897470d8c5a1c2e317896e8d4718942bf8a8a8d072a0c57180008cef375c75346759dae0e12336ce111fc1192e32584ac8cab0a1c256464b844627341ce8113049e00ec0838157204a18ce322833d139a044c698902f141e15b4012840f0a41180e111833d0c8a44b41c483850afe04546988df68327064c59a88348bf70cf44e6839d022617ec698824f0042038c25f80cd1a123d122fdc33d139a0e74698824d071e283a2fbcce900c60e3c79980248bdb024469890a9023640d22ddcdd7137116963df87f316e1168e2648a6a8b23361c02445418076056a28ac7290ed5144e25680488a23150c59944e5894a1c3a26ccf750e5911c615081610cd911be7d48eba88d71ddc3608c890a222eaa161cfb70586144a22fce9b08ba3a22161c09d0586431222dcf9d0cae074c1dc44558796164220ac68308230edc86283ec825b137c09643ff8eee0f642f243c58142096a09bcbe708ba277206ac0d503d104ce09989b1027a2bba099c1370266275210ec21d0ce904b6884842a818f071c0634127824e04cc0968ad4824f2bbc0938b28837b16040de43339c1e009217fc33305fe3fea1adcdeb1cfa20fa199ccbb1422115465f42ff88be111c50942bd97ae0fec6484191841a06442bf8c4a843f0f9c2dd421b94a6248c5908854837b0e3c26c806319d106463bb820d081e06f2082c4c91a823d7206fcb2906de2eea06dcc5d18b501f60428b611b89012603e8049157a43c419f90590022036c6a1823104462d4c6bc8fe301be041410f877303220a9c2b18eb105820ee410d819d0df20f12153c179098212042a6421f820a012403e833f16a63f8c299421b8ac620d4629882283231fac0b48f4e820b012419f807d157a43c482c80110afe041206fc04900fa0cfc82c8011157a43c406d8eb10afe35e45a98d4304623f8c1488293085e041429986f901be04c40c1c441008504c60508f52820b12f47c140df877206745d140db80fa012419f905916a6036c2a18dc50321036e03e8049067e41640088d79157a150c06f83b9057a036c0d08dba81bf38b418c8f5281b701f40248fe31a8608c4217854305222af4878833f20b200442bf8d7916a60ee41db82bd033a32bc25180db203a1392024c07d0092192a035d03f2079012606f806b1d6201247ea90c302160f9c88a8cde8093037c0358eb100fa01242018cb321860f9c0858ccf020a04c4606829308a22872098c5330df23372085c5f3194104161f38105052628742018451199d04163208403003a008c32690e8809301f4035802301be3ac4082846f07ce1f3c4c48131081a01f420a80df00d63ac401181051ef2430c2da846f07fe0f9c0858cc518e232f410f81410ba60bfc235870b0e1a19dc71c8049175614fc2a389510c2d0126010825d0c821324024829306b628444cb8b0e809309741b18c0d184607cc5e682a7191e0b4c10d82950ac22acc508811903462cac024410ba18604c406f806b00fa3ac47bc85b507ce106c0a0810b042225ca085c415181a17b40858492828317cc78f413187ce01f47bc802300d6037c7588105218611bc3e785b5026205041ae821105220a1c0c189731311060e6628cbb18e232f46478c3d0ba616b4816413180fa01ac7bc90c307ce104423b81830c8204c4578418387ce01f47bc8af10526303429981828263008400e802300fa0a4c32a90e8820b08b4882406b80d6103c2018105165e01f47bc8415081a008c06f8333026211c41f382c7222a330c66f8bf112d2106c78f4131a26a116c57690a3019e04c2199c06b081e01f420a80df0bc9041603e80df00d610542018f790b6a0f9c20681050f9e))) (q (q (ReplayFast.packedGroup 6 0x11ae25b80230092217c366886d0a623e142da84e1082e362c2f285ef0c5a1d8484687351e32161c309900487f303947718a511ad22c62182c0890e7a14c427190070577088412690610739080e1108b1883a31d7c4e481b7131e3aa40e88c1081130aec0048585011211ac29886430d1a401c6b4824d070a0e240878f2b028a12bc1618d61040607fc26e83eb07f20c1424744af852e3ef471487f918e511ae00482bb011201247cc846b0a623e1427484e3200e16d420b86c31a7e0934314804904220e74359887488d701247da871f0a62190c10c84e30c5216944444089991601242c28365096a1f3c7fb846b10e614c43218f85200e13847ef901318f616d40f7824d082e15bc0448587021e051439784af052e1cac1cf8fbd092a11a4024825d10ee1754121c5f9223e447404b830304861b2c6f682ad08ca279243bc8750bab17cc2ea4875923a086447a4873978a10b215dc585001201247cc85310c863e142da8c8b0e7a21c443682bb09c218a46868505049a1ef40a28042857718b42c284171ca610a43618dd708120d14399891d211a0aec47b4871896a11bc592907f1f411cf629885851bea3ff2380c6c31a7e423448e821911ed0f3e25a8f68801300242c283cf0b4703bc2989009200e3be411082b5117d002600484b98b6a3e12004c3cf0012168c10890090c4218a42d288f280130f3c2d1821101de40243108629097214c43a390b1082e0024149858d0c1e057c39c83d303b21c04829439d849a3924307839d0f79168e2989009200e1894314824d1c921cf430786db0b4600423e7c531158d0f3e2c287472012394c68642bb84320f3c15d87ce90db42dc4af47cf8c5a1f3a33dc0490cf51c2e1a3870a82fb05f4008432f85360a7c127832f1a46422a434c0511d59219e72284988553191435382a9097a009242bca4d10ad216e15a8ff490b3093c880485787d640bc04f8aa4907f3ecc012483d867a00640488d31216907b6322833d06ba089c6c3910903da0e8c418cd990711173e045810f0b9d208e00d82388e7b03bc0878c07070514b6077852c820f41cc0878383020e057220fc41f1d6211e469942fb87d60bea277c73d0efa13ba401d1131005204e00f8347049a3d2a26bc2b71cd10a9e15384d689cb13942f242b388f20092080c075221a39a457e8b9303520acc15b80bd0662040424a417d933a18940be48059f1224223f9c69b0cfd1f7e3468ca68f9f1d6c7e08f608f8f07fc14b47558be62cec3aa877c8f8b0afc00347c19ea2364a3dfcf2918411e9e75885e7057e00920bec47b13922f440bc817d1c791e668378d8a8e531ca4752478f999a16b4623474385721042394c2bf1d7107c625a81f11acd181e23d81f51cc61894303471f91de154c42b470d86961aca385c24d04151b5e1508b9087a3221c1e8891889df3c8c2778db48d67160435946cd896a201235ec04900a51a9e0108f908d4701245be468d896e37ea29bcabd0a6d0b0e1618e4e892f018c24b46818b821c7a33fcd6b0f8910ce00d84328ceb028463f466d850e291232ac1f518da120a325c2b9000d180e30f8fb30da517ee76b816884a3094484745ed8c52283a2f0c62b20ba138a2d1c24d0d651646434885f213e219a104c61f0c4e0e142c1810d0411160e31286a68a4f03ec0af45138b3a423c0b645078966108c82585068a23159c2ce4507884643ca26fc5f3012d12be25a84ae89b312cc4d4837f209603d2257c9b71ed101be73f8ca71a1a009426f806e895735747b4403588f627240fa870f094a027c01a445f924610d442a442d88f614444e4440f8bea0f1e4368c4e84a332b41288eee873b043c36d437180921a3219ac389028e361a104c2090da6024c12a43338da6331a17ec05f010e29fa173c06300be021c04982e685870124725426381c600920fcc17703f101de0248076846321341e388ac8447088c43d84af10f908b6255878e844712ac2548880841b08cc1ae419386ba089c86b412d8f32154c2aa88b8820b114c13140bb8b82185a024c1930c8202ec08280490f9e186c878833d1af619b205dc1930c8202ec55e833f1a8635e4111856d009204b4684852f0b4504b605d81930c820cfc55e8d43044635e42b6862b041a1f3c082851320823cec14383bd0c9e178c096848e8177064c024859101760e7407186028177012419e8591041a064c3208513049e1b5c3e780f7097e02ec812420d8326041429584b301d637ec6cf874283af075c1fd845e83ab43e42f8888a8327064c024833d1806190c6c48d87095a039c0ea41938f9e0414024833d0c861644106822d01c608c43278153059e3e4c0c942318caa190c19e87cf020a12b41c282231a6239d41678e0f091d08b602485910f4e0836321833d020a03ac0788f4b049a12b4143864f09be064a0ebd129140d06462f886cc8177173432280f701760e1c1f581d70322276a0c9c48f209a0cca082c10503262af419f8d431af23f8c878905916a6088c0738049204208320c9c10500920cf43e38d891b0e300c25680e7044608340c98a351fae283c878840f06e1064e08280490dae0cf46c48d87180612b40738223041a064c3218231045a343c25d8df91c22151c209864d0a0e1ca482189c0845b012419e81051b1212b46c386430dae1f1c60180e704460834118842f0326) (ReplayFast.packedGroup 6 0x1040f680090a7616442768217121e1a0448d4591872e242229dc8bb119e1a0446041ed88a6064e0c980090c9608f46c384ad044e0cf432185a50b0a002411e86bd067a190c0f685cb13ae0b3c264876c866b0f2423541938c9608f419e81931b0e008c00485850c86172c29d85a485b718d431b88c2847b0b6c11e8585066a163600485ca866b0cf4321864f0cf60cd211ec2db0baa1644006c0090b0a190c1b2800d008314bc30b400d8656161411e800d09da01041cb88db12120c7478e8c1a801b0cac2c2823d09da0034020c585047a227445d88971182198c71788b30b82106c19084a90c6e05f42c68ec3115a1cbc2f785f3008239b446844ed89da17141cb890f0f6e2422276c8bb118217043db400d8b0a172c1368cad0b8a307c13d89ef1c8a05340a981551526003459f8b0109da2eda331c5630656225c46088c50642156460e459185b6114e32180090b0a14c430b431f867a0c7c2e6836108a611767a58d99219a0e1c04e811a863f0cf42568d8701ce39ac7a542db863e117432585910012161445d880d112e1704294841b06420f2c7c78ec3116623142f984ad11a20b6c2158d6688bb00242c8864b08ba0c7e1cd8815063e20ea22ecc03218243d40f3832b0c861614406884d112e17041908baf00a61dec4e9909308ba34fa325c0090c25185e2e5864e8c2717fc1cd8397103917fe40683991139175600484928b9b17342d2c5a51ed63c5c7a545a5870e0e143b18dca8b2300241088585095a1afa249c5850d7d04ae321812b07050e7660e827b13d9098660a827b13d107c660289ec805307c401489e713c507c6138826104ea27c2004c1f1073a012485580091fae217a1cec00903e200640248091010e07ac6828585215a019402f801d003638dc2c8842b09263dd41ce459183e20254048878b0baa15a47e544d980ca025404980630c0217a2257c3450d26209c1f0864b02ea0e3a248c82100490dfe1bf84908913383c244440f833e0baa101c34704050e7631686170b220e743ad8571088a1a1a1adc7510efa103a0f8c1f10b4a0024024835b0cc6190c00480490b0a14ac2598ee10d4e0c1426c8417095e15fc2148e7d08061cbc6e48d110aae3c8a257c68d0fbe36046b4824d18f60e141c48e6903a6004476b8e29174d0d6e2578009009215fc2db800900920d6c20d882c895f0024024852b1dc20c1420b835b86b612bc2bf45158732247428a890e8bdb0e6483c45a58012169402485ed0afd169600480490b8217fc2bf41f183e2002402486130b4a198e6d386178836170425b857e8c2707c400480490b4a15fc416841b0739169629584b30d4e138480a8aad071e214420184e51b9107c60f884c70012012429983050afe106c25b41f18b4a07c42eac049001217542bf45ff89de20ca2eac5d50bdb16e41cc84ef121d175641a8765086a20ca2d2c0090092369c416459192360e6441741f18012190c024858503e215fc2dc8591073213bc48145918b7213bc41441f1896a07443af898f0c4e3eec1c381f11b0915fe37d891a8a2b145457b446d8d3e36da1cfc4791f3d00260048d9f0fad0b7616e84a684e70d14349400984e60e7c004857f083614bc20b846d028217e42228459091e1ddc67a457f84e6002420d85c112e225ac277cf350e761cfc3c08753081d107e2548f8d16b10fe6011823a84e70e7c024827307f214bc85884fb08da107c6db872f1a221cac2c88075050e19b47328efc87f309cc329800900920fe420f85710b6e36dc39b87310e3215fc27784d08aff0f24487427380120e7c2bf82730b4a14bc182846d0baa1b0c6d2898a8bab12dc87c898b0b7701d46d945a580120e7c2bf8273009217042d28da512f6149430b45a5896e154448d90f912f6260c03a84a90a4a169439787370dde1c6426a80cf035628540b083a912a916966f5898b055b11ec6104273809216942978305055a1544139872f0e6234443a8840f11e6260c25384bb08de042a2d2c0490b4a1704316908d123625ec47982190f6d16962e082730e5e1ce439886e70ea234442078d110aa2246c87c897b11e6260c10c817d094e12a431b874912aa042c15083d70ce60102139cdb704e515fe00485c112e212de6db84af8e5e1cc46888751081d11b6089870b0a5e11b42f6846f822611b47818a6b0eee1392236c57f14ad0e7e0048957073d11ae3b0876b0ce23444207441f80920f2448d43f987922422143c52f203642c4145828d050e0bbc37f81a31d590f1e1ab891a873f258c1cec5f50b8236dc39787311a221d441e343058b6a42c2156c62d0ec2423439a827391e628e448d42438a861aea044c58512b10026044830504e60e7464580e5001209741b285310c863e1434690070b6a10fc5288d6903de09341c48385021e05141e98297064e38a488b82b50a6a2c948098473082e15bc36085570b0e1cbc688839f2016090c33183f9223a0c0c5c386cb1bda1c24156846d1402114464043f9a2320c0c5c386cb1bda1c24156846d19090e766458bc507f212dc20f427380120224182858504e60d14298864310e2445c2dd8c0e84e716140048089060a11ac024862d10be14c43218f8508de16d443687610e6a0e7401184b70bfe09cc270439d81ca3b8c528839d07cb31ec1f2446b81ca2f141fc8c8b08d60d1434990b90d49)) (q (ReplayFast.packedGroup 6 0x3fc143820b03be078415d846f14d63c0c3bb84a11cf229047638e83049e067c60983af05d50aee52a82fa84171c2c0898ead02b20a54149828d0ada0ba41058c1308de0eba07fcc8b0a5e1a9c07f9045184a072c0f4804b01f624a2101c1c505ad03fe08980fb02b101be00680ff045e01bc32185c91e4a29247738f850c9e216481c856f0c4a105c7058707021a40d429183d31f6608fc10182bb0b7a25ea15dc97b055718d4363420387a63ecc11f810d0c6e0aac3be877f0e261cfc15d865104060b1c25484d50eba033c1aa8b0b1fba3e240bc8f448407042c32886370bf2080c61885b109520f1c26a42bb85561df438984d105760b1e2de897085770e7410142ab8c6e3bf459d898a840718dc2fc81410cbe33ec6188b790efa1dfc27a875d0e7e0d4c2d8890c81ff03fc004896083b712a40ed40ff801225e400680ff00de168c03a868f024609740048365123225bc4c38525095216f42fa843503b6254c25785f919ea193467d41db886a17d42de863710320f5c3be877f0de21c7439f83a91ce613f42d082f881ff03fc0048f5707a20aac4c340ff8c8600340378531200e1a341a3824d0576080c110843f09c60e141c484e118f617e445a810f05d20bb4714848d222e1b042ab800903b603fc4c385f5012d076e004897881ff190c1c283d3001218cc330877f0e3a0e2407f84ff086a261a037c00d092608bc0ed86430b923c9416388131dce3a1432788590af6189435685331b8e1b4c81a8f6300de0faa163c6430b923c9432784250a6508de5d5843b087e10342a340d38af2001a068c2d318cd01ae2bc89c8801b003403586430012011c06882c719aa08dc16d852f01a50b6e11b821705b619b42e38397121e246c31d85f505ba0f4c7238c1885b7233c71782db0b7a17d416e83d307ae391c45642378b1a198a068c009001a011c03586430a6208dc06882df0c2e0e5c3a38425120d0b7e459885d21250b1e10b862f09f61cb416385c7072e0d6c48d42c78556233a11bc009001a011c27d832b00d6190c298864f0b6a0344645856319aa0c8411b8397121e246c142863b0bea266c8024237913a08dc4674047808e2462069c1130d2e12ec6f190550a3a157c28840d1896a2c942118d690bc100360358643001a31e42e48f850c9e148c7058fad01a20b7c87c897112c623cc2a883211306034c2fc810b0022262c1638955054a0f5c5cb85fb18dd0b7e2de86350bea0b7c2aa8551060a23b44bb895d11060b7406983d70022253a182c5f50b7a10d467d85f9048632a427c8557060a034c3f98f74860b0c8486442df8b7a25ac4758435064233ec1218ca881a313ec16f87f512e225ec3f8891b11e618bc06842df89f60aae2de82ab0c5e11aa155c909046f18c419a41fb8bde17da069cfd50af21a640e884c3213900360358009001a14bc1828c8b01b2246447889870c6a17d419a82dd1eae07ec4c0400d8012237406980d912321fa43f688f112f225bc31b8525001a03444c089870bea16f416e81fb87a60f5c723895281a3149425486ed0c6e0c8456c8761083e2d6420e84190dc603441ab874905be07ec33282aa81a701ac32180091f0a16d44c388f112f218cc19085f50c1a0b743a983d307ae1cfc4a982f9047e3b62035c61301a6190c24985c90c9e3eb411b832f095600442fc84bf0da616642cb8a0f213a03e411e840300d615fc2fa85bd147512fe0108115097e215c3ff432f81a6124c11b86430b92176a11bc6430b92193c11b907d115e1094356806b065d034e24986130afe172485885f509b614ac07e84c50b7a12ac2fc89a1163e115406944ab8b923eb42bc84ab068a283a26dc61303b7124c2e490b103b614ca262c5ed1005076e2bf85f50c2617240f382370af21e0c2fc85bd17fe33ec21a883303b6220a255c4ab097617247d686430af2334430586d4895717247d686430af2334436a8edf047a1cca11bc5c9216208dc2cb4493801224641cc8838801b3d5c4b78919110e00344bc445399f207c60f88c0513f90e76317863112110ca631484aa85cf18bc173431f8c86140c1c342e78c62240211ec4211ad108de32184db08463df206cc62f0c62242a020cca30705003606c8b588013003402080090b0a0cf404980630c8642bc17e867b070900360068041046e098422985850012208c17390a70479098604a809301220194030852f1d0642ac52f400d88a616140048041104608dc049808706620b9c3d2879b001908f604880950aca161400e842b010e01444118329092609841ce8d0708361f6211bc041003600242c2864b095a1a8c11b41ed8f16025404881ed0ad23f2c2b38ee083db190c41e41d5867a0c7c6c385a5044e12b20c9c8b9109222dc37488a8808307b42ea823d095a08446c3833d0082190c00481931b1234840718f951c5e130471981d5098a222a331c8bb0aa223122eac041047a002422986630b1a085c33685d5072e241a2eac0750b8616142ea83971b662472336c3971fb9198e0048e2f117622cc2a888c500ea16142ea85c11b662342229c4530c95185e1cb8fb48bab01d40808fc31bb1171620b89ac8b230e5c48e458d872e2012020c0410c86193c2c2858c808301040c984ad1b0e190c004814709d914ee27681470c2d13b619e883119a5085e2c888ba8083064c32180090b0a) (q (ReplayFast.packedGroup 6 0x40e41f585891e4a165c5c1816d0076075a037c0090b923e12004c00d00121fba020c041001a00640f68fd7124d0106309800d0082426404980950bfa00642e48fd7214e367c85580f510be01bc43687bb0fee405431885150f2900a60438095012602446ff801b0f5e0cb411a802880df42b4048808700be01840f2878715f2000458f87a115d1010600680090f2e0e641cd87c300921ec2006c00d00de010402484ad0456045434e40798db638a4175406f808200341b880410c8a003419e804900de193c029852b059e01e41c4850b0ed901e63228049067a193c29582cf095a36640fe831f05060e8a037c00d0092172a020c00d067a01240208d89095a361c073864308b9011e2aa871a8083010400680470092190c037833d0b9a12b427681471946193c2ca819280df190c19e80491e0e361c2d2822b0959011e6c3800c8083003402086430092361c29d84ac80830cf4024864303aa361c075845d0959003602080470c8a003403c806f057614bc0898583022e040c7b983451ad233b43bb84030b3a0374711819d1d5a08b443440dd82263dcc4e882a91a9e077c4344097893a15a2020c2bb001a011c0378041012e409c08685971ed6082204bc0410576190c3278531008e0034037902705be26cc04b80ff01ba0c2c1988ed70c063e8206ec0ff012e003403780470082409c15d82df0c86193c29889b30a4601e486e85931f423b5c02880dc81ff025c006806f008e010415d86430c9e14c42918079070a0e0c76c8e85029a052c0a381ad05ca037650681da812f003403780470082409c15d86430c9e14c42918e0b1b9e32b412a8d6504a200ec7d281db031a17cc2e38a3a8083010415d800d008e01e403786430c9a025c06e830b06623b14047818281bb0aec321806f0082003402380790c9a025c06e8e4521be014417590eb0351037603786430576003402380ff00f23dac7d980dd020e05741bc8192820f173c07f8f6b0c86041c17186db068a0ecc1c48e010355041e3a382eb042e345c1d040978b1e16541288feb1f66025c1858331020e0fac2968ea9068a1d5c33b409795fa0ba418885cf07d60d1415a82230349010615d800d008e01e40378643012e03fc143820b004207c4326804102ba08f408782e105ca06a411b83768083391401d8041035908f6321806f057601e43a3823d1db2085a155c3fb140908f632182bb02ba0dec0c941f180420a1c3a3864321be19340f883831db2380410b82e51c2608de11b8042842f08f44fa8216847b446c0ed41f181fe09540508182812f011c32182bb001a01e4037858f0b2a1f6c1288feb1356183c1c183851db240241a3823d012e19346c581f1042e00a4832881f09be06320f8c64304a20e141a38383021e183c8048ed91746419440f8f491a2e3da42b1845303b5025e087900904a207840a582ab042e00a483283311bbe02847df82ed0ad614fc0cf854903e23c642f88096842f085c157c52511810aae0f0900904a2076c88d83311bbe0284176856b033e15240f883970509076e0918365042e233c45688c103b62272116c03b1dae304a111c423041501e603c800d008e01bc11181178c8a0d1c11482511fa20e241c282b5055e045c1f5422380f20d1c0068047045215f4037864304a23f447d78389070a0ad41579030831b1644468410d8b2e15ec15540798576011c03782c700f23dcc1a480fb0207044c297906680f30b6c321800d00de011c15d8079021a193c0c68fb302063b641a283e10a0a0e241118e451a5e328c76282eb18ae0b4c116839710c10b4e423822d8d0629dc2238adc844701e4321810d02060d140c9c5050085040e15d8643001a01bc02382db00f20434327818d1f660b1c07d9067001a011c03782bb058e0b6c321810d00f2193c0c68fb301f6043c1d281931c8a34bc0818d251a4e3aa476b860f1ed2366c4428b048207040c7a4419382be41140c1418d995a0954831808d1ee10436321806f031a0d140c9810d0711064e6568f6b076d063603782bb0c86063403c8047058e04342c1859d0b2e082c52c815705a63492086c2bb021a01e402386d31f910636694814b05f609541e1407985b6190c006806f008e0aec1638a4f00f2193c2ca8feb02be1da42844079808e0aec16382db0c8601e41a281a480f301bc02382bb058e0b6c52782fb00f2055c525805080f30aec02382c705b601e40878d630c86011c194833280f30e9415d814d00de0bec42f8523008e0b1c16d8d63149e105c7ba8643217a0b9c0c98223031a425403c808d04aa114c2ca8a0c831b08b40c642239eea088c1cb90828327105c0c9422d86f63b7a0c9c193045a2b6217dcd290296095483842db80de011c15d82db0c9a0b7e3218fd504150b6e32182db058e082c52c906710ce043c0af81e9014e1262105cd6904150b6e210823d04150b1e68682c685a700ec76b8382858f14c47fe84e108463b8a15dc06f0c250456312857b02290aae2cb861f107d0a1e07f8512849f409c012420b804a04347d98f6b070d04563228d6920ea009207fc57d04521672042cd3907c9011e004804700df01bc07f8c79001a01bc07f80850c8a17247928ee70c9e15ec2958426810b003403780ff045e172477387071faa02142b781150ffe08fc1e9857f0b7a0aaa07fc00d00de124c089852f2162) (ReplayFast.packedGroup 6 0x223c1c68890805700ac63a81f3192a3bb410e907a83f31e9401190e283c33b540f0827b04ea3b4460d41e183c2014486f87eb17450786505827113d636741f98a16832304fc7fc820282fb0024499838d0722242402488ba827717d42f988d2821707d400840fd87663dea064cff10ac5030e29a848a818303f407a80c109c102fe0cb86ab1f0d019e05f80c90596030c008806702760e3447f810b123904ee02480bf01920b2c061801100ce0e4445688d102170cec1ea810a8187078406482cb017e030c0be81908187064403381e1027611ec32983df018617bc6e185e90aae0a846bf8e270ef104ee033813b00920e3447f413b80ce0e4445640678192002409d88fb009222940fc8941042a019a0fcc0bf001204ec47d861b03c20324165861503f20a9c74341f9801202fc0f080c9059618540be892507ae0f9c09d88fb00920cac1908945054a17cc6328d15193504ee00480bf03c20324165861502fa249419c8397114a04ec4a085c903f225141eb810a8277032410c806783f603240048321017e0784165861502fa249432985b70ae204ec21b894500ce080623d849483f700244a141f983f61a620f0c0c903c222cc0fc82110426241c256824e83f303240f088b3063a0b2c05f81f9002225944a582d90dba1bbc100827c83f303240f088b31e160b2c05f821f120e07e430d822d049f0e44496422d8c860cf42568d891c6612ec22e421f801231a2100c0c9059602fc00889651a16252a0fdc47b0319042e15281038be6194c116410182f20ae413740c98012040c08080490192236a081c101112e00241c888e08203064405f821f049e005485381fb020205e41338efb0c860d1488683bd1cbe3b4c24b8d80820306440fd80bf049e429c00a821f0202397c7698025043e02fc12780150202084408181ff03fa08046d58457063605b4714810b1f02250445289450b860cda080c075002a0402081c1fb043e09fa080c1011cd22bf47a4810302da396c01182838856363213fc38d15b5099e00a81791df644340488e5f1cfd07ee05f824f043e09fc0fd8015072223320fdc27f017e093c85382830a6e087c3288653050e38fc15488ad067618e40fd88d10ae617cc59d822d0efa0a8439886911cd2132c13342a9817e093c85382830a6e087c1438e3f04fe22a431c81fb117a1d542db88ce850f0e4413f41fb80ea3f3c08080c3044e07ea13fc0bf049e429c1418015043e22944a080bf049e429c14183230b860ab413f8944850701d47e78643095a0cf41138edf13ae11dc7cf427f817e093c2b9827f0e621d44391427f8b8a161a127c24f04fb0024496424f843e0e44459421f817e078400a8f5483c30024024835883230644004838d0c29077e0ef830d0f7d077e57e827d1b55064640280490cc600241c8861481930e3447040c38c72194c1ef865f0efa1bc43bc84711c1902fe00490d1017e0e3483c40bf8012434402483911c5d005e2ba8190802b005c5c98efb017a00547348229220d005605f801717263bec05e80c900c201d400a81f508421dbc7cf8e0f076a3cb45f54015802e2e4c77d80bd0192018400a86d30b3a108401282b50185005657e8307002e3bec5c980bd017e03240bc80150a8a3082070c0091d9502fe00b8b931df602f403080bf0c8e1c1a061cd931e5a308205fc01717263bec05e806103ea191c7ea4017817e005c064857915f6030c32386d48187005c05f857901922bec0708aa903be08bc61b80c30b2a352c324850e83bf02fc52481008193030c84c81f509ae0092061c421073d005e1418075035602fc84c80170cba15e4524824f0186032c0bb80c921be18ac32086430c92056c04086f9043d02fe03a80bf03be07844d684951b3e108414381ab055208a411781f502ea05dc13f8f470142017c6d542a980ea06ac24a8e6915fa396c88684731bce440c0ba9106850f02fc4d684211b3e038412742838046008488340bf98420a0c7ea8d9f049e2aa405f848a85071724887910c849f093c0fa85c9221902fe554807502ee130c34d81ab1d66072c05f8641135a0b5c315859315f909fe3e0876f16c509be1dd8ee484d31d0c3498319190d09865d480da84ab17e418b8167000d043e08e8465021d03ae19f80ea8227044c6de40cd8c4a189c06640d98c5a036211ec5350ac508de2728546845b0e9c37b87850dc21572111c4b30a56190410bcee109c6108c82d86ce841700241f3420980121faa101c817072220220fac229004907c673f83be83db32640f6827f04de30d20f6ca0304d227ca0f2c12300a5078e28e85190976353a08fce15023d076e00882c483af07fc11d80491d7d00d601a842c83ab209c31381f48327186436b8672831b3a7c33a8c3283070ec45f5416d813a3a3208bc3db104904560f1901882272cdc279410f889a284a086c3230642224a083c049061e104418a86848207028472640ff88ce113c50940eb88220c2c34240e7835a080c0d540dd85ae027402f4091a02e0ee2037ce0f0905017e0578330808306b40d581c520d500a600f823a801b18b43804009801a025404880091a620cf40248093010e37fc7c0400980820024130800c801300340208009010e024c028806305fa00a2004c06f001a025400e844300120034049809100be007403085c92162367c8558985084e))))) (q (q (q (ReplayFast.packedGroup 6 0x6b403481bd1f7d0a1e13f8177096a0df406484a5037217da140c173096a017402b805b04de2a7c3608ef31d52304406484a1152a13343fa427f83523af40e583ce84f7016402e805b0fca04f40be86f50ee909e63e4838d002d09d602c805b027a1dd437b878510321fd2139c1890a3e1904747852100de027c75b42718012059a137c05900ba016c3fd85d90e961d0437b87810eea1f7409e87c902f2190c1a2848884d301d43ea41d583aa04f2133ca99159e16b456142659e5a3d1c6c9421d8f920e543d641d580ba016c00b87fb075a35342ec41a18572398c0ea8b7b0bd1041e19f810683370cfc13440e98726048c08140619dc235dc80a80090966190429586cf080603a46bd80611fae09941338d8118f639a410e834e80c335dc00484b300c23e7480a80e9034214ac3208ee10a3a100c0128d81033501a6074806904ca09ae71a82ee84cf009473f8f0c80cb01941594265804a3f5c07a425390b60042127c4bb0d1109262ca82ce8483143c3ed8a20846b08d4837407f86da0dbc664807f18a108fe21f844100460f120cec9c3146613dc512407b8d1a1094592807a81ef02f40ce80f6847312cc3674235803e00648038e70845b2074111c0491019030606084e8843f14a40be421d9dc2141c111421987961ac210ac00913f1073e00f84328307073c0c14213897a2c8a0c9c3d7032506362e48fad0c8615e484c8a490d321b54392818d080a1242101c3db1285005e48d85bd042a019c0be862f04063a4440c8efd11f604f41e98213068a24741db87d305421d1400b875107e21c8a101c0090efa08540be8067040623ec10c8919120e0054575886484331df4398862f040636dc3548417222226b44834215801223ec748877f0e7e17d410182151232241c1798425121e3c94120889c842b15c43be877f0e621cfc6db84451b69084e10183d304e630620f9c63d0bea07ca101c91b11b616f40fc86350bea0b740f984a707a6306447d8753068a3e0439f884f047e0be448741f9903a00241c988fa83e70f6c16e40dd87be03720f0c1a3001206ee452838d1139068e0048391072e23ea09ec0090279066e63d82ec832301244568009027504f609e813b115904f602488ff071a249209dc391124904de1f38923017104663468024821309e41bf40c5a01a3a4c0624103801203c607889f911f60e6c07fc049114903c6004882481d718b469f87711a6e084438c8b9a81bb0a940818c7c817303fc50d40938a8a1a2203dc4991bd23d6c2474069817a068407a400f8126003c01580b91c7e310c03d8a1701d636e4084812f192a037403440eb812602e471f800f00f6285c0158bdb027a01a4076880b174603ac5c4407b8172003c01588531712079440580ed00d3003c0158093017238fc0348a1710a601ea034c00f0056024c05c8e3f188601a464a8109174501a604980b91c7e033c007802b063601a40ec8db9030a2e245ae8b9d10d6210c40586d907fa03c46a386fd114219e435a85550f3e066a034c00f0056024c05c8e3f18860d445ed8119157205b41958b450596347403441199c2e3ef461382cb04922ce2084c2f51b7206145ae8e811739037607680dc81d705b45fa40b9801e00ac0758e210736024c007802b02320fd400980e3026e36e407683f5026e1eac084826b0172273a084c3f5026e02bc1c8839b13f62e3c5a3803700b206ec36c8ddb02120a0463140b9837601641c8839b060209ac4e180b91ba904de5e0826b13b90466621826b142d024e00786851a86024c170832a812735e4007802b0126325461c836b060204645d183dd1a8a36e45058e4116a90466007802b1af203ae88d8d451745024e007802b1af20fcc5d18c431b72099403dcb891149003e01587eb07ce01ec6a1800f0126014488d409387ce01ec6988d790126038c3f580eb1a863abc18c8311001e04dc08c8cb4826f03ac757831901260f9c03d8d79028607841f3807b1a6235e404980e301d63abc18c8311023304ec1c785e681d70f9c03d833f01d610440498b530fd604560288d2902b903ae04987eb026237847e240938fd60f9c03d8d43001e35e419f81310056370408a8d51027e446c4058e2d012617d4407409398c60dbc5bb400f801e03aa03dc07b0fd6014203dc13702320644185831100f60ba411c8093002a34a2049c191061600ac88d88b280f70f9c0c88311061600ac88d8119026e068c04983190fd608d40f98aa11bd201ec86c8eb10021068e0d1823518aa07ca0d1c2eb034634a209bc02b03220c2c88d889902320c4404e8ecb0d9207e41748fe50b2a0aac09b41f9832200ac185911b11320c4418c8da319d204641f387eb046a00440f98de9154104660c8809d003e07e40918119010204fc10a80f483f3007c01581910616446c18c831104060e347fc821319d207e4453421384260642101c02b03220c2c88d8319062220241098202842b008c00d819d134d084e011801f00360c2c18c8311013a0f9c6948ce9134e004468b82ea8407007c674891d03f317cc6a941e187f62fea0c8c3ed1d5e07240ae8190805716fc76a81e1061e3b4410183510d0a38fc6138eed05d222441c98ba3100e00ac6068a17108207e47018d4504a60d84589809d0715080e7688ed503c20c3c1018eed05d207ca101c1e11c7e095c1878ff483e7) (ReplayFast.packedGroup 6 0x20342eb88b9025a18bc35488c88403012403cc04500f1073602281cd00920f3442541cd879a07320fdc045113507361e48862836f160400f82bf069607340db8f6483f310bc2d38c8e83e717cc4c641dfa1f63b320eac5b703e507361a58da8837b1c5c26841b99b46149a0d1cee3158d0666089817502e705cc2d4419183921d3a0c7c2bd07e60fd45e541898a6237420c1cd29208a24540f4809107c60ee20bbc7810ce2403a0bac177009205d44894177808a230a0bac009071a24f20b9c18f0f1d015602a90c68073015401c417180aa37320b7c0551ca105b602a89ae82d701546ea413b80aa2f92080c0550e0503f63b3904681cf438c1138e74819704c410340458722011407e85d70345011607e806701ce171c12e80090346032c291817d0c5e14943e58943127217d4364845511c208cc1068ae51a863fac02283e72186043a065c067072e171c065827c81cf039c08140fd80120e6c41240e7872e03f403383970b8e002400b894102fa106c07583c1079a04ec6be886e8197097400480cb01ce14bc07e8017128205f400780bb1af20f040c840e78196039c07ec5d7002d039e0048017128224e40be80bb0f6e0f041088d430275032e06584e7002d032e0be81fb0c5e002400b83e90bea115447040a3985a0d5c58d40978ab224e203cc009114501be00488f880c70c843f3405f8b961b2202ec2d105aa302a02dc0af1cb5016618880631bc205aa02bc6391d29015602a805700b200243da405980ae015402c87b300920e443d1405980aa015c004838d0f69015e02f805900ae016c02e804900de086436e86e50dce344435b8759002e162c0be87f50bea3a4425384b90f9101be02e804900d101763d6800907221f2202ac05500be01740be80090f920e3400b83930bae1e4a02ec7e50aa60f3402c805d00ae131c334827b0e4e1ae42c581991c76005a02fc05f0f390156037805504ea181c3ea406f80de1fec02e805b0bb21d2c37b80590eea04f2037c7d500be01e426084b50ff6019c03783cd0f3901be02e806f04ed01e604b80790aae017402d87fb0cce176203cc079012f18d43fa40798a8e1fec23b805d00b63c04037c3d31db9017e004805f04f101a610a801680bf002402f8d7d009208743c683910f11017e02f805900ae016c09e87b90eea1bcc371821880bf01a4134805f1346015c02e805b153e01bc03c8ab71dae1ff203cc05d00be015c134809700f22b2a04bc06904d2017c02e805700b61c1454f4079812e01e2034c06900de09a402f809700ae017402d8a9f0142268c04f8d93003e0b240658beb031229945648f45156e028c25185df157e18ac27b864104e1028e02e80570145017e04b806f00d209a402b805f0142027c24f849b07d604040ba818904ca2fac75b84750bc618ac139864301fa1fd40b3817104cd017e04b806f00d209a40738101039a05cc02b805b00aa41a454d81771cd236ac0ef805f02de05b20bbc05b00ae07340c48a5d1546147c1398b4d09ee09c20b6c47914a205b202fcd93064e008405e805f1726120a0b9c30d05d5040613481cd00de040471582ea820309a404b810081cf025c037806904d2015c79880e70c82190c1f387f50876059c0ba8267031205ca073c06f00d23cc407386db02ea2fac75b8a4304c905d604b826900b2015c7af40e7812e01bc0348f3104d2016402b8f2d01ce40ac7af8eb1037201540b7802482e705c407e40e7812e01bc03482690a3e120c01080e703123e6c139828101f905c613880570cb62b1427b8a6881fb015c55d8ab514c213dc3f040e7812e01bc134805900ae29e453d865b041629ba04bc269103601a413480970ad2015c02e805b153e129425081bd0fe901be034826900de125407e809701cd03f624a805900ae016c04f817114da0ae424584051359039e134806f092a016402b805b01ce29b453c82b1195e29ec00483ed0cb629ba073c06f01ce0ecc6d580090e9d039e42d8175220e01be004806f00ba015c134805b153e0ad415c89a301fa2adc1ed87c880df01a4134805900ae147c03782b91f9a09bc539844514e101be0348269039a05c4004806f01ce09ba037c1830262121c0378c410c861d3a080c05700b62a9c551865b1535039e02a84011882197415c8e5d0d16073457f849f02e219541938e5e81472b2c03cc65b159101a6134805500b2015c02d806902f204044d181a914da0ad415880a30d5e05cc554807900aa05e44d1805900b6015c53682b50562028c37581a91412039c7594173932211f46a040e782f2104c3208b4f097618ac801855f067e26447a140a382f206a4504801508e611dc4c88df100f2028c0e582831cf1028e504869b01f101e6030827e80d309a402a806900f2018484d84b504fe40240bb802504d6039c07981f9001203a41c6878c80f301a413481d50146080403c40a39f9e01540d589a301da11dc051407980aa077c0b98079050e11dc4eb428780ba015c55b828715950756034826904020752143c65b0cb217cc02c805b07561f42034c06900ce016402d813d02fa0f043ba862f1cad0a061eb813c84e30f5c3e641bd899a09c454a40a393ae03e2034c26900aa018425a900904fe05cc0bb8281050e151c240847f014607ac7bf806881470184143827f02ee023433f81bd056e001a034c1eb0146)) (q (ReplayFast.packedGroup 6 0xdbc0814163867e058c3208fe3157a375c74382ce82c701146be82230d7a0cfc004845b1fc601e4299813e828b0444004833f157a0d746bc81450c8218fc26485011b0202f42868656828b0cfc08880490a0a110404780510c92090208ac24f0cad044608a864d1af20cfc1ae800900920b046be812d0c8204442e58657049e39da096cd790092214c19f82c11b722efc0ef41159af205140718d7d00121934007833f06ba041c55e8049022a10440ff826302c63494045808f0fd6195c840812d031a084c707856b01a5063632080ff088211345a141639af22af40a2833f06ba0024024864d1afa045420881ff04c6058c0ae9045008613243208440822b023408a4163828a175c19f835d0c8e09220a2c64d008a1af4111813f001201e47f181e681ff011400480fe828703a41908814823325e40e6893881cb18a486290f68193007406e818d019206340f94085848216540214037806e037469c405f813a360a026c10900c228f40694037803e0d2c6b081ff218a420200ed015042219042958009003a08e47708e1d096614ac27080090c82007411c80370a362fd404f8566806f14ac34680090c82007464482388067072c0ea401d842e0b2c07284b32012085410886410a560024042801d02c641246cf81110286051408c805f03de088463d908905da0ba46c88e970e9e3ae45a281a3009a07dc1ec8219034200cc01b90c3173900ce01985f319f900de01b853917ee340466c8c8d18be184418086de8343273c0d08a2c8433086423290c31395086623281a1006617cc51841a18a72277c1fa8a18809b190429580090966145c5c681a1043228946418cf5199231445d28cef0ba6013210cc451142e28dc4fd85ad10a90686226846514260fd44ec40858012084425990090a56190432785b51dc2105c10b8215069e03940428d8b0342387410e8516842f12cc10a82110c8214ac00482170c9e16d47278ee1082e089c1148e1d08523e9c28b851d0812155c0a2829704aa179410c4229844e14ac25982150422190410b8e4f01ca402400e8d9f209204640a28d91052d089e77084170a56190432785b50966402410a80e50422002418d856117063ef43a78243044e007408c90a518f633a475c849508d208a411685f31e0a2472116c60d160e1d443988db7131508a646b80eb199e113466e42278a5619041218ee1082e193c2da84b30422002470e84291f4e145c20485e5043b155c10cc96112ca166c49642178a5618fc10885ca842b14ac00486410bae405411c84b31dc2100c10a856684230844320852b001212cc10b4215813e2fd482442118bae31e40f0420d8b9242c2105c01f0046160401282bf19d217ac24f8c48835705e40d542078a4a2d62100c20108a2113c4f0420193b2119c5f741fb871a247a0fcc0dd09c507ce06e80d283ab14d42b441d18a6a364a030c54900c106ae2a5806083471534030419b8a9e01820ccc47300c1063623d806082f705ec030417f82fe01820bcc17900c104b62608060821312ec030400f8092003a015c0090055007600e8108824b097c12240bf824a02fa068d0a90f4d0176096805d153a0b34555405d80ba03420c4cc93172a14e464b41779246117c0ca8ea311ad04b66058a8d05a2305a084c023021103de76d806081ab03540dc40eb8bea07ca06ec4b500c1034e2a38060819b3af403040c58c623d0203dc34504520ad47e8903704a101e619f8d7901ee406203bc0cd0da501d6022880d07262292037c3e700d7430c0cc4065913e01ea01ac03500c1018e0228e3e806b019407486d50d3242642bc83ff00de1b2403180510a1e14c403581d108f600d42588c211b5d01ae2bc89b300e9018e2bc86d50d320234047854301a61c3c7a6806b03fe018c213406f808a2032032c04901d2019463c806e80eb374411b406581d215e484c8fad1956074452486d5046e0ffc2408d8b1ba20194031818d225e004c1f3808d1b8a02e2037c215103901967678f6d1f42032a031c481213215e40c481a280c3082c0248061025a011403c88c70f520e4c885880d117230346be8b530c5e08cc06e88e511650186030820100c2081c0374061840e0184032804506ca03141f380610092018c195807507b61614096807703f10316103812d1afa084203ac0610c5a081c0968075002203ac46c891d018a23f2075c62d00c201d409680110092011406ec8951156232c062c33b01b901d6096820709b201d406285ef1d623ad410840c58092018409680c502ee2252062cf3d0efa08641254075840e0184032c8d903aa245a030c207025a0184024806511fa031403a85f5122d01d603a83c107b618e431680571962058403381ab01de0842062c0610092081c4834065840e01840248905018a0d2c1a6812d040e018402483650b8216ec48e8065034103160968075040e018402483650b8216ec48e8743064a3102030c0450b8201840fd821d025a0d9445c820d0836066c07588aa80c304b41ed8365040e17040308b5b0efa1cc487f801680c3018414285d701e61af406282611069087610381fb043a019a0fdc20703f508762eb821082ef05dc79e40eb878203aa10cc07700cd084602283930459083609688cb0b8216ec458412d825a082e00b8207871a002449f41cd8c5a1aa2096c0090092073402288a30726) (ReplayFast.packedGroup 6 0x1ec011801b009239fc030801f0c8609347a5829702be03bc01b4071811e008c6a580b1011e008c06a811f1ffe1724024807900c201c4054c1b90c2501ee08f8049011e008c6a580a9008601ec85d802b0b2a3eac195407b823e012400d80e10b960cac03d87eb019d0386030801d011e008c6a580430152047c02480790116006c2e4829105160c9c729870d0022125406181f901c2421a08fca21025e047c7ff412f803e04bc024902700361b4c047808d0c02034438380231cfe42c420a412f944242ec08fc01d04810446011801b1cfe022c046801f0cae104484082bf03b5012602482410046012476b8a21003e006c00e85b3217607f411581f5044a0cac85881bb218607b2024c009009104360fc8fef1d562cf405340498116018407585c9021a0074765801f0242012404683ef011e008c6a5856b027e004e40e8013025d04360478023021902c685d804280e30054038832b0161018603080ea814f029c513844d1465029e2328b6a80c302ac011808f0222007422180430482172421480a70a8612547598009015602bc04787eb023e008c00f8ce91d72030c0fc80dd030a0182097c113025b0e3449c411f82ce1f1a088c0ab011e008c015810da17603566a5804280571724112802a80e7010c00e8641085610bc203840521da003c1618c21092a296403980d4820f0f9c8618144820b065420d88d6820716547e14005800a014207fc72904a503f606e8eea81e7106c23640bb81762502076c00903f6251a075c00f03c1039e007806881bf091c36490b1047d036e075841b0281033e01180b99cfe0ad41db40b7803a1f6c79b40b5816a0e34486890b086a3a442b8874c816b24dc277893481430e344954099883606f203ac0e9105500b631a863702e900ae2d981ce804f007c0148186801f00240248045001e00740338079004e203436485b502fa04f431783c108d6233a013c049024601d2007c111009a040c015809f088202e4007864d05fd003e01387db009a00b42eb80450206012405c85cb0b2a0d8c0a38099001d00ae015802680af096412b809d003e0482016c027008a040c024880d201a041a015c1210da2415a013c0450092036c4068027016a00ac01681511da20d8a016c049008a036c4068027009a0c3c34280570206055c4ea80ed01fa2ca404e80a105e2017c5a28bdd03622dfc673817117ae00b409c8bd4816b012402280db101a009c187868500ae040c29180fd011a027402f8309016a07a45ee8bc916520574278803b05d2043205ac0ed0a82303204cc8c1010714940be405783b2012402285d700ce01340ab80cf01da23040be8231040d009e08180271682264c02b808301fe18e41b380b48107015c0ec8049008a036c05b880c80af009c0818b291682012402280db101a175c46088a502fa0d9c02b81510a4a003a02bc049118220342eb817d095218e40818993168235e41af8ad5027a18a41a083430782015c2ab808316922d2c2d588ce80af04f4024880d0bae05f44608b5f020a156c03080d302c21eac0cf8d8b00ae29845ab8303087a133c4dd815516b9009e0138049008a036c406810303b202641b7837306d2265405a80b78a4601340ae40b583b2012402280db101a175c033810300f201340ab80cf01da230409e817d046212a426987111a221bbc33590d3074e064c2e888d08133011445240278092011445280b5004e012402280db101a175c0818b8906de037c0aa89f302a2411403c836306be3acc314834318a602dc082819b180210ec61e844b013102d60138049008a040c45280df0092011445290451d66314c27888c0804f012402280db101a03b4013852320cd009e0248045114a040c024804501b6203407680f3016a2d4c1a1862903160d445c4836f01be05544f98027033e039c11e81051889009e0138d2a81e7058c58140db809207940818123025e036c21c81e701e614ca07ec04901f9044603c83e6820f041c08f8eff0265041e06d8c37024d011e491819514a6117c2928046820b01242ac88c081cf068c030849d1d663bd205bc3a50f56055a026c6bd009239140268c6b00a1013602480510bae0124722800900f20f9c043808b011e02ac05681110c8214bc52d812d009a430c083885313a2078c28d84c906ba346c05b80e70856041424c84850fc60622096c0790116296c32080ab0092391404780091d061ddc0f18853020f002403c83e70092430c08341118222175c0248009025a05f402282af001d05160898045118104b605581110116021c00481590242007c0d341118156022c0a9835f02a600240248e4500f20f9c1c58103020f2a04022884c820701e4004804900c5038e220806e80f3012455e8111028a01e46bc81031c8a014c02885d701c6054c68c81652176382424a4103831a0024081812d020d0636088818c80f3044403c818d8d92040a03cc079028a044419f8009009235e408185d701c604b4083805102a6022c754864f02ca195c3108af518b104b66bc81470259041e0a281110012041c0c681a1143e058c0e5c45116d906860888009020e27fc0b189c6831b119c22781450012041c4fb89bf02c70dbc07f410380f201140a2811100921af40f390c1040101e60228d7d04461af419f800908b63f8c0a28111020e01e459a8163137a112423089f7137e))) (q (q (ReplayFast.packedGroup 6 0x3c073864f0c3e18848588011053e0a640a780df0d2a138c2f38067005e235446b810510aa16e400640118b923eb4106864f0c46006c3b9863f006e0ee45df80310022071401c40318b9218fc106864f0c46006c01b83b9177e00c41db8e0b1f5a1dcc30f8a470b320c4c12185430bf22c440428f4f006a010401e818e8083048c01a863f177e352401e803f08c60fcc654403f971233c46288b69162e070c1808054807b18fc226844f1712025c67f4011806e172431f8e0b0c9e188c00d8e070c3e165c52385991f5a00f400881e901560212008c0111d4a10142f2403d8b9218fc106864f0c46006c01b83b9177e3eb43b980398c7e382c327861f0b320214693818f089a2e245f940378036172432786230c7e083401b81d3177e195a01bc5c90c9e187c2cc863f1c16083404285970fd637140918a4702d204c471680cb0c46006c7d68773006e0ef432b8fb7007e06bc2f28d8b016600e46ca8604807311342278c6116ea340c67f830309ee04ea01bce07001e1a843c88411002234a40ac80bd1d923bc2018c5c90c7e00c200dc5c90c7e08341f3801b0063382c017c02f08c61134666402f99b6113c664401b841a430a005c023003600bc73f80790002002c85d802b00a23ffc00f86d300621b140988e2d01a200dc042820f008a01642ff40378262008c00d8e7f003e1b4c32090e11f7220dc0858114806301e4000802b00a2008c73d806b054602a2017c00b21760004015805107ce00bc232844d00c6284a017c3e7008a38fc08e400b8002010c0b280511a4a00ac146800b0e1a0f9c86180488017010c0b282950bf2001467585f9089a32743048ce4800b17e4222845901b633d2000c009011a022c0308037014a01040038031007a0134872802f001600140008039089a020c09a8a63002e05f40d981dd1f0d00f6011801b1cfe007c0908641035a045463d84108063007c01b804d01f61fac035402f800a00dc0118007001600e4041844d08b200bc215802b20ce014a017cb65162a06cc05f4005801600143f58048800b002c01c801f011600dc0208023003639fc02e8007014a02b4026808f011a07bc21585950b0a1b4c0158053000a048c386820f0bfa0ad400880fb005e00f45608031185500be5868c95155e2d540cb802f0c3a390c5cc403d807a2b345488a9714ce16b40d9816e807b00c43048c2e80630c8c018403980ba001c01b80a5015a018401c87eb17b500e60f7802308b211345f18bcb150a10ac2ca858500562ec4002803104be2ef2005c01f00c200dc020802300ba001c056804d03de0f4c03580fb007200f422c844d17c62cb4579842b025200ac002800a807b01740038037014a02b4030802317da2f3c5988a89007a111417b81bf17ce040421585950cfa01b45da4039803e001c01b804d00820f4c011801b00d603ec05c80a5015a019400b817d0072048c06b8143161900e601b80ad014a007c030804100460f4c0358007009a03ec02e806500de1114025842b0056001401c406f87ee3292032c44d07a6013400f808302fa14a403580fb00c901ae011801b01fd01960da806500d60fdc584406b836a02fc1fb8aaa80cb298c1c08ad6807300e41fb8b54807300e41fb8c3880730dd401c8ac10aee2c5a01cc375060206d4222804b007205b402a81030cde10d456981251619002e22c844d01062f8c5e58b2d177a002c081825f1761012e64f83f717cd01267b38459089a32ea020c041006e013402281ba808300dc00380a5009a0184047808b0046007c015804b085603e40208d4b09320604024405d800e023c045808d0046007c31f864f088615ac311864302ca0484215802b1e5e10440374007806e02b4026808f01160234011801f0036007400381f90ad6017406690870302012c73f806521621fac12c8e610172105413681ba80cb006c00f808b006e001c0fc805d003a023c2b580cd03020134843804b03e60374270808d0b961b4c3e28d3480bb001c0fc80ef003a00dc02980090046023c221808b003e046c06e84e1014a02b4046856b0c021fac07b81f300ca03f4064893103b601ac6ad807108be017446f407182263024476406b80d6430c08988ed00763022032c023003e006c2e4909d0d3234d2003c037000e019403880ef00a617247d6407180ca00dc05280071fe60134843804b008a22ca037c08d1dae04ac0834065806e02940038ff3011e0184045801d0046110c27181ad1716012643c8a77089a2b72003c01b003e023c01180370092394c052849501860e3c030808b003a3aac221808d00de019427181ad036e001c76b808b0126008c0478443006e0294030801f040a183c2e581210436012c089812715022002037c01b003e0e3c047808b1d5602343278601000e190c0688205024201ba032c0490036007c0478023006e394c052849501860e3c04687c5006e0184026808b003e074405281a900ca421a024c03700c2022c052804d003e13842748499009207440d480c100cb012c0f04049815a0294135801b0222082c00880e5116a08143de4037809200dc15f801b003e0e3c0468006806f0124011801b041202e4008801b006e08240248023017201c403d806100ca40ca01bc209011e01240118071003a01e46a580610116007c01b8ecb0242094c07a810c806f047c2e58071003a) (ReplayFast.packedGroup 5 0x2dc00e85b5002200e4101810e800f00342da8011001e001c22c80090051001e00680b7001200040118131199203a400e9045155203bc0ad81f9051a08f401f4001801a002c05b801d005e00240038011001e3acc0188cf100021564019c12d121d000606e80cd03e634ec7378001054500c601180b7003a16d422884450026005c0ce814f052607e42ac80a280470074063400b805e0024003800d0022003c00580230862114401881491b7201cc4da803313d5008e01a8017004600ec2b38d4b0816123a01dc031029236e40398b1706ae30aa011c0ed00ce0224011403580ce03642da8335002d00ce1ab80168063190428e851900660422005c035001e004400685b5000e002401780310882002c01c8b6900fe00440048035005e00da01cc445086a004a01bc06702fa24e404c8940806b00bc004800d0b6a0044007817501da02d420d806709a21c5400b83c91fb100c62208149038e048411a8042805f002400685b50022003c22c8029802e0e344a084b71285009e0338023802e0f241c689411b4a250a009c175096e24ec1c68910800f00240038f0f03ce007400880270016096c0098db91dd1002e0118d4b0015009e22c821f022e20ec2368838802700bc01340078882001c7878eb30df2004c0e481c70012002c12d8027971203c2009c1e70022003c0f5906b00c2010c05380091ce2177477f8081004e362c59e81aa800f079c00480291fce3acc22080111dfe00d400380ab0086004c01884dd01a6021c3ef8798806b3f9c7598f0f122a03346e28031821e029c2ac89228053079c0048029005f1fac5b74029a16601ac3ef8074804f0f9c008800f002617740bb82fe8027003c0408012801b003431f8e670481006e01d828914f9003631f82410c9e00a442290b10c46003400d86210c7e00440a784e300ce009c041802f047a156466c913519fd00be3278621216218fc0088031005e235c42a845f0b7233ca018c43b1756034a013d0b10c7e00440134029a162193c311800d0036188431f8011001e0ee41db8161038a059c79080ab20d6053c0c184e302f2019c00b80c507921c840128027823205d2012c5590a79006e1f387eb026237840c88091081e060a006c64f0c3e42c400d800d07ce1fac0988de11b7e374a006c01b0c9e188c8588011001a0edc1dc8167038a075c14c899f00b5006e073864f0c3e1884858863f0022003c12182550bf20a6414e8d6d07f200a40a78d7300360092006d0b10c7e00440068561133e02bc5c18e591d66038c007804f004e0482006c00d001e00441fc80e70c9e1884858863f047607f414e814f087e006e271800a801b)) (q (ReplayFast.packedGroup 4 0x13ac2e4825d001e0bc402f8cf7038205c400b8003071a05aa00ec011086a03ac00685c90b7a28a200dc0eb001a0054117801109d6172411f8441133e0a7200ac0eb001a17247d6818700fa000400680eb0b923eb40c381530b32167c30f8e850a6206946cf807702c21b4c03384170c4a004427585230c6e007400a801b02fa0a6426887111a221c84012817b02fe0c9c0cc80d30aae011c330401d8002003407585c90b3e14c420b86990022003c71880670002148c7f4817c802714bc07340118002003c008852f00d100460078032801b004c000800f0022019c291801707920032009c17d0023000429880e6801b0e3405d40058c9a00060758011001e0024000801d000a080c005c067002e05f41ed83c91282106c6d24005801e00240038005001200440078f13002d0016000801d01e605f2000c00900020044007802d000e005c2de85f5007200140058efd0efe1cfc2d785711e25001622c800480170fd41c68bed016e00da003cb1d002d00162318028800300240058001000e0044006809b0eee11d4002400d800e002c008800f002e24bc20d80a08017003c0088027000f001c00680b7003a000404a85b50022003c00481310046002c6a48f1503f213a420b8013208a08f421a811300d62152005c009000204c40078007001a) (q (ReplayFast.packedGroup 3 0x3c10081e1000e0a7414d8015013a027c0e985610c0208bc0058172802b00343b681210e9e39c4117824307ea05ca002c003000a0c5475740058002000c073814b177e0044007823f00ae059c00280150242007c00c802104b607c41848137000e10d40c74015800214c4008809d04b600ac85d876c8023000c000814d01cd003621f84410042027c090400381d6003400885c9000613ac70540038002000c075800d002a34b414780110b92003c00384350b7a355a001c0e7024600340758015044a08bc00885c904ba003c00d8007086a007423381cb0006096c4088a1f048615843a78e5502e5000e075800d0022) (ReplayFast.packedGroup 0 0x12000400980010c9a000c00080e7001a00140a585310022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30654 : (runProg 6 (evenMask 217) (s30654,get4 s30654 0) p30654).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [57] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 30] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h40 h54 h56 h63 h64 h66 h94 h100 h115 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u104 := (R u40 Z2030 40)
  have u39 := (R u56 (R u40 (R u36 Z2036 36) 40) 56)
  have u38 := (R u56 (R u40 (R u36 Z2042 36) 40) 56)
  have u48 := (R u56 (R u40 (R u36 Z2047 36) 40) 56)
  have u8 := (R u56 (R u40 (R u36 Z2049 36) 40) 56)
  have u120 := (R u56 Z2878 56)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u112 := (R u128 (R u126 (R u124 Z3302 124) 126) 128)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s30654 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4742,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z845 65),Z6823,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1672 1),Z7490,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z2876 u115 115) u120 120) u127 127)⟩,⟨⟨(R u7 Z312 7),Z5021,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u28 Z990 28),Z6937,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1914,Z7667,Z1914,Z1914⟩,Z3375⟩,⟨⟨Z503,(R Z5363 u38 38),Z503,Z503⟩,⟨(R u7 Z1146 7),Z7093,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2217,Z7850,Z2217,Z2217⟩,Z3619⟩,⟨⟨Z646,(R (R Z5817 u48 48) u112 112),Z646,Z646⟩,⟨Z1386,Z7299,Z1386,Z1386⟩,(R u121 Z2551 121),Z3884⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4799,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z891,Z6859,Z891,Z891⟩,⟨Z1744,Z7521,Z1744,Z1744⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z332 71),Z5092,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1023,Z6978,Z1023,Z1023⟩,⟨(R u71 Z2021 71),Z7709,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3425⟩,⟨⟨Z545,Z5421,Z545,Z545⟩,⟨(R u56 (R u32 Z1197 32) 56),Z7173,(R u56 (R u32 Z1197 32) 56),(R u56 (R u32 Z1197 32) 56)⟩,Z2241,Z3733⟩,⟨⟨Z683,Z6709,Z683,Z683⟩,⟨Z1455,Z7369,Z1455,Z1455⟩,Z2617,Z4108⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4904,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z926,Z6886,Z926,Z926⟩,⟨(R (R Z1816 u100 100) u115 115),Z7599,(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,(R u124 (R u121 Z3047 121) 124)⟩,⟨⟨(R u65 Z422 65),(R (R Z5158 u48 48) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1070,Z7018,Z1070,Z1070⟩,⟨(R u121 Z2126 121),Z7773,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3472⟩,⟨⟨(R u28 Z566 28),(R (R Z5488 u48 48) u112 112),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u121 Z1270 121),Z7218,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R Z2321 u61 61),Z3789⟩,⟨⟨(R u7 Z723 7),Z6758,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u62 (R u32 Z1504 32) 62),Z7419,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,(R u56 (R u36 Z2678 36) 56),(R (R Z4288 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4941 u38 38),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 Z972 28),Z6908,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u36 Z1834 36),Z7628,(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z467,(R (R Z5215 u48 48) u112 112),Z467,Z467⟩,⟨Z1103,Z7060,Z1103,Z1103⟩,⟨(R (R Z2183 u110 110) u122 122),Z7799,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3530⟩,⟨⟨Z599,(R (R (R Z5732 u38 38) u48 48) u112 112),Z599,Z599⟩,⟨(R (R Z1339 u94 94) u122 122),Z7263,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,Z2440,Z3841⟩,⟨⟨Z795,Z6791,Z795,Z795⟩,⟨Z1590,Z7460,Z1590,Z1590⟩,Z2761,(R (R Z4595 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4752,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z853 65),Z6833,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1695 65),Z7503,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u56 (R u40 Z2888 40) 56)⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5037 u48 48) u112 112) u115 115),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1002,Z6942,Z1002,Z1002⟩,⟨Z1922,Z7676,Z1922,Z1922⟩,Z3384⟩,⟨⟨Z518,(R (R Z5375 u48 48) u112 112),Z518,Z518⟩,⟨(R u71 Z1161 71),Z7121,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2223,Z3663⟩,⟨⟨Z651,(R (R Z5839 u48 48) u112 112),Z651,Z651⟩,⟨(R Z1391 u92 92),Z7314,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R Z2582 u54 54),Z3979⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4850 u38 38),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z897,Z6867,Z897,Z897⟩,⟨(R (R Z1761 u66 66) u100 100),Z7536,(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z363 71),Z5105,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1047,Z6983,Z1047,Z1047⟩,⟨(R u57 Z2086 57),Z7716,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3441⟩,⟨⟨Z550,(R Z5426 u115 115),Z550,Z550⟩,⟨(R Z1229 u96 96),Z7193,(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R u36 Z2257 36),Z3756⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z6725,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R Z1470 u61 61),Z7385,(R Z1470 u61 61),(R Z1470 u61 61)⟩,Z2623,Z4160⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4911,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z942,Z6890,Z942,Z942⟩,⟨(R u36 Z1821 36),Z7604,(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u128 (R u124 Z3103 124) 128)⟩,⟨⟨(R u65 Z430 65),(R Z5167 u115 115),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1075,Z7024,Z1075,Z1075⟩,⟨Z2140,Z7778,Z2140,Z2140⟩,Z3498⟩,⟨⟨Z577,(R Z5532 u38 38),Z577,Z577⟩,⟨(R u121 Z1277 121),Z7225,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2344 u110 110) u125 125),Z3806⟩,⟨⟨(R u71 Z739 71),Z6764,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u62 (R u32 Z1513 32) 62),Z7435,(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,(R u124 Z2707 124),(R (R Z4343 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z268 u8 8),Z4948,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z977,Z6916,Z977,Z977⟩,⟨Z1871,Z7637,Z1871,Z1871⟩,Z3319⟩,⟨⟨Z473,(R (R (R Z5261 u38 38) u48 48) u112 112),Z473,Z473⟩,⟨(R (R Z1124 u94 94) u118 118),Z7066,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R Z2188 u110 110) u122 122),Z7813,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3566⟩,⟨⟨Z620,(R Z5739 u38 38),Z620,Z620⟩,⟨(R u28 Z1344 28),Z7274,(R u28 Z1344 28),(R u28 Z1344 28)⟩,(R (R Z2451 u112 112) u127 127),Z3868⟩,⟨⟨(R (R Z808 u96 96) u112 112),Z6798,(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨(R (R Z1602 u96 96) u127 127),Z7466,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,(R (R Z2769 u118 118) u125 125),(R (R Z4649 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4768,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z864,Z6848,Z864,Z864⟩,⟨(R u65 Z1703 65),Z7510,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z2935 57)⟩,⟨⟨(R u71 Z324 71),Z5058,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1009,Z6955,Z1009,Z1009⟩,⟨(R (R Z1972 u104 104) u110 110),Z7698,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,Z3390⟩,⟨⟨Z526,Z5384,Z526,Z526⟩,⟨(R u71 Z1169 71),Z7139,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2232,Z3707⟩,⟨⟨Z656,Z6077,Z656,Z656⟩,⟨(R u32 (R u28 Z1399 28) 32),Z7334,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,Z2590,(R (R Z4022 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4864,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z905,Z6873,Z905,Z905⟩,⟨Z1765,Z7566,Z1765,Z1765⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R Z386 u104 104),(R Z5140 u38 38),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1051,Z6990,Z1051,Z1051⟩,⟨(R u57 Z2100 57),Z7722,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3447⟩,⟨⟨(R u28 Z556 28),Z5465,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R (R Z1233 u96 96) u120 120),Z7198,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,(R u124 Z2284 124),Z3776⟩,⟨⟨(R u7 Z707 7),Z6739,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1485,Z7404,Z1485,Z1485⟩,Z2635,Z4168⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z4921,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨Z954,Z6895,Z954,Z954⟩,⟨(R u40 (R u36 Z1825 36) 40),Z7614,(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,(R u62 Z3189 62)⟩,⟨⟨Z450,(R (R Z5174 u48 48) u112 112),Z450,Z450⟩,⟨Z1079,Z7038,Z1079,Z1079⟩,⟨Z2157,Z7783,Z2157,Z2157⟩,Z3505⟩,⟨⟨Z585,(R (R Z5559 u48 48) u112 112),Z585,Z585⟩,⟨Z1288,Z7239,Z1288,Z1288⟩,(R u62 Z2354 62),Z3827⟩,⟨⟨(R u71 Z746 71),Z6780,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u62 Z1519 62),Z7441,(R u62 Z1519 62),(R u62 Z1519 62)⟩,Z2732,Z4407⟩⟩,⟨⟨⟨Z288,Z4960,Z288,Z288⟩,⟨(R u28 Z981 28),Z6924,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1898,Z7652,Z1898,Z1898⟩,Z3335⟩,⟨⟨Z482,(R (R Z5292 u48 48) u112 112),Z482,Z482⟩,⟨Z1129,Z7074,Z1129,Z1129⟩,⟨Z2196,Z7827,Z2196,Z2196⟩,Z3591⟩,⟨⟨Z628,(R (R (R Z5769 u48 48) u112 112) u115 115),Z628,Z628⟩,⟨(R u28 Z1350 28),Z7281,(R u28 Z1350 28),(R u28 Z1350 28)⟩,(R u57 Z2509 57),Z3876⟩,⟨⟨(R u1 Z814 1),Z6807,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1608 32),Z7475,(R u32 Z1608 32),(R u32 Z1608 32)⟩,(R u56 Z2826 56),(R (R (R Z4653 u48 48) u112 112) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4790,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z882,Z6853,Z882,Z882⟩,⟨(R u36 Z1714 36),Z7516,(R u36 Z1714 36),(R u36 Z1714 36)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z328 71),Z5073,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1018 u92 92),Z6968,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),Z7703,(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,Z3417⟩,⟨⟨Z540,(R (R Z5397 u48 48) u112 112),Z540,Z540⟩,⟨(R u71 Z1175 71),Z7159,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2237,Z3713⟩,⟨⟨Z677,Z6469,Z677,Z677⟩,⟨(R u32 (R u28 Z1406 28) 32),Z7349,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,(R (R Z2608 u118 118) u122 122),Z4060⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4883 u48 48) u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z914 u66 66),Z6881,(R Z914 u66 66),(R Z914 u66 66)⟩,⟨Z1802,Z7584,Z1802,Z1802⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u1 Z398 1),Z5149,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1058,Z7005,Z1058,Z1058⟩,⟨(R u121 Z2119 121),Z7731,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3458⟩,⟨⟨Z561,(R (R Z5474 u48 48) u112 112),Z561,Z561⟩,⟨(R u57 Z1242 57),Z7204,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2310,Z3783⟩,⟨⟨(R u7 Z716 7),Z6751,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1496 u94 94) u125 125),Z7410,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u36 Z2669 36),(R (R Z4227 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4931,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z968 u115 115),Z6900,(R Z968 u115 115),(R Z968 u115 115)⟩,⟨(R u40 (R u36 Z1829 36) 40),Z7620,(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,(R u63 Z3229 63)⟩,⟨⟨Z459,Z5200,Z459,Z459⟩,⟨(R Z1098 u54 54),Z7047,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2162,Z7791,Z2162,Z2162⟩,Z3522⟩,⟨⟨(R Z595 u92 92),(R (R Z5712 u38 38) u115 115),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1313,Z7258,Z1313,Z1313⟩,(R u63 Z2413 63),Z3832⟩,⟨⟨Z758,Z6786,Z758,Z758⟩,⟨(R u32 Z1559 32),Z7455,(R u32 Z1559 32),(R u32 Z1559 32)⟩,(R (R Z2743 u54 54) u61 61),Z4556⟩⟩,⟨⟨⟨(R Z295 u66 66),(R (R (R Z5005 u38 38) u48 48) u112 112),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z986,Z6929,Z986,Z986⟩,⟨Z1903,Z7658,Z1903,Z1903⟩,Z3355⟩,⟨⟨(R Z490 u66 66),Z5319,(R Z490 u66 66),(R Z490 u66 66)⟩,⟨(R u7 Z1139 7),Z7080,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2210,Z7831,Z2210,Z2210⟩,Z3613⟩,⟨⟨Z635,(R (R Z5796 u48 48) u112 112),Z635,Z635⟩,⟨Z1379,Z7292,Z1379,Z1379⟩,(R u121 Z2538 121),Z3880⟩,⟨⟨(R u1 Z827 1),Z6812,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u32 (R u28 Z1617 28) 32),Z7484,(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,(R (R (R Z2872 u115 115) u120 120) u127 127),(R (R Z4658 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4744 u48 48) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z847 65),Z6830,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1689 65),Z7495,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2877 u115 115) u127 127)⟩,⟨⟨(R u7 Z314 7),(R (R Z5022 u48 48) u112 112),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z997,Z6938,Z997,Z997⟩,⟨Z1919,Z7669,Z1919,Z1919⟩,Z3376⟩,⟨⟨Z514,(R Z5364 u38 38),Z514,Z514⟩,⟨(R u7 Z1148 7),Z7098,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2219,Z7851,Z2219,Z2219⟩,Z3620⟩,⟨⟨Z647,(R (R (R Z5818 u48 48) u112 112) u115 115),Z647,Z647⟩,⟨(R Z1388 u92 92),Z7300,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R Z2556 u115 115),Z3885⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4802 u38 38),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z892,Z6861,Z892,Z892⟩,⟨Z1746,Z7531,Z1746,Z1746⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z333 71),Z5094,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1025,Z6979,Z1025,Z1025⟩,⟨(R u71 Z2022 71),Z7712,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3427⟩,⟨⟨Z546,Z5422,Z546,Z546⟩,⟨(R u56 (R u32 Z1200 32) 56),Z7179,(R u56 (R u32 Z1200 32) 56),(R u56 (R u32 Z1200 32) 56)⟩,Z2242,Z3735⟩,⟨⟨Z689,Z6713,Z689,Z689⟩,⟨Z1461,Z7377,Z1461,Z1461⟩,Z2619,Z4123⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4906,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z938,Z6887,Z938,Z938⟩,⟨(R Z1817 u115 115),Z7601,(R Z1817 u115 115),(R Z1817 u115 115)⟩,(R u124 (R u121 Z3048 121) 124)⟩,⟨⟨(R u65 Z424 65),(R Z5160 u115 115),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1072,Z7019,Z1072,Z1072⟩,⟨(R u121 Z2128 121),Z7774,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3489⟩,⟨⟨Z573,(R (R (R Z5489 u48 48) u112 112) u115 115),Z573,Z573⟩,⟨(R u121 Z1271 121),Z7220,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2336,Z3801⟩,⟨⟨(R u7 Z725 7),Z6760,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u62 Z1507 62),Z7421,(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R u56 Z2679 56),Z4292⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4944,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z973,Z6910,Z973,Z973⟩,⟨(R u40 (R u36 Z1835 36) 40),Z7629,(R u40 (R u36 Z1835 36) 40),(R u40 (R u36 Z1835 36) 40)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z469,(R Z5224 u38 38),Z469,Z469⟩,⟨Z1108,Z7061,Z1108,Z1108⟩,⟨(R (R Z2185 u110 110) u122 122),Z7801,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3531⟩,⟨⟨Z602,(R (R (R (R Z5733 u38 38) u48 48) u112 112) u115 115),Z602,Z602⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z7264,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,(R (R Z2448 u112 112) u127 127),Z3854⟩,⟨⟨(R Z805 u96 96),Z6793,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1591,Z7461,Z1591,Z1591⟩,Z2764,(R (R Z4622 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4753,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z854 65),Z6835,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1698 65),Z7505,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u56 (R u40 Z2897 40) 56)⟩,⟨⟨(R u71 Z320 71),(R (R Z5038 u48 48) u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1003,Z6950,Z1003,Z1003⟩,⟨Z1923,Z7677,Z1923,Z1923⟩,Z3385⟩,⟨⟨Z519,Z5376,Z519,Z519⟩,⟨(R u71 Z1163 71),Z7122,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2224,Z3665⟩,⟨⟨Z652,(R (R (R Z5843 u48 48) u112 112) u115 115),Z652,Z652⟩,⟨(R Z1392 u92 92),Z7323,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R Z2585 u54 54),Z3988⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4852 u38 38) u48 48) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z899,Z6868,Z899,Z899⟩,⟨(R (R Z1762 u66 66) u100 100),Z7548,(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z365 71),Z5107,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1048,Z6985,Z1048,Z1048⟩,⟨(R u57 Z2089 57),Z7719,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3443⟩,⟨⟨Z551,(R Z5454 u38 38),Z551,Z551⟩,⟨(R (R Z1230 u96 96) u120 120),Z7194,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,(R u124 Z2271 124),Z3757⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z6731,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1471 u61 61),Z7386,(R Z1471 u61 61),(R Z1471 u61 61)⟩,Z2626,(R (R Z4162 u48 48) u112 112)⟩⟩,⟨⟨⟨Z184,Z4913,Z184,Z184⟩,⟨Z943,Z6892,Z943,Z943⟩,⟨(R u36 Z1822 36),Z7606,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u124 Z3105 124)⟩,⟨⟨(R u65 Z431 65),Z5168,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1076,Z7026,Z1076,Z1076⟩,⟨Z2141,Z7779,Z2141,Z2141⟩,Z3500⟩,⟨⟨Z579,(R (R (R Z5535 u38 38) u48 48) u112 112),Z579,Z579⟩,⟨(R u121 Z1279 121),Z7226,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2345 u110 110) u125 125),Z3809⟩,⟨⟨(R u71 Z740 71),Z6770,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u62 (R u32 Z1515 32) 62),Z7437,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,(R (R (R Z2715 u100 100) u115 115) u120 120),(R (R Z4344 u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z4952,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u28 Z978 28),Z6919,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R Z1894 u38 38) u39 39),Z7639,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,Z3321⟩,⟨⟨Z476,(R (R Z5270 u48 48) u112 112),Z476,Z476⟩,⟨(R (R Z1126 u94 94) u118 118),Z7069,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2189,Z7814,Z2189,Z2189⟩,Z3570⟩,⟨⟨Z621,(R (R Z5754 u48 48) u112 112),Z621,Z621⟩,⟨(R u28 Z1346 28),Z7275,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R (R Z2452 u112 112) u127 127),Z3873⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z6802,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R (R Z1603 u96 96) u127 127),Z7468,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4650 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4774,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z875,Z6849,Z875,Z875⟩,⟨(R u65 Z1704 65),Z7513,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z325 71),Z5064,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1012,Z6957,Z1012,Z1012⟩,⟨(R (R Z1973 u104 104) u118 118),Z7699,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,Z3412⟩,⟨⟨Z529,(R Z5385 u115 115),Z529,Z529⟩,⟨(R u71 Z1171 71),Z7141,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2233,Z3708⟩,⟨⟨Z657,Z6197,Z657,Z657⟩,⟨(R u32 (R u28 Z1400 28) 32),Z7337,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,Z2596,(R (R Z4023 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4869 u48 48) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z908,Z6878,Z908,Z908⟩,⟨(R u36 Z1768 36),Z7572,(R u36 Z1768 36),(R u36 Z1768 36)⟩,Z3018⟩,⟨⟨Z387,(R (R (R Z5141 u38 38) u48 48) u112 112),Z387,Z387⟩,⟨Z1053,Z7001,Z1053,Z1053⟩,⟨(R u121 Z2112 121),Z7728,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3449⟩,⟨⟨(R u28 Z558 28),(R (R Z5466 u48 48) u112 112),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R (R Z1234 u96 96) u120 120),Z7199,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,(R (R Z2290 u100 100) u112 112),Z3778⟩,⟨⟨(R u7 Z710 7),Z6742,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1487,Z7405,Z1487,Z1487⟩,Z2638,Z4191⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z4923,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,⟨Z964,Z6897,Z964,Z964⟩,⟨(R u36 Z1826 36),Z7615,(R u36 Z1826 36),(R u36 Z1826 36)⟩,(R u62 Z3193 62)⟩,⟨⟨Z452,(R Z5183 u115 115),Z452,Z452⟩,⟨Z1082,Z7039,Z1082,Z1082⟩,⟨Z2159,Z7784,Z2159,Z2159⟩,Z3517⟩,⟨⟨Z587,(R (R Z5566 u48 48) u112 112),Z587,Z587⟩,⟨(R u28 Z1290 28),Z7242,(R u28 Z1290 28),(R u28 Z1290 28)⟩,(R u62 Z2358 62),Z3828⟩,⟨⟨(R u71 Z748 71),Z6782,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1553,Z7443,Z1553,Z1553⟩,Z2735,(R (R (R Z4526 u38 38) u48 48) u112 112)⟩⟩,⟨⟨⟨Z289,Z4969,Z289,Z289⟩,⟨Z982,Z6925,Z982,Z982⟩,⟨Z1899,Z7654,Z1899,Z1899⟩,Z3351⟩,⟨⟨Z485,(R (R (R Z5293 u48 48) u112 112) u115 115),Z485,Z485⟩,⟨(R u7 Z1132 7),Z7075,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2198,Z7828,Z2198,Z2198⟩,Z3594⟩,⟨⟨Z629,(R (R Z5770 u48 48) u112 112),Z629,Z629⟩,⟨(R u28 Z1351 28),Z7287,(R u28 Z1351 28),(R u28 Z1351 28)⟩,(R u57 Z2512 57),Z3877⟩,⟨⟨(R u1 Z817 1),Z6809,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z7476,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,(R u63 (R u56 Z2827 56) 63),(R (R (R Z4654 u48 48) u112 112) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4791,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z883,Z6854,Z883,Z883⟩,⟨(R u36 Z1726 36),Z7518,(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z329 71),Z5080,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1020 u92 92),Z6973,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u71 Z2016 71),Z7704,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3418⟩,⟨⟨Z541,(R (R (R Z5398 u48 48) u112 112) u115 115),Z541,Z541⟩,⟨Z1182,Z7167,Z1182,Z1182⟩,Z2238,Z3716⟩,⟨⟨Z678,Z6521,Z678,Z678⟩,⟨(R u32 (R u28 Z1411 28) 32),Z7364,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,(R Z2610 u122 122),Z4084⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4884 u48 48) u112 112) u115 115),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z915 u66 66),Z6883,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R Z1813 u100 100),Z7586,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u65 Z415 65),(R (R Z5150 u48 48) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1060,Z7006,Z1060,Z1060⟩,⟨(R u121 Z2121 121),Z7769,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3469⟩,⟨⟨(R u28 Z562 28),Z5475,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u57 Z1248 57),Z7209,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2316 u61 61),Z3784⟩,⟨⟨(R u7 Z719 7),Z6755,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z7414,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2670,(R Z4272 u38 38)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4932 u115 115),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z969 u115 115),Z6903,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u40 (R u36 Z1830 36) 40),Z7621,(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,(R u63 Z3231 63)⟩,⟨⟨Z461,(R (R Z5201 u48 48) u112 112),Z461,Z461⟩,⟨(R Z1100 u54 54),Z7049,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2164,Z7792,Z2164,Z2164⟩,Z3524⟩,⟨⟨(R Z596 u92 92),(R Z5713 u38 38),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1322,Z7259,Z1322,Z1322⟩,(R u63 Z2420 63),Z3833⟩,⟨⟨(R u32 Z770 32),Z6787,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u63 (R u32 Z1560 32) 63),Z7457,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4562 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5012,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u28 Z987 28),Z6931,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1905,Z7659,Z1905,Z1905⟩,Z3357⟩,⟨⟨(R Z491 u66 66),(R (R Z5320 u48 48) u112 112),(R Z491 u66 66),(R Z491 u66 66)⟩,⟨(R u7 Z1141 7),Z7088,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2212,Z7832,Z2212,Z2212⟩,Z3614⟩,⟨⟨Z638,(R (R (R Z5797 u48 48) u112 112) u115 115),Z638,Z638⟩,⟨Z1381,Z7294,Z1381,Z1381⟩,(R u121 Z2541 121),Z3881⟩,⟨⟨(R u1 Z830 1),Z6814,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z7485,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,(R (R (R Z2873 u115 115) u120 120) u127 127),(R (R Z4659 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4746 u115 115),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),Z6831,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1692 65),Z7498,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u56 (R u40 Z2884 40) 56)⟩,⟨⟨(R (R (R u7 Z317 7) u8 8) u39 39),(R (R Z5029 u48 48) u112 112),(R (R (R u7 Z317 7) u8 8) u39 39),(R (R (R u7 Z317 7) u8 8) u39 39)⟩,⟨Z999,Z6939,Z999,Z999⟩,⟨Z1920,Z7674,Z1920,Z1920⟩,Z3378⟩,⟨⟨Z515,(R Z5365 u38 38),Z515,Z515⟩,⟨(R u7 Z1149 7),Z7101,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2220,Z3645⟩,⟨⟨Z649,(R (R Z5819 u48 48) u112 112),Z649,Z649⟩,⟨(R Z1389 u92 92),Z7301,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2560,Z3886⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z4806 u48 48) u112 112),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z894,Z6865,Z894,Z894⟩,⟨Z1755,Z7533,Z1755,Z1755⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z361 71),(R (R Z5095 u48 48) u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1032,Z6980,Z1032,Z1032⟩,⟨(R u71 Z2023 71),Z7714,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3428⟩,⟨⟨Z547,(R (R Z5424 u48 48) u112 112),Z547,Z547⟩,⟨Z1209,Z7182,Z1209,Z1209⟩,(R u36 Z2244 36),Z3739⟩,⟨⟨(R Z699 u94 94),Z6715,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1464,Z7379,Z1464,Z1464⟩,Z2620,Z4124⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4907,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z940,Z6888,Z940,Z940⟩,⟨(R u40 (R u36 Z1819 36) 40),Z7602,(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u65 Z427 65),(R (R Z5165 u48 48) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1073,Z7021,Z1073,Z1073⟩,⟨Z2131,Z7775,Z2131,Z2131⟩,Z3491⟩,⟨⟨Z574,(R (R Z5490 u48 48) u112 112),Z574,Z574⟩,⟨(R u121 Z1274 121),Z7221,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2339,Z3803⟩,⟨⟨(R u71 Z733 71),Z6761,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u62 Z1509 62),Z7428,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u36 Z2682 36),Z4334⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4945 u48 48) u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u28 Z975 28),Z6911,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u40 (R u36 Z1836 36) 40),Z7634,(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,Z3317⟩,⟨⟨Z470,(R Z5230 u115 115),Z470,Z470⟩,⟨Z1114,Z7062,Z1114,Z1114⟩,⟨(R Z2186 u122 122),Z7802,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3533⟩,⟨⟨Z609,(R (R (R Z5734 u38 38) u48 48) u112 112),Z609,Z609⟩,⟨Z1341,Z7265,Z1341,Z1341⟩,(R Z2449 u112 112),Z3861⟩,⟨⟨(R Z806 u112 112),Z6794,(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R Z1600 u96 96),Z7462,(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R (R Z2766 u118 118) u125 125),(R (R Z4623 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4761 u48 48) u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z856 65),Z6837,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1700 65),Z7506,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩,⟨⟨(R u71 Z321 71),(R Z5047 u115 115),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1006,Z6952,Z1006,Z1006⟩,⟨Z1957,Z7682,Z1957,Z1957⟩,Z3386⟩,⟨⟨Z522,(R Z5377 u115 115),Z522,Z522⟩,⟨(R u71 Z1165 71),Z7124,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2225,Z3668⟩,⟨⟨Z653,(R Z5853 u115 115),Z653,Z653⟩,⟨(R u32 (R u28 Z1395 28) 32),Z7326,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,(R Z2586 u54 54),Z3991⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4861 u48 48) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z901,Z6870,Z901,Z901⟩,⟨(R Z1763 u66 66),Z7561,(R Z1763 u66 66),(R Z1763 u66 66)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z366 71),(R (R Z5108 u48 48) u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1049,Z6986,Z1049,Z1049⟩,⟨(R u57 Z2091 57),Z7720,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3445⟩,⟨⟨(R u28 Z552 28),(R (R (R Z5457 u38 38) u48 48) u112 112),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R Z1231 u120 120),Z7195,(R Z1231 u120 120),(R Z1231 u120 120)⟩,Z2272,Z3763⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z6732,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1472 u61 61),Z7393,(R Z1472 u61 61),(R Z1472 u61 61)⟩,Z2632,(R (R Z4163 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z188 u66 66),(R (R Z4914 u48 48) u112 112),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z945,Z6893,Z945,Z945⟩,⟨(R u40 (R u36 Z1823 36) 40),Z7610,(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,(R u128 (R u124 Z3114 124) 128)⟩,⟨⟨Z436,(R (R Z5172 u48 48) u112 112),Z436,Z436⟩,⟨Z1077,Z7033,Z1077,Z1077⟩,⟨Z2149,Z7780,Z2149,Z2149⟩,Z3501⟩,⟨⟨Z581,(R (R Z5544 u48 48) u112 112),Z581,Z581⟩,⟨(R u121 Z1280 121),Z7227,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2346 u110 110) u125 125),Z3823⟩,⟨⟨(R u71 Z742 71),Z6773,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u62 (R u32 Z1516 32) 62),Z7438,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,Z2719,Z4387⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z4956,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u28 Z979 28),Z6920,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R (R Z1895 u38 38) u39 39),Z7641,(R (R Z1895 u38 38) u39 39),(R (R Z1895 u38 38) u39 39)⟩,Z3322⟩,⟨⟨Z478,(R (R Z5278 u48 48) u112 112),Z478,Z478⟩,⟨(R (R Z1127 u94 94) u118 118),Z7071,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2193,Z7817,Z2193,Z2193⟩,Z3585⟩,⟨⟨Z625,(R (R Z5761 u48 48) u112 112),Z625,Z625⟩,⟨(R u28 Z1347 28),Z7276,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R Z2453 u127 127),Z3874⟩,⟨⟨(R (R Z810 u96 96) u112 112),Z6803,(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨(R (R Z1604 u96 96) u127 127),Z7470,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,(R Z2771 u125 125),(R (R Z4651 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4777 u48 48) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z877,Z6850,Z877,Z877⟩,⟨Z1706,Z7514,Z1706,Z1706⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z326 71),Z5065,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1015,Z6965,Z1015,Z1015⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),Z7701,(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,Z3413⟩,⟨⟨Z535,(R (R Z5390 u48 48) u112 112),Z535,Z535⟩,⟨(R u71 Z1172 71),Z7145,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2234,Z3710⟩,⟨⟨Z661,Z6413,Z661,Z661⟩,⟨(R u28 Z1402 28),Z7344,(R u28 Z1402 28),(R u28 Z1402 28)⟩,Z2602,(R (R Z4024 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4876 u48 48) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z911 u66 66),Z6879,(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R u36 Z1773 36),Z7579,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u1 Z389 1),(R Z5142 u38 38),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1054,Z7002,Z1054,Z1054⟩,⟨(R u121 Z2115 121),Z7729,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3452⟩,⟨⟨Z559,Z5467,Z559,Z559⟩,⟨Z1235,Z7200,Z1235,Z1235⟩,Z2295,Z3780⟩,⟨⟨(R u7 Z713 7),Z6744,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1490,Z7407,Z1490,Z1490⟩,Z2666,Z4195⟩⟩,⟨⟨⟨Z194,Z4927,Z194,Z194⟩,⟨(R Z966 u115 115),Z6898,(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R u36 Z1827 36),Z7616,(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64)⟩,⟨⟨Z453,Z5194,Z453,Z453⟩,⟨Z1088,Z7044,Z1088,Z1088⟩,⟨Z2160,Z7785,Z2160,Z2160⟩,Z3519⟩,⟨⟨Z590,(R (R (R Z5567 u48 48) u112 112) u115 115),Z590,Z590⟩,⟨(R u28 Z1291 28),Z7244,(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R u62 Z2367 62),Z3829⟩,⟨⟨(R u71 Z749 71),Z6784,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u32 Z1554 32),Z7453,(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R (R Z2740 u54 54) u61 61),(R (R (R Z4527 u38 38) u48 48) u112 112)⟩⟩,⟨⟨⟨Z293,Z4970,Z293,Z293⟩,⟨(R u28 Z984 28),Z6926,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1900,Z7656,Z1900,Z1900⟩,Z3352⟩,⟨⟨(R Z487 u66 66),(R (R Z5294 u48 48) u112 112),(R Z487 u66 66),(R Z487 u66 66)⟩,⟨(R u7 Z1135 7),Z7076,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2204,Z7829,Z2204,Z2204⟩,Z3595⟩,⟨⟨Z631,(R Z5779 u115 115),Z631,Z631⟩,⟨Z1358,Z7288,Z1358,Z1358⟩,(R u57 Z2518 57),Z3878⟩,⟨⟨(R u1 Z823 1),Z6810,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z7478,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,(R u63 (R u56 Z2830 56) 63),(R (R (R Z4655 u48 48) u112 112) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4792 u48 48) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z885,Z6855,Z885,Z885⟩,⟨(R u36 Z1727 36),Z7519,(R u36 Z1727 36),(R u36 Z1727 36)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u71 Z330 71),(R (R Z5081 u48 48) u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1021 u92 92),Z6975,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u71 Z2018 71),Z7705,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3422⟩,⟨⟨Z543,(R (R Z5399 u48 48) u112 112),Z543,Z543⟩,⟨(R u32 Z1193 32),Z7171,(R u32 Z1193 32),(R u32 Z1193 32)⟩,Z2239,Z3719⟩,⟨⟨Z679,Z6577,Z679,Z679⟩,⟨(R (R u28 Z1418 28) u60 60),Z7366,(R (R u28 Z1418 28) u60 60),(R (R u28 Z1418 28) u60 60)⟩,(R (R Z2611 u118 118) u122 122),(R (R Z4095 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4885 u48 48) u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z916 u66 66),Z6884,(R Z916 u66 66),(R Z916 u66 66)⟩,⟨(R (R Z1814 u100 100) u115 115),Z7597,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u65 Z418 65),Z5153,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1064,Z7010,Z1064,Z1064⟩,⟨(R u121 Z2123 121),Z7770,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3470⟩,⟨⟨(R u28 Z563 28),(R Z5476 u115 115),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u121 Z1265 121),Z7212,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R Z2318 u61 61),Z3786⟩,⟨⟨(R u7 Z720 7),Z6756,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z7416,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u56 (R u36 Z2672 36) 56),Z4276⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4933,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z970,Z6905,Z970,Z970⟩,⟨(R u40 (R u36 Z1831 36) 40),Z7622,(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z462,Z5202,Z462,Z462⟩,⟨(R Z1101 u54 54),Z7055,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2171,Z7793,Z2171,Z2171⟩,Z3527⟩,⟨⟨(R Z597 u92 92),(R (R (R Z5718 u38 38) u48 48) u112 112),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z7261,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,(R (R Z2423 u39 39) u48 48),Z3835⟩,⟨⟨(R (R Z780 u8 8) u48 48),Z6789,(R (R Z780 u8 8) u48 48),(R (R Z780 u8 8) u48 48)⟩,⟨(R u63 (R u32 Z1563 32) 63),Z7458,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,Z2757,(R (R Z4564 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z5013,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u28 Z988 28),Z6933,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1908,Z7661,Z1908,Z1908⟩,Z3372⟩,⟨⟨(R Z492 u66 66),Z5332,(R Z492 u66 66),(R Z492 u66 66)⟩,⟨(R u7 Z1143 7),Z7089,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2213,Z7839,Z2213,Z2213⟩,Z3615⟩,⟨⟨Z641,(R (R Z5798 u48 48) u112 112),Z641,Z641⟩,⟨Z1384,Z7296,Z1384,Z1384⟩,(R u121 Z2542 121),Z3882⟩,⟨⟨(R u65 Z840 65),Z6815,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u32 Z1630 32) u64 64),Z7486,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,(R (R Z2874 u115 115) u120 120),(R (R Z4660 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4751,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z851 65),Z6832,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1694 65),Z7499,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u56 Z2885 56)⟩,⟨⟨(R u71 Z318 71),(R (R Z5036 u48 48) u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1000,Z6940,Z1000,Z1000⟩,⟨Z1921,Z7675,Z1921,Z1921⟩,Z3382⟩,⟨⟨Z517,(R (R (R Z5366 u38 38) u48 48) u112 112),Z517,Z517⟩,⟨(R u71 Z1158 71),Z7112,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2222,Z3649⟩,⟨⟨Z650,(R (R (R Z5838 u48 48) u112 112) u115 115),Z650,Z650⟩,⟨(R Z1390 u92 92),Z7303,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R Z2581 u54 54),Z3976⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4809,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z895,Z6866,Z895,Z895⟩,⟨(R (R Z1760 u66 66) u100 100),Z7535,(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z362 71),Z5098,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1046,Z6981,Z1046,Z1046⟩,⟨Z2083,Z7715,Z2083,Z2083⟩,Z3430⟩,⟨⟨(R u28 Z549 28),Z5425,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1220,Z7186,Z1220,Z1220⟩,(R u36 Z2251 36),Z3741⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z6716,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R Z1469 u61 61),Z7384,(R Z1469 u61 61),(R Z1469 u61 61)⟩,Z2622,Z4128⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4910 u38 38),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z941,Z6889,Z941,Z941⟩,⟨(R u36 Z1820 36),Z7603,(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R u128 (R u124 Z3102 124) 128)⟩,⟨⟨(R u65 Z428 65),Z5166,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1074,Z7023,Z1074,Z1074⟩,⟨Z2136,Z7776,Z2136,Z2136⟩,Z3495⟩,⟨⟨Z576,(R Z5494 u115 115),Z576,Z576⟩,⟨(R u121 Z1276 121),Z7223,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2342 u110 110) u125 125),Z3805⟩,⟨⟨(R u71 Z736 71),Z6762,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u62 Z1510 62),Z7433,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u56 (R u36 Z2685 36) 56),(R (R Z4342 u48 48) u112 112)⟩⟩,⟨⟨⟨Z247,(R Z4947 u115 115),Z247,Z247⟩,⟨Z976,Z6913,Z976,Z976⟩,⟨(R u40 (R u36 Z1837 36) 40),Z7636,(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,Z3318⟩,⟨⟨Z472,Z5231,Z472,Z472⟩,⟨(R Z1123 u94 94),Z7064,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7806,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3534⟩,⟨⟨Z615,(R (R Z5738 u38 38) u115 115),Z615,Z615⟩,⟨(R u28 Z1343 28),Z7270,(R u28 Z1343 28),(R u28 Z1343 28)⟩,(R (R Z2450 u112 112) u127 127),Z3866⟩,⟨⟨(R (R Z807 u96 96) u112 112),Z6795,(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨(R (R Z1601 u96 96) u127 127),Z7464,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,(R (R Z2767 u118 118) u125 125),(R (R Z4624 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4763 u115 115),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z859,Z6838,Z859,Z859⟩,⟨(R u65 Z1701 65),Z7508,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u57 Z2933 57)⟩,⟨⟨(R u71 Z322 71),Z5057,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1008,Z6953,Z1008,Z1008⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),Z7697,(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,Z3388⟩,⟨⟨Z525,(R (R Z5383 u48 48) u112 112),Z525,Z525⟩,⟨(R u71 Z1167 71),Z7137,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2226,Z3670⟩,⟨⟨Z654,Z6005,Z654,Z654⟩,⟨(R u28 Z1396 28),Z7328,(R u28 Z1396 28),(R u28 Z1396 28)⟩,Z2589,Z4012⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4863 u115 115),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z903,Z6871,Z903,Z903⟩,⟨(R (R Z1764 u66 66) u100 100),Z7563,(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z368 71),(R Z5138 u38 38),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1050,Z6988,Z1050,Z1050⟩,⟨(R u57 Z2095 57),Z7721,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3446⟩,⟨⟨(R u28 Z554 28),(R Z5458 u38 38),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R Z1232 u96 96) u120 120),Z7196,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,(R u124 Z2278 124),Z3775⟩,⟨⟨Z705,Z6733,Z705,Z705⟩,⟨Z1484,Z7400,Z1484,Z1484⟩,Z2634,(R (R Z4164 u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z4917,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨Z948,Z6894,Z948,Z948⟩,⟨(R u40 (R u36 Z1824 36) 40),Z7612,(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,(R u124 (R (R Z3121 u92 92) u122 122) 124)⟩,⟨⟨Z440,(R (R (R Z5173 u48 48) u112 112) u115 115),Z440,Z440⟩,⟨Z1078,Z7035,Z1078,Z1078⟩,⟨Z2151,Z7781,Z2151,Z2151⟩,Z3503⟩,⟨⟨Z583,(R (R Z5552 u48 48) u112 112),Z583,Z583⟩,⟨Z1282,Z7232,Z1282,Z1282⟩,(R Z2347 u125 125),Z3826⟩,⟨⟨(R u71 Z745 71),Z6775,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u62 Z1518 62),Z7440,(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2731,(R (R Z4396 u48 48) u112 112)⟩⟩,⟨⟨⟨Z287,(R (R Z4959 u48 48) u112 112),Z287,Z287⟩,⟨Z980,Z6923,Z980,Z980⟩,⟨(R Z1897 u39 39),Z7642,(R Z1897 u39 39),(R Z1897 u39 39)⟩,Z3326⟩,⟨⟨Z479,(R (R Z5285 u48 48) u112 112),Z479,Z479⟩,⟨(R (R Z1128 u94 94) u118 118),Z7073,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2194,Z7819,Z2194,Z2194⟩,Z3589⟩,⟨⟨Z626,(R (R Z5768 u48 48) u112 112),Z626,Z626⟩,⟨(R u28 Z1349 28),Z7279,(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2507,Z3875⟩,⟨⟨Z811,Z6804,Z811,Z811⟩,⟨(R Z1605 u127 127),Z7472,(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2825,(R (R Z4652 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4784,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z879,Z6852,Z879,Z879⟩,⟨Z1712,Z7515,Z1712,Z1712⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z327 71),(R (R Z5066 u48 48) u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1017 u92 92),Z6967,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R (R Z1975 u110 110) u118 118),Z7702,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z3415⟩,⟨⟨Z538,(R Z5392 u115 115),Z538,Z538⟩,⟨(R u71 Z1174 71),Z7154,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2236,Z3712⟩,⟨⟨Z663,Z6425,Z663,Z663⟩,⟨(R u32 (R u28 Z1405 28) 32),Z7347,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,(R (R Z2607 u118 118) u122 122),Z4028⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4879,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z913 u66 66),Z6880,(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R Z1791 u39 39),Z7582,(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u1 Z392 1),Z5148,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1056,Z7003,Z1056,Z1056⟩,⟨(R u121 Z2117 121),Z7730,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3456⟩,⟨⟨(R u28 Z560 28),(R Z5468 u115 115),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u57 Z1239 57),Z7203,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2297,Z3782⟩,⟨⟨(R u7 Z714 7),Z6749,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1495 u94 94) u125 125),Z7409,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u56 Z2667 56),(R (R Z4226 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4930 u48 48) u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z967 u115 115),Z6899,(R Z967 u115 115),(R Z967 u115 115)⟩,⟨(R u36 Z1828 36),Z7619,(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u63 Z3228 63)⟩,⟨⟨Z456,Z5198,Z456,Z456⟩,⟨Z1090,Z7046,Z1090,Z1090⟩,⟨Z2161,Z7786,Z2161,Z2161⟩,Z3521⟩,⟨⟨(R Z593 u92 92),(R (R (R Z5710 u38 38) u48 48) u112 112),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u28 Z1302 28),Z7257,(R u28 Z1302 28),(R u28 Z1302 28)⟩,Z2401,Z3830⟩,⟨⟨(R u71 Z751 71),Z6785,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u63 (R u32 Z1557 32) 63),Z7454,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,(R (R Z2741 u54 54) u61 61),(R (R (R Z4528 u38 38) u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4975,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u28 Z985 28),Z6928,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1902,Z7657,Z1902,Z1902⟩,Z3353⟩,⟨⟨(R Z488 u66 66),(R Z5303 u115 115),(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R u7 Z1137 7),Z7078,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2207,Z7830,Z2207,Z2207⟩,Z3596⟩,⟨⟨Z632,(R (R Z5789 u48 48) u112 112),Z632,Z632⟩,⟨Z1378,Z7289,Z1378,Z1378⟩,(R u57 Z2521 57),Z3879⟩,⟨⟨(R u1 Z825 1),Z6811,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u32 Z1614 32),Z7483,(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u63 Z2836 63),(R (R (R Z4656 u48 48) u112 112) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4795,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z887,Z6856,Z887,Z887⟩,⟨Z1743,Z7520,Z1743,Z1743⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z331 71),Z5088,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1022 u92 92),Z6976,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u71 Z2019 71),Z7708,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3424⟩,⟨⟨Z544,(R Z5403 u115 115),Z544,Z544⟩,⟨(R u56 Z1195 56),Z7172,(R u56 Z1195 56),(R u56 Z1195 56)⟩,Z2240,Z3722⟩,⟨⟨Z680,Z6589,Z680,Z680⟩,⟨Z1447,Z7367,Z1447,Z1447⟩,(R (R Z2612 u118 118) u122 122),(R (R Z4096 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4894 u115 115),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z917,Z6885,Z917,Z917⟩,⟨(R (R Z1815 u100 100) u115 115),Z7598,(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u65 Z421 65),Z5157,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1067,Z7016,Z1067,Z1067⟩,⟨(R u121 Z2125 121),Z7772,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3471⟩,⟨⟨(R u28 Z565 28),(R (R Z5481 u48 48) u112 112),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u121 Z1268 121),Z7213,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R Z2320 u61 61),Z3787⟩,⟨⟨(R u7 Z722 7),Z6757,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1499 u125 125),Z7417,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u36 Z2676 36),(R (R Z4286 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4938,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z971,Z6906,Z971,Z971⟩,⟨(R u36 Z1833 36),Z7627,(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z463,Z5208,Z463,Z463⟩,⟨(R Z1102 u54 54),Z7059,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2177,Z7796,Z2177,Z2177⟩,Z3528⟩,⟨⟨(R Z598 u92 92),(R (R (R Z5725 u38 38) u48 48) u112 112),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z7262,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,Z2438,Z3837⟩,⟨⟨Z785,Z6790,Z785,Z785⟩,⟨(R u63 Z1566 63),Z7459,(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2758,(R (R Z4594 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 Z309 7),(R (R Z5014 u48 48) u112 112),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z989,Z6935,Z989,Z989⟩,⟨Z1911,Z7665,Z1911,Z1911⟩,Z3373⟩,⟨⟨Z493,(R (R Z5333 u48 48) u112 112),Z493,Z493⟩,⟨(R u7 Z1145 7),Z7091,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2214,Z7849,Z2214,Z2214⟩,Z3616⟩,⟨⟨Z644,(R Z5802 u115 115),Z644,Z644⟩,⟨Z1385,Z7298,Z1385,Z1385⟩,(R u121 Z2550 121),Z3883⟩,⟨⟨(R u65 Z843 65),Z6816,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1659,Z7488,Z1659,Z1659⟩,(R (R Z2875 u120 120) u127 127),Z4734⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30654 ok30654)
