import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s37299 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539285) (lf 7674512144379207122956) (lf 155653)) (node (lf 123705863938193) (lf 12214255640) (lf 101166210596902) (lf 123705863938193)) (node (lf 1597507) (lf 954857684640268332) (lf 1597507) (lf 1597507)) (node (lf 15369789637) (lf 1026943867054456904) (lf 15369789637) (lf 15369789637))) (node (node (lf 42334217805837) (lf 85771235328024) (lf 7231799298206673846292) (lf 42334217805837)) (node (lf 12550774955) (lf 1035913683047612444) (lf 12550774955) (lf 12550774955)) (node (lf 44535388921925) (lf 139650862661696) (lf 44535388921925) (lf 44535388921925)) (node (lf 974947) (lf 9372063005305799114848) (lf 974947) (lf 974947))) (node (node (lf 14161207443) (lf 981879286095626284) (lf 7453205264187376533526) (lf 14161207443)) (node (lf 106114751766673) (lf 981870486714236956) (lf 106114751766673) (lf 106114751766673)) (node (lf 121510330671253) (lf 100061330079798) (lf 121510330671253) (lf 121510330671253)) (node (lf 16376365244) (lf 792710509358350348) (lf 16376365244) (lf 16376365244))) (node (node (lf 18143888187405) (lf 116557561364556) (lf 7453232291282698944544) (lf 18143888187405)) (node (lf 846779546229620890) (lf 119852807847976) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6510321741) (lf 9150620990736868098106) (lf 6510321741) (lf 6510321741)) (node (lf 3457321) (lf 936838891574001700) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1597579) (lf 3490145) (lf 828747003226963980) (lf 1597579)) (node (lf 15235063971) (lf 1144014369366392856) (lf 855785096081817648) (lf 15235063971)) (node (lf 46734412128323) (lf 9371900847131911159852) (lf 46734412128323) (lf 46734412128323)) (node (lf 16577847527) (lf 119852807929932) (lf 16577847527) (lf 16577847527))) (node (node (lf 385035) (lf 9328836632) (lf 7010483405318030360596) (lf 385035)) (node (lf 11068532857727317475340) (lf 116558702215196) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5436465223) (lf 16643981388) (lf 5436465223) (lf 5436465223)) (node (lf 2023603) (lf 118756383613016) (lf 2023603) (lf 2023603))) (node (node (lf 954848892909928580) (lf 14228217940) (lf 7231916392896497319958) (lf 954848892909928580)) (node (lf 30239992635415) (lf 94563100622888) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287348821) (lf 1116992771199778870) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227907) (lf 891794099207192596) (lf 3227907) (lf 3227907))) (node (node (lf 103914654638229) (lf 1026937272601968724) (lf 7453340377673756033056) (lf 103914654638229)) (node (lf 69823216705567) (lf 1035951066443415592) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332690001999) (lf 1144019866924712000) (lf 53332690001999) (lf 53332690001999)) (node (lf 3408183) (lf 101166882029616) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10000375941) (lf 3309935) (lf 7969714092754625363980) (lf 10000375941)) (node (lf 1026915284114751620) (lf 5771984920) (lf 8781623053369664536624) (lf 1026915284114751620)) (node (lf 1026937276495052932) (lf 102266795671606) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15973761226) (lf 981901273039814740) (lf 15973761226) (lf 15973761226))) (node (node (lf 7600842271574581133446) (lf 85766739034123) (lf 6494001592850987663380) (lf 7600842271574581133446)) (node (lf 3288719403) (lf 837755297430192156) (lf 3288719403) (lf 3288719403)) (node (lf 53331750412361) (lf 125358956118106) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523800679) (lf 972865488294707232) (lf 8523800679) (lf 8523800679))) (node (node (lf 48929945346069) (lf 100060658843659) (lf 972859989193064470) (lf 48929945346069)) (node (lf 100617327796375) (lf 15033172008) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769417) (lf 8043645209526441345082) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260687) (lf 909809597228335126) (lf 3260687) (lf 3260687))) (node (node (lf 2080595991) (lf 1026943869671735392) (lf 828759099465662500) (lf 2080595991)) (node (lf 140200551866551) (lf 125355869110316) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332287299617) (lf 9150593972437638709312) (lf 53332287299617) (lf 53332287299617)) (node (lf 3440961) (lf 909831587460890686) (lf 3440961) (lf 3440961)))) (node (node (node (lf 79174032212100) (lf 3375485) (lf 909828289194442764) (lf 79174032212100)) (node (lf 1035927981531652230) (lf 1117012562409111576) (lf 118759604600920) (lf 1035927981531652230)) (node (lf 48933166964805) (lf 12482953274) (lf 48933166964805) (lf 48933166964805)) (node (lf 1958095) (lf 1117015860944044118) (lf 1958095) (lf 1958095))) (node (node (lf 14027071633) (lf 102263909990440) (lf 936849887495585812) (lf 14027071633)) (node (lf 16040452267) (lf 1116978477548503068) (lf 16040452267) (lf 16040452267)) (node (lf 14698569923) (lf 7822257256844736544822) (lf 14698569923) (lf 14698569923)) (node (lf 1693419988264583256) (lf 134704134553680) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 120407194837147) (lf 1026922976333217803) (lf 7453250302382673575962) (lf 120407194837147)) (node (lf 1531963) (lf 105557948629032) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357895706) (lf 1144016568389828666) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3440925) (lf 101165808287776) (lf 3440925) (lf 3440925))) (node (node (lf 35736342732825) (lf 1144000075715018776) (lf 891802892481642532) (lf 35736342732825)) (node (lf 175926222913568) (lf 8043618180232095678508) (lf 175926222913568) (lf 175926222913568)) (node (lf 6778806307) (lf 1008922871206674504) (lf 6778806307) (lf 6778806307)) (node (lf 3162443) (lf 111059801981002) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 5682272791614206427148) (lf 77978150488493595035746308)) (node (lf 1008894837821505680) (lf 622616) (lf 7969885243834116915238) (lf 1008894837821505680)) (node (lf 13356277955) (lf 1116987273641525292) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 1117018059967332424) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017453136398098442) (lf 94567328481304) (lf 6051225691885624573972) (lf 81000834017453136398098442)) (node (lf 6862972516324592599178) (lf 774704902646890524) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 59928820162629) (lf 14630469704) (lf 59928820162629) (lf 59928820162629)) (node (lf 1007699) (lf 134700107628564) (lf 1007699) (lf 1007699))) (node (node (lf 1220629) (lf 12214255627) (lf 7010501420816051503126) (lf 1220629)) (node (lf 864788446912544912) (lf 8265123215508996046876) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9003002017000365523092) (lf 1116992771199664182) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 14093884496544902529086) (lf 909804099670196236) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10478164982626875818004) (lf 119856096297036) (lf 7231916398394055458848) (lf 10478164982626875818004)) (node (lf 12685107357) (lf 136347495530536) (lf 12685107357) (lf 12685107357)) (node (lf 6241755165) (lf 954868679756546112) (lf 6241755165) (lf 6241755165)) (node (lf 3244331) (lf 792724803009511462) (lf 3244331) (lf 3244331)))) (node (node (node (lf 7158066364012550996100) (lf 3375461) (lf 7453178237092054122508) (lf 7158066364012550996100)) (node (lf 12013887651) (lf 954868679756480536) (lf 936849889374634032) (lf 12013887651)) (node (lf 55531042054213) (lf 1144008871808516140) (lf 55531042054213) (lf 55531042054213)) (node (lf 16577781927) (lf 1026940568519524428) (lf 16577781927) (lf 16577781927))) (node (node (lf 1302673) (lf 126452897726488) (lf 7674566191972782178324) (lf 1302673)) (node (lf 97318390292621) (lf 125354795368476) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989323) (lf 123159530176596) (lf 6375989323) (lf 6375989323)) (node (lf 1108019663920054450) (lf 792710508083281932) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 47832447000599) (lf 14630469643) (lf 7969786155846221561878) (lf 47832447000599)) (node (lf 11437512784544503578662) (lf 1008900880973791272) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287348809) (lf 9371927874227233570870) (lf 53332287348809) (lf 53332287348809)) (node (lf 3449251) (lf 81372988030996) (lf 3449251) (lf 3449251))) (node (node (lf 103914386137229) (lf 123154631229526) (lf 909815091967901728) (lf 103914386137229)) (node (lf 96114251522628260181950494) (lf 1117019159478976552) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 52232909938767) (lf 981890277923536960) (lf 52232909938767) (lf 52232909938767)) (node (lf 3359035) (lf 936845488643768368) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221666949) (lf 3391859) (lf 828753600296828940) (lf 13221666949)) (node (lf 1368103) (lf 116554004594712) (lf 972881985465417790) (lf 1368103)) (node (lf 56630151028807) (lf 116560447045686) (lf 56630151028807) (lf 56630151028807)) (node (lf 130857051963562) (lf 9150566961834990714964) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 5435957261) (lf 954848892238331932) (lf 7674593213570546450452) (lf 5435957261)) (node (lf 3154468903) (lf 864776895462899740) (lf 3154468903) (lf 3154468903)) (node (lf 12396644407632502259728) (lf 125359358771296) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7986798647) (lf 134702523777060) (lf 7986798647) (lf 7986798647))) (node (node (lf 1261056275853262868) (lf 100064886964278) (lf 7231844337501482516506) (lf 1261056275853262868)) (node (lf 9076653869361651925158) (lf 17046683688) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136904298930389) (lf 9150449853951027707962) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227925) (lf 1071939183813967894) (lf 3227925) (lf 3227925))) (node (node (lf 6375596055) (lf 1144037459983581280) (lf 855785095276511268) (lf 6375596055)) (node (lf 140200551833759) (lf 6863008545114027376684) (lf 140200551833759) (lf 140200551833759)) (node (lf 12986944727638820388896) (lf 9371981922920320254016) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3547567) (lf 891820487486259268) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1138699) (lf 3473789) (lf 7453340366678639755276) (lf 1138699)) (node (lf 162730472685604) (lf 1117015860944044056) (lf 7969903274725300846660) (lf 162730472685604)) (node (lf 1477229061188665412) (lf 126456320278586) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 17114718415) (lf 1144040757645852758) (lf 17114718415) (lf 17114718415))) (node (node (lf 1543675923) (lf 5771689995) (lf 7674728321559367811092) (lf 1543675923)) (node (lf 1450033) (lf 981870486714155036) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 8486340043499488362550) (lf 48933972254741) (lf 48933972254741)) (node (lf 16711884985) (lf 972886379418288198) (lf 16711884985) (lf 16711884985))) (node (node (lf 120409073901723) (lf 105562176553024) (lf 909828290133966874) (lf 120409073901723)) (node (lf 11585104751532957843482) (lf 1026926274868150312) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 120410684874907) (lf 9371900854828492554298) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211553) (lf 909815094786474016) (lf 3211553) (lf 3211553))) (node (node (lf 35736342700049) (lf 5771690008) (lf 972867685774458916) (lf 35736342700049)) (node (lf 106115691389105) (lf 9371783753541599313964) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789635) (lf 1144030862041055304) (lf 15369789635) (lf 15369789635)) (node (lf 3457357) (lf 1071975467697684568) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1335429) (lf 3277149) (lf 828744804203675660) (lf 1335429)) (node (lf 1008911880453062800) (lf 15033171992) (lf 7453277332776530870314) (lf 1008911880453062800)) (node (lf 13624729795) (lf 981879282807177260) (lf 13624729795) (lf 13624729795)) (node (lf 65427854647335) (lf 1144050653250650184) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 6346382602072256233604) (lf 102258473893899) (lf 7231817312605183361044) (lf 6346382602072256233604)) (node (lf 24741897609229) (lf 8412490002516081475612) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947140) (lf 16643981384) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 679987) (lf 12349145211) (lf 679987) (lf 679987))) (node (node (lf 10182981046450943836164) (lf 12885426187) (lf 828753600967917590) (lf 10182981046450943836164)) (node (lf 3959840787) (lf 8486511165991677591580) (lf 3959840787) (lf 3959840787)) (node (lf 48934106488855) (lf 1035927976699068470) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114775790) (lf 693635715602530324) (lf 17114775790) (lf 17114775790))) (node (node (lf 88521223397525) (lf 125353654517836) (lf 7969786161343779700768) (lf 88521223397525)) (node (lf 864795044787617948) (lf 1117009263874179112) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 14832853149) (lf 1116998268757803072) (lf 14832853149) (lf 14832853149)) (node (lf 3391789) (lf 909818393321357350) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630618117) (lf 3506533) (lf 6051252709085342334988) (lf 4630618117)) (node (lf 55528357404707) (lf 5100863512) (lf 7453367408067613327408) (lf 55528357404707)) (node (lf 97926090784102505085681668) (lf 8412724198492798189612) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16711999717) (lf 1035951066443415628) (lf 16711999717) (lf 16711999717))) (node (node (lf 1433739) (lf 139647305891864) (lf 6493992585651732906004) (lf 1433739)) (node (lf 103915728511117) (lf 6863008536317934354460) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449862223) (lf 139652204838996) (lf 7449862223) (lf 7449862223)) (node (lf 2040053) (lf 76973666451468) (lf 2040053) (lf 2040053))) (node (node (lf 84023517546408279848181766) (lf 15033524320) (lf 909828289865531414) (lf 84023517546408279848181766)) (node (lf 101717107957927) (lf 12214255656) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106505241) (lf 9371972910223507357750) (lf 48934106505241) (lf 48934106505241)) (node (lf 3178765) (lf 738672811387944982) (lf 3178765) (lf 3178765))) (node (node (lf 8117414157133615939732) (lf 136348502523990) (lf 7231871364596804927524) (lf 8117414157133615939732)) (node (lf 140200686117051) (lf 102266124582956) (lf 140200686117051) (lf 140200686117051)) (node (lf 105785658228184424664121374) (lf 1144019866924793920) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3522875) (lf 108864000294982) (lf 3522875) (lf 3522875)))) (node (node (node (lf 319495) (lf 3408249) (lf 7453250294686092181516) (lf 319495)) (node (lf 56628540153895) (lf 1035944469373550616) (lf 909834889216999492) (lf 56628540153895)) (node (lf 98530627489893313900199942) (lf 125356540198966) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1957999) (lf 9150593983432754987092) (lf 1957999) (lf 1957999))) (node (node (lf 9731940489) (lf 1008892087498440732) (lf 7453250299084138692628) (lf 9731940489)) (node (lf 7449468967) (lf 9150449837458353291292) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 126459138850916) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 972868787232243750) (lf 16712130743) (lf 16712130743))) (node (node (lf 32437539397651) (lf 102263641669690) (lf 7969714100451206758426) (lf 32437539397651)) (node (lf 9076653868811560468630) (lf 1008906378532012072) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16644776148) (lf 981886979388538938) (lf 16644776148) (lf 16644776148)) (node (lf 3424537) (lf 882790198487318554) (lf 3424537) (lf 3424537))) (node (node (lf 12819112095) (lf 85764591550488) (lf 972878685588357156) (lf 12819112095)) (node (lf 9371810785588751483038) (lf 7822239236948668891180) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 123709622460577) (lf 119852807848008) (lf 123709622460577) (lf 123709622460577)) (node (lf 3211591) (lf 107761267097668) (lf 3211591) (lf 3211591)))) (node (node (node (lf 614411) (lf 3383707) (lf 7969885229540465754124) (lf 614411)) (node (lf 32438747504683) (lf 774704900767809564) (lf 7969930299621600002122) (lf 32438747504683)) (node (lf 50033081294923) (lf 12885524544) (lf 50033081294923) (lf 50033081294923)) (node (lf 17114718415) (lf 9371954915616207143002) (lf 17114718415) (lf 17114718415))) (node (node (lf 3422740499) (lf 11543863340) (lf 7674755343157132083220) (lf 3422740499)) (node (lf 35737416605713) (lf 1116978477548535836) (lf 35737416605713) (lf 35737416605713)) (node (lf 102762974726248130400518164) (lf 7822284278442500816950) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1007675) (lf 1071975466825269336) (lf 1007675) (lf 1007675))) (node (node (lf 8043618172539944263818) (lf 9328836680) (lf 7453340374375221149722) (lf 8043618172539944263818)) (node (lf 103916399583387) (lf 5100863528) (lf 103916399583387) (lf 103916399583387)) (node (lf 990912328639266970) (lf 1144016568389910586) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178789) (lf 1071944681372106784) (lf 3178789) (lf 3178789))) (node (node (lf 87046200935750735069642768) (lf 139646432772120) (lf 828759099599880230) (lf 87046200935750735069642768)) (node (lf 106115557171361) (lf 864785692227010604) (lf 106115557171361) (lf 106115557171361)) (node (lf 1859747) (lf 126450683002952) (lf 1859747) (lf 1859747)) (node (lf 3211601) (lf 6124985642184786214924) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 7969669056758351577100) (lf 1335431)) (node (lf 3422904355) (lf 17046683672) (lf 972878685991010346) (lf 3422904355)) (node (lf 15235375299) (lf 1144008871808434220) (lf 15235375299) (lf 15235375299)) (node (lf 13208400242012120989734) (lf 1026937269984591948) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 774704907278172292) (lf 116557292929048) (lf 7969687075554907602964) (lf 774704907278172292)) (node (lf 59926403915789) (lf 102265050841116) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939107644646129676) (lf 14630469708) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2007251) (lf 108860778963014) (lf 2007251) (lf 2007251))) (node (node (lf 85771907383428) (lf 622599) (lf 7674593214670058078230) (lf 85771907383428)) (node (lf 12550824099) (lf 9372062967922403770396) (lf 12550824099) (lf 12550824099)) (node (lf 65426780905495) (lf 9150539923744552026166) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162371) (lf 792714907404861460) (lf 3162371) (lf 3162371))) (node (node (lf 103914386186389) (lf 116557561380948) (lf 909828290536620064) (lf 103914386186389)) (node (lf 69823350956087) (lf 139646433148968) (lf 69823350956087) (lf 69823350956087)) (node (lf 1008927827197329564) (lf 981890277923455040) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3211569) (lf 792727002032767018) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9463472261) (lf 3457383) (lf 7231844329804901122060) (lf 9463472261)) (node (lf 125905692565667) (lf 123151745351704) (lf 7969903263730184568880) (lf 125905692565667)) (node (lf 125358554259650) (lf 9150611975841031946284) (lf 125358554259650) (lf 125358554259650)) (node (lf 16040878283) (lf 1117018059967332428) (lf 16040878283) (lf 16040878283))) (node (node (lf 1695879) (lf 10470121500) (lf 7453223277486374420500) (lf 1695879)) (node (lf 846773498580123788) (lf 8264961085922410414108) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 13893198023) (lf 15435874390) (lf 13893198023) (lf 13893198023)) (node (lf 8523817079) (lf 972858891627593748) (lf 8523817079) (lf 8523817079))) (node (node (lf 100065692762246) (lf 16643981323) (lf 7674728322658879438870) (lf 100065692762246)) (node (lf 135802505339063) (lf 622632) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287332377) (lf 864793387868880954) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326221) (lf 101165137199126) (lf 3326221) (lf 3326221))) (node (node (lf 2214846491) (lf 1008926172627337306) (lf 828755800930730020) (lf 2214846491)) (node (lf 140200686117039) (lf 116559775957036) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332690051105) (lf 9150566950839874437184) (lf 53332690051105) (lf 53332690051105)) (node (lf 3326271) (lf 12349145182) (lf 3326271) (lf 3326271)))) (node (node (node (lf 1368199) (lf 3506553) (lf 7969786150348663422988) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 125351037157400) (lf 972886383511928902) (lf 88859811120685952352403462)) (node (lf 126457193447558) (lf 105565599039546) (lf 126457193447558) (lf 126457193447558)) (node (lf 1648386740299874350) (lf 9372062998708729348180) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 10805715081) (lf 1026906486276390940) (lf 855785094202769428) (lf 10805715081)) (node (lf 12819243183) (lf 85767678918684) (lf 12819243183) (lf 12819243183)) (node (lf 5839151123) (lf 139653412798566) (lf 5839151123) (lf 5839151123)) (node (lf 1144050661371723958) (lf 104465953677374) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 85232590957989897477251082) (lf 102260353220619) (lf 7969732114849716273178) (lf 85232590957989897477251082)) (node (lf 136352328261814) (lf 864793387331960872) (lf 136352328261814) (lf 136352328261814)) (node (lf 52233044189211) (lf 102260353368122) (lf 52233044189211) (lf 52233044189211)) (node (lf 3277083) (lf 84671522914330) (lf 3277083) (lf 3277083))) (node (node (lf 855771900802187414) (lf 85767678558232) (lf 7674701308757696561188) (lf 855771900802187414)) (node (lf 35738356162593) (lf 7084387488397454164012) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709555343520) (lf 136347495530568) (lf 123709555343520) (lf 123709555343520)) (node (lf 3408201) (lf 108860778725446) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1663115) (lf 3539327) (lf 5903633724897170210836) (lf 1663115)) (node (lf 10994520702000933650442) (lf 85767007567900) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13893198019) (lf 123158187999296) (lf 13893198019) (lf 13893198019)) (node (lf 1958065) (lf 9372063002007264231514) (lf 1958065) (lf 1958065))) (node (node (lf 12013707411) (lf 94567060389932) (lf 7453178242589612261398) (lf 12013707411)) (node (lf 11215908654132681342992) (lf 8265096193911231774748) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 117112149942421) (lf 8486367065097252634678) (lf 117112149942421) (lf 117112149942421)) (node (lf 1711434936395595868) (lf 720652915320291340) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 18143888236565) (lf 125351037042695) (lf 7969732118148251156512) (lf 18143888236565)) (node (lf 102816351084699) (lf 136347495497768) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241869909) (lf 8412724206189379584058) (lf 6241869909) (lf 6241869909)) (node (lf 3260711) (lf 101166076723236) (lf 3260711) (lf 3260711))) (node (node (lf 106113677910173) (lf 94563771711512) (lf 891813892429758502) (lf 106113677910173)) (node (lf 869299194305118368) (lf 8486367059599694495788) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13134604257418382426148) (lf 1026940568519524424) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3391829) (lf 7010429357724455305228) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 548871) (lf 3359063) (lf 7969660049559096819724) (lf 548871)) (node (lf 123708011454621) (lf 12482723864) (lf 1071957877524906022) (lf 123708011454621)) (node (lf 4765294659) (lf 94563771940908) (lf 4765294659) (lf 4765294659)) (node (lf 15369789605) (lf 1035951066443415624) (lf 15369789605) (lf 15369789605))) (node (node (lf 80999653353768227677749252) (lf 9060024344) (lf 7453160227091591118868) (lf 80999653353768227677749252)) (node (lf 11745452195) (lf 1116978477548240924) (lf 11745452195) (lf 11745452195)) (node (lf 44535388921869) (lf 622664) (lf 44535388921869) (lf 44535388921869)) (node (lf 974931) (lf 9372063008604333998182) (lf 974931) (lf 974931))) (node (node (lf 12013756563) (lf 1008900883591462956) (lf 7969714098252183502870) (lf 12013756563)) (node (lf 12953460909) (lf 1008892084881113116) (lf 12953460909) (lf 12953460909)) (node (lf 9003002018649834406084) (lf 981884780365283382) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2089087) (lf 101164466110476) (lf 2089087) (lf 2089087))) (node (node (lf 51129505521685) (lf 9060401228) (lf 7969741125347505913888) (lf 51129505521685)) (node (lf 855786745484361882) (lf 123151745384488) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510321693) (lf 9371981919621785370682) (lf 6510321693) (lf 6510321693)) (node (lf 3522857) (lf 972867688593031204) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1335443) (lf 3514795) (lf 7010456379322219577356) (lf 1335443)) (node (lf 11476983971) (lf 864793387331960856) (lf 882806693846089776) (lf 11476983971)) (node (lf 55530505150531) (lf 981879282807259180) (lf 55530505150531) (lf 55530505150531)) (node (lf 16040911047) (lf 123151745466444) (lf 16040911047) (lf 16040911047))) (node (node (lf 81605370723245044590002182) (lf 119856096296984) (lf 7231844334202947633172) (lf 81605370723245044590002182)) (node (lf 11068532859376786243596) (lf 10469687324) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6376005711) (lf 17046683724) (lf 6376005711) (lf 6376005711)) (node (lf 1859795) (lf 16442785886) (lf 1859795) (lf 1859795))) (node (node (lf 116558702747780) (lf 1106006) (lf 7305703369191469744150) (lf 116558702747780)) (node (lf 34638307581975) (lf 954857684640038952) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106603593) (lf 1144014369366655030) (lf 48934106603593) (lf 48934106603593)) (node (lf 3252619) (lf 909808497716707348) (lf 3252619) (lf 3252619))) (node (node (lf 121506840682645) (lf 119855827861590) (lf 7969849211738563002400) (lf 121506840682645)) (node (lf 96111964126363120197550110) (lf 1117015860944044072) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 69825498701911) (lf 954868679890862144) (lf 69825498701911) (lf 69825498701911)) (node (lf 3424567) (lf 882802293115224112) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074117765) (lf 3342703) (lf 828752500785184780) (lf 11074117765)) (node (lf 125355399856260) (lf 123151745384472) (lf 882809992917844030) (lf 125355399856260)) (node (lf 125358554259588) (lf 105565330604086) (lf 125358554259588) (lf 125358554259588)) (node (lf 15973761194) (lf 1008922871206690900) (lf 15973761194) (lf 15973761194))) (node (node (lf 1187857) (lf 85771235688476) (lf 828753600833699860) (lf 1187857)) (node (lf 3288719399) (lf 8412553052910864777244) (lf 3288719399) (lf 3288719399)) (node (lf 53331750395977) (lf 126458467762266) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523800663) (lf 1103500666699710496) (lf 8523800663) (lf 8523800663))) (node (node (lf 48930482233367) (lf 100064886882358) (lf 6051252716781923729434) (lf 48930482233367)) (node (lf 135802505322663) (lf 15301640232) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287234073) (lf 8265006138411358617658) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293455) (lf 936831194992607254) (lf 3293455) (lf 3293455))) (node (node (lf 4228112411) (lf 1035951068658057312) (lf 7305703376888051138596) (lf 4228112411)) (node (lf 140200551866543) (lf 126455380754476) (lf 140200551866543) (lf 140200551866543)) (node (lf 12986944728738600517712) (lf 9371954901322555981888) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3473729) (lf 936853185225162814) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9195012228) (lf 3391869) (lf 936849886958714892) (lf 9195012228)) (node (lf 8486322024707295297670) (lf 1144034160575987736) (lf 1071975470918910040) (lf 8486322024707295297670)) (node (lf 48933703852103) (lf 119859250413626) (lf 48933703852103) (lf 48933703852103)) (node (lf 1958063) (lf 1144037459110920278) (lf 1958063) (lf 1958063))) (node (node (lf 14027202705) (lf 9060286504) (lf 972878684514615316) (lf 14027202705)) (node (lf 12819226791) (lf 1144000075715379228) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 837769592020877366) (lf 14698569875) (lf 14698569875)) (node (lf 206716307144792) (lf 12349038686) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 102814874558611) (lf 1026922978950807610) (lf 7453277323980437848090) (lf 102814874558611)) (node (lf 34638576050203) (lf 954868679756480552) (lf 34638576050203) (lf 34638576050203)) (node (lf 104576584816600607743361050) (lf 954865381355978810) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3490077) (lf 855771899257929760) (lf 3490077) (lf 3490077))) (node (node (lf 53328528777241) (lf 94560953106456) (lf 7674755351953225105444) (lf 53328528777241)) (node (lf 106115691421881) (lf 8264979109117012951084) (lf 106115691421881) (lf 106115691421881)) (node (lf 13060754226330580041762) (lf 1026937269984591944) (lf 13060754226330580041762) (lf 13060754226330580041762)) (node (lf 3195211) (lf 972891877848842320) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1106053) (lf 3391835) (lf 5903633720499123699724) (lf 1106053)) (node (lf 1008911880453079196) (lf 14227767320) (lf 7969930279830390702118) (lf 1008911880453079196)) (node (lf 13624713411) (lf 1144008871808401452) (lf 13624713411) (lf 13624713411)) (node (lf 61029808365607) (lf 1144039658134208584) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 81000834017453136196747268) (lf 196615) (lf 6125012668180596998164) (lf 81000834017453136196747268)) (node (lf 1417261) (lf 774704902915325980) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 15033172040) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007667) (lf 134700241846294) (lf 1007667) (lf 1007667))) (node (node (lf 46731190542357) (lf 12214951990) (lf 7453223278585886048278) (lf 46731190542357)) (node (lf 1466419) (lf 9150566931048665137180) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834291348) (lf 1144014369366540342) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 14093884496544902398014) (lf 936825697434468364) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10478164982626875817996) (lf 123154362794060) (lf 7305703374689027883040) (lf 10478164982626875817996)) (node (lf 12953559213) (lf 139646433067048) (lf 12953559213) (lf 12953559213)) (node (lf 105180088500219139439820828) (lf 105558888218688) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3260715) (lf 101166210940966) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1089541) (lf 3391845) (lf 7674539165976971395084) (lf 1089541)) (node (lf 15235113123) (lf 105558888153112) (lf 972878686393663536) (lf 15235113123)) (node (lf 46734143692805) (lf 8412697176895033917484) (lf 46734143692805) (lf 46734143692805)) (node (lf 15503777959) (lf 1117012562409111628) (lf 15503777959) (lf 15503777959))) (node (node (lf 1433745) (lf 136348502523928) (lf 7969714097152671875092) (lf 1433745)) (node (lf 103915460059301) (lf 126454307012636) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449731147) (lf 125358553464916) (lf 7449731147) (lf 7449731147)) (node (lf 991349) (lf 101164466003980) (lf 991349) (lf 991349))) (node (node (lf 47832446984211) (lf 14630871130) (lf 855785094336987158) (lf 47832446984211)) (node (lf 11437512784544503578646) (lf 1026915279751708712) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769431) (lf 8412724203990356328502) (lf 66526963769431) (lf 66526963769431)) (node (lf 3514795) (lf 1071938084302340116) (lf 3514795) (lf 3514795))) (node (node (lf 121506572181645) (lf 125351037157387) (lf 972865486751203360) (lf 121506572181645)) (node (lf 106115691405495) (lf 1144040757645852712) (lf 106115691405495) (lf 106115691405495)) (node (lf 69825364451415) (lf 1008911876090413120) (lf 69825364451415) (lf 69825364451415)) (node (lf 3391803) (lf 972874285662797872) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221798021) (lf 3424627) (lf 7453232280287582666764) (lf 13221798021)) (node (lf 30239321546787) (lf 981901273039798296) (lf 104465953439806) (lf 30239321546787)) (node (lf 56630687899719) (lf 12214517814) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315693645) (lf 9371927890719907987540) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288604689) (lf 85767678558219) (lf 7969741118750436147220) (lf 3288604689)) (node (lf 4228243499) (lf 7822284264148849655836) (lf 4228243499) (lf 4228243499)) (node (lf 15101206735) (lf 126458870415456) (lf 15101206735) (lf 15101206735)) (node (lf 7986667575) (lf 1103486373316771876) (lf 7986667575) (lf 7986667575))) (node (node (lf 1261056276323049494) (lf 981884783653765174) (lf 7305631313796454940698) (lf 1261056276323049494)) (node (lf 9076653869361651925142) (lf 837769590141796392) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136354476007636) (lf 102259682246714) (lf 136354476007636) (lf 136354476007636)) (node (lf 3211543) (lf 720660611901685786) (lf 3211543) (lf 3211543))) (node (node (lf 6375858207) (lf 1144039658134208523) (lf 882806693040783396) (lf 6375858207)) (node (lf 7084410014100092207262) (lf 7084369473998944649260) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 123709890961617) (lf 9372062987713613070400) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178821) (lf 909834885995774020) (lf 3178821) (lf 3178821)))) (node (node (node (lf 106507) (lf 3506557) (lf 855760901323079692) (lf 106507)) (node (lf 162730942472230) (lf 1144037459110920216) (lf 7969930296323065118788) (lf 162730942472230)) (node (lf 1477229061658452038) (lf 136351925076026) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 17114718383) (lf 1144050653250650198) (lf 17114718383) (lf 17114718383))) (node (node (lf 1812111379) (lf 123151745089547) (lf 7969876226739257507860) (lf 1812111379)) (node (lf 35737416622125) (lf 1008892084881031196) (lf 35737416622125) (lf 35737416622125)) (node (lf 102762974726248130400632900) (lf 9150422830154240180278) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1121531563521802424) (lf 108859503657030) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 120409073868947) (lf 105558888153099) (lf 936849887898239002) (lf 120409073868947)) (node (lf 11585104749883086422042) (lf 1035933474257109032) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 120960977617098) (lf 1008908577555529786) (lf 120960977617098) (lf 120960977617098)) (node (lf 3244321) (lf 936836692550746144) (lf 3244321) (lf 3244321))) (node (node (lf 53330676293657) (lf 123151745089560) (lf 1071946878650400804) (lf 53330676293657)) (node (lf 106115691389089) (lf 864785691287486508) (lf 106115691389089) (lf 106115691389089)) (node (lf 15369789603) (lf 119852807929928) (lf 15369789603) (lf 15369789603)) (node (lf 3490125) (lf 5534689831825006821388) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1597573) (lf 3162463) (lf 7231799293808627335180) (lf 1597573)) (node (lf 2617548835) (lf 15301640216) (lf 7969786166841337839658) (lf 2617548835)) (node (lf 14161600707) (lf 1008900880974053420) (lf 14161600707) (lf 14161600707)) (node (lf 13208400242012121219142) (lf 116554004594764) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 702640716170477700) (lf 9060286488) (lf 7305604288900155785236) (lf 702640716170477700)) (node (lf 59926403964941) (lf 8486276978811053899804) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344237589254090412032012) (lf 17046683720) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 111830139851395718072385586) (lf 134703328854084) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10182981046451145187332) (lf 1105992) (lf 7231871356900223533078) (lf 10182981046451145187332)) (node (lf 12550856883) (lf 9150593952646429409308) (lf 12550856883) (lf 12550856883)) (node (lf 52232641470535) (lf 1116992771199696950) (lf 52232641470535) (lf 52232641470535)) (node (lf 140204243271870) (lf 720657313366802452) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 88521223397517) (lf 126452897726540) (lf 855785095008075808) (lf 88521223397517)) (node (lf 1564735) (lf 1144030862041055272) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 1144019866924679232) (lf 15101305045) (lf 15101305045)) (node (lf 3457325) (lf 936839991085629478) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483200005) (lf 3539301) (lf 6493974566855176880140) (lf 2483200005)) (node (lf 55528357437477) (lf 116553870278680) (lf 7969876242132420296752) (lf 55528357437477)) (node (lf 97926681079912863791333380) (lf 8486511174787770613804) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2040039) (lf 1117015860944044108) (lf 2040039) (lf 2040039))) (node (node (lf 1695883) (lf 774704907143184412) (lf 7010501419716539875348) (lf 1695883)) (node (lf 103915460010125) (lf 7084369465202851627036) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448523) (lf 14630469718) (lf 14027448523) (lf 14027448523)) (node (lf 2007269) (lf 720657312494387220) (lf 2007269) (lf 2007269))) (node (node (lf 84023517546408279781031942) (lf 15301640203) (lf 936849887629803542) (lf 84023517546408279781031942)) (node (lf 101717107957911) (lf 12482723880) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426882073) (lf 9150620988537844842550) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195149) (lf 747680010642702358) (lf 3195149) (lf 3195149))) (node (node (lf 8117414157133615939724) (lf 139646433148939) (lf 7453232293481722200100) (lf 8117414157133615939724)) (node (lf 106115691372719) (lf 105564659515436) (lf 106115691372719) (lf 106115691372719)) (node (lf 105785658228184424395685918) (lf 8265123235300205346880) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3211583) (lf 111063023550538) (lf 3211583) (lf 3211583)))) (node (node (node (lf 581639) (lf 3424633) (lf 7969759128750899150860) (lf 581639)) (node (lf 56628540137507) (lf 1117009263874179096) (lf 972885284000301124) (lf 56628540137507)) (node (lf 98531217785703672605851654) (lf 126456051843126) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826438291535) (lf 9371954912317672259668) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10805715085) (lf 1008892084880637963) (lf 7453277320681902964756) (lf 10805715085)) (node (lf 7449600047) (lf 9371810766343270563868) (lf 7449600047) (lf 7449600047)) (node (lf 5839167571) (lf 136354743648356) (lf 5839167571) (lf 5839167571)) (node (lf 17114783975) (lf 101166479269930) (lf 17114783975) (lf 17114783975))) (node (node (lf 50031738724379) (lf 102259413696523) (lf 6272631660065350516762) (lf 50031738724379)) (node (lf 136902151184567) (lf 1035927976698888232) (lf 136902151184567) (lf 136902151184567)) (node (lf 16644833497) (lf 1026922976333332538) (lf 16644833497) (lf 16644833497)) (node (lf 3490073) (lf 891797397742075930) (lf 3490073) (lf 3490073))) (node (node (lf 10671579287) (lf 10469212184) (lf 101166076379172) (lf 10671579287)) (node (lf 9371810785588483047582) (lf 819749695953223724) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 123709823844560) (lf 123151745384520) (lf 123709823844560) (lf 123709823844560)) (node (lf 3227975) (lf 909835985507401798) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1155211) (lf 3408255) (lf 891789698342109196) (lf 1155211)) (node (lf 32438613270563) (lf 10469310492) (lf 972888576495386698) (lf 32438613270563)) (node (lf 99739700883462732043010058) (lf 116561118134336) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17114718383) (lf 8486529214475047567450) (lf 17114718383) (lf 17114718383))) (node (node (lf 5570224147) (lf 837764098019508268) (lf 7969930269934786052116) (lf 5570224147)) (node (lf 35737416572945) (lf 1144000075715411996) (lf 35737416572945) (lf 35737416572945)) (node (lf 119311307530437) (lf 864791189785149494) (lf 119311307530437) (lf 119311307530437)) (node (lf 1007725) (lf 666609719791747084) (lf 1007725) (lf 1007725))) (node (node (lf 8043618171440365453450) (lf 119852807815179) (lf 828752502127362080) (lf 8043618171440365453450)) (node (lf 105015911276715) (lf 116553870278696) (lf 105015911276715) (lf 105015911276715)) (node (lf 120410617757850) (lf 8265123232001670463546) (lf 120410617757850) (lf 120410617757850)) (node (lf 3162407) (lf 747687707224096804) (lf 3162407) (lf 3162407))) (node (node (lf 87046201075363972919820304) (lf 11543085080) (lf 7453277330577507614758) (lf 87046201075363972919820304)) (node (lf 106115557105825) (lf 8043645201829859950636) (lf 106115557105825) (lf 106115557105825)) (node (lf 1876069) (lf 136347495612488) (lf 1876069) (lf 1876069)) (node (lf 3244369) (lf 6272559594774731063308) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1597575) (lf 3342687) (lf 6051225687487578062860) (lf 1597575)) (node (lf 11208532131) (lf 837769590141796376) (lf 101166479032362) (lf 11208532131)) (node (lf 1613893) (lf 954857684774584364) (lf 1613893) (lf 1613893)) (node (lf 16040911075) (lf 1035944469373550668) (lf 16040911075) (lf 16040911075))) (node (node (lf 139275) (lf 116553869885451) (lf 6051252713483388846100) (lf 139275)) (node (lf 11068262641749675245580) (lf 105563585773596) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 100344827939109294114897932) (lf 15033172044) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2007219) (lf 134703731507274) (lf 2007219) (lf 2007219))) (node (node (lf 954848892909928580) (lf 622603) (lf 7969741119849947774998) (lf 954848892909928580)) (node (lf 12550824083) (lf 11543085096) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151174) (lf 9371900852629469298742) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3187075) (lf 101165002981396) (lf 3187075) (lf 3187075))) (node (node (lf 103914386186381) (lf 981901273039798283) (lf 936849888300892192) (lf 103914386186381)) (node (lf 69823350956079) (lf 1008926169741606952) (lf 69823350956079) (lf 69823350956079)) (node (lf 53332690034775) (lf 1008911876090331200) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244337) (lf 891806193835098154) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10000343173) (lf 3244399) (lf 7305631306099873546252) (lf 10000343173)) (node (lf 125905692565637) (lf 125351037042712) (lf 909823888060923952) (lf 125905692565637)) (node (lf 116561454579844) (lf 9371972904725949218860) (lf 116561454579844) (lf 116561454579844)) (node (lf 16040878251) (lf 1144039658134208588) (lf 16040878251) (lf 16040878251))) (node (node (lf 1433759) (lf 819740903416971292) (lf 7674584206371291693076) (lf 1433759)) (node (lf 846771849111306380) (lf 9150404801462079504412) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040714443) (lf 16643981398) (lf 16040714443) (lf 16040714443)) (node (lf 8121147495) (lf 720658412006014998) (lf 8121147495) (lf 8121147495))) (node (node (lf 100066162565254) (lf 16644137080) (lf 7969876227838769135638) (lf 100066162565254)) (node (lf 101717107859607) (lf 14227767336) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426865737) (lf 864793388137316410) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162383) (lf 855766401699790870) (lf 3162383) (lf 3162383))) (node (node (lf 2214846487) (lf 1144034160575987723) (lf 7010528450110397169700) (lf 2214846487)) (node (lf 140200686117023) (lf 11543429164) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332690018385) (lf 9371927879724791709760) (lf 53332690018385) (lf 53332690018385)) (node (lf 3350935) (lf 130854232850542) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1630343) (lf 3539321) (lf 855785093665898508) (lf 1630343)) (node (lf 819750800901554310) (lf 136347495612440) (lf 108863999950918) (lf 819750800901554310)) (node (lf 126457663250566) (lf 12482838586) (lf 126457663250566) (lf 126457663250566)) (node (lf 13503584176538181550126) (lf 1026940568519524438) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 11879456905) (lf 1144000075715018763) (lf 882806691967041556) (lf 11879456905)) (node (lf 16040468655) (lf 981870486714122268) (lf 16040468655) (lf 16040468655)) (node (lf 14698586323) (lf 139654620758136) (lf 14698586323) (lf 14698586323)) (node (lf 2039929) (lf 134703329247300) (lf 2039929) (lf 2039929))) (node (node (lf 85232590957989897410068490) (lf 981886979388424203) (lf 828753601236353050) (lf 85232590957989897410068490)) (node (lf 16644513974) (lf 102260353220648) (lf 16644513974) (lf 16644513974)) (node (lf 52232909840411) (lf 1008908577555447866) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293467) (lf 738678308946083872) (lf 3293467) (lf 3293467))) (node (node (lf 1318945) (lf 1008892084880637976) (lf 855774095462613028) (lf 1318945)) (node (lf 175926223028272) (lf 837764093523214380) (lf 175926223028272) (lf 175926223028272)) (node (lf 1013430876934635680) (lf 139646433067080) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3424585) (lf 1071965572093034566) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1155085) (lf 9060024331) (lf 6051207677487115059220) (lf 1155085)) (node (lf 102816082665643) (lf 954848888546983964) (lf 102816082665643) (lf 102816082665643)) (node (lf 14698537163) (lf 125357211287616) (lf 14698537163) (lf 14698537163)) (node (lf 1712305) (lf 9371972933313251541088) (lf 1712305) (lf 1712305))) (node (node (lf 14161191059) (lf 94567328825388) (lf 6125039690877872898070) (lf 14161191059)) (node (lf 11215908654132681310224) (lf 8486457122796149047324) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 121510599237829) (lf 9150449851752004452406) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007261) (lf 738667313829806092) (lf 2007261) (lf 2007261))) (node (node (lf 18143888236557) (lf 125351037042699) (lf 738678306127511584) (lf 18143888236557)) (node (lf 855787295844221098) (lf 139646433034280) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6241869901) (lf 9150593969139103825978) (lf 6241869901) (lf 6241869901)) (node (lf 3309863) (lf 855774098281185316) (lf 3309863) (lf 3309863))) (node (node (lf 123705863954589) (lf 1026915279751708696) (lf 909828290939273254) (lf 123705863954589)) (node (lf 869299194305052832) (lf 9150449846254446313516) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 13134604253569890156580) (lf 1035947767908483144) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3424597) (lf 7231790286609372577804) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 155659) (lf 3424599) (lf 666609716973174796) (lf 155659)) (node (lf 123708011454609) (lf 12885426200) (lf 7453340380972290916390) (lf 123708011454609)) (node (lf 5033730115) (lf 981879282807144492) (lf 5033730115) (lf 5033730115)) (node (lf 15369543845) (lf 1117015860944044104) (lf 15369543845) (lf 15369543845))) (node (node (lf 81000833945388945089052676) (lf 2684551179) (lf 7969669061156398088212) (lf 81000833945388945089052676)) (node (lf 12550791339) (lf 1144000075715117084) (lf 12550791339) (lf 12550791339)) (node (lf 59928551710789) (lf 14227767368) (lf 59928551710789) (lf 59928551710789)) (node (lf 974899) (lf 76974941708300) (lf 974899) (lf 974899))) (node (node (lf 14161240211) (lf 1008900880973791243) (lf 6272631657866327261206) (lf 14161240211)) (node (lf 11879686289) (lf 1116978477548617756) (lf 11879686289) (lf 11879686289)) (node (lf 9003002018649834406036) (lf 1008906378532159542) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 69826438225983) (lf 882782501905924108) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 51129505521677) (lf 9328836684) (lf 7453250305681208459296) (lf 51129505521677)) (node (lf 12953559227) (lf 125351037075496) (lf 12953559227) (lf 12953559227)) (node (lf 6241820749) (lf 9372062984415078187066) (lf 6241820749) (lf 6241820749)) (node (lf 3162411) (lf 90169081053220) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597587) (lf 3539297) (lf 7231817308207136849932) (lf 1597587)) (node (lf 12013854883) (lf 1144016568389681176) (lf 891813893100847152) (lf 12013854883)) (node (lf 46734412161093) (lf 1026915279752052780) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911015) (lf 136347495612492) (lf 16040911015) (lf 16040911015))) (node (node (lf 1187979) (lf 123154362794008) (lf 7305631310497920057364) (lf 1187979)) (node (lf 97318390292645) (lf 119857237147676) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449747535) (lf 14227783764) (lf 7449747535) (lf 7449747535)) (node (lf 1859763) (lf 720652914045222924) (lf 1859763) (lf 1859763))) (node (node (lf 30238247673875) (lf 704523) (lf 7453277321781414592534) (lf 30238247673875)) (node (lf 65424633159703) (lf 94563771711528) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526426882133) (lf 8412697182392592056374) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293443) (lf 936830095480979476) (lf 3293443) (lf 3293443))) (node (node (lf 103914654638221) (lf 119856096297046) (lf 7969885240535582031904) (lf 103914654638221)) (node (lf 96114251527134608856825886) (lf 1144037459110920232) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 69825498701903) (lf 9150539929242110165056) (lf 69825498701903) (lf 69825498701903)) (node (lf 3473719) (lf 891809492369981488) (lf 3473719) (lf 3473719)))) (node (node (node (lf 13221601413) (lf 3482023) (lf 7453223273088327909388) (lf 13221601413)) (node (lf 1026915284114751620) (lf 125351037075480) (lf 891817192172601406) (lf 1026915284114751620)) (node (lf 47833655337027) (lf 12214403126) (lf 47833655337027) (lf 47833655337027)) (node (lf 15973564586) (lf 1117009263874195540) (lf 15973564586) (lf 15973564586))) (node (node (lf 2214731789) (lf 85767007469579) (lf 7231871355800711905300) (lf 2214731789)) (node (lf 4228259887) (lf 9371783744745506291740) (lf 4228259887) (lf 4228259887)) (node (lf 101553310987325458780586000) (lf 136354072559706) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523800631) (lf 972865488697360416) (lf 8523800631) (lf 8523800631))) (node (node (lf 48930482233365) (lf 954863185889493046) (lf 828750302701420570) (lf 48930482233365)) (node (lf 135801968320663) (lf 15435874344) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526963769369) (lf 8412580091001303466042) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326223) (lf 972859992011636758) (lf 3326223) (lf 3326223))) (node (node (lf 6375596059) (lf 1117015861950873696) (lf 7453277329477995986980) (lf 6375596059)) (node (lf 140200551866527) (lf 136350985551916) (lf 140200551866527) (lf 140200551866527)) (node (lf 12986944728738600517664) (lf 9371972915721065496640) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3506497) (lf 972881982244192318) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9664798854) (lf 3416479) (lf 972878683977744396) (lf 9664798854)) (node (lf 26940786663461) (lf 1026943867054456856) (lf 7969930293024530235454) (lf 26940786663461)) (node (lf 48933703852101) (lf 123157785346106) (lf 48933703852101) (lf 48933703852101)) (node (lf 17114718439) (lf 1144039658134208598) (lf 17114718439) (lf 17114718439))) (node (node (lf 7674638256168252833928) (lf 4832165899) (lf 7305793440084505690132) (lf 7674638256168252833928)) (node (lf 16040452263) (lf 954848888547278876) (lf 16040452263) (lf 16040452263)) (node (lf 981901281160872082) (lf 8264979114614571089974) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 16712130777) (lf 972881981371777086) (lf 16712130777) (lf 16712130777))) (node (node (lf 120407060603027) (lf 1035930178205564986) (lf 855785094605422618) (lf 120407060603027)) (node (lf 11585104751532957909034) (lf 105558888153128) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 121510733439179) (lf 8043735281518988918842) (lf 121510733439179) (lf 121510733439179)) (node (lf 3522845) (lf 882793497022201888) (lf 3522845) (lf 3522845))) (node (node (lf 35736342732817) (lf 327704) (lf 936838888755429412) (lf 35736342732817)) (node (lf 106115691421873) (lf 8486340038001930223660) (lf 106115691421873) (lf 106115691421873)) (node (lf 15504023779) (lf 1035944469373550664) (lf 15504023779) (lf 15504023779)) (node (lf 3293515) (lf 114358336864336) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1138821) (lf 3440987) (lf 6124994649384040972300) (lf 1138821)) (node (lf 8265006124671624773776) (lf 704536) (lf 972868785286086694) (lf 8265006124671624773776)) (node (lf 14161584323) (lf 954857684640301100) (lf 14161584323) (lf 14161584323)) (node (lf 56631493189671) (lf 1117019159478976584) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 95118293082253) (lf 196619) (lf 828747003763834900) (lf 95118293082253)) (node (lf 26941055131685) (lf 7822194192156302082076) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132727140365) (lf 15301640264) (lf 51132727140365) (lf 51132727140365)) (node (lf 811091) (lf 134701315588134) (lf 811091) (lf 811091))) (node (node (lf 10182728842672787832836) (lf 12482723851) (lf 7969732112650693017622) (lf 10182728842672787832836)) (node (lf 3959873587) (lf 9371927859933582409756) (lf 3959873587) (lf 3959873587)) (node (lf 52232775721031) (lf 954863182198439990) (lf 52232775721031) (lf 52232775721031)) (node (lf 14093884496544365527102) (lf 972854494453497868) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10478164980977407000588) (lf 123151745384459) (lf 7453277327278972731424) (lf 10478164980977407000588)) (node (lf 12953559197) (lf 1026937269984591912) (lf 12953559197) (lf 12953559197)) (node (lf 15101305051) (lf 981890277923422272) (lf 15101305051) (lf 15101305051)) (node (lf 3309867) (lf 882796795557085222) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409392645) (lf 3424613) (lf 7969687071156861091852) (lf 1409392645)) (node (lf 8338730055520019054755) (lf 1035933474257109016) (lf 101166881685552) (lf 8338730055520019054755)) (node (lf 55531042086981) (lf 9150566939844758159404) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870067985174806694) (lf 1144034160575987788) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695889) (lf 139647037456408) (lf 6125057704176870785044) (lf 1695889)) (node (lf 95119232770189) (lf 136349911810076) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989319) (lf 126458065109076) (lf 6375989319) (lf 6375989319)) (node (lf 958565) (lf 891789699885613068) (lf 958565) (lf 958565))) (node (node (lf 84022336846697872777953286) (lf 15033171975) (lf 882806692101259286) (lf 84022336846697872777953286)) (node (lf 11437512784544503480342) (lf 1116987273641295912) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 53332287348761) (lf 9150593966940080570422) (lf 53332287348761) (lf 53332287348761)) (node (lf 3547567) (lf 693636815114158102) (lf 3547567) (lf 3547567))) (node (node (lf 6936696433977169445004) (lf 125353654517846) (lf 6272640672762163413028) (lf 6936696433977169445004)) (node (lf 106115691405487) (lf 1144050653250650152) (lf 106115691405487) (lf 106115691405487)) (node (lf 69825364451407) (lf 1026926274868330560) (lf 69825364451407) (lf 69825364451407)) (node (lf 3440955) (lf 104465953783870) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1105927) (lf 3252619) (lf 7969741114352389636108) (lf 1105927)) (node (lf 56627600613411) (lf 1008922871206674456) (lf 1071961177267748926) (lf 56627600613411)) (node (lf 56630687883331) (lf 119858981978166) (lf 56630687883331) (lf 56630687883331)) (node (lf 7315693613) (lf 8412724220483030745172) (lf 7315693613) (lf 7315693613))) (node (node (lf 5436088337) (lf 85771235803164) (lf 8781397857995132813332) (lf 5436088337)) (node (lf 7449468971) (lf 864776896133988380) (lf 7449468971) (lf 7449468971)) (node (lf 15101206673) (lf 136354475212896) (lf 15101206673) (lf 15101206673)) (node (lf 17114800375) (lf 134701181026340) (lf 17114800375) (lf 17114800375))) (node (node (lf 1261056276323049492) (lf 1026920777309929483) (lf 7453205266386399789082) (lf 1261056276323049492)) (node (lf 9076626847213796245654) (lf 864791188308672552) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15034163412) (lf 954865381221662778) (lf 15034163412) (lf 15034163412)) (node (lf 3227927) (lf 101165405634586) (lf 3227927) (lf 3227927))) (node (node (lf 10805829787) (lf 1144039659006836836) (lf 891813892295540772) (lf 10805829787)) (node (lf 9371810785588751548590) (lf 819749695013699628) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 123709890961569) (lf 116553870311496) (lf 123709890961569) (lf 123709890961569)) (node (lf 3195205) (lf 936856483760046148) (lf 3195205) (lf 3195205)))) (node (node (node (lf 221195) (lf 3539325) (lf 7674728317161321299980) (lf 221195)) (node (lf 162730942472228) (lf 1144040757645852696) (lf 8781623064364780814404) (lf 162730942472228)) (node (lf 1477229061658452036) (lf 139650460008506) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 17114718439) (lf 8412724223781565628506) (lf 17114718439) (lf 17114718439))) (node (node (lf 5570207763) (lf 136348502523944) (lf 882786897133862932) (lf 5570207763)) (node (lf 35737416622121) (lf 1026906483658948636) (lf 35737416622121) (lf 35737416622121)) (node (lf 102762974726248130400632852) (lf 864791188845625398) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1040507) (lf 1103500669920936016) (lf 1040507) (lf 1040507))) (node (node (lf 6862900449933387776138) (lf 1144019866924613643) (lf 972878684917268506) (lf 6862900449933387776138)) (node (lf 105016045559979) (lf 1116998268757737512) (lf 105016045559979) (lf 105016045559979)) (node (lf 120960977617050) (lf 1026922976333447226) (lf 120960977617050) (lf 120960977617050)) (node (lf 3277089) (lf 972865489569775648) (lf 3277089) (lf 3277089))) (node (node (lf 53330676293649) (lf 126450682626072) (lf 828755801064947750) (lf 53330676293649)) (node (lf 106115691323553) (lf 864785691555921964) (lf 106115691323553) (lf 106115691323553)) (node (lf 1892579) (lf 123151745466440) (lf 1892579) (lf 1892579)) (node (lf 3539277) (lf 5903624713299868942348) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1138823) (lf 3211615) (lf 7453160222693544607756) (lf 1138823)) (node (lf 2885984291) (lf 15435874328) (lf 855785095679164458) (lf 2885984291)) (node (lf 15235342531) (lf 1035922479140929580) (lf 15235342531) (lf 15235342531)) (node (lf 13208400242012121219110) (lf 981901273039798348) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 774698310208405636) (lf 9060319256) (lf 7453178241490100633620) (lf 774698310208405636)) (node (lf 26941055082509) (lf 9150359765465805717532) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827885064449117683724) (lf 14227767372) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2023669) (lf 108860778913862) (lf 2023669) (lf 2023669))) (node (node (lf 117108525670547) (lf 589835) (lf 7305658333195195957270) (lf 117108525670547)) (node (lf 12282388643) (lf 9371954881531346681884) (lf 12282388643) (lf 12282388643)) (node (lf 52232641470487) (lf 954863182332723254) (lf 52232641470487) (lf 52232641470487)) (node (lf 17114775742) (lf 738671711876317204) (lf 17114775742) (lf 17114775742))) (node (node (lf 103914654638235) (lf 116557292945492) (lf 882806692772347936) (lf 103914654638235)) (node (lf 35738356244535) (lf 126450683002920) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101304989) (lf 954868679756578880) (lf 15101304989) (lf 15101304989)) (node (lf 3522861) (lf 972868788104658982) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4630683653) (lf 3359079) (lf 828750301761896460) (lf 4630683653)) (node (lf 55528357404677) (lf 5771952152) (lf 7969885249331675054128) (lf 55528357404677)) (node (lf 125908377182403) (lf 9150593961442522431532) (lf 125908377182403) (lf 125908377182403)) (node (lf 2040037) (lf 1144037459110920268) (lf 2040037) (lf 2040037))) (node (node (lf 1302663) (lf 10469212167) (lf 7231862348601457147924) (lf 1302663)) (node (lf 846773498580123812) (lf 819740899189112860) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14027448519) (lf 15033172054) (lf 14027448519) (lf 14027448519)) (node (lf 2007253) (lf 1103472078591655956) (lf 2007253) (lf 2007253))) (node (node (lf 819742003734659206) (lf 15301959780) (lf 972878684648833046) (lf 819742003734659206)) (node (lf 105015777091751) (lf 12885426216) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287332425) (lf 9371981917422762115126) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244301) (lf 765694409152217110) (lf 3244301) (lf 3244301))) (node (node (lf 8117414155484147122316) (lf 139647305891926) (lf 7969741127546529169444) (lf 8117414155484147122316)) (node (lf 106115691372703) (lf 11543314476) (lf 106115691372703) (lf 106115691372703)) (node (lf 1843297) (lf 8412697187890150195264) (lf 1843297) (lf 1843297)) (node (lf 3277119) (lf 114361558433872) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1122439) (lf 3449251) (lf 828759097855049740) (lf 1122439)) (node (lf 88858040197222780681601030) (lf 119852807929880) (lf 107764488323140) (lf 88858040197222780681601030)) (node (lf 98531217821735768159698950) (lf 136351656640566) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 69826438291503) (lf 9150611997831264501844) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11879456909) (lf 1008892087766876188) (lf 7969786154746709934100) (lf 11879456909)) (node (lf 11879702699) (lf 85767007830044) (lf 11879702699) (lf 11879702699)) (node (lf 6107603027) (lf 139653278580836) (lf 6107603027) (lf 6107603027)) (node (lf 17114783927) (lf 909823889604427824) (lf 17114783927) (lf 17114783927))) (node (node (lf 85231410240267290920763402) (lf 102259682131979) (lf 6493992588950267789338) (lf 85231410240267290920763402)) (node (lf 12886417590) (lf 1116992771199516712) (lf 12886417590) (lf 12886417590)) (node (lf 136354476007636) (lf 1116994970222919738) (lf 136354476007636) (lf 136354476007636)) (node (lf 3522841) (lf 909811796251590682) (lf 3522841) (lf 3522841))) (node (node (lf 12819095707) (lf 819740897712504856) (lf 1071957877390688292) (lf 12819095707)) (node (lf 9371806279240076607646) (lf 9150404810258172526636) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 123709823844512) (lf 125351037075528) (lf 123709823844512) (lf 123709823844512)) (node (lf 3293511) (lf 936857583271673926) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1269899) (lf 3441023) (lf 972854491634925580) (lf 1269899)) (node (lf 10994466657705893576714) (lf 864776894657396764) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12175202411205714526218) (lf 12885606464) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 140203773452495) (lf 9371972930014716657754) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10134659219) (lf 94567060275244) (lf 972858889681436692) (lf 10134659219)) (node (lf 91880723694654925561987088) (lf 954848888681562140) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 121510330785989) (lf 8265006136212335362102) (lf 121510330785989) (lf 121510330785989)) (node (lf 1007709) (lf 675616919046504460) (lf 1007709) (lf 1007709))) (node (node (lf 8043618172539877081226) (lf 119856096297032) (lf 7010501426313609642016) (lf 8043618172539877081226)) (node (lf 105015911276699) (lf 119852807815208) (lf 105015911276699) (lf 105015911276699)) (node (lf 1810525) (lf 8412697184591615311930) (lf 1810525) (lf 1810525)) (node (lf 3211559) (lf 765702105733611556) (lf 3211559) (lf 3211559))) (node (node (lf 87046201075363972919787536) (lf 94562832187416) (lf 855785095410728998) (lf 87046201075363972919787536)) (node (lf 106115288670369) (lf 8265006130714777223212) (lf 106115288670369) (lf 106115288670369)) (node (lf 59930162520133) (lf 139646433149000) (lf 59930162520133) (lf 59930162520133)) (node (lf 3342673) (lf 6493920523659648335884) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1204363) (lf 3408225) (lf 6125012663782550487052) (lf 1204363)) (node (lf 11476967587) (lf 864791188308672536) (lf 7453340383171314171946) (lf 11476967587)) (node (lf 46734143692867) (lf 8043735273822407524396) (lf 46734143692867) (lf 46734143692867)) (node (lf 15504007367) (lf 1117009263874179148) (lf 15504007367) (lf 15504007367))) (node (node (lf 90119) (lf 116557561364504) (lf 6125039689778361270292) (lf 90119)) (node (lf 11068532859376786292772) (lf 10469572636) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1695823) (lf 15301640268) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 134704134160464) (lf 2023651) (lf 2023651))) (node (node (lf 116558702747794) (lf 14227767303) (lf 7453250300183650320406) (lf 116558702747794)) (node (lf 837769598262853778) (lf 864785690750451752) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 103367511432038939215151126) (lf 1008906378532274230) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195139) (lf 855765302188163092) (lf 3195139) (lf 3195139))) (node (node (lf 121506572230797) (lf 981901276328181844) (lf 972878685319921696) (lf 121506572230797)) (node (lf 69823216705591) (lf 1026940568519524392) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690034767) (lf 1026926274868248640) (lf 53332690034767) (lf 53332690034767)) (node (lf 3309873) (lf 909820592344612906) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11074084997) (lf 3260783) (lf 7453205258689818394636) (lf 11074084997)) (node (lf 94569074278532) (lf 136347495497752) (lf 7969930285327948841008) (lf 94569074278532)) (node (lf 125357547602052) (lf 9371981911925203976236) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040681643) (lf 1144040757645852748) (lf 16040681643) (lf 16040681643))) (node (node (lf 1695903) (lf 837755296490422283) (lf 7969732111551181389844) (lf 1695903)) (node (lf 846773498580074636) (lf 9371765730346996776988) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16040714439) (lf 17046683734) (lf 16040714439) (lf 16040714439)) (node (lf 8121147479) (lf 101165137092630) (lf 8121147479) (lf 8121147479))) (node (node (lf 819742003734659206) (lf 17046683659) (lf 7969885235038023893014) (lf 819742003734659206)) (node (lf 135802102669479) (lf 704552) (lf 135802102669479) (lf 135802102669479)) (node (lf 48933972287513) (lf 7822284280641524072506) (lf 48933972287513) (lf 48933972287513)) (node (lf 3211535) (lf 882787999464062998) (lf 3211535) (lf 3211535))) (node (node (lf 4228128799) (lf 1144034161448697946) (lf 7453250307880231714852) (lf 4228128799)) (node (lf 105015911309487) (lf 119858310889516) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332690018337) (lf 8412724209487914467392) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375425) (lf 882809989696618558) (lf 3375425) (lf 3375425)))) (node (node (node (lf 79174032212100) (lf 3187075) (lf 882806691430170636) (lf 79174032212100)) (node (lf 1035923583015338118) (lf 139646433148952) (lf 972888582535184458) (lf 1035923583015338118)) (node (lf 1035941177349128326) (lf 12482871354) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1958119) (lf 1117012562409111638) (lf 1958119) (lf 1958119))) (node (node (lf 14026940553) (lf 327691) (lf 891813891221798932) (lf 14026940553)) (node (lf 11745452199) (lf 1008892084880998428) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 837769591081353270) (lf 14295916739) (lf 14295916739)) (node (lf 1693419988264583256) (lf 134703463465030) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 87421711769747) (lf 1008908577555300359) (lf 7453232287984164061210) (lf 87421711769747)) (node (lf 136352328261814) (lf 1008908577555300392) (lf 136352328261814) (lf 136352328261814)) (node (lf 104576584825608357357961290) (lf 1035930175722324026) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3375389) (lf 747685508200841248) (lf 3375389) (lf 3375389))) (node (node (lf 35736342749213) (lf 1035913683047514136) (lf 7969876235535350530084) (lf 35736342749213)) (node (lf 175926223028256) (lf 837764093791649836) (lf 175926223028256) (lf 175926223028256)) (node (lf 1859683) (lf 116554004594760) (lf 1859683) (lf 1859683)) (node (lf 3457353) (lf 936859782294929482) (lf 3457353) (lf 3457353)))) (node (node (node (lf 24740957921293) (lf 9060401163) (lf 6124994653782087483412) (lf 24740957921293)) (node (lf 11745468587) (lf 85767678656540) (lf 11745468587) (lf 11745468587)) (node (lf 14698504387) (lf 126456722931776) (lf 14698504387) (lf 14698504387)) (node (lf 15973613744) (lf 9150621011627589025888) (lf 15973613744) (lf 15973613744))) (node (node (lf 10403111059) (lf 981879282806915079) (lf 6272613643467817746454) (lf 10403111059)) (node (lf 11879702701) (lf 9150539909450900865052) (lf 11879702701) (lf 11879702701)) (node (lf 121510599237781) (lf 100060658991158) (lf 121510599237781) (lf 121510599237781)) (node (lf 2007229) (lf 747674513084563468) (lf 2007229) (lf 2007229))) (node (node (lf 51129505521691) (lf 136348502523976) (lf 8781388857392947822624) (lf 51129505521691)) (node (lf 855787295844221082) (lf 116553870311464) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6241869853) (lf 9371954898024021098554) (lf 6241869853) (lf 6241869853)) (node (lf 3408169) (lf 891802895300214820) (lf 3408169) (lf 3408169))) (node (node (lf 123708011454623) (lf 1116987273641295896) (lf 936849888703545382) (lf 123708011454623)) (node (lf 869299194036617376) (lf 9371810775139363586092) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 107598678076771388835266596) (lf 1117012562409111624) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473749) (lf 7305577262904345001996) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 286739) (lf 3490135) (lf 8781316788803793485836) (lf 286739)) (node (lf 864779649745649808) (lf 589848) (lf 7969876236634862157862) (lf 864779649745649808)) (node (lf 5033746499) (lf 1008900880974020652) (lf 5033746499) (lf 5033746499)) (node (lf 1099004218327990436) (lf 1144037459110920264) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 81000834017446539126980612) (lf 94560952975371) (lf 675621314274443284) (lf 81000834017446539126980612)) (node (lf 12550758563) (lf 94568469331996) (lf 12550758563) (lf 12550758563)) (node (lf 42336231399437) (lf 704584) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007715) (lf 76974941757452) (lf 1007715) (lf 1007715))) (node (node (lf 7748434236364146507923) (lf 1026915279751708683) (lf 828752501456273430) (lf 7748434236364146507923)) (node (lf 12953460881) (lf 1144000075715493916) (lf 12953460881) (lf 12953460881)) (node (lf 9002984002601856041108) (lf 1026920777310076982) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 14093884496544902529118) (lf 891789701160681484) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 85837127537679366701088780) (lf 119852807847947) (lf 828759099197227040) (lf 85837127537679366701088780)) (node (lf 12685107373) (lf 126450682921000) (lf 12685107373) (lf 12685107373)) (node (lf 6241820701) (lf 105558217130048) (lf 6241820701) (lf 6241820701)) (node (lf 3195179) (lf 1071946880395362340) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597603) (lf 3309923) (lf 7305604284502109274124) (lf 1597603)) (node (lf 15235080355) (lf 105557948629016) (lf 909828291610361904) (lf 15235080355)) (node (lf 55530505183301) (lf 1116987273641639980) (lf 55530505183301) (lf 55530505183301)) (node (lf 16577781959) (lf 1008926169741606988) (lf 16577781959) (lf 16577781959))) (node (node (lf 1187975) (lf 123154631229464) (lf 7453205263087864905748) (lf 1187975)) (node (lf 103915728511147) (lf 123155772080156) (lf 103915728511147) (lf 103915728511147)) (node (lf 5302214727) (lf 119860995244116) (lf 5302214727) (lf 5302214727)) (node (lf 1728691) (lf 720652914447876108) (lf 1728691) (lf 1728691))) (node (node (lf 30238650343447) (lf 1138774) (lf 7674638250666331865110) (lf 30238650343447)) (node (lf 11437260579116744491030) (lf 981879282806915112) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 48934106603545) (lf 9150566945342316298294) (lf 48934106603545) (lf 48934106603545)) (node (lf 3318163) (lf 972858892500008980) (lf 3318163) (lf 3318163))) (node (node (lf 121506840682637) (lf 123154362794070) (lf 7969903254934091546656) (lf 121506840682637)) (node (lf 96114251527134608588390430) (lf 1144039658134208552) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 69825498701855) (lf 9371900858127027437632) (lf 69825498701855) (lf 69825498701855)) (node (lf 3522871) (lf 909823890879496240) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11074183301) (lf 3359091) (lf 7969732107153134878732) (lf 11074183301)) (node (lf 125355869642884) (lf 136347495530520) (lf 936853188446388286) (lf 125355869642884)) (node (lf 56629748359235) (lf 12214435894) (lf 56629748359235) (lf 56629748359235)) (node (lf 15168258218) (lf 8265123246295321624660) (lf 15168258218) (lf 15168258218))) (node (node (lf 3288473613) (lf 85771235721244) (lf 7453232284685629177876) (lf 3288473613)) (node (lf 7449485359) (lf 864776895194464284) (lf 7449485359) (lf 7449485359)) (node (lf 12396644407632502292496) (lf 139652607492186) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7986798679) (lf 134700912590880) (lf 7986798679) (lf 7986798679))) (node (node (lf 10330573015638421454868) (lf 100064618528822) (lf 7010483408616565243930) (lf 10330573015638421454868)) (node (lf 7010591510958326464662) (lf 16643981352) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426767385) (lf 8486367067296275890234) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195157) (lf 82472499658774) (lf 3195157) (lf 3195157))) (node (node (lf 4228112407) (lf 1117015860944044043) (lf 7969786163542802956324) (lf 4228112407)) (node (lf 140200551833775) (lf 139649520484396) (lf 140200551833775) (lf 140200551833775)) (node (lf 12986944728738600452128) (lf 9150620994035402981440) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3522881) (lf 104462732214334) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9664798852) (lf 3441021) (lf 101164465766412) (lf 9664798852)) (node (lf 1333091880732508196) (lf 1035951066443415576) (lf 972881979425620030) (lf 1333091880732508196)) (node (lf 12101460473106039095364) (lf 125356808634426) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16040911055) (lf 1117019159478976598) (lf 16040911055) (lf 16040911055))) (node (node (lf 1204243) (lf 9060401192) (lf 7453367392674450538516) (lf 1204243)) (node (lf 16040583343) (lf 85767678951452) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 8412553067204515938358) (lf 1744981) (lf 1744981)) (node (lf 16712130745) (lf 972885279906660420) (lf 16712130745) (lf 16712130745))) (node (node (lf 120409073885339) (lf 1144016568389681163) (lf 882806692369694746) (lf 120409073885339)) (node (lf 11585104751532957909018) (lf 1008911876090232872) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 121510733373595) (lf 9150539925943575281722) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178785) (lf 891800696276959264) (lf 3178785) (lf 3178785))) (node (node (lf 53330676293661) (lf 105557411561496) (lf 8781587017975575740452) (lf 53330676293661)) (node (lf 106115691421857) (lf 9150422824656682041388) (lf 106115691421857) (lf 106115691421857)) (node (lf 1876195) (lf 1117009263874179144) (lf 1876195) (lf 1876195)) (node (lf 3391821) (lf 118756383375448) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204357) (lf 3490139) (lf 6493929530858903093260) (lf 1204357)) (node (lf 1008911880453079184) (lf 14630469656) (lf 828759099868315690) (lf 1008911880453079184)) (node (lf 15235326147) (lf 94563771973676) (lf 15235326147) (lf 15235326147)) (node (lf 61029808136231) (lf 1144040757645852744) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 95118293049477) (lf 1138712) (lf 7010456383720266088468) (lf 95118293049477)) (node (lf 26941055131661) (lf 8264916049926136627228) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928820162573) (lf 15435874376) (lf 59928820162573) (lf 59928820162573)) (node (lf 811059) (lf 16443179144) (lf 811059) (lf 811059))) (node (node (lf 83418980732527781374738436) (lf 12483387450) (lf 738672808569372694) (lf 83418980732527781374738436)) (node (lf 3959840803) (lf 8412724189696705167388) (lf 3959840803) (lf 3959840803)) (node (lf 52232775720983) (lf 100061330112566) (lf 52232775720983) (lf 52232775720983)) (node (lf 140204310388927) (lf 675621317093015572) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10478164982626875768844) (lf 123154631229516) (lf 7674638256163890004000) (lf 10478164982626875768844)) (node (lf 12684992669) (lf 1035944469373550632) (lf 12684992669) (lf 12684992669)) (node (lf 14832853205) (lf 1008911876090298432) (lf 14832853205) (lf 14832853205)) (node (lf 3326251) (lf 891803994811842598) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2483134469) (lf 3457381) (lf 8781343810401557757964) (lf 2483134469)) (node (lf 1351717) (lf 1144019866924613656) (lf 7453340386469849055280) (lf 1351717)) (node (lf 46734412128261) (lf 9371927868729675431980) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892581) (lf 1026943867054456908) (lf 1892581) (lf 1892581))) (node (node (lf 1302667) (lf 139646432641035) (lf 6272631656766815633428) (lf 1302667)) (node (lf 103915460059277) (lf 139648446742556) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449731143) (lf 136353669906516) (lf 7449731143) (lf 7449731143)) (node (lf 958549) (lf 936825696159399948) (lf 958549) (lf 958549))) (node (node (lf 84023517438318590189256710) (lf 15033171979) (lf 891813891356016662) (lf 84023517438318590189256710)) (node (lf 105015777091763) (lf 1144008871808172072) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526426882121) (lf 9371954895824997842998) (lf 66526426882121) (lf 66526426882121)) (node (lf 3383707) (lf 720658412878430230) (lf 3383707) (lf 3383707))) (node (node (lf 8117288054694580748428) (lf 126452897726550) (lf 828753601907441700) (lf 8117288054694580748428)) (node (lf 106115691405471) (lf 100067101294636) (lf 106115691405471) (lf 106115691405471)) (node (lf 105784551419033653416149022) (lf 1116998268757917760) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3506491) (lf 107764488667204) (lf 3506491) (lf 3506491)))) (node (node (node (lf 188423) (lf 3375481) (lf 828755799320117260) (lf 188423)) (node (lf 56628003282983) (lf 1026937269984591896) (lf 891820490707484740) (lf 56628003282983)) (node (lf 56630687948871) (lf 123157516910646) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315497005) (lf 8486511196778003169364) (lf 7315497005) (lf 7315497005))) (node (node (lf 5436219409) (lf 981870490002604060) (lf 6494019607249497178132) (lf 5436219409)) (node (lf 4228243495) (lf 8486367050803601473564) (lf 4228243495) (lf 4228243495)) (node (lf 123159329751184) (lf 139653010145376) (lf 123159329751184) (lf 123159329751184)) (node (lf 16712130791) (lf 882796794684669990) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269787) (lf 1026920779927552054) (lf 7674566195271317061658) (lf 1269787)) (node (lf 9076653869361651826838) (lf 981884780365135912) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136354476007636) (lf 102260353335354) (lf 136354476007636) (lf 136354476007636)) (node (lf 3277079) (lf 855768600723046426) (lf 3277079) (lf 3277079))) (node (node (lf 10805829783) (lf 1117019160485757030) (lf 936849888569327652) (lf 10805829783)) (node (lf 9371810785588751548574) (lf 819749695282135084) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 123709890896033) (lf 5771984968) (lf 123709890896033) (lf 123709890896033)) (node (lf 3162439) (lf 972885280779075652) (lf 3162439) (lf 3162439)))) (node (node (node (lf 352267) (lf 3359103) (lf 7969876222341210996748) (lf 352267)) (node (lf 1400875) (lf 1144050653250650136) (lf 936857580453101638) (lf 1400875)) (node (lf 1663051) (lf 12885491776) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 9150593986731289870426) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812127763) (lf 11543085067) (lf 7969885233938512265236) (lf 1812127763)) (node (lf 35737416605737) (lf 1035913683047907356) (lf 35737416605737) (lf 35737416605737)) (node (lf 102762974726246480931749908) (lf 864791189114060854) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1007707) (lf 134704670687320) (lf 1007707) (lf 1007707))) (node (node (lf 8043492070650799079562) (lf 9060401224) (lf 101165405290522) (lf 8043492070650799079562)) (node (lf 105016045559963) (lf 1144019866924613672) (lf 105016045559963) (lf 105016045559963)) (node (lf 120960977551514) (lf 1116994970223034426) (lf 120960977551514) (lf 120960977551514)) (node (lf 3293473) (lf 87970057797664) (lf 3293473) (lf 3293473))) (node (node (lf 87045020344130017658339344) (lf 136347495235608) (lf 7453250308979743342630) (lf 87045020344130017658339344)) (node (lf 106115557171377) (lf 7822284272944942678060) (lf 106115557171377) (lf 106115557171377)) (node (lf 1859779) (lf 125351037157448) (lf 1859779) (lf 1859779)) (node (lf 3178833) (lf 6051198665889813790732) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1204359) (lf 3277151) (lf 7674521151578461880332) (lf 1204359)) (node (lf 2886000675) (lf 16643981336) (lf 909828291207708714) (lf 2886000675)) (node (lf 14161633475) (lf 1116987273641558060) (lf 14161633475) (lf 14161633475)) (node (lf 13208400238163494748198) (lf 1008922871206674508) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 774704907479523466) (lf 9328754712) (lf 7674539170375017906196) (lf 774704907479523466)) (node (lf 59926672416805) (lf 100066027552796) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827939109294114947084) (lf 704588) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2007267) (lf 134703463071814) (lf 2007267) (lf 2007267))) (node (node (lf 117108525670533) (lf 1138760) (lf 7453232285785140805654) (lf 117108525670533)) (node (lf 12282388627) (lf 9150620974244193681436) (lf 12282388627) (lf 12282388627)) (node (lf 52232641372183) (lf 8265096208204882935862) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114710206) (lf 747678911131074580) (lf 17114710206) (lf 17114710206))) (node (node (lf 121506840682651) (lf 116554004594699) (lf 891813892027105312) (lf 121506840682651)) (node (lf 69823350956091) (lf 136347495612456) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832803997) (lf 105558888251456) (lf 14832803997) (lf 14832803997)) (node (lf 3178801) (lf 91268592680998) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630814725) (lf 3424615) (lf 7010483400919983849484) (lf 4630814725)) (node (lf 88255274378863047984037892) (lf 119852807815192) (lf 7674755358550294872112) (lf 88255274378863047984037892)) (node (lf 125908377182341) (lf 9371954890327439704108) (lf 125908377182341) (lf 125908377182341)) (node (lf 16644882660) (lf 1035953265466703948) (lf 16644882660) (lf 16644882660))) (node (node (lf 1433735) (lf 10469212171) (lf 7305649324896429572116) (lf 1433735)) (node (lf 792728653582860428) (lf 7822239228152575868956) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040730831) (lf 15301640278) (lf 16040730831) (lf 16040730831)) (node (lf 2023543) (lf 134702523645972) (lf 2023543) (lf 2023543))) (node (node (lf 86871553228934) (lf 15435874315) (lf 101165136855062) (lf 86871553228934)) (node (lf 105015777091735) (lf 589864) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526963769429) (lf 9372062982216054931510) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293453) (lf 792716006916489238) (lf 3293453) (lf 3293453))) (node (node (lf 8117414157133615890572) (lf 1008926169741606923) (lf 747687704405524516) (lf 8117414157133615890572)) (node (lf 140200686117047) (lf 11543347244) (lf 140200686117047) (lf 140200686117047)) (node (lf 53332690051161) (lf 8486484164185122619456) (lf 53332690051161) (lf 53332690051161)) (node (lf 3309887) (lf 118759604944984) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1237127) (lf 3473785) (lf 7453277316283856453644) (lf 1237127)) (node (lf 88859811084653856798556166) (lf 123151745466392) (lf 936857586492899398) (lf 88859811084653856798556166)) (node (lf 113263053914246) (lf 139650191573046) (lf 113263053914246) (lf 113263053914246)) (node (lf 1648378493358686254) (lf 9371972926716181774420) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 14026940557) (lf 1026906483658555403) (lf 792714904586289172) (lf 14026940557)) (node (lf 11879702695) (lf 954848888547246108) (lf 11879702695) (lf 11879702695)) (node (lf 6107619411) (lf 136354877866086) (lf 6107619411) (lf 6107619411)) (node (lf 16577781943) (lf 909823890007081008) (lf 16577781943) (lf 16577781943))) (node (node (lf 85232590831888008332066826) (lf 102263910137914) (lf 7453223280784909303834) (lf 85232590831888008332066826)) (node (lf 136352328261814) (lf 1144014369366392872) (lf 136352328261814) (lf 136352328261814)) (node (lf 1794139) (lf 1144016568389795898) (lf 1794139) (lf 1794139)) (node (lf 3195163) (lf 936833394015862810) (lf 3195163) (lf 3195163))) (node (node (lf 12819095703) (lf 85766739034136) (lf 7453340379872779288612) (lf 12819095703)) (node (lf 1581121) (lf 9371765739143089799212) (lf 1581121) (lf 1581121)) (node (lf 123709823778976) (lf 126450682921032) (lf 123709823778976) (lf 123709823778976)) (node (lf 3342663) (lf 972886380290703430) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1400971) (lf 3506559) (lf 5682272796012252938260) (lf 1400971)) (node (lf 10994520702001000833034) (lf 85766739132444) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 12175256455500754599946) (lf 119859653066816) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1958097) (lf 9150621008329054142554) (lf 1958097) (lf 1958097))) (node (node (lf 10403094675) (lf 954857688331354156) (lf 828747003898052630) (lf 10403094675)) (node (lf 11215841098488869093392) (lf 8043735265026314502172) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121510330785941) (lf 8412580088802280210486) (lf 121510330785941) (lf 121510330785941)) (node (lf 893021) (lf 693631317556019212) (lf 893021) (lf 893021))) (node (node (lf 1286173) (lf 123154362794056) (lf 7453223284083444187168) (lf 1286173)) (node (lf 105015911211163) (lf 125351037042728) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321755) (lf 9371927876426256826426) (lf 6510321755) (lf 6510321755)) (node (lf 3227943) (lf 792723703497883684) (lf 3227943) (lf 3227943))) (node (node (lf 87046201075363972785569808) (lf 94563100622872) (lf 882806693175001126) (lf 87046201075363972785569808)) (node (lf 869299194305118384) (lf 8412580083304722071596) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13134604257418382426180) (lf 1008926169741606984) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3375445) (lf 828743704692031500) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1335435) (lf 3440993) (lf 6272586616372495335436) (lf 1335435)) (node (lf 12013838499) (lf 100061329932312) (lf 972870984309342250) (lf 12013838499)) (node (lf 55530236715075) (lf 8412670155297269645356) (lf 55530236715075) (lf 55530236715075)) (node (lf 15504007335) (lf 1144030862041055308) (lf 15504007335) (lf 15504007335))) (node (node (lf 253963) (lf 9060401176) (lf 828750302298767380) (lf 253963)) (node (lf 11068532859376786292748) (lf 10469605404) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5436465227) (lf 15435874380) (lf 5436465227) (lf 5436465227)) (node (lf 2023635) (lf 134704671031384) (lf 2023635) (lf 2023635))) (node (node (lf 116558232961156) (lf 14227767307) (lf 765694406333644822) (lf 116558232961156)) (node (lf 1499191) (lf 94562832187432) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 1026920777310191670) (lf 1777753) (lf 1777753)) (node (lf 3219847) (lf 882786899952435220) (lf 3219847) (lf 3219847))) (node (node (lf 88521223348365) (lf 1008922874092453972) (lf 101165807943712) (lf 88521223348365)) (node (lf 69823216705583) (lf 1117012562409111592) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825498701915) (lf 1116998268757835840) (lf 69825498701915) (lf 69825498701915)) (node (lf 3359031) (lf 93467615936554) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221568645) (lf 3285391) (lf 7674566187574735667212) (lf 13221568645)) (node (lf 125355869642914) (lf 116553870311448) (lf 972874282844225584) (lf 125355869642914)) (node (lf 1026937276495052932) (lf 9372062976718496792620) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15235375275) (lf 1144050653250650188) (lf 15235375275) (lf 15235375275))) (node (node (lf 1695919) (lf 864776894657298443) (lf 8781388850795878055956) (lf 1695919)) (node (lf 1433647) (lf 7084387479601361141788) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 123159932829786) (lf 1712209) (lf 1712209)) (node (lf 8121147447) (lf 972859991139221526) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143619768341) (lf 837769595577647158) (lf 7969930271034297679894) (lf 18143619768341)) (node (lf 135802102669463) (lf 14630469672) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426865689) (lf 864793388808405050) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244303) (lf 891795198718820374) (lf 3244303) (lf 3244303))) (node (node (lf 6375612447) (lf 1026943867054456843) (lf 7969759141945038684196) (lf 6375612447)) (node (lf 105015911309471) (lf 123156845821996) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332689952801) (lf 8486511185782886891584) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408193) (lf 891817188951375934) (lf 3408193) (lf 3408193)))) (node (node (node (lf 79174032212100) (lf 3219847) (lf 891813890684928012) (lf 79174032212100)) (node (lf 1035927981061849222) (lf 1008926169741606936) (lf 972891881070067792) (lf 1035927981061849222)) (node (lf 44535120453701) (lf 116560715481146) (lf 44535120453701) (lf 44535120453701)) (node (lf 2089199) (lf 1026943867054456918) (lf 2089199) (lf 2089199))) (node (node (lf 11879587985) (lf 1138728) (lf 909828289731313684) (lf 11879587985)) (node (lf 12819226795) (lf 1026906483658915868) (lf 12819226795) (lf 12819226795)) (node (lf 14295916691) (lf 837769591349788726) (lf 14295916691) (lf 14295916691)) (node (lf 206716307161204) (lf 108864000188486) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 102815008792731) (lf 1008908577555300363) (lf 828755800259641370) (lf 102815008792731)) (node (lf 16644571321) (lf 1144016568389681192) (lf 16644571321) (lf 16644571321)) (node (lf 104576584825608357357961242) (lf 1116994970222952506) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3391773) (lf 792721504474628128) (lf 3391773) (lf 3391773))) (node (node (lf 35736342749209) (lf 1116978477548142616) (lf 7969885242734605287460) (lf 35736342749209)) (node (lf 1441187619047604256) (lf 837764094462738476) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6913040483) (lf 981901273039798344) (lf 6913040483) (lf 6913040483)) (node (lf 3490121) (lf 972888579313958986) (lf 3490121) (lf 3490121)))) (node (node (node (lf 24740957888517) (lf 119856096296967) (lf 6493929535256949604372) (lf 24740957888517)) (node (lf 11611234467) (lf 1008892084880736284) (lf 11611234467) (lf 11611234467)) (node (lf 981897982089117834) (lf 136352327729216) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1007735) (lf 9371981940512506298464) (lf 1007735) (lf 1007735))) (node (node (lf 12013723795) (lf 981879282806915083) (lf 7305631311597431685142) (lf 12013723795)) (node (lf 12953460911) (lf 9371900838335818137628) (lf 12953460911) (lf 12953460911)) (node (lf 119311307415701) (lf 954863182198407222) (lf 119311307415701) (lf 119311307415701)) (node (lf 1810621) (lf 765688911594078220) (lf 1810621) (lf 1810621))) (node (node (lf 15944730714125) (lf 139647037456456) (lf 828753601639006240) (lf 15944730714125)) (node (lf 855787295844155546) (lf 5771984936) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6510321749) (lf 9371972912422530613306) (lf 6510321749) (lf 6510321749)) (node (lf 3424553) (lf 909817293809729572) (lf 3424553) (lf 3424553))) (node (node (lf 106113677893777) (lf 1144008871808172056) (lf 972878685722574886) (lf 106113677893777)) (node (lf 869298094524989600) (lf 94563100852268) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 13134604257418382180388) (lf 1144034160575987784) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3490133) (lf 7453151215494289850380) (lf 3490133) (lf 3490133)))))))
set_option maxRecDepth 524288 in
private def p37299 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e5413c47418e82028aa01c0391025500601c805526a94ffe01e8812a6e700f40304abfa6e6021a558cab107322afa02fc135001e017a033c03f00cd4ff6312825ca7f705dc04953f985924d329fbc7d10fc7217c3f153f580ee0b5406053f3860a03029f8c15311014d7e051935f025d4fbe0e1806d01de0c8c9c147458e8a028a9f6c70507514fae05480af01254ad62df92b48e771cec0514247848e095a9efd3df01454eb637483589093219442486928ef7020c9d6877aa7d30e5c5a553e7808e04629f2c30307f54f8e1b183a2a7c30f6417d43a78e0a0e9a9efc7410f6b20fc3da53578012028c9ab871ca7bb20643c653db80ae04e29e9c05701ea4f4a9ecc21d05714f5e07a934ea7ab015c9e9c1cf026d1f5e3dd87d6a6e74dcc05153d180860ab49e7c21d04794f3639e80a2a56b028c26492b50e754f2e03a80e702e54f2602b81d702694f1e36d835ea78b15dc26b859b0abd4f0e2cd8e7aa7830b641e84267a73e099c3c08856a73f1aac9cf531585de0f823bfd3150efd4efe1cb83da8f5721943d553bd907e1e2a9ddc51f0ba94ee63178242a76f00ec02f53b58dd20d7a9d9c7f50f761ce222bc05b096a102422b53b181064ebe3c693ad90321cda9d5c8530f814ea636f93a78df2214443288628f0321143c05369815202d49b453a580ae4e8e07a81388e571cac3ff53a1a5d217129cfc6b90dbd4c9e439880b90ca202a429c85510a51d0e3a180a2a59b201c41188768ff321943fc47858f0a4b3417a47a9a64e1ea2385c6c30b461c2a9cec1d507a94e6e186839d06cd21be438886f265d4d3e02b81d7269d4e661f580d9040d1de602887410ef2028c3298258a72f09d49cac0a326ae1e1a9c9c85d0f094e4601e92d8a71f015406e8064a71b21343bb538b83ae4e2619b813b80ae04ea9c3c0550076018a9c2c3d705f54e0e02780a326be04ca9c0c8710f514dfe07085d1041d4df605e83d4a6f701cc04a536b8f0e4dac17b53798076204a399c85f0e654d269a482f6a5431a4c37c92a1108d1cbe397870aa6e301bc028821726e209d43ba937790be1e1a9bac1b902f6028c04293738e762174398473f8e7e028a3e9c84d0fa54dc610b8256a6df00f495b536d81060bd4399936b90be1e629b4c03b00b94d9e03c9365896603029b1d35f01454d86426874ca6bf1d34426873e8f3b028c3a182f90e4f1c9c3ce471b809e1c6a9aec83f0eb14d6e0398092a6b30704096477390ba1dca3abc85f0ead1f3e42e87cea6af217c39e47238ece07c20b8c07502e11c7e05483088e3703bc051873b0e7a1cfc38d871f0e461d9c3ab874d03e2055c2cd812ea6ab034402e535381ea04d23a7c74f107e1de23a3c76910be1d1a9a8c7270ef54d3e19b8134848f1dec05187270e8508fe11f8011048d05d603a8174a69b085c12a417581fa05d29a5c2f52693028c3cb885d0e754d1e05480ab07a94d1635c870926874a4436e534180b6102422c533f80264cf6013823ca55f00fc957533b8e121cbe437872f10c3218437c529380ea05d21e7c6b925250f361e780bb07994ce605e83d08f4f1994389472d8e5a1e9a99bc225044e1aa2395c72b10b14cd635a8700a667160c0f185c4a6631aec36e532f8d724c5a981d3030f511ca642987290f820f6a996c2e907b50836070820ca6571b1c225851aa6531b4435883530dd54c9e39787bca64b08740218240a6471b14385532183d60f7298fc7bd0f3f21c43cf531d8b864c6e3fc886510394c660f383dca62f1bb438553158e521f02989c12906554c4612883289097212c349530f8ec21fee42a87fa90132024438875ca61b1b3438947538e561d4a985c5311e894c262258fb0a60f1fdc982c87110114c0e438884ea603037c18452ff899a176a97ec7290f460caa97dc51b25f31fdc401c87110054bde1fd92f5860e0bfc06052f38d9614b4094851ca5e30e3438052ef85be0a22976c6dd25d7170c974c85310aa207a973c6c507320ca2972c6af0a46134c27552e3801e4b86012843aa5bf012422152dd843e08741c052db843a0aac14452d78dfe164c96b52d980aa018a96bc20b041207441fb52d581f20462959c41125654b4e07a8118a5a304640118242a59f0bdc3b992cd90ba1e5a965c38707014b261c58700a58f02b405e82088c4f016c22b405f81b2017a30ec61d0c4e1aa2962c6ad0bfe4b0e37c882d10aa219a960c21f04421aa295fc05b0972115a95ec0d9039e081a2e3c59f0b8d4aee0e782089027036495b421190ba204a105c2110152082a95cc6b10d9a1baa030c05501b6018295bc05500c14ad642e87eea56701e425c847ea563173c38052ad80f2102c95652af80aa037402f52ad896611fa955c4b508ad4aa637c83db10c621943df46e18d7e151437052a7871e1c02952c55d25471be440492a190e2218294fc22305114a7635586df0bf24a6e428882b90ca20aa94cc6ef0af6193c14e92978df21e4c4228868a52b15dc2af52938dbe1c24948c84f251f21c4437528d8d561af429986e0a51704140b752898d56150437152878d561afc370528589ba137c01452838de20c341ca8364a503088c16e8262a4ff15dc377859b09ae157293ec529098649d293dd27b0a5614bc6c7527b9b1615046d552799b5e37042948d90a4ef094413346dd8d561b7293ac44b08cd) (ReplayFast.packedGroup 6 0x217438c47c990ba1f823e3c7c90f8d1ec63e487b08f2b1f243ca47838f921e0a3b2c7c90ec91d563e487549043208c410480f9046203a403c823100d1ffe41187fe8fd7208c3f547df90461f7a3b1c8230ec520d642288388fd321143f447dd908a1f72417c845105d1a4e4388692903721c441a47bb8f76210a40cc7bb10351fd63dd87f48bc720642f1483f903221022c5c83f0b15205e41f88168edb20fc3b6471d90be1c723e6c85f0f991be643686f8908f21ac37c482790c61be2408c8690df11c9643386f88d27211c34945e3904e178a2c5c8110b15002639280088e431c84004471d8e3a002238cc71900114d661b181c305960e8a977c05127f14b6e077804f26b14b560dc936ca57f1bbc9e2470b8dda1c2a955c1d127314a7e03b92eea517011c96a528180ee4b6a8d0c05b255511fe03c847e813301cc04c425b80b2096a131c05904c5097e02c825e84bb016412e426180b20982144c07705111e3603b929e8a0b1ad4282413d80ae04f2032c05500c902460398090812f01cc04b413780ae04da303c6b30c0d142e35a850a8a0f1ad428345038d6a140a284c6b50a111bae35886ea8f0b01d4945416f80ea05ba0b6c07502d905ce03a817288b3016c22c445b80b6116a3a6c411257d04e606e936e826b00fc409409580b24a0202ec74d00ba48149179171243a0b0c036821701264684065809520d20a3c0bd82750f1a206439b808300564b647e04095812a3f02031c76b03dd017e3c2827480bb1d3402e81350272458c8f9921120ae01b40e182cf06c6085c13c878d10321d6c02f8063274504e60498f551f223e741628057042e4edc09c50b9858a3da485c8f08a7bf3c8c0bf8f08a6a7073c0d7c05726a504d63a681af22c647cc908806d03860d8c167821704f21e3440c875b026a4e8e8c6936d274a434a9b6c06d01d605e40aa413580ae073c09a800f01ce0bd20d7c05d035e3e729b4c5ef00511e4e4228792835f01743a681af1f223d5402b936927463c8a9b4c2c5042e03ac3ac81791ed14d561c582b485eb034c03993fb0eb106be3a68093839e04ea02ec74d00ae01748b191f3242201b40e18363059e085c13c878d10321d6c04a905700be018c8c6817b0eb203ac17a90d280c7015c0e7813480bf01b407380f502aa05fc869405d8e9a0b14049805d22c201b402f918501960f6404a905102f61e1c03141ad835e1bfc0d64787805600f48de8265052a4db2031c05700c50bd69b4813480bb0b1402b806f042e017c04a805d2052453414782750f0e217c3cc82f504ca455c01e8062a173031c147817b276101761628217276e015c9aa8265026a02a49b4805d214e00f43ac80eb21714ede07380f50eb2429e853817b02f23ffa853d03d02fe429a9aac2c500de085c1b182790f0e217c3cc9355051e40f406593e0a6ab0b14037836304f21e1c42f879905ea40f406393b102fe4d5401d90a6a76301bc1b182790f1a206439b87590002020a17ac2c505e94d560bb903d02fe4b4c85342f581960f6417a405f80ae073c02f534d851e0a34822475980de070c1b1941b02a9024e16291ef22ba01bc0e1836301264604065809520960a3c0bd82770f1a206439b875b2699025601c805726a9024e0378057039e04d400e800f01ce03d486380932096031c147802d02fe4ec413b409381b2024c06c806f02ee05543ac883f0f16025413b474da7be1d34902922f22e24874161806d042e1ddc8d080cb280241a4147817b04ea1e3440c8737010648ee01592d88eef500c8348777224b4ffc8eb4777858601b410b828f04ea1e1c42f8799018e0bde13282f68e9b1ddc8b191f32422449403681c306c603bc02882cf042e0c8c13c94130f121e1c426885f0e9a1ecc09983a90b5648ea3bbc2c52802445c3bb911d20a20c8c8989199a72246f2898c0c700a2084c1328295259e09523bbc2c500de085c3bb90f9202a070c1b180c7051e09e43c3878d10be20643cc87370eb644c48cc910102f64d36041800102a9466614780c727fe442c132941505e91dde10b806f058a11743bb9029229a031c14783d904ea1e1c42f879905f11dde19181c7042e01bc162836304f21e1c42f87b327c60f5c1ec873d86aa466222ec323042e01bc02882c5014640a414782750f1221343bb934d04ca204c01e91568147036419181c7042e01bc02882c500aa0d8c077827928261e243c3878d109a217c40c874d0eee1cf43d9875b02664d3412c93e307520554132860907ae0bcc2d5817700ba081c0518013007a02f4227845d23c1445e162805523de457488b904b00de070c1b180ef051e09dc3c688190eb605540bd817f23024edc86353dfa7be3f02a12c07301a6024aa11c073012b0a2c04a541d8fde131aa09c06d28394f7ea098f908b5316ac2d493df0751504ea098f55059e01b40e18f9d06c6085c13c878710be1ecc9f18fb3282b0f5c1aa415b838601b40ad941501de4492a10c05b08b9507e7f082cf0b5a16ac9f7541d82b6506e9de8278a8331ba42a95415859e070c03682ef1f3a3d041b180ef2829505e32f8716a82b056c13b93bda77a1d62a09c3231e811ede40c87b6a8231a7c38a4c238b46308a3bdc2c3018e4d34147877aa81f03a409f812ca81b0094220540b81ee00a2a04c21b280f0b949fec05927f950160e780c0a72b)) (q (ReplayFast.packedGroup 6 0x4e4c12a8279063e0d841e5529582ee020a93cd4231f2105560aa93bd04f14816021935aa2634b04122503d897a212e20494208e7b508c13a419f82b6085c160806f0002067c425903d051e031c39e484b9096031c7849061042e0b041f593ff269a09d43c4904ba71a4812425c217058201bc93c8f09051e44c20cfd21d1096000482580cf28023f740cf8f231f66034c0e883eb041e17447ef814125174e247a0520584aa0c7c1aa513184ea017c3c483d7271a095418f83551f65212e0ad80011096031c902903d1e124ffc898527b8806114a898c0c7042e0b049a682750f124e3412a831f20c2030c1f592ab26f244c2902c84b240a4876a008f68a40b00040ad9401243a033c7ee80c31f663a6c0e883eb240a4ac4107521d842e0b047bf828d04ea1e249c68255063e3ecc1f58354807300e49ad484b82b6085c160806f243a212c81e828f0e7b09d402f878907ae4e3412a831f0e79212e10b8051058201bc93c8f09051e212c13a86090f124f749b0938d0e6e095418f922f26a63d040e080ef025e1d0c227849d1fa650842008409001200c47e5522f9e124f7c9178f22a4f34ffc10b934d00b944c60e8820f0b2a06d41c491310c8948be0168082a43b056c10b904b1ed2034401c942300b9475e11e82210c8d412e0ad904b23ad481602180d30566069404851d781a63e44145828d1efe010c0489181834a069c74d8700a097460482551b3a58617f28c0c28b0072034c9bd5171804609123a7d2ef0e9e4b6a898c2e70795412e0ad8f91842e0176160805c82b7056c8c0904b1f2144960d481ab0e01445e0eb813aa217010c863c0d726b542e642e928b0232180c07d86a906721b9c1ad504b8582032ca00904b051e05ec4389391236541a6302823e9f83035c9bd4ed78082026276ac9d113c60e3c15c4871805e0854435c083275e09d20adc2c102b6412c14780c71f224de4863817f005a020c398939304ea08549ff91b28f0f038410447598df20d3e3e383dc85eb103c20686a884ef071439d415ba8063e420acc0432849028e160828d042a01769b582748003017418f827700a20bd4051922f22c6484476a8ed720ae0b2c1b181c300da085c13c87890f164ddc9ee938d26ba1ed439b825907521b040ad918d02f603140ac875910d64f342d680010526194c383808510e615ec3f3415ba45e085c0ad90d326f23e9a0adc17f069d028e17a82770146056c3c3921c8f33211c41085c28f0f3e74828918507b245840bd80c700da0b0c3c392d882b7028c13b82c305ea085c0ad93770f3221c48b8914d20520f64062828f05f121c613b805d063e085c16182f502b61e249c6825504ca1e2c3da80a310e242e47e0487190e241a49c891d6a0d3031c147886b270e429a438d03d20d20f649ac415b84ea21c414790288147017413b80a305ea056c82850f981c2133a55fc7eb108d1dde07a813682b70c7c7ce82c327fe44c48de40a384ee0b0c17a805d063e085c051815b20520a3c13a8789271a0954132915727fe3d520adc217058621c43c4878b271a1ed412a826502b644947e0415b84ca085c9ac83d705de0bcc0ad8f091efe21ac0bb93df08bb03d49f3415ba57a204c0bb803d10d64112051c27705ea017418f80a322e243e422e8f548147085c16188710f121e2c9c6935d0f6a095405187771f81028e13282c306c6070c9ac83a905e6028c7a0941f02b5028e9ff80a3221521c613c827506c60a3c83442f5a8020bd47d347b383521c0217ad40105ea3e720cfc041033e509217ac2772802017417a8fc1042e0b0c18f8f691eaa0f641b1935904f24ddc3d942f59f82085c161831f10e209947bf8f55008650940cf82f501d63c8a438c0d3042e0b0c977877526ee09e413a836305160a348ab886d80864dea1a7c0eb0eb10d1e1a386a1069d09de02e831f22ba48148f791f306c60b2c436904b051e09dc3c587b526b20f5c1ec91811f22412c06391ef051e457488b93ff257a46cc0bb821510d521b6a008f908b53072c2d4471b838a1c6a02fc2c100bd21ae16593b08ef701ac3bd486980d62afa123c051048d1cbe376872e8ef30b443bc4867818a4dd23acc2cb0eb1219616293e090c70b3c9f743cf8dda0f3a42fc59725ad217602392d090ab49ec93c484d8376503a425c2c926e12116378939a9087011c11e48418dda4d1241cc6ed2645158637785608abb1bbc2ae45fb8d5a17ea2fec6ad0bf90556036815484ab014412a408780d6021a045c06b011509d6037827482af01b40ab445380a6114a041c06b010511d6038847488a3014c228445580a611520acc06d02b10966028825884af014412b4133809e04ca097c04f025d04c60278130825b013c096447380e211ca042c06b01090226035808889e31abc27844ef8d5e13ba276c6af09d909e6037827888ef01c423b46df8d561b7a383c6ed0e0d0d9637883648ac71bbc2b1455f8dde157a41bc6ef25290dae378836a86d31bc41b443678de20d9a371c6ab0dc513ae35784ea8e131bb4384470d8dda1c3213bc06f04ed17fe35685fe8bef1ab42fb45f98d5a17e2416c8551095209e42a8836900b215440247db90aa1f6a3d1c8550f451d4642a87509047215441647e790ca209a3f0c8650fcd1e4643287908ebf21943af4721909a1c823a4c84d0e911cee42e873a8e33) (q (ReplayFast.packedGroup 6 0x17dc34684eaa75f16142168498a747136c284539d872e0da29cdc6770c814e660b381b4a72b0a04965538987121c029c2c5e70c814de634d8700a6eb0e4c1be536b8b224daa9b8c763108d4db63fc85a3103a170a9b5c1670ad94da697486dca6b3167c2b053538ffe216436e534d8ff613b29a2c6b90db94c8e16f83d0a5df1f343f852e183d61722908c58324214b5e26d856aa57b0bf49f952ab870e1c028dec57923794a5633586690182080426685d6a51719ac0605279a7560f72100c20103f6030291dc525242d48e61c983dca46f0a04321523185020dea917c3030cf9489e1c9921d8cbe1c4a90bd3a70db94846036806b23e7079c0c551efa57e478e8e2880ca3af076c1fc51c590a61b728dec4d50ac5466616f83772739463603980d301814616007823ca30301149ad5169808e090a8b1c6b3048545862f68640a2bb16540db51578b1a05bc007935aa29b074c07e816ca24b036c033412d838e0c8c096511d81ee07340c8816ca1bf0324018848b010d04160b68171020a15aa869d2b104154346022937aa173075c09b50a78be24da284ac5970e01415e36a8710a0a30ccc19f904b882a104c354504580de0b2c1b1939487e70fcc3805015834a1c027efc4b528413e9e08f859703653dfe16c80df07da0c2276ac4a30e75278e02b81d7018100064f180009d37008c08c49e38cf21912438c3ef0e0121ae0d087008f674c7c1ed478980824dea3a7c6710e211cf632f864483570f441e9838903551cde02b94048e6b02ec1034723817e133a274c00b26b5108e0e8820685630ac438041ef87a606ae1898380833f0e3c15d415b875e03020aac5ed0c8d017e33080c080030004913800100be485a099c5850df1022e2f3864680bf00048b4815b042e0b0c02f800102661cd401592d91f65017e0009061000250047d940018002055402f91f32422022c7d3905723e60b248b1918d02f603140cf93912389067e148887081173e9c1f581d12422085c164805120ae03649ff92ab041e471415b81770b2a00bc148827510e21e249ee80c90e6e48dc04592af0ba24de491c923122c601b4869850b01d613a439086470846179c60f405f82aa00040ad81ab00be3d5416191612052085c0cf93872129067e0658181005a07ba02fc05f1f3a067c391813f270e4342391d11d269e003c96c419f80be3e740cf82652331067e02f905102f63e740ed905113a206b401d8ed505160a548eb91bc80bf017c0cf802b0e464b6439e4723833e00ac09f814324763c247918fdf00623f2c27f92e1023d067e10b82c30e6a3c240cf938b2029067e16182170e6a04fc9c38ffe80bf085c161805f04ca1c8c0cf923b0e79067e02882c3042e0994391923b033d1c8e39a8f092722411202fc05f0e451cf67848f41005a4f5c79147238e464f5c80a828f02f63b5202fc05f0e79067e077806d01963c24147817b033e09d202fc02b0e9e0c7c10b806d0196017c15b934d13c51cf63a7831f042e01b406582c30e6a3c24391821700761cf4822805f86aa0f5c02f828b23ad1cf6117828d056e278a39ac0cb02f607ba391c1db214e06b44e841ef851e21aa0d5c15b0586055400081ab22c240a48a6828f018e3d549ff92ab22ae05dc43841ab82b60554000813320a246147ce83eb018e0b0c9ff92ab237a05dc109829504ca00bc041904b0e69056e8ae815b23dd0556a008fa728023e74a0080010e46014410b81ef02aa09947bf8e9b1eaa010c099873d03561ecc85c476f85661c020d5c0d703564d6a39ecf2321be0b047aa873d1e451db631a823e8e7b05e407580cb1efe010c06b806f0e7907be391821700a25004000876d0152030c069815504ca3dfc74d8f551fba3da402181ef1e46449485c41ef837205e48c082c100de1dbc13a82ef03de1d9c8f1873a90db10243134245848a1e2e013843c8edb1c8c10b8051058201bca00815504ca3dfc7aa8fdd008604cc0dc80cf23c64b5a0aad40102aa3d52393c6b10e011c8e0ad915c84f31cec39141558266056c0008155015602a406880d71fba032c0dc821700a20b0403791e30e864d449ee872704aa09e418f8361270a0f2a0aac00102b604cc0aa80cb008249e239ec73d033f06e43c5937726ba1db40cf93cc8edf4ddc8f193cc82ab06e410b82c110da02a40688f2302f203ac0aa83610ede460609f928a8edf02a405580cb037246041e583d70ede07ba8f1c4a31fc1460618f83370e9e3d023b7c0a901560b043b787670e4e4e1495e486d90da500479190df827e4e2c7a0486d842e0b0486f8275051a0a2ca00886d1efd437e06581b900a20b04037878b26ee4d743b693cd28023c8c0bc80eb033f07c40ab859d1fc104ce0ad8001033e09948c081331ed24e448bb413384ca085c02882c100de437c9bc8e9b1efe3ecc784804707d648749eb90b9018e0d541af82751e8205dc18f86e90f124ddc9ee81c101de3f7c9b0938d0e6e4f34099825901061274288860900623f4c4258fcaa1bf0b048f1906121be0a3c063817f005a21aa8f1c2c1243a09d49ee8737245e033c06391e31e1204e4822522fa45e204c9ff92ab00564a54822521d851e4d349ff8f08a3c73f749ff91e2a30348748c094031f654b6e00c823ca5af1d0c9ee873ca3030fac06981d12802460410352d18b121d6295ec2170ee6) (ReplayFast.packedGroup 6 0x23c60a9916e917702c400f825a917301e403b88b90d46191a45cc07500f215ca44ed4330b891cf62a686ea85271bc448786ab11e21cf444e829328c622ec45c89450b0e252446fc6bd2475231e42886dc917351d44a5815300e601d44a19020852751ac48788f10e7a227445c88c7052651d449542938d5602c40398077003e01d42be8153061a1bc48af902121ee0a4c37c87b106ce0c8c12d915a918f51d446790090d7e1aac37888c70af64ea245cc8f10e7a243c44e88df117201e40398075131e2604040902102a626824c7c8f10e7a243c44e88df1172161c18686bf0d561bc403c807300ee01d432286470ca21a8c2ee85711322193c04090210cbe21840a9945b137a4a3c38448df91e21cf444e898f0b1a15d418686bf0d561bc44cf86ab121e01e4039800d00ee007c04586470bba09044c8808111be410a4cfc07900ee402446488cf09aa191c2ee92a0932326444c092a109aa26224c7c90f11aa263c040899f00f201cc010800d00ee022c4e08441085a4172a3ec7ff09d551e62c29216913b4414498473d91e21cf448594791139402603c8077201151e6a3a86ab0de201e403b89ad119e22042bb86e110a21f9c804c64d011623624d6c597071a4cd244ec90b00f201d444e85750afe15dc4d0c56f133922762da86f1113a14dc4d6489d80f201dc44e864d011626824d6c6ab0de24a1c428894f0fcd1cf647886ab0de2160c39e89ad28c625144309475260a252c0a992bf129126b639e858311e21aac37889ad0c9a1f9c4289009250e14ac4cc500991e21aac2c186f1135a19343f388510df21ec4186947520120d9c0a992870a562692804d475072640240a99478a0130e4ca3a900928f3505ca2d5009873a0e4ca3588f10b061aac37889ad0c9a218498280b100e6007c03a92bf136a1c543698263201227360408984935b1afc2c186ab0de201e403b894f0fce214436e852b011626b24a7c64f13211cf62c188f10d561bc403c80770a6e51dca3c86bf0dba214442787e7251e193439e8645139a253ca3dc6510e1151e629b85830d56518c3f388510dba1af44a449438102250aa3bc07900ee022a84fd09f211a05ec7fb54718b1a454aa12c073001a01dc00f8243057546ee1c5807300ee0c0c15c5105871a01cc03a9104a35b426c0bd8feea0471aac1ce83ce929f253c1ce89cca013402480e83232045237e46f82331269243e487835aa2a701e403a856ea20b165410181b2913b1aac44e8945133e4e9c370499180f201dc3268990921f51ac05880a500f2003403b801f0d624adc12d9471071a3e9c1fa83eb1216243c46f9153047a23c48828233011624d2882c0772209454e1fa838d00ee5092882d153220a0d8c7bd5105a376441419191aca8e351aca3888b91216003405292b7111e51d4487892b02a651dc0948926a8ef01d4796547580f201d42c7946ea8e32484a38890a924322e4447810b124151c649088b9121e0074006811928d651c4a3a5079a0ee3fac0bd9078a8eb223c03a892b124e054c0949076a6271b2c989547180f201d4a38856e914314e44505471803a003408c80af014a16341049471126151ce269852709d951c6447853903c61ba485552f98b0e1b2c09485270216147497c84eca2ab16043924fa780e6007400680751f4e06b28a9c07300ee01d480d9153051e4552a37c4db0ae151b6006801f047951ae057801d0279186e30d86a8a8cb204441785f6a8b726f41ce894aa5fb0cac39686de9323022c4c8508f8de21f9a39ec07900ee1cf281bd037211d428635f9464a06f516c850817f206d451e97e8874a11f423c8a354698e5a0caaa33c07300ea451481081812119519619586dd0e5b1cb442d546380f201dc326808b129d518639584eca05706040bc902a905b20b443a534da69a1c929f0d3e109d5517e37f83fea8bb197c33e508fa11e0604811545b82f205ec7fc504182fe4102a2cd0e322da05fc832545785ba088c12e545585ae5142a29cb8d16fa109c5b94229845208ac354545184360972a27cfc1071e4d6a9fbc4a7080e11549fb8476855f066c15780988e330144109871881bf037c1fa8308a6bf03bc9af544d80e212a439d5273818e032c77c51a98b7a17047f251a7a35249cc2df91a6a35316ec2e091a8a89707541bb816ca8931b04384544783a20302a22d2ad0ada13ec2e58554a88712f422d544185aa0a94a1fc21d0511096607781c1009e4f3439f93830e3a4e34226825890df21bc427543da862030403a8380a877120c2408ffaa64f4c9c2af543988fe1922196c3550dd50c9e19386850659433616182c7219950de2ad8472a86b011c08f54339042211aa18c07705be03029afc04f26bd50be0258028a85b1b5c3544215858208541468274a7df074c07e813ca6c712e49f7413183764d8c098542b83aa0ddc16f83caa8530ddc94f542781aa4deaa12c2b50572069c3b7542387560c4c1bd5291873a4a1c9489316a3af0e4c8eb541f84a247d2a0dc5df0bf15056269852109d9504e40d8828a81f208443b54058b261c02a01c5930a05048e07b816c823b048c007811ca7f7136c28153f985c24a029f9c549276d4fbe208942088871ac495344398872004c22153e3808a102c21d53e18ffe211a9efc1db0ba94f762cf93c58aee17129dbc58f09b614129d8c7f91056)))) (q (q (ReplayFast.packedGroup 6 0xc24a4094958d6a047aa49cfdd090e3c2aa48c167291f0c4c1be530f80aa016c7ec507789fe41da4e2c01b001610ea306d30f00aa18347f34903871e240a306c60d2106271429789a6a91b513c380548b8036002ca44c43d0c5e22a2a43c0551e515216288889ea9073c9c2318f248c1b16d43065481802e002c380838d0231183605c80a7099e1832a3fc6e30d2711b4308c7df10b1183602a911d1fc90fbe38083ef06bd03c6161804d279a1d0c123871d26a2184430680f101e609543499139109e1b74455486780da219aa35c38d06bd519e2ef85f6a8c718148b4545b816a029c1075433835202424e4c605139113a605384e8a297006c0059423087940eea19914b02fe40eaa19c18102f2409aa11c6b30e01503635c870682630c8c1678130a23b420c88e85410a5226c288ec05b223a01549878fd6a7f30fac10753f1872e4cba9f6c0b7016a4fb288ec463261e44729f6c3e307a54d5e1c683589327260c2258992a63f4c7c7898ef302f63c4298fd31f1df205fc7a5531f830205e477b530fa106154a950c2d105863eec33c8fa0a47715fc2e241518c9a054290dc38b06060ffa88fc05b00aa3c8422f8f1ea107447c3749082a273049c0929356a23f224c88ec0551fcd440626984eaa1ff43fc4bb8523134d43fe290853512dd43f61328faa914b3cdc0a08f189127224c45289a70a8625ba452c52d0a6225da449c8a5112614a444f4fc780b6015c02a8fe71e8e14447ec494780ae01547a38353113e251c0a18fc707d63dba841c0551f7141ee7db81431e7141e609f8f38a0ef005c005811ea0db02d4053820f071a0822833c05700aa3d1c7b7813f1e513f1e02b80551e8e0c8c7e35017873220e4809c3db20171f1c43c5009870a0fea4e6c5910e0122a645488930896227a4e4c00b0032090a4e0c0b9014e133a4dec56708fd26e695b89b58022096a123c2c3048d26a698f83dc934b1a8c353822c93430c4c4cfc38706f926760e981369333100c23084509323084c1688256931f165c2814989807e4b624c2c0130036008401392850a0d260625e942092e302f4056820e92cb102c23f49638daa1c4a3f2c4750cae20fc3f2495783960b4c9f6494f809e07243a1494b88321aa24a4c1010279251613a878f0f76195a4a1c437008e181a49fc1eb121f49e4371490b8332048a480c13706a123ee1c2942291ef284c554810b195523ce85b90bd0a2241ea478c851105617da404c80903152226040888891c30e1438048d98cca1b4c38848d58c9e1242464c64b1191233e2ca85d6919b1b541db87149193109c2fb48c389b617442b6911d276d22ee0e89430917310a49d847898f1206c2459c5e701164fe432048b18bbe192c2fb84910fd620c2453c5e704fa190a451c64f0102228640887e90935225e2bb859f0ab922260c7930f09dd21fe007940c8527193411982ef054505561cc83dc80ff011404c407d80f201dc0aa4001921e0004479893f01620294006801f04b6238403e825112ca4adc3178963048208cc7bc407d91e601e4039800d00ee007c8f6904923f60a3c14891f1235e19ec120860523fa47dc24089568003243ca35890b00fa4414149800111f601fc459807900e6007400680750a92046c47b888909a6042c09492f920ee420c83c855b0b9a15bc4804001921e4414a358001119a01e4010800d00ee022c45388d90dd615244648881118610fc09484292259000648788bb220a51ac43f855702a6000403fc8a70dd5000603a80732042020400e800d0a92046ca3385d122de029400692b700f2008403b80750116000421f8985112e04a403f487f921e22ec882807900ee01d400088a70dd6152403c8077011651ac0398021001a10fc450858d0b9626944c488a3025221fa453c07900ee1a7432348a1a8d601cc00e800d0236454c4d2899d1312228c040810b02523faa3d3c6cd0e291cf62c3810b28e5168636987a680fb01f4149c29312750d8e14a904e82a308cc2ff407d921e01f40a885a106c60e3437888fb135226644a788a10afe1abc03980750e7a227426a81db134a16440d9473d8afe1abc0398075113a211c0ed87ff035a04242764363871a01cc03b80750b2e06cc47d906722de486c1b1828f24960fb491645a182a201f448785a128ea1cf446645a180fa233403e85a08e7b01d447889a48b43243c0398021001a23ec4cc8971130a0204212843b20b9054603e80b3014a01cc010800d02a251d445388fb135223344cc843b099e26144b88081084a130c836415180fa243c0a889a5117601e403a80770002156c039902111f6273446641518b42165c487807d02a21cf22d0c38d0e4d054636689a51352167c4da407f80e601d443f89890ab63cb203ec90f00fa0e340a888a70b4201fa453c07900ea16442b7487f90fe405c240901290ff120c243913882a301f41c6890f121605442d0c6cd0dd61534139c6b121290546487946b016202bc1ea807700ea45bc925839d06c622c4094911e80ff01fc4dc85a3137901fe2cd85ab139101f605980af1172242c487946b014a008403a86270412250c453812921ee01f446a859b119d01f60e2807900e601a403b815302a2240443f89b90b42078c87e900b220243fc138827300fa01fc2039356914f228c2cd88a6928701d48b7892b27e2228a495c129226d) (q (ReplayFast.packedGroup 6 0x3cfc07480b9014e225443184cf1fa9218ea2d805500b6015c79f83eb1f7e071c02c8f8f07ea3e94161832310fa033c44c938310c601ac7a981931e0d226602a805b09463f6244ac05b00aa182c7eb80571e7e1ba4074887d04060d7a43ec05900b601547c780571e7e02d4053820704123f641fa83eb0ba207247d28fbf1faa0b0c0678323094621f49c1460b80aa016c02b8f3f0282227a096c05500b6015c79f812d1d110c9600d800b0b2610ea096c05500b6068c01b80571e7e3ec474b812d027e3d9c2e686e9064104b60d1812d0b9a182c02d80551f623a5c190c70107e20d7a096c1a3064a164c01b805500b63ec40d185b51ece0c847ea80cd025a3a5c380412d80aa016c02b8f3f037603a402c8f8f016e02d4026889503e21dac3b493610eae2134096831f1f7e0f8c1e5836106de4b547a9489580b601540c08f07016a029c02d8055002e002c0bb817929320242305c549064b226402d80550036002c44a843b084a3f22190c03700aa016c02b8f3f03463a347b384bf0b6a01647c78e991d2a3ec474b867b0cee3e947ed89af063e0c8419183251f7e3a8c28f85cb0dd211ac7ec87010fb21f7428a93ed1092215c46c860b0dba273a751c05500b6015c7448f3e9d1b015402d80571e7e1744744cfd90a1e3f5a4d7c05500b6015c79f80a7009a002c09f81bb019621349b0876b11f307c40bb818126b63c1a449c6a30a11068e02a805b03463ec2308c6dd0c2211a20d1c05500b6224ca0c8fd6806f02e40538037099e26bc02d8055034621ae7d88faf08be3ed23bdc05b00aa18367b28f6b08be3d9a0d1c1a3006e506222acf0b08be3c1201bc9af0346183402d80551d1a11543bd8e89223e00dc7b3886b1e4100de88f8e8900aa00dc78f886b1ec900de02a88f90ba200dc33d8f5e806f015402b88f90ba23cbc28b8f13293a12b488f8e8905861c0483b91391d4649cc01b48f988be447c74480551e4a21ac7b547d780d60b0c06387448ef711544d781a300b601547d88faf1ec2117c2e88fb488ab3a344d781a30c1a016c02a81bf0ef63a3c7d88faf095a117c2018fb50b9611543eb94811e051f5e02a804d00d60314950874488ab015402d8fb100ae3ce428b84ad0fae115430786771f751dee74689af034602dc02d8055009a0064744911f11f23f2479086e926be3c1c0188701261e41dca5194971efa05dc1c493571f4a0a2418f82650ef63e6a9afc1db2902175a89cd30f286523e60d189af11f2447e00b800b0b96164c2ca811b1e493e2602b80551e7a117c7a148f983463a2430688f90e013c9602a911f1e493a2602a801700161ad408f8e8891f3015c02a82591e1e528c374946a84b3145c4914037816a01540268017080623e41c78387294605b478a8ef31e22084c01b806b04b244e49af4ea380aa3a8c1c494a31e2a0a547794e8d935e068c306805b00b2015c02a801700163a347c78f8b1e663c5c7c6851708be3e4c2e594a5261e41dc08c9433292e0e2447c8ea31f11529602a80591d1a1c02a51c01700160462a4ac5950aa941de37480170016006408f835f108613f49644087852a021a7e3c517113d26be0d18fc70dd2154c005801b00aa10ec27f84fb20ee183402b8f0f0a2e26bca4a85d6a93b015c02a81bf03923cba4d8c6e313610ac605b80a710e20ac418454958a3e076c44f89b1029a1d5442d86e2a90f0fc40ca8206a907064c9ad54638e561b8a83bc1a320ee016c02a8f20a7f302d400b929326a30e240b751a98ba227027e3c055034641dc78d4f2b8036002c27d843a932b3ec42308fae83473cac00d80170016068c2ca859308763f1c0908994a1ff1af436e4fc7802e002c090805b00aa3c842308f1e834727040d1499580aa3c9a0d1cf2b0c1a520c7e381a323523f1c0d18055294643fc231850d08c226542808fcc834702d405381a304113f1e00b800b0b2a164c08d4f2b8c1a016402b805500323f1c795949d2906521c25694951f563f8c7a28f95019e0b0c22f85171f9e21f4a31894f1f064d44109826504aa0c8c7e285d3016a029c9fc94a2a92b174c449548780b6015402b8fd51fae3cfc2dd850f0ba6269a795c9c11e56521ca4a87009e57183402d805700aa3c847878f270a2e118478f89af80aa016478b805b1e42006c0058677087a3cac31789aea93f1c041f885d49f8f3f1c33d948380b60154a418f209f8f183402a8fc7294a174ca4f91a92946143423189a70b7a3daaa52c0b9014e527c2ea84ce935f183c4d74fc78e02251c7e354a380ae01547b68fe31e8a16fc28b89a6a353016c02b80551ece3f5c8d48f3f0a1e269aa43d49f0ba94c3e00b800b071e0462435d49f0e011836987860d10d6521aa50c86f273d527e00b800b03420462a4ec05b00aa526e7d88fb708c63ed2a4ccf53291b0e1c0b65481814e002ca465433814e002ca194fc780b6015474f8e9708c23a4a7cbc265048d3a8e05b805500320a2c1448ea31df60a3477f4ea3851e0a547ba49478036002c35a86b3087d21ae02d80551fce3ee47ec84611fa221ac00d800b0a0210ea435c0551fce3f1c02c8f971d4602d405385d5113e151c4d8894710d6081a987c60d290e015498785cb1f720154751948127694c3ea438055261e3f9422f90771fa1507639d941ca92b005c0059494a92f02dc05380170016) (ReplayFast.packedGroup 6 0x15dc2e348638b1e23b2112c22510c5267607e899c93830e6441c49b18afe5052426c04f10991b8635586e08347187c0d149af85be40b23c6c2dd0f19268e2b686a70701266617080c093271e543f6498b8dda1bbc4dd49838d420dea4a3c72b2519248e42986de9207080c46748ed82ce1152473d297053d23462a486ea915b208c2fc48ab8ac6135c49248a9a3c649fa44fc23311b922661db8962910708cc326941a90fb0b5c130487b84661934134941b0efb20ac3be48698046003c12148638662097a3ebc21b04bd1dee06b80968eeb011c09047198af21c623b9ce150c9e307238cc5870b0a2ba2332cf1f20824542305c5930a09146636386bd0d863a0a12ac42d08522dc2109c213059e095201cc0d10071090610e824089d3163422ac4db0ad910c606484a510d10c8635c832087df188c4c0432581b20192158c3d120ae0f2a12cca73150e08cc55442578b2a4a9a123c1d707a507c614082b483471a7434b86a3266e0b5c12e4091808a0242096c465091600c406484a1080604b44cc87d10fa61f343f984310a721312096c465091600c406485270a5a10c497784c481e3149c29685331ca103b606d806480b7019496c80ad0026189a02cc64b0bed00de35d85df11e21b7a019c12d00b600cc02b805500b23d14799846308c23d0c79e867b1e6e3d1c28689c91e620994473403380aa016c02b8e8b006e00cc09689c111323e2201bc03300b604b405c80a7006e106c2678f88806f00cc836805700aa016c05c80a71e5e3cf401b84cf1e8500de02a805b00ae248c01b887d13923cc40768f3701e23bd430589af1e5a0e3c0bc88d081e321f401b8181052a240c43140ed8dfe1bf402b80550562068c77a838f03022342026c1811d1100ce019805700aa016c74590771eca3e6c77a805700aa016c019812d0ba23d1ca4e84ad1e5e00dc01680c50302013205ac55b1e81013602a805700b23ccc026867b1e6e0b0c9e687331d12020c798828b03e100ce02d805700aa04b47c4803313923cc2019c05700b601547a18923025a3e244a383250dd200dc1f78f37019e128402c8f330a3e0134019821304ca220c476887b11ce0b0c22584450d7a091c12b86dd0eea213c42c871d10061d4c076814b037e147202dc0f104b200dc491812d0212016c09f80b52831064e22f8fe4816b1ba402a85510d6a164c28484db09d21dec05a845f1fa2145c4d1845f0172029c02a801b0016260c23f8fcb0906156c22a94831ea102d605c80b500aa006c00b8fe51f9a145c4d1898308fe3f742ad84871eae11540c9816e89d302e402a801b0ba23dbc28b89a30e024fe47a5855b08fe3da202dc259025a016c274855280b70964491805b0dd222aa02dc0f104b2147c09680370212016c02c86db113e22a42a885170a32164c28486dd0d3e1a8c427862d251e19443838665115903c612c851f124600dc20d80f10dd21c6409f947f11551c6612c8037025a248c07887730e32522a3b9c92304b246a437480f10836147c096805508da1f7442b8fe50a2e26c23b8c57909aa13aa38cc94701d2042405c80a700aa3dac751867b1df23d7c93984cf00aa01647ae82c300d601342da907720ce072425685170fae4e0c40c831f064616cc7b1870327d913a67e39082888f21442bc84d51e550c869a1870681e304b401b801b001603c409f9488846f084c7cb40f184b2248ca0c8237064209641928947006e015400d800b0876152422389c901e200cc77d444789d2080c4e740f184b2006c005843b09e6248c09684a1128e147c02c8055139244e4380856b07de0fc49fc89cf1dee3c2477e8e871d0a3bec780806d0382101c1098265019e03c2190c325128e029c02a800b1df24dec953935a846f04b412c803701d2248c02a802d138a111c11b83211ed2120c00d800b087a18bc4c943218a9213ec4a38320846f13ec00d800b0dd210f411b914a888f447400d800b131610f211bc5f300d6251c02c805520da3d7430283ef1eb63d7c10982c304ca0a5411b87710ee61c642238256a23b096449189c509e613ec88e9139803602e44a380b5014e11fc2b694870e01447612c89c509f612fc2eb49c3873252824d3c7290dc5262e09689a71316260c28b911c934f130c4d3844b0c5e270a88fc339065e1aa283bc5cb0e0140b61b69280a02b08f43034fdb8d6a1ac42a54f9b80da01ac03780b7016a015400b80191eca3bdc77f837105120e3c0b64f65814e002ca274ea3928e3a8a795c7f909d53c9627286a89e3f06040bc902c84b300dc12c812d0282521212cc055025a09647f34f078d3e1a9c1a8492380aa015c79c812d00aa248c28b8fb89d4702e4053800b099e513c19287009d3313ec3804e958ab2055a746c601255a1902744c2950105273e05a80a728b6081c2e69014935f029c005937a91f31654380487d8b6a21f244ccf2b0e0122561cb94a090c721f4468460b816a029c00b800b0336523404841f180164b6a0d1c0b7014e21c4184412d80b6015401b80571d2e3ec479f80e9025a182c7eb88631ece04fc0dd812f26c21dac0d188951faa172c0f880c5113107c62e585b500aa016c02b8f3f037604fc74b81f103022266a408f06912b16d402a805b00ae3cfc0dd80e9027e04bc9b0876b014e002c06688f890fb16fc88e486380b601543058fd700ae))) (q (ReplayFast.packedGroup 6 0x55c617882eb0e81405e1779016aadf16ac711556d8b0215fc64a53538d7a4d4c972556b884a4b92ab4c5811ded4bde1c492f6aab707ac1f054cda99a556a97bc15f032e4bdaab3c535084a130c27584910fd21ff2ab2c14f0359558e2128770aac31094a69555f8022009c21d555d884a40b2aadd55b0b0215dc70a555b9c2e15ec723542d8d064f822f2c6b30bca50b271ace35084a381a7a5c6910d0a3d2aaacce530a8237a2aabc2ef07b554e66d88d932656372200ac075002a54fa7b7c57f1edd40b62bc902ca3e754dc1bd40f1a3e62224a9c8a5301e239128f9d55923e6555aaacce431ca214bc6f055579c0a148c73055558d721afc35d8d34aaa704dc1a35015804e004c2f49014aaa314ac643554f8d9a54c2aa6c4bb2965552e35f86bd189555262a98502aa8f551c503852d190d551e2a1852914195516aa28cc70b3632f2aa2c5a30b3e32ca932d53924c9550e3558e8aaa8316042bb8c98aa7f0df41bf80772a6d54f603a807706fd54ee06a90d0aa73151429585411469499693285330a8e37b2932ca390a5e295a8d1d1a324ca16fc933553786320c6c01455358bd608b2a99c6bf0d7a33caa98c3b10e29235626188d49beb14ac2a08df4aa5f07fc1fd5013a0261c22a96c5ab281954ae2d1852b0641534e37794d2aa53168c99955278c96211aa92c64d006d4d5e2cf9356aa470e643855521aa4215ec2bb8e32aa4339bc2c08e2aaa3f349c6dc83991cf154762d5859f1cc1546e64d857b197d546666085771991545ea8b85770b0238b2a8bce350af639c2a8ac4c30b85544ea898d9b0af636caa89c5770b023662a88c6bb0d7a39a2a87c6ab242d543605e816eaa1721a40f755098d4a0deaa83c58f09b6140c9db95058816540e024843caa0354045788581162554062c485831c6553f6a7e85810b062bb2a7fc58914fd53f67178589161d53eea7d8c9b0b122a9aa7dc5810b062a7aa7ccc9d0b122aa2a7bc58f09b653d602580470a1153ce2cf880d10ea23b49bad32f029e4dd2a78c399255153be17792a8a9db392c2bd8e1ea9d71ac418986d10d511ca617487290dbd53a632882e90cf9539e1748f88a5d74bac9a254e586260e0aa71c4d71c89538632687e6a8fb51f441854df8dfe16540b78380a9bb192c21693e0a9b714d421484eaa5471abc95154d990461f02a6bc5790b0a3262a6ac5790b0a38b2a69c4d527c1534621693b0a99f16ac72f54cd8af216142bf8e26a9972f5c614812913fd53260858a1883df05bc0f7837e9373036c4dc5483a90620c2a63c5a30e0d531636883530691530e2c28810a82305a41e294110ad953062ef86bb253952fe29b8ccaa08b0e4c99648079042201c3ff86c309a6168c82254bd8f8e4c52a5dc7c10ea205329f0c6af27c152e635888e0a96f20043aa8146a96b079c0f08a10a9671b3438854b18d761b7aa57c5850b0e2a7aa56c4bf0ca219f2a55c0430131252e20b894a8833009c0098418a953168c5dd54a781021262a52c42d00b1528e392882300b152762c48c94a9330e1418983ab06f9525e1848f88a91b4a5c15047eb8102211c3f58498883310642059014a91710ec3034af9a9165234572858115f152362c185891c2d522e2c2857f0b0e2baaa44cafd0b123872565cd950b122b2aa43c1e70eb1521617482b4a3e7149465a43df8eca1f1c0f3838725960dec0a7839323e60f7c03d82e905714a6e02c929b2689520e3ff84f09deb4ec477a4f8989663e22a40c4e302d615b217dc4c305f551fe3258036a8d70f04a2dc6d50e2922762d1889c869f0d3c43c41ef82de07ba4c1c9830e29513e18983bf06f550ce965837b03aa05baa0cd2c30bf1505633b8710a03b01b4035893728ae183c80e540b840e175a9fcc079250a140c282840b022a00a29f6c6c30b561cba9d3c0bd07a54dc63419316a6bf4da42e2535980f2140c282840b28154d5e2d18e5aa38b1ae48e2534387161c9a987c0f702314c2e35586ad19a54c1e1ca8f40a5f300cc4bf497d806625f2977c03312d14b6e1cc8f409d071af474152a183aa0f42948c0250026047a939c023252548b636283990e11478e34086dca35303840d951878ffe20c28abc6d30c593c7e78f8874a2a30d2c8a5c1d301fa05ba77bc6ed1ded44e642886e2a23b079c0c75083a6e2063a836c6e91ec1419e91491870b7e48b282bc129261539062cf85a31c814116275851b08be170a820c523196940b626a91bd260e13aa7eed3b110a13f1e2cf94a09f37004c121492b8b5624aa7cbc6950e013e2625d867c9edf14dc278420f8176083a7b4d2e90dc521be43786dc9ecb112c3094f638d7a32f27a8c42925c902de05b80289e974d4c2754f438d721b0c65d4f41a4f24a1a795c23b0c0d3c7e429939e9dfb1aac3578cae9df307340604ef78fce21449cf4ef590a24d12489c03312253bbe29a8521190d3b1e0f589d29d8709441334e859d0a16ec2e08ec69d471bb435c92169d174e9c3714e898b460c82743c6b90d7e315a742cec30b7e3bba741c52b242d222629b8539142d1f962c38888895712ac3f248a38b12228a49fc545127d273e36292909163070c822404d8196013217dc4271161021e06782fa805f00bc04349b985ae26e2461c5931185272626992f8938b16548ab48ed8aee4d62432c0cb10c90f3e35583ce8b8f) (q (ReplayFast.packedGroup 6 0x525661b8c2f0b3630a298ed26f06422f12937cc37181630a460c8c3d098649ba4a8c9511f414be6a76864296cb0c5c0144b5b972e2d6c4d18b6496b30e641ce8b5891c700cc471526b85ca09726c0d54519151c1e383870d0d8236041cb8dc6a4d307ac6a4c58124d133ee6a4839d19f549a626185c89c8f168c72e4e419c82391a703ce072639497e6e18db10b3636ea92ec1d707a125a6267867c912b15fcadf40b9808a49741c786b30bce4e1432188a711f24f8c13f8597112a02e42a993f892a309947c54895a7c60234039896524be4be4019897d12de25dc4b489510b46225292fc4db0b2e03040b0c1610ad949761c786b3139a0eb631a83ac9b4b133c05480e1252650d40d64b5189ae16ac9954b4f969e167c5a843ad8d660e3c84a83ac9ac7165c9428029022a14126add4cd1b4a3702044d0652456497492f80c70906127c0444d4f8ffe2164667928919250eb6a76863d048e0e3c35986770cf21c042ba8595292a57d415e860524d203c43288e7d10820eb41cb95ec875b0c846a78d632b260eb42cf8d5aa4d349a4703d5a11c0e5562934d61320de49ac9348483194557d62ca94012be95256359838f292a1c026aacd551acd39f66668cc50b3e57e273bc70d289239dc2cf8e7c9aab357c2128d54ac33317c62e842518b5585e70884251cb158566c98da1084a369ab09cca319621094649531dac261b8c7088e791cb238fc98e8e80ac27214442c87f9104256943b88de91c3e545472955a59ce238b4ad285c2ac230e5c632560f8d4e0d226a7cd510b56353a671c3970732338aad0ce111cb214d47404e078a7614dc7034da59aca3692223cdcb1b92369c6dd8447266155f61cb8364944b0e545124e479c8616ac7234a5fab42297c2d58a569ddf3bbcabe4a6394c658362cd8a5c9a7b012408f4cf19a7a0e746784db987320e5c6754d659b72167c6e04d639ac616ac6b24d199a4e344c68c8d09263a34b2b05c7a310e958261cb8950ac0f1b44b0056058b2a1c9ab01c0f901f61aa2ae5c6b92b95580618b8348abd707441e855bbabd6331a044c4752b760222affd293035957f62c8856aabf7094497354eda9da0e3c35986350cf21c0415c85972bef5004afb4da59b3e36e46d2931d1b2157e6afc95fb1e3e32446578ca1263a3312afdcc93198e328c98e8cb0abf333341908cceabef152cafac0f12be70d7c7db55f18db21aa2724c59f1c9237f4af48e2aabdf36446cf95e91b4949be225926eabd3130caf455ed98f231bc63b8c7118e6167c98e55eba99a333c6498ca31962551498e55e19746094473e5479abc251e4190551189c615b2a3ccc770b5631d2a27c35f2aa550f635d8e689b131b7c9cf951093470e5c1e7492b8d561494a3c4247871e0a044d18d890bce0a04321864709760e3c359847f289e50f431a865f0cf2198c1ab92ab057206741bf8247125557a6212853524d553b63598256a89f179c14086430c8e12ec1c786b308fe50f447c94ec9e3f3c7ca06543d80360a041c78313289e0dec1de943d0cf2023415c54ed8bce0a0432186db1b120e3c35983570cf24aac15c8597280253b2af3c399108153b62a586db1c4303c47db4d89850253b414085e70c8e190c25d807908fe006c140838f1b12056c1bf815f0cc603021d6ce271c5a3a24710415b875a056aa76c38f1347059c2c889a29b4716549644d89871e023418082b8945328a4af3853d0a4628aa514cda31b1214c451454d5a9aa53b2af1d5e30a4a578c29f8a2aabcf289c2938d8aabc331d42978c6e9c8b3914af0853d0a4e37caaf2cc930a5e32f2524c53b0a8e29224fcd5e51806151c4fc55e58a5e14cc4fa4c1b983614ec2928c029837306c2978c00abc736242978da29c8b391452985311bcd578651e852314b5576e10195daabbf362c6768129144d5776651857b198d23d601988f4abb716542ea4e678d82399a495ccbb18aa285c662892b19b557661af8346abaf02ac05483d2abab0e641ed55d3885a56629d9d3b3098d574664a84271909573e2bd8c94aaff55fc43055cd8d864b34383559fab3e0a8aae5c6c30d8a3482ae4c42702a1571621695c4ab8f1ba48964713878619ac38955c58852374294ac595252a1c42a71c4d529c5570e53285331cbd2966295854514b13a0e3558e82848b012c12252cda59a1472ae0c6910abd4dd626a8851109e202c94793750abd21be35c886ea38b1c2c8e28874a3df14ac8f755bf8b02387aadec7910f7d56ee3e48730ab730b1c9a455b78b0a326aadac42d194156ce2138036ab6310b42148dd2ab5f1d0440b85aea64f1b0c26b85ab264e4c5aad6cb830af62e6aad5c633198556a63ef8830ab4f0bbc14e55a5898637faad1c34f0e15308e2cf8c22ab43167c2d18a54ab3f1e54419559d84a21852acdc7510f8151be2cb816728dd48e691c87a6ab3310a46415597821213c2acad04b2841564e212926b24d2120c837557daafa37742968a32ab2341046f68527147147be35e91eeab1f02f4267558d8a7a322aac5c2e10e2d562608093daab0f1efc98a5585827e1712ac1c6ab1d4556060f594bda97a1be2abfd3050abd55f6294854314914db629a936d25c955ee0088023023d4c7621284c30a6a4c743b85579808a06d2abbc4d70b364bca99ec04b267a10eaabac33506f555ce011802709c9) (ReplayFast.packedGroup 6 0x381c3805561881600a2aaec40b242b3e2423f4e07814e0e345f185911c0e07fc0cb921500ca2e6290ac35b29324852aa4c40b0c0d381e2c880a7071a2f8c70383f907fe552490ad2152a7754ec9c255498b22179c7e0860706ee19e432081ad08320124a454e07814e0e345f185911c0e4854a9d838d17c6164490a9384aa77179c15794698022009ca4552158832179c7e0948b08fe004485cc0bf0511381e2c88575014e0e345f183d70bce181c20d835b29320eac0a783fb224a19ec33c938508de106423f849d01e215541b0911f217215548d18e0703960e947f441a7834e3c9a60ed39f10a2214c3f087f929e613ac70a8ddf11aa307288fcfc51fce1c147f450b99ca640b473843a585a60e947e1c6590f761ee2002c12f000a1cea7e0c5e70c86191c3308e7d883211fa5f1c30305792576b0b8e3e834f3d140d2c13f1ed906767288e33084a3812053c0a7071a1acc0d288e1034e067490d83ff2a763f0a1b9c3732be1067605381a50d6623840ce949906b510361ad921a834b029c1c686b3212a029c1c686b3034a1dbc2ba85910b2a069c20b841b008a4f8c21d92e3004e006c2f4840d12a2023418182b507f64e141c986510cc250c41da80f1063a1aa435b8e7d17c61fe44ae4e7d879e39f220bc5e70c0d0696053838d0d66105c3b78591034e0694181921b07f6180c88f835a97c721445f141a5808608f42f581a48edf0e34a114417814e0e3435987010b224f443518643011619840d4c41708fd06969e88043047a009ca34864682bb0d3485c8348814f48540ae8597014e1acc0d48509034a1a8c30341a9835223e20d2c0430d6648540d2815d0b2e1dbc7e085d6aa3f165caa452158d66057490a9094a99b136caa4521582ba165c05381a90aa6142a72ed51d1cba168c7375015a02a30d2868ce111cb238fcaae8e78a02b53347198e051ca239bc32795609a33356ca66951f073234b42cf8d1891eb193c5c148e391ea238caab92ee82bb057405382471f871acc1c485e70c0e010c11e92dd033a1c020d2c1a511f1399e328864282bb057435988f9034a16546b9c5510ba9353e28c8e6697c71b7466d489585c609720cdc5a318e9057680a9215014e1acc2f38607284e03c4021937b2b7e03540698fc108de1644a0093d10c861944380819b0ada13442a5815d1f8a22547f38b5ba1a231e244ac54b24ce0e5c05c81b1a73e0f3c42d83970f8e06c46b98fc30b464c545ad41b197c6168c5ef415d9946057461f8e811cb2384432788952acd05766a78cb119261094ad0410782ba06c40e78106ab2736141ca8d369c8f167c7235015a02a485405385e70c0e010ca349426aa730e5c1ee54ed978a555c5a3547996920bbc5e35469a6f602b423f54278bce4e14323821d055d405690a80a720294fa623e9384a4cf46ac93383d9247d111eb0a84469f8716fc7d483d91f8537a642887f927d22164410880b299a56942e1855d09aa387c2618de8a7d339c47298e350ee148562f39214a4bf4924930870524c548560538607055a4be2868c5a3194a325caf48c869ae758441e740a78d66029c1c490951ae5371e67f8d050a6e34226dcc64f171535ce05386b3071223e4afb4d6b8c9e534a6b2c6b928d24d1267dcb791746130c5c440a78c5e029a66ec6d716ca1aa25d2cdb919f52d661cb8cdc817335ec2d18d6e814f02e41458045284e02e4145926f014e165486880d30bad25766588771198d029e05c828b0d6653b405347a9872e555c3d483688737216c3e388510f220bbcaab829f072e193c62e40a78c0a02e41459401014e0f341ab90d1015609843838b49073625745a6cb5927d22d321cdc41b01722e94053835728020a2c30086b312a216a436c839b045213cc9328fb6974b029c1ab9401173303c44afc54b1f6d257690a91c9051a48824a8c2af27091c1e4a88f78814f564c05c85a90836029c1cdd3850ca2336c1cd8d651b5e37046cf8d911b8e1c1c93e87db10e90e6e6668cdb2a8a1c1c43a87db07362e5c5c48b7924fa2ea21cdc8790f8e555c1cb8c6a814f564c05c828b21a216a4061831f083601ec6c4885110ae1e443ee80a710aa022c13793850ca225741e7839b1e3d2576b0d8b98814f564c05c828b014e1e3404545a989b657f2053c0b9051643442cb80c3063e029c35993850ca21c041e78321033615bca3c839baa8a0e5c1cd895d1ad635cc4af85a8814f3624427880310ae1f744288791051643440538605008a106c5cc8ba509a21a2434195fd2a2e57e4a874ba580e601ec5d284db250a497c4d2826f2c352e96afe925f2c3609bc0454b9997322e9292fd25f2a71586e177829f2bf3193c6514b9997322e2c5bd927d175557d61a695f382021aa2adfc0ab01520f42ad0ccb1199e324c65e857f25c9564e05c828b008a434421d80ab004e0a240455219a45647441469218855f191c3318288817302e435982af29db4f8c86880ad29da2592aaccc0b187a4c2461454ed89b6165c2b6819b0e01525642888570f561f749ce8bdb97b62f945f18bdf24fa2f7298ec3972345485e3559555242d2d9618a8b64a4df01147e04c238a9657ca157c60101721acc9c286470ca219dc330866310960a24013804521a210ec06985970e020abc2cb85d70ade308c937931d1e3e309c60485291869308ea4a8c23177d))))) (q (q (q (ReplayFast.packedGroup 6 0x13ac2698bdf2a720c840ed9564946f2ee42c28bb691ab2fbc5f58bed0b0a4b945f840b98c5e02e22d4c581199d02e605c85e70b5228dc30345a991aa02e4044841b1ad639c466d85a91cdd3a263788c6c8b53328c6678e8908de16a2744c6e310a21f84355864f0b023a2c24886f10986355a737cc3f183230dc61e8c0b0dc6215c3ee8e6e9ce3022446a8d6b0836545c73b8cdb0d561b8c4298e712bf21c9273bc6ef0de235da738c8570fba306461b8c3d181639be93e8c289ccf10d426e850891ab18bc46a4e478cba190a46ac8d5002e02246b58bdb98fe3334635839729da1ef4947870b1975235646a8bda983b087485c4bdb8bce181c05c8a37811228dc1c48c1c91ab005c04480b91ad62f6c46a934510b61f1c73383972aae2d047238b389ccf31746328e478d56391a724c7052391391e327956891ab106c00b808901722f6c9a2885110a61aac37688d508de16a4a8987251c83193c63848d598f21f846388c6f0b0223525edc5e717b6181c6b58c1da99a2fd67e0944118392f6e9a288570fba106c5fa860528460e245ed8e0709b639025edd34510ae1f749c2865117b62102720c389268a215c3ee841b17ea179c7038bdb07124d1442086510c8615b4137814f29292f6e1cb8bda9c0f07e4aae4bf597da2fac5fc8bf524fa2fc26adc26f1ccd355603a80770701308e1cb9556957f109464841b1803619f205cc1b10172336a1b1c4c30afe559c2488689157d06769078363237106569398288817336dc05c819507f250d20cac5e71ab654ea05ccdb7011210042f381b1002e029c3598e07284e1c045258c230cee198c31e80b9035a152c1af93ff1f6d02e699e814f032a4a842a58e47017239040ce8d55263a57ba720d233051e41ba05cd21f1c8202e2723cbe7186a4c745fd4e4198fe1ea45a34e079b6e0224200862f0bce06c400b953b0c0e2f2401f80111496381c31e926b0a960d7c90c8707165936de0448d6b8d664e226adc60700922f22471d2ef006658244714d1980f255825e4d54929152d3e5a7921320b20a448e34b5b83b606b25a7cb4f051a0a548294b4fa08e0a3c8df4977a3d241d414a923e8b930e641cb8bc886430e5c1b342db8afe17220d8c0890362009c0098419047a508c1c4953a8363022435981b10e020e24459953a83631b8c42887f90362584cad041b192ee005c371884f251e179c16d86b9146e0e245a7933d1846194433b83210e120e4c2a58b5b272206c2611ce07043a190a5a7c5e70c0e522c01f8c22946f0224a11497785b63e224aec39518ad05960b29510803702fc00d4447a79e190a16dc08908010b5616a82db0c85100635987010bce0e2451b953b083219e4a45864300220d3e16a82888113165c2ca80f1088e02240cb80170b2a165c2c885750dfe25dc0ed8a4b0c5e257487c867d0ca210046ad834f0726523c68c434f869e39da4bec2511b6d111e2cb8591002e111c6b58401983a1002223c089032e16542cb85910aea1bfc00b8fc1050a4c045258e7d270a194431786e310b61f1c0ed844712fa51e41f0497d8dc6216c3e38f1f2bce21041c9837d06262d3c98a8bae888f57b4223495d92ba25f2703c67d0c86133c055828894ab0d74924497f8152563a044c08912ee164460e8597011225dc2c88401949639f4a9d408992ee292c2c880a71f8239f414293850cee25fc2ca859701e225dc2ba85950b22292c73e85e70c0e165c20d93850cee3f043288a55002e029c0bb8e0706ee06b4024948b0802152c0448e21a3a2419414a922a92ff25fc710804702be06b271ad22120b60a548e44e219f8201dc4bf800b007a03940604e078a9656ec7038d5b202a391c9334e07a68a0c844288e410ff21dc427584d3196537a6177826c8e3f02ec38f4d6b946e07e252ac01706bd25fe9e78fc092ef005c2c881f91f820b5418480ad12ee4f3a4becc3f1c7e39646b58e7892ef004c23f896f8cf24e120fcc5e70c0e19e49c2864308160b5423f801b815a0c2200bc6b3071a23e41c686b3212a0e343598701071a029c00b81ff03f2006c18182b9060646ec13e8a4b099e0304917897d00661944078896f12fe3a244bb401b8036381c2c88a55183b509c5258e7c94ab006c51b8e068037091c1c68017032e381c96e81f903fe164411e8fc1001a002c00d82850182292e33083a59f124e1200dc55527fe0fd471040178b22381c1c680a70d660e9411d830324360ae41fd85e706b64b6419c832f076a1aa452586610cee0394a18801700361392525d22f270a12cc0d44969815602fc4b44a37a8821dce2f386790c850e9670383f9286a381c1fc83a50b220e3405381ad252607541fd94411f810fe60119184874b0e341d2830324360fec1d5835a874b03c42aa85750bce0d842c88e07045e0e341eb80a70d663bf47d38fc104de4f3c005804b008e00f40d6814f06ee0de41fc83fb25ee0d6c174867b0cf21274320846f0ee628dc1d290d0946f394c7388e3520590e9637191a31bd221440e5880b074a4a64af4926c8ee73bf42aa87731cde39247f34773a68a21444058773197e46f472085608ee74d14429885929e628dc19f86a909a23074ad287731ded28de0d38a371496201c52a5299a37a387c94c8c20abd337fc72584251c5939be7288e6f033a40b2ad2cc89084a3262703c38d0d66) (ReplayFast.packedGroup 6 0x545e1c79604959f2c444ee81eb159d0b7655c8a7f04a22c4212dc22305ba096aa89d41304c2040405d813caa231b3ca84c261017604ea58ac03b023d2b3656681eb03ce2762566ca2b03c62b324f0c9e11b8628bc0f18ad293c3278458a81e114d527860f581e713c151560d194550c0d53ce25884a50b8553be2c6856c85cb0b9413053c58b364f12395c72b21fd471629591c4a9db161c08584f0a9c31a8c2b6482d905a4c5aa6bc755100120562d781570eae2052a69cf890cc21902a66c3b507f9525623e856aa8f315f43f354618d56162477b53e587164f92745c6ab0b123a2aa20c04b1a31461629291852689015e02b953f01fa00a27abc0cf1ead4d960e6807501c24d92a1ec1cd02d9504e99b825ea81f03642ed4451894e101c22853fb81d606e40ab422b851208ac320536d8bce190a9afc65f0c8511562c78454a67b094430c47d98ff21f62998c5910e4d4c762f69236a28f1b0c8a3870aa5f3402ca9c52f78d3e4daa977c393282d4a662c087e6a517033c1f044d981d2136428e527987120df2939d27f24db11bc3205231897e48ba079c0f301d213b2911c58f11c1487e3788e82a4330c3419452138afe14dc9af520f9f16183c7d851c7a826185a8dfd4610db946e618683950651468e32f9384a30b21448aec7f9220143461c392309127224c30350b9a46e0a04a84404d805a0132043c2c7010d07c61c381f0805f031c01741658b22059273bc6ed1ced41e62c793fa82630144098471b80da1c6a837c6ad29c141662e1940f262d414e2bd8724a08f16342eb411b80924b8c08d455f89ae054c2af50158b0a55aa7e0c04908753e9e1028e709e9749e436f46698cd24a2a751c66b0e2d39c61dd83b9018139060f385830b89381e2cf88389beb23ec1d582a507f536de321878d0c5936962bf936c83570ce43544015871201d403b80af016206ac00a4d6baa82546a6a7c57929a530f61cb8c5a816f02c405b4bf5827e3cda5edc6b91a9d2f261c6820322b9286e1cb8a1a91ab12cc26743ad8b023a0a00bc4db09be4a4a005c00b071e005c107c5972845005e005838f002e508a0fcc0ab041d029e0e69292802f005c00580a7179216442ca8bdb0bce4be446a81f9075a11e4a2080251b4a19f25edc41725c634f45ed896503f12f6e05e89712bfd2f26123800a9697564c6e54a4b8bd651a246ac59125f207e4a2092148a331464a1e41f9875a4e1205cc5a30f31002e317800a8113151470b400b8d66005c04480b90a3e235400581f911f1002e0058e450171111e0cc8570801702e400595e483f3111c0fc42018cc60b5433e400b91aa02e428f86b3001623e41008447888e4eda200c6630c85080600b808903f22352005c8d50172147c04480170016306caf186b30736179c30383f9273e216c3e385d50ba6076c0fd86772a724c541ee815506be04dc3218b4b0726515c1a3400b91aa02e4044801725c64cf4359839b0a3e179c200953b28d2292c03c8bc900164e7c42d87c70baa076c0fd82010cc6306c32195e328ae4a7ca9c931502aa513c5a54abf8a7e14ec50348e3a9ae573c65348d58172235466d8df5199d23566db801717b6499405cc62f01711ea67b08747a0f23c6a246c6ab2bba3a2a087c747021d0e6e1c488f881731ea400b839b017202240fc848d0836235466d448d89b61acc24688f891ab1ea40538017011202e40fc839b0d6623e41c485e71902235430394f7279e190c1af94790cf2488a46ac6e310ae1f7442886ab086a10dc22c88d51946193c66c8c9318da1bc43f38bf5197923561af92d92ab11ea61cd80b90d6623e41c4961319b61ea477e8c6d0de2328c3278e8b0b0a32c23d4cc19184230f46058585266221443fc92e518510e6e46a80b90d6623e4044801703f2136c1cd841b091b1424223c19909d10e6e46a8017011202e40fc86b311f20e241cd85e7178a335c6358b4718fe1b041cb94ed0f7a4a3c38486510c8613a4137814f0f510e6e46a8017011202e40fc94750d6623e41c485e70d721b7442d87c711c60e6c3038e4129ee111a1cdc8d5086e10d400b80b90d6623e41c486b90dba216c3e388e3014e02240fc94750bce2afc7038e410c8609bc1cd83971ad50e6e35c86dd10ae1f743558c5d18d2316c599864f07363a8c246927518c1390633b86611ce1381e22c86b90dba215c3ee86ab18fa31c4637864f1d4631d45fad275089612345fa4d6b8d721b7442887ab1082194432184e904de053c1b44abf8d721b7442d87c710ae1f7455f8bc3176a2ec4a9c81db1776175c5fcc4bf24e92fd61af905e957f2fac5fc845917e20d7c96c930883f31acc47c83890bce3f045fa80770c0e07e47038a4b270a254433b86630032390246ac0b90d6623e41c48017014e23546b58ca1157e32ba6b5d39f10b61f1c6b58f4b2c320e5caab8b3b166e109459c4f4b98e631c42128c6e9ad72ee45db84251769235677e838911aa3bf43768bc518fe32bc6358ca1168e0e5c327858529dd23561c4939f10b61f1c6b5939f10a21fe45dc8a372b2e2352738c6631c8308042eb4d6b9ad6390473883972aae2cec2c28b389ce3317c2c28c5c9cdf0a341ed4e41a68a216c3e38ea30c9e2ce46118c5c9ad735ac639858518e135ae7208ea291ab4d1442d87c710a21fe43d5838911aa2ee45db85851e96)) (q (ReplayFast.packedGroup 6 0x4bc31b5169839e4dfa75bc6b106be3ada8a4c5251bdd3a3e358835f1d1d339643e825b025d2d9e96581d506f528762e790f89437286c50e4a75a9922aba4e8c9e713a127ae1cb839919c9279e4f381eb03c629d24f3cb6703c229fa4e8c9eb13ce079c4e85145820605b26d8c25d06a12d661cc8b589ae3346c6b483951b4d348e6b88d23072a36c286bc64f0541430626b851aa14b04a462250a38c962ffa21fc011004e10fa84ec5870b12386a495c6bd125513b6269852509d90dfe03c807700ea0dfc1c186ff0d4e15c2332d28726064a0a138c66504e142266aa86a51ee9067e0398077033d11c623889c0a0770a4414790b09aab0e146aa449b8102126a81bc583290d40c61cc90369eef46b48444f01a062450c0bf909a9dff01dc03a83132595084681d821081633bfc0588efb051a3c02058c28f05223dda000c0b1015e00041e54f99873a1cba7bac07900ee191a77fceff1eea0a547cc42d9804e009418e42a9870e0aa416c838103aa030284cc02902d654fa849c5e7004a0a0418d923701164b2c25d816b08fd3cae21b8f2aa1230a041c381f10576422e06a935a8347515c0d18642a10f160c3f3507f8d76285281cd5b5195d40d65a08cc904662efa812c2331771402e14088fa9fa71ad45068fd30a7e32923e7c15319111f2e3e787ca9fc3177ca324fd38d6232ea200c69708013a4e35986b52ba232aa727c6bf1e952946727854514a1298e21c8e9294bf297c5318a6a9f3f17b43214f9d8d9256727acc5ed0cda190a7aac39525060f6c13794849ea7023415e4f4f88de45827a3c6b51e7f0e3c84a41d786920d340eb95f5026d3cee9d888c68f1700443c54f358cda2262796c0d904111cb61ce86bf1e521cb49cf4ef5884a16143258ef49e53094490c4019804e007c00c8011071247ca791c6b50b1e1c02790c59f28193c4635e859b25d9391e36192cd262d37262c6859502dd351e37f82b899f301242814bf5a202134c97d4747873a0c341b2412f8bda391a089c747022604ba40bc295018e4b3a3b5c0f701f615b23b4c5970a111d9e32e91608e8f060409746938d3e583a2d9cdc91a8e0e7467c45b18d9209448dc44e9896a116a23bce710e2911c6805815488af174c07085d4873f0e7c0bf817920710e7e8128181229108461088ffc867f004c95b4271a00642640bd90aa844742440bd90a2842342940bd909283e7422c0bd909c825f40d40bc9020822705fc8a241118466334a077cc5104662eba074cf8302863cc2073c26104ba0cf499b40c5ac06046205ad2c122d102160778156805b164c0ed95670059020e1c681b2806708a4144402d83b6164c2ea84f3025e044c0628989006601ec5e4802d09ce16d41eb80e90446076c03585930d6a175c22b80851e8e3cfc3d481bf00a612b40f987690ece1d5c39982110e76020c05a8f2d01ce044479a82711e760b14438953a84e307541bb810482230b2c1478f3b07d254ea073c28b037e4ab4438855711c22fd42d882c5051e1c0c79d8f3523320ce430f40b59e8e053c9fd9445016902160ed85930bae115c279812f018a2624019802d0b6a0f5c111806b0d6a2674a2280e7037207cc3b487670eae1ccc9fd92d5010a020c138833f00a61cec0888fb30ab63ee219fcfd90ab63f4a138c4711fc212b47e9411185160d8415f827102223e7c2ad8f9c82230a240118229067e4f6a073c0c513122674097802d00f62f2401983d70b6a139c7ac8f531e9a3d540df805303e61dac3b38749289a04444ce80e727b64d3c46694991e9e2a641cf8aae82270314019812f005a139c2da83d70225088e0ed81f78b265592089c1f70ed61d24089412f83b6164c2eb8989006601ec5e4812f03b6164c2ea8f290a9213cc22b8ad91e42145c787899d1e2213a4a22822315b504be25f81db018a262403d8bc900660f5c20d85b508ee267483f851f0a921d1c09781f30ece3c3c7948211095a145c2d98b050d721a4c36e474788ae3c8223bc45713123c841eb80c5006616d44c48f11037207cc3b487e309d23ca495684ad1e46101c2ad84768447156c79141f584464ff2097c1bf0376421a019d561102e115c0ed80c5131200cc0bb817b03020f5c2da86b51e423c444ce81d51e1e06ec83f8f29095a145c860874703ea1dac3b39361042204bc2d780e7219b155c0b750c187c641da83fc5930ba9205e0ed85932acd103e207843c8c3f08a494f413187ca1c02019d56103b600cc33d83fc8067164c35a88710b26076c2ea89892ac2550427f956b02ee06041eb83fb070a267422b84ff09e615242da86b50066187c0988f1c8c3f0d6c31b8331067a187c3544131818a01ac79081312b1e0b14062806b1e1e014c0de8741102e3ca478b8517064616bc9c18557279504c6a9d907f2182435c28b84ad026100ce4ce807508ae00cc062806b0b261ad473384370c0a180433b835b16ca1aa419e8f1d037a3c84029958f219a54ec83f90c121ae145c09850cd818a01ac866879d052a3c52ac7c4ad1e5155ae0bd81811e2155a621e80250231559e27f85d4aa83164c35a9540aacb15242ea556183b655662c985d6aa9305b4a8dc00f2a35423618683668e8f1d1c4ce908caa834b245da8081190554ee5fa8f18821f01bc036901e81d303a4087551b804a10f2087c1bb027e0604016810f03e9) (q (ReplayFast.packedGroup 6 0x4cca8f1c6ab0e4a543c41186811191353e2a092eb103a207c415885323c62322242c8471a9e203c242855caa8354e49d595409fbb3f7437153a1ab5249f282cc5a320b143fe2d195ee9f331b2c22585df04a2185a0a3c129028d3ca63648f2891e3168c7cc4749825257ca26cd3a121fd043618193d917c5018e26986bd0a6e15fc36e921310a2213c42c87f91006208427691010a3a13642e18035037604fc08680cd0e92018a343d50f0dba1a1c47855f3873a0c348a348078afe201aaf7c1e708e157b644194d9262957a60058636a47707ac29c923aa67b1b2c225933cabc70c3498955dd8a9214124a4c549026e03d4080860a835f25240d78504aaff15f40a9957eaba30784a9c54d18b0a534277bc6ab1ded558e29d9562ab9f12dc51055c18d5a177c32592c3119156ee2ef88c8928f161c085894709d9501635a9404a51b078494695a5a75654e2223d3b709b6541c22355918bbe184a94bc53108d13bd629d8ef4a26353dc8984ffb87163fea777c313020650f240bc265102d390e0df81bd10dd11de3a78476854702042c49297054529263279086946b28d42978a48946b28d4299853f1bb928d651985251469293677795911bc229342988e42a5bf13fc96f539780de4e5aad0c5d121f1567e1fc8774ab3b0b648255597850e08b2ac9c34b069a0b8c043558f85c6098aab5c5df29494d36357934caacf1afc9d4c6ab27515596378830d109155862ee868128f6190aa9dc04f029516e61cb9583268a21bc42d85b92a7555062a29344aa771f1ca9c551590f24c5aa64c52b21fd52fe1cb870aa91b4bd43ea53d9847e4f641215487a14e191a883d1af23920c8c88352eb8b0254522d2c5410982169497546258c4a0b9233ac6d30cea1c42a42d32f10e61eac40595c106cd51162b581729f973f342418fca84ab0954a228b84851f01ec147819ca8d3412c313473581561cd2a29cc8d289b320ca23c42d19095116a298255084a2dda12ac25528a5219e24584a110cd50ee5558cad02162852a1bc0d3012d50ce06c88ba9b270e541ce8d928f3312cc23f4485890212143cc44a9895250da9e5c7250d0e17da9dac3870502424c1239432a75b0e2c791538d81ee05ba863c041218d4e0e825845899e7338c6794c2b8c9e192c61553618c8e4d4625d8964a69f397474048a98a561af44544f5f9eb63d7c1328f5c8bf3567c2fc531d8de2543a968c281070e0aea965c39503c2393a94ec65d2639017e331805ea4f71a1c94e509f83c24b42487c1e1121d051e37181470ea6216283dd35106f5401e2c38adaa00b00940098118a007329c0858aa494a352fc52850019f6e3ce40a08f1a948728fc5218537148d3ffe34f86a706953ff693586428c33112c30c4ffb86060fda7fcccf71fad3fde1c6838502d93fd6368899d06953a9e7528ea72105103e9c2840f0c813fce83d8f608fd7193c3f54ff18c9e02042c4948c86570cac28788389fdf0e7418681290a6635927f6c5251de53fae9bd81ac9de7134c216858509d53b5614086469a6b0e24511c6b521290d26352869d069128861739446943704743d448e5943628841cc839d14451f561c683fa893f033476a4453808a34620fac623288500160028ef2810f4cdc12e4005800a401c0438ffd07de004c96c4087800a401c0768ff503ea4e3c800934f064a3fb424f8feb0376013c250898927223fec7f7845f010e1cfc3e984531fe209949b0408780de23947f98265279500160768ff503ea4e3c800934f064a3fb424f8feb0376013c2528d351ffa021c80181432596144400240879ffa4e3c80087d51fe2427c0434d35a70640149c79001269e129424f8feb009e03b47fa81f5064a3fb40dd85bf283a34d49c79001131250ea4c8c4a108be49ea3eac4a101da019496c84531fea02ac00887d5058e097441f86090cad021e7fe8ff91fe23ffc3078fef13224e343cd808707ae4ed47fb4ff99ff21e6c3e98453894201944c492d901563fec008845f0806097430484529ff30c947f6808710ca0f5c7fc8ff7066a4eb220ad3631fbe1054320542f88120fba24fc49f001e4b6477953fd8c124d8a9fdc7110d3a190295ac1bf25694f2e7f8862528ad127e24f8136a763183c229538380e234d29b0d34f00a20c947f689891ff6117c80288e525694d3e0668fed064a3bca24fcef301520192202c49f080a11d297dc0ff2be54ad625192b4800b1fcc3f7936100094b560de82c50e750afe17a942e83eb0afc16082c3058e3fcc7f881f5200d251606784c885ef0a3417b42cd859a2512967c0bd08fd427e1328fef1fff4e447794d358e9a3ffa698c36d071e4a7a30dc6210c3533de7e7845f1fc533a62a38541149917062e085bb22f527ee4fd8ce78c9e29125f4c64d0c9630625ecc64b13ed2f5e29f85451c99044e089909e8b6716cc6c183951a692f2e6988dc5072a35fa5d2ca2f19ee0e746a24a2f87320e5c6734a258b660e641cb8ce88b9317245e58bd9073a2ff22e4c5c917ae0e545f44a21943628945174a1b943628825a5cba51695350e9438d3099eb33d41ce8d4296cf0e1c5b350f193e62a1c0858bb882c316440b050e9a87643a2243d2cf21e2121c80052cf891612047ff52cd8196028a220c027044e51a42204e8f860a01941818e8ea59712842e084630991486633d85d6a35b) (ReplayFast.packedGroup 6 0x1eccaef4b5b83a60f0a51cc913214d25d648994712a821c42444cee303a6145c3a68ede8f67079c0f08a388d1752948c38ef287874bbc34587c10dde197c3d98df72d023634b3e83dd03ce2b6c69a8ddf07864c342a588891dc90f0e48986ef2cfa34d46ef865f0d161f044ba82e90cfa1ecc6fb96811b1a1bd41e183c516ea37f429b91bf02121c449fd869d26ce190c06b8b5a96eb1bbcb3e83c11a060f0c69a8ddf0c6a18cc6fc8b7504c237ec21c95c5158b0944767468b8dde197cb3e868b0cfe214c3d186df1bfa4c34319839307822dd46fd93111a0525d637796811b1a4bbc1ed47b38cbe1ecc34e86a12cfa25d405d80bf07860a14a1c8025158925d638b89132d061bbcb3e87b32d0236343668dfd12ea19fc6f95683acfa1ecc34e92372d0202b418494d28f6759f4389874f0f653aee0f08eba8f67244c37796831bfa5a046c689752cfa1a2c33f865f243a18cc5ba839307820f146fd8d0301820944b25832905d21ecab41c9130dde5a046c689752cfa19fc32f921d1be70e4c1e280c10e52592a51eca3d1be55a06b3e967f8762505a4c1d5310d3e0ec438b83851306163431e856aacfb1bc462d4b5b87260ddc5ad83dc814f029c0db52a58dde4a92b3dc1cd0322081a97dc37702e13f2e97d81369e0b3f2c78256798b2615420a3c533028d46fe33f8689237d4d36269934cacef183c93156758c96414a8e7d17323a616fc8e756739ec23ee42df8fb4824f049c0e590a0ace314fc0859482acdf042c83e566d8b1a1c029d1c58f274559ae79982651e6152461c49490acd3155c23f56678d664ac2737c3951cde4a0ab2bc38f0569414e377905289b314ac26c4f3b8c963cea395c5250e56161cb2b54a38c96177ca5156658a2e3ec2b31c55124a559862a890009a7b13fc69e565dacba4732b2fc6cf0dd5507e1cc941eacbb183c8ea565b8b26174ab2cc57d211d455e2f6866d22ad595e2929100aaf30124abc5379a6f24e52854c4db0f0940fe35483790065406e35d86bf16a53dde320864705c200ca780cf011eed05fe80d817f02f642a280dc00502f240fa77cc0751df13c06780818102f2406a914d545299e32fa831c58d0b261392064c6fb0ba5031e0639063019e4152063c0c7019248a2b2ac08100090a3614690428f971c441ea4433891600c422f840313221f2c2195451807a4adc055945104364ee2814c06b00e240a2993c153264d2b9e32593ec8f9b0e1c1bd474b8e961f342194ae58b26142a270c4e309c200a246fcae515e22b9c38c88deaca7129426455418e2a1754aa085d2aca31f74234564f9daa12ec91b564d8086090aa7fc58129fd592e266867c9b0b1bb43788d84ac93154ca835145842e0b2413a507b8be209fc3214e1b870e0a0415c4ac5a0f60e0a13bc06d04ed0dd60ea837522892af66eb8e1b085238da558cab1157a2b12a67cccf0b5632d273dd4cf1cf5591e1c2837aac8b3bdc6665643969259061198bc6ac7f16242c28ad6a91352242c3858515e119262f7847d0c9140ee81d800483572d940d54a3da4ca38142968a3cac7b0a049b645f98c9a0bbc11985f8a90716142169483294937ce9328a5b1be6150c7304c39ac7a38e43278c38ac7b19343258c16ac7719343258bb68fb3148c97287d908cd58e61c78aaca42b04bc3b382a7242958de05680bd040d58d632894c6ab1b197c38845398a725634654563382a6584229cc5430a7232121b3c7ab10160d9c34888369aaf2d646ab5485872e52128f1c64b23c558c61cb93aaac5f4744915826523fd518ea3194da9797167c5e5562d81164db4b15c4bb08fd3c3e0a18f0ea7570f749d5939eac532bfc29d8ae2ac4f0974a2b82d7056d29d653a8cb0ac4b007408c5623804a004c090562184de04bab0fc5d5039e5862a42c1530afa5212569c2fd0cf92ac65588abd957a2b4c1ce8ab2ac3b400c507561b9406042c62f561988ae081c2ea5617942e2ab40858cae92bb25746365615872e1bb4430872f2c274e043428320ac230e548464abd872e0e5455e560f83ce54e2afbd28f289157d63529592811314fc04455dd99922aa40f38c7aab4b56949a24ac793ae2b1c0f58adc97970e5c4374ba5974a2f2aa22d4450ae1573e26b85ab0a3534de1ce870a8d97572c3658d369cf3397473c54d18c965342aa0c0e12b9d0e9e0e583a6900f148c403552f83d65502a6dc57f29b5531e36194c6aa231b44a885433871a54ba74ac1c51d2910162408404a6ab164caee53258d2e57da02ac05528654b5e156932497b70c0c9aa40218e062f6a00ac0210029146636d851883a7163c96b410f80d6043a0bac1d302e9562e06b918086c71abc1b148df8d5e237aa6fc3172be937d61c58df487730ee4ac553f98b1a537a820c59727f106960a081a4802b003400a45198d7214625f1c38b17c5391651a8e449bff14d482042fb8b020bea204c409082614226f5cdeb1bfe168c6fb49998c82191c25e8998aa7f0e14a9f4d47847e090c10e8d46ac13034c8c056058d563312affc119023a012483c4345804a4f6c1a083452095013e02781c70e853fe61c4838f069d3f36022840b08790e9e16983a69f930754a184cf79f9233dc23184611f993f267fc8fc908ca3f52afec5930a92174aafbc69d0d4a4e0aad4c2e304c13cee2c0842d0a6e3cea999c5451ed2)))) (q (q (ReplayFast.packedGroup 6 0x10bc62d839d1916381c6c98c88885f4d1442881d31a0e341421793ad179a33f42c0906e885f34149a2884f251e214435c81d31a064d642cf8f2120de4bb43289231179904ae00480f1001204ac8df8c5b268a213c9478c8b1a6e321a210ce011a6e37ba095c009024a2dd40e98d0b1a0e33fc6e38d05268a15fc428812b072641bc5e693e503b61ae46828cff2426168c680412b96ea451c6854009824a0e342ca9335024a31148df8c5b001204ac28f95da82571afc7678c848013378c8a48b770e5a25ec4bc839d061a1afc35581d3268a3594428884f0f3e37541948def0b0a092c26991850256212421784210bc60022093c47d0c8104965ba8b59188a46fc62d81251b1e28f4093471b9bd6167c2d58dec824f05dc38d952f191504966228c5b16ea2d648df8125144e3fbc6c5412582ee4e2497a85b5061a1aac94389cf2bce1c6c850885110a6049c2588fef024a1eac1908dcf2cea20529c4ca3b1fde37ba8dfcb751925363e6c791c51b151c6e1869287139e579cad290a110a2216c25887ab0f8e1d1c19093bf05821c6a6a5c64b1a95451e68291c51a01364e1ce93811b2537c609491469b2742340a7845488e3167c238471b81961c6a3eac2030fa9355e2c28ef699db37c46768ad69a7346fc56b4ced8b0e15f46ef4b5996b233b45ac8d931a712d666ab839516b2342a8b0cebb22c11f361898f47070e1f344cf8f2328ae452c1a853798d5a51929b3c58327514d962cb9388901320242b153599a0a15dc6815227a44e24fa89cc393127d3a467488c8ca0c344e4388476ba76e1dacaff4dd18afa16246e84f098af62b5256ecadd0b12160c6e94add95ba160456a4f0584663232074c0e91eb51206782848309024172782d251091641820dacf05292612042458f0880030edc0008e70814f029c0da52858b2e4edc282850b09be137421e9285008a029a98cd29301054c467cb86a8a5eb324495eca070a66321a94ac5331b9d26a61ca81eb1352578a942d57908793c462bb8f10a4ef5544645521da982323a8f9c5a10c6d46fe570852515b1463610280c0a30f035404b4ef98466220c17788330f0649da489c9131df1138648984e0a273244caa050ed922654fa0d5c9130355266648989989f93244c7e44477922611da872c913290d429e489948c80bf244c02f50a392264d9a229c91308a50afe48982bea133244ca204a2192262882154c913055133764898cdca103244c84c5041922647ca738c9131ce13e9e4898fa6a00f244c9b24669922619a268cc9131a31056e489815a9ac7244c6b14b6592262d927cbc9132a6d3cee48993589de7244c82048bb922622ea778c91327e93ba648994309dcf244c95e4ee592264632771c91325e9030648980c08053244c0144edf92264a1276cc1e727893b4e87290ed0a2e4202768c65f246e1a743884ecf918e320a762c10b140d3afe2168a309d771d343164e09871a164470487009d4f192c6414e918c9a428a733c65f282e1c4434f869d0daa15b4a15935e9c13244ca3886990d2a058494a4dfd8cbe1c4431c94170d3e1b549af942b29dd37ee2c3857f15b90416082856e8beb1af4269950f0dba21443fc95650bea44026fcd3e10d06543a02cc585085a3cec340868328fa0162463d4d1118d1ece29f87b29bef11bc3b34df38ece18da6dbc5ed1b6d37c62bc90069bcf09bc3214b7590762b1632f94b29077236431b47b3a9a244e2389c38b07fd196e1c393788c93026403f80410a110f0e04c807f0086105a0e9c6ed192659f41e186cd0e26074c90e86350c660f041308439191e514c59b8ac51889100e1c489cc8787074c1e1967d0f66179c20182cb01e1100e3d985e703a61bd433f86ed0c92197c317935f270a152c3a68ef11dd212bca2b8ed105a2183c32d8e0d1be2379441d86dd0fa621449d887f908064402324c7b30bce19225adcde72b6a38223d9c7b303a603c43d981d30a96074c21c94531dcd222648984e1292a00a23d9c3c30c9218e62c686a30d3a15ac31c87108c930f0cb3e82cb8b1a197c38b935f0e220db47cb41d3acfa0f0c2c782cb2822136c3d9850903a6011418d968127e6082c0078137007e4edc50386e90f510c6e1c49398859759f41e181d32d02136c2c787b30a1200fca3583591d21074e48983c309b6163c3d98509276e51d435a96812cfa1bbc18d86490bce399ca9b86a926821b5436685530b6a53bc38081d3282226741b8836f08f60d649b68ed31dbe3b6475e8ee30ce601bc16580530396222425680c1018656ba324c3c309b6163c3d98509087a102c0e9431b92261b4c2f6866d0d520c6418d95371a3219241bc8570958f4bbc98c49758bce4d7a3d9c3c30f6625d408496812cfa2b1c1058b5b008e01049688bb5140e31bc37a86f3153a320c04081e11d4d2d6eb4083c30f6625d4563820b2cfa163c36684db0d6a2d6c354811902d603d42b8863f07060f045038c6f188a321c54e81291d752d6e18d8118958f244c3d983c30d9a51d426d86b52cfa059ca378117158e1aa423e9536958f163ca7049758d9a163c2a489748f670f0c26d96812cfa2d6c3a687b329de51ac4ce83591dbe3b8c75e8517190d1ece1e1967d10c6244c1e194750b1e136c2a98503009259f45ad840b2a6e28f435a968104163b1456395070bce1aa436a93a51d7e) (q (ReplayFast.packedGroup 6 0x2cba7e8c12f26da18da0c9cfd103263f629facd8124c143f6321864500f228e27d1cf9521fa3e0a334c2050cd11e1e9588786957b122c55e4209815602ec1044f93ab062e4a730cf931f1a117c7c74bad9f46117c7d249ef93de14c45cb4b9f972e2eb42d58b9e94d329a42a1852914b529a653485311cc14f7e40d87f6a797296c73081e316094df605f937ca78b10943ec52d5a0da3db2713c42508961f62584c59128452ae655c85810af616245844ab98dee2bec55c92d50afa389a9abca090af6283a546ca8d0b1230326e3d3570b12371a974c57d0af62baa944c5411a924ba494447198e32550a820c6df10a2214c4159040a7631a8c28353998de24ea2292c525118d0aee03b807305754e2620d846ca6c316049d44f53833e3b9c7a980c08deb1bdc37a48938dfe224a57dcafb0a8214bc7114afb9b9e14ac6e94ad795ea2bec2258ad6a6b3500489282bca6af2a7c2bd8aa494631b4c1ba86a893b329042978a3093af276429789d6a66b21f4172867ca64f21f413082e512d14c0e1288c7ca5f7279411989f2a5ab160caa15299966a08cc5d952879d9e4ea26f5cdeb199d3fae3278585084a37e270ac13b27de4e9405481cf1fd52f5e1d68cc895d352d470a4107a7b604ec07f810695732f5c5744ab395722aca93dc4590826140a909c58d2425002636d800880030ec400040598a6e0162165c639059549de06796528d971af436552318d86573a379c67f0de5110610d84409e2314ac78843758d420dd284ec1d525f50c6e2c8831aa05301b4814432b8d860caa40bc2c3102d42069b086429feb0d4c7fa50418d5a4f2a416c6ed10590f7e2c183de8fd716243f542a980e60aa21b1c42506c51bce379927a851f0ba4147501d81964b5224fc1bf093d1106008844085ef0b0417b437f86fe420202bd53d00ad043e80e810e9d8f54f48204ab9957207ac4ea4e159d8e2a9a6e3c57d19312f262a38bc886eb1a9c1ba94ee947f10a42138a3e979314bc5154083840616545e480f7010535961ce8c6094b32964ae14d17993e16146564d15a7b64e9426f860a9a0f135c2d5957e8e331c646e38d168e3314dc2958d148deb1c6437a85890afa38525ebc57715d5237e5eb909d1ac91bd637a87191a0e237a68fc6bd0d7e347a69cd3571a71371e2928d1c944b0e2c6e38bda8b6728942d940178152005a5ebd09d15f529965eb8a649c3f55b4adb8ca895e70d6c1fb4acb95962bfc2c28af29597161c2c48e1e95932b2c2c3858515912e0ea7f8b830b0629e2909c1fd0bad17f634685fc9bf752bca4e8aa0956f37ec6868589156d37ee2c38585156937be6fd85871bdd2e1e0f3931495032a042c48b86a30b371c15a515d8d6a4aaa8a8c0d305714526641858915390dd61ba8714a28f4c0c3a34b4d969a2d22898c6b90e1137e63448df8a173047400246898d1213aa7ffcb4d0e113ff61ea83fa9e770e1c5b382b505721a6c12b92049e13151c29d8a4e9d9f31e42c08c709cf70d7ca2c4e0b8d7a1aec65c4e07a6da022c338847e869704041a5466b8086011c0db43c7878e19ac4b14e018b2a4bc26fdcb7d0b1229ea6f7c58514f136e66dc8b2e87c70f8c3804ded8b2602f4a054d9587e6175a4f1c4cd0996278a5f7cd950c9e2fba6f5cc65072e31e26f1d4571ff91f3e4ce87ce9bc3097493588a69bbf02ac9ad4ddd992e193c5dd4a67959e07840f38a669bab079c6a44a899512193c56a4dd18c9e2ed2577ca930c9e2bba106c97f0419371e90282b88e371c6c4374d8f8b3639fa16bc2d701cd362e36a83c90e2935962c28aee94cb299429b8a4e9aa7192c94c4d4d801e4dea6a5cfff010d34e673d8e6c845708ac3224d37a746552422a47898f12020a685c6a30ad5341e2bd8af6821b0e2c0864d059ad6560a681c6b509b61aa22d4c5a9194534068ae887299f30ef41df80c099db2b7c79d49e98a5e151c4f44c05856a593415c4b778996030256fccf90a092b6e98085da95831ae42bb859f25d9206626d8818896b12d4a344a2786260eac8a8949880c7168c03149cf8de241ba151c64f054525ee2be932692f311ec2b54849933a0d421e0c3c1292121061c991c490331ad489848158dda4cea3e7c0f504e11e3e1da80c089b3079c2d184d88beb0e1c85c45e3a45a53a4aea45af8b3e218c6024515951216245ff442f9ba23c2456d4367873a381c2cf815306ce21ca210c009192104969ef87588013002462285e3024a4bd49a28851109e1eac2108c5b073a42346c987ce88432b044eb8fef15b104962f18c450012108469c8125085e1454b1f85871b991456186839d0d7e1aac28a85af0f4221cc1958ddc8b5f423c3258dcc8a2b149464341259aa604946a644218bc6311435f8009268a214442787ab251e1e7c40a8c5b073a0c344e7884121420ca43a385af084214546fd85831bc1145610b84b10d7e1aac0e9931d20de192c16685df2aca14546e745afa68a21443d5874704de21140a9814f061a213c3cf86bf073a0ca44e78841096242840e4928f0d5616d464685af0b1a15b426895612ac916be35581d319da377c83785f5228a16bc40c878e902b1afc56b8adf118e2b522f1cc4500122dd47058ae30d7e074c6ed864b0b124ea2217d1491bc504ae3258ef6824b161c6a58ef680130494004812b24ee46fc9a2884f251e) (ReplayFast.packedGroup 6 0x193c6864b0d8dee2c32832d065167145b630886db082e0d5c2e48a4b25c630bea3b86b32cda16341c88af5164700fc5914b0d961a440459e4b238aa23eda586cb230c9e2df257ac1271a3213841b8857095af19e4a9f4611882e1b6c1ab85c902362acc971807f0bce1acc3088da70616237ca6a8b0c8c23179c2e48a4b082e54fc3308965269e022c33c86db06ae046c55995550dba21443fc92e300fe298420d86b30dee369c1bc8c2f0e0e019c06c81131512184456b8af509d530be61790658c9e2c6a617cb7d0ee22e02559c07f14c2197ca9f8dfd0a962aca2e4d477082e10d421b8c2f0b923e5c7bbc3911e45394e36c8d029c5b136ca0283910db24c42617c417086e10d42f394770d66307c2e44b0da42e560c3778eab1c5a30bc0408b0c983f1a9c3508f971eee11fc05f80ad017a00cca3e45c98db6307c20b84370bce51dc35985c91ca63b7caf845c98db6307c20b83570bce1accaa485c8983f105c03f85e71b86298436d835726be197ca9f8dfd1e460e441b8855322d91a2660f853b03a519ce34487e68ce3105c2f3955f25c654dc33986710512482266fc589294d17261e6841700fe419492485c91562337c0408ca2aa9313ccaf84e5394c2565a6d3c6d91e492e1ea2b957495ff369c6108aff170e394aaa0c5e71312557c6f187730aa23e8aa9fd3851d1a19f400d89649d1b19dc74655298a761dc252ac5511c8a295271bc53f118d35f6b38853f0d02231a166c64b0c9a2f3a125c39d273e213c3cf88510f560f3ca5084b10d721cb41868747065209bc125812f059a193c71b4b2bac762caa590c6b90dda4e7c9d48851165641bc3258b2099bf17245588cdf0c9e35f25abcb571b72559a564c52d2a511dce1a7877291bf4e7c77b884f11be37bc55b8ac90f3e57ea595cb2b0c9e2e12a9ec02500464d3c321879904020a22965c9f1150a2dbc5ab92cb16bd54de9b69385051202fc4b2452f99c614bc5ac51a9811a46a2840c27f210133c62f38cf0aa5f19dc67b54af93a23db2a49c099012e003ca4952fd8d46181c27985509f4b12dc38b4b2d95062e240408b2c9f1f3e3c1328fa4a38f197c36991618bda45828b6c20b23fe4674832926324b245b40bd860f159d3b6632f80769af70a74ade9556963b2ca45928b1d164e3b645384b6796ce05ba6b7cd7b1ace14846b74e2ba95e56b2585c7e70f4216c2364c6c904a2471c4414b018d7e0c3497e4a3181560bf416f91848c73136c31c8a3095ef2bdc585857b15e12bde2c4857d1c552bd65808af509ae2bdaa7fc233278553a653885831651538688b813b039e4f92580c4d509a62c02a51c42d2945537661380811c4952be2bb85811701089e12f825b044e4d7aa4ec65f0bce4db49c2949d08f652baa5aca890c9e130c54754af8156133c100549da87e292c14451b381760a22559c20b20ca47fc871919d13a206045598251159d0eee1dd816c9f530944094966e87730ee4a1f4bad975a3ea2678cf250c0d0b9e34e869f05ce4a825adccf116b535e605e81709a8b1ab48d94ac39a8a35e40f38ac2902f12ec388439f9c0e102c0454223873e088c0024213902e084aa4ac55501e2069a9dbc553276d524e054816c8ce3004c00886730ce20a2423f86468bdf190c32285ef08fd5236848804125a13cf609f8f3ca15f40ec8574f2585ea3c928b7d16f08fd521e2c495c0a82350441be547d80be190a8a6d14d08a930ee5f48c3aa5434a842b64127805211f48724077a1fa01dc51c8127005151be3268a8aa74f11fc850c717017a0ac2173c2e705be190a800c68127853afe2ef86149a470c341ca90a0831307840c44cf58c961be24f5cd2313d633d272ac64b0c9a304a61dce3b0c9e30ea714cc2b1c512fb6325864d17d938e63568fe0845b179c11692089c3b1614a6e48e78b1202044734e1982c203021e9c37b07a60dec0ea83808e572ac46708ce30e562d2a565cacb28de2b226e1d363207a1902131c0bf04c534a61ca8d289afb518466f4cf38c9e2bb2115d3630456009c6794a3394663afc51d41af839e06ba677cfbd19de3f1269dd3db200133be2308fbe8d0f19fc3434cdf99be0e741cc8d3a99bf337c1cb8cee9ae306044ef4d2f817e4e9a691cd7d1b860e546974cf38bde4d3a671cd2319e60e746718d3e983f1bb43778e4a981b307c325864d181933c670e8e391ca9307e60f864f1c3133866b88cf1072e0e646704e39884a10a471c4e1d884e10a470e4ce78c9a339aa3ac6a31eea3b7aa37c399156d50663678552a7871ab4a0c422ba84226049b180bf04554d3e1578640945b299c516516f8ce21c5a73ad3c31ce939e60e4916e9aff1bc46bf4e5d9cba4d3c73c859b1cd5393672684251c5d385e21384291c2d51663028636a1d304bc9b150e789fe046a4eec25113b93f569b18981270912b625684a31fa9121e24390e921cd2c7e58f8b7b0c9e2dc2a29cf1504ca3c5a25ec4bd0e2151062cb8438a87308140724db78cba36da5bdcb7116f229dca308b7aa86316248375411933a0d1a537c74d28864e12530c25b0c4a4db252dca5b14c216ac5374a69a58e43e251eca69147927be10483fc93d327a44f74a69a4ca29a2905c593259126564ca8fb69f1b3e3c2308f8ca413105c68c808aa40f4824903845f2415502e0098458a7f72cb45948b252a56))) (q (ReplayFast.packedGroup 6 0xae36d82af06ae105c015800b0596165c7a38e670bc50b2e36d85e70056002c32f84170c82102ca458a3516450abe01586db00ef26b41c685e7082e1acc00589cd0cbe3a34320922f083219a4338402b80ee0abc624862f00ee0abc525825f00561b6c20b82cb00fe2cec6568aa1192a2ee4128808106b64122157c62f0d12314c35d8a97188e01dc55b8a4b0056105c20d82cb188a2ebc29d864f0dba560c4288c570fc20abc24d84c3189d1a2635f86890dbe21443fc80771bf600ac20b841b059623d49728ddc93d72f0c3278c9e91eb3744641468980ee37ec35f86890e561b7442887f9082e106c6fc472b8db603c2344c0771bf61afc525802b055e1a2429d86f59dee324a344c6dd10a21fe4ac18ca31926405465e42cb87160c0c4af8be317b609f48c0958b2c1202a4a2e8ffc855f179c32f8975055e1904181834f08320b2c334c3b122dd18a61c993e48c4314ec27540f981b60af203bc0f900561b6c03b8be317b60c0ca00825b06b61c1a305c6b31d32105a03bc07701f200ac5a08b371672130c9d68b3f1e222cf207cc0770c1600ac359862f15f6188407c864f0cd116ce2d987e70de21bbc5cd8b5d0c370e14791460b80ee182c5df86e310ae1f745da8629176d182e305861b00ee1cac37188570fba1a24623862918891a2603b861b0c161cac37188570fba214401588f50dea1a2247ac61b0c1600ac359864f0c5e105c5308c9f224a09447ca8f8b09f621c2395d4fb230e00ac6278aa71916326c35f80810c9e1b7477b8857199e18bc41a887d199632d4128933d209219441f487168c3701dc395861b005618bc35980f90cd31aeca7d86ab29624ea4428885303a61504334472b8c3601dc34480770c3600ac35986ab0dc6214442b88530fba19a437ac62929f61aac847958318ba59fc6514629898618a2334d4fb1936423c8298c65244632fa30dc0770c3618843278afa8c534e2420b461b8dc6215c3ee862f0c1601dc015841714c20f0c20d861b176a2efc5db8bc324fa2eea30dc4170c5e1acc3278c9f188e320c128861b11c213ec8da82992099186e3178c9f18ba1cb4651861b192d18865da8541177d186e20b945d08362fe2305c02b00ee18bc80d852e8b932c945bf8a4914f916ce47a8b288a5f2e0c5a09065166e150477b931d169259fc599448f94922ce203bc593005601dc1c5942280ef01dc01586b30b2610c61f9921885a31c1c168439f83fa19a2168cb3716362d145398b3d16720204225905e80ef00ac1e186db06b618bc20b89890b261acc47082af05a2174c33b8e8d11864db426d86d900ed0d66102805e85a3105c15785930d66238421b84350bce51dcaa492fd0db2307c16886770ba201dc9b642d18402484c019943928f90abe2f394d328ee197cb258e71282d046e77b95430de22d7a07ccc8f0a82332a03bc2290c3e0d3c1fe402b8db60d5c157802b082e01dc4af852f079a26247d6402b8db601dc157841712be0f3420d8e8700561b7442887f914aa2b2c670910119c500ae1578e8700561b6c2f3862f0db203e4681410399c62d6422585b281f31b6c36e884f251e29841ab8417086a179c03b8f2b00560abc4af9477131203e483d80290206115207cc6510cf21c1c08d402b855e105c03b895f1cee1b6c1e6828b0836179c3598e8701f2557c971831d02e633c46d386290c420d5c9c2872b0dea4ab49f18d192496416c8fa924722ca4934a87802b038a014424782d1086103e620b84352c5a105c21a85e700ee3cac36d82af12be0f3413f839f01f20d5c924926119c627ac2cd85a31b7634a46bb40f9a8ee00a476f83cd0bce1acc36d860b274a580c07c83590db2186c924938511ca4e1c23f96371fe50e7e36d855300ee105c1578e870db6257c1ac86dd109e4a3c746940514c2262415387070cfa194408d43798dfe0af2157c39f0b921b6c157837892bf424402292d0873f172420b955f25c60de436d8dfd1db20d5c4af437980ee105c1cf828100ee105c1cf827d0cbe0de420593848b93172446fc58f1ccd1a260e98add2a8518462c484988b9301dc2f38f2b2122105c21a8e0704fa0de632f93a7270901de317807682373ffc96540778bce105c53086db06ae51dc35980770a3e172452592e302360abc30880f12cda16341c8837915ea00fc38346118db637bc8328ef716f614ec5c943798cf60b5456d42af9bfa03c208dc5c900ee1b6c07880770b92105c2f1868915ae4b8c08d8a4b00fe179c53086db06ae1acca9f955d055e022c3088ab30e0e019c06c8da706160de446f81132c512ace6f78ef716ad184620b8ad71d1a01dc28f8a610db60d5c832870700ce03642ec45c980ee172493245e38cbe54fa2e4c417086e10d403b85e70db651dc35985c91bfa38b22e4c51f082e3a34b2d40778db60d5c20b841b0b92292c08d92e31566555436e885110b61fe43e3861100ee178c55a8af91bf2560c57f4ab586ae30bc20b45e39bde37e47c940778c221b6c20b83570b92292c971916d0bc601dc4afc03f12bd178e20b841b0db617241ab811b1566555436e88510ff22c348b686f710b61f1c427928f10ae20d43ee86510cee2f44275868d17de178c5778a891f3a11b4a5a8ab48bc7178c3278bbf176a2ecc686c1e72511178e63885e3188d2fbeafc8bc697a32bfc5f785e317a2) (q (ReplayFast.packedGroup 6 0x2c824ecc82b13b217fa339d63b0ce527664ec959919292766ae4944693af32743278ef7193a16146554789ac761e2245cc42d0bfd212629d88b88f1328dc77b472b8c9e3272344c54125d519ce77b8a870b122eda30cce171c99182e4fd8ce717b1172672a8cc88b670e344e642138a764d4a041c5850a761094297402b8c5e00ac11682130105124e1c982e9134d10c69e985d486fb0c4c424837c87c7194493642d1889641c2041c02b010608b636a958c810708b40419264845b124c20b8437005a1b6c041835f0ce5020e2498417086e08b496c86db005a0d7c2f38dc30106324c66c93091979020e2498417086e4b6436d802d06be50142c9849505a20f8c9b684310cee020a1f1d457054e1c1a168cb3d14e62cd44f2928d166508b616883c3005a14642d986db06be08b41f189f90102162475593a88b6708b432789f885a30f0c2498417005a0b441c893c70b663c8c56b860b1c4116ce0168493082e0b449e38391280a146436e885910423ddc56b8515163a1e344c487068a2b179c2e442d18926105c21b85b325b214541e1802d0bce105c6e18ad72aba191ca2b82d08a2b124c20b843725b20f0c28a89d90926105c21b86db0b661a2437f9477086a1e2228ac9eb0db600ac24985b30d121bfc39585e728ee105c21a843716ca146436e8857106a2f1c37695830a2a275cacb828704924db4328861915263a2c60a49eb8926105c21a843725b21b6c2d986890dfe0f0c5dd89d713b30a1c9b686790161275ea3b8789a90200a2395c5e70926105c21b85190dba213c94786db0b661a2437f92d90e56008c6f18ddd0f12193ca408417005a2b5ca9f87070ca236e4a968b808f13179c2498417086e146436e85b30db61a246ee872b0046378c96c86ff109e4a3ca408417005a2b5ca9f87070ca22cbca968b268e5700ac24985e728ee105c21a843716ca146436e8857106a00a4acb828704924db432888f513d618646ee4689882e10dca0286738aa64b647db45c98c8e4d449b645b3805a4f1a297c6ab0a5e214436e867f285914be3fc8672892b257c20b4493805a1b6c20b835f0aa239144c48fb688634db433c82b687cb054c9ce437f817e4ce219ecf8f1ef90abe35195f4823723eca4c94570235084e36d800a814f165c0078117014d015e6a680568307080c2ca838d0f11046e8a58346810758242eb4077a762181a02bc2030b2a020c98c402d805a4994317802d0db6154c016802b0db6105c08d88cd0bce10dc0c180770426449418186790c82259405e81a300ae54f47db83f50aa6046409b82ae80af19e49b68417224a10d421b88cd0d660e141d588e1050e015c3058501068e0fd4157c1a714be3f9a109c6db082e046c03b802b030610dc21a85e728ee1acc109838b057a4204530960928ea06ac9f2421380561b6c20b88cd00ee179c28c81831d1a19f4328955d0c8e515c15781831cee046c20b802d0db61b7455c89890aa621444278fa304250abe20b81831d1a19f432886db00ee00ac466811b086e00b435983850756238430583fb0aea204c7508fa30dba21444278213a51e1aacaa185b31b72531c2e44183882e046c21a9477005610dc5b284db0bca060c2c786b30db601dca11821307ca21c433c81a3229a0d1a109c6db082e046c21a9477005610dc5b284db0bca01dc9d685e71a061adc01689890aa64edc08c80231bc63e8c297411b823600b43954183870a0eac47d828706fd046e01586db023601dc524411b8c5e105c01589890db600b42aa955f0bce1acc6f188cd0236060c470411b8db60abc20b841b0ee63e8c08d4183805a1b6c1578599078600ac2f384172abe378c4c48555063e0eaca4c8567270a19e47d18f951f563e0c7e282131e1900b6015802d03061acc9058e0113f22334116833d0b120f8e4eb85470a662b6219ec64f1dee5792116c9d90a8e4a520c1ca35005b1a2420b802b005a1acc700920b0786164c2f39477045a3a341008d9529a6060c0fe918c845b164c470843129a6060c0fe88c3040a017c33e4183a99a0ff41d980c1099a2624072402d8056233420b86890d66164c38083f1005a3a342eb402d8056179c3448417086e51dc21a8b650c5e146436e88570fba21443f089890d66164c38083f107c621c4700920b0786238420d831f0db6340c19e822d00464d3c237802d21ce060c2eb402d9f463c347e2802d230645e41099190845b00ac2f38689082e10dca3b843516ca340c19e84db0c5e146436e88570fba21443f089890d66164c38083f110e2380490583c311c2106c36d8119288a08b4237863d0cfa060e25f84930dee060c5408b7b24ea29f42c48b7e83071bdc20d8f5f005a001424a8183153d124e28c86dd10ae1f7442887e11312106c5598493005a3d7c5978a8501022e2a249c49319452ace4c4841b1dee2acc0168f5f20c92ace24989eb11ea49d464b4a6187160af4b0483fe8d131acc700802b0d1229262f384170d662f8cb04804524364f94a45832f06720bd2344ca4b005623343598e01082e106c36d8689070a292408dcdef0dc6046c42887f91619295677b8b489493105c31795408d134b8c35985e70e0259b474686890ee655749a74689a93237240e685510bb119c62c08ef68cd30e3c5844403861a0daa165c26f26d90abe359841700ee002c2f184032939) (ReplayFast.packedGroup 6 0x136c9cf83972c62214442d94a1079e1eac3e384b1037e4efc2b682f305da053c9e68321273a4ddc187827480f71bc477b807a8cdb2b5c39581dd0056295457c866d29f6371c6c58a35280919b63958ad714aa2be459986f10c961aac34093a90df2550c20d86850f62147c83c8e0b0cda3e7c137836b14e6054c59f4a558516192c5658a550b1222dc45a8aaf273e0e5cb18885b29420f3c3e384b1037e4efc06595b894ab192c52a4ad783ba018c1c88adb045a192c33386b515ae2abcb2085890f112b6e031839103ba08b456d4af98c9637ec340842d16752b6e33386b516922b5e3258ef70aea1c02333c64b1bf63bdc333868095972a64a308c6c8e57018c3258a9b18b2162437893a90d7a31d20eecad703ba2be456d80631bf653ec6e38c470d7e1b7c427885b0f8e1cac6fe8ca28e57364c1cc8c5d2aae12445db41dd95f22b6c56b81dd188e1afc36f885110b61f1c57f872b03e20ba433c8acb07b51cae5db963b0e552bfe3d58063149e37f456042f78aae4aca0eecadb1946018c36d8ad706ae2be456d86b9273e3bdc428884f10b658ec3d5928f0f3e1f1c6238399138248b4aea83dd153e246c48c84b105d20bcc17681dd03e21cec62e83cd0f2e4a0c8dc82f723912be656d806318e12b6e0318aef15b653ec6fe8dc695b72bbc2c48ad715b637ec6e38a97155e4e7c1cc884f10b6364c3e38a992aae12445434aef8c961a042138ef7005646fa56dc06315b6162454d4adb95b61afc5778ad695eb04bc12d91c695df192c03187890d024ea4119842d0de22ecc639849118b12b6e0318c4295b309bcabe4ad7967200ac56b858914e52b5e3258681084e3bdc8df4acb872617d2560cc71188e326c54f86bf03ce1b7c727885b07321f1c5638ca28d031aac82086810cfe51920c4cc71153e326422a93a3029e04240c48a08949f31c46238a9f18ba58cc64c425384a60172343c5410d0d291659e8bbb110632e216fc0bb05be51f251fc6f127851a1e32591e3084e1a1a109c429042528ee5228a4f084a28ea519ca3f14652afe01f93a2952333cc5484ab9993e16245554a8d951a16142c38a8a956f141456f95690a051b262ef86c8956b17c4acb4ab38aee4ba2092c6ed02492a4e2bc937491e31b0c4784a8581523cea540c0ad1bd929f61c79284901315f44044a67819a4ad2512c303144929861eb8a669113454c4444a5f8a6e518a524c6c320b128de0bb961c85530354154476b8b1e1daa51ac455121634da4fdd0f10c9a23da4bccc9d17ae32da3eac6db10750e7e8dd87d5073e10323ead1bb060648bcb2584cb1ce247ca395c2330f1119c636d863680c71b6c015883b00c513c6882859512f23862248c2812122257ca46800f00264e8c23386a516ce4e52233ced52c9e11fa031c063092200ac66a8ca308ce13c466780591962165c35a92c889e3119c01584910db613c2333c42d196113c6101838b0606486c9f2835b07660ed47a986370cce132c33e446780c600ac66a8ca309222abc2788ccf0b12192c338846718d919c63788e83197913c60318491155e328c0158cd5143235f44ec8cb088cf0c0c0f8407b9ec64ea2031c49109e201ec338817707ae3d1c2338c951936018c64b46739e4252b45604467892213c403d8f470ce24e7c42c882110ae1f7442887e110561ae4339805908ce3212339cca91c6e2842338cbdb06060e2c39587d505be0ed47a984cb120501ee03d867129f64eb40958a9f193632642cf9333141101ee33894fb273e21443af812b153e325464d8be300f619cc504467193b237ec9cf88510ff204ac54f8c9514121cf464b44f1892219c427886b513f6165c96449fb805613c455489d919924eb4660859f2666284a4ecc6b5241513c601583d7195627640bb84f11992018c65b44f193b24e7c42887f9040600ac64e8cab0b0a2d0c1818be327ca486ca008439191a2afc19b8335142610947af8f3d09e127660158c9d195616149cf88510ff223dc2768cb68ce300ac3388c9c8ce7042c0f1818e8ce300ac4ec8cc9092200ac5a18c510ce619c24ecc02b193a00ac62889d90d6a164c4708c6714263fbc65b49d9892200ac5a18c510ce6355c655472b84061b6c20646738056092c18181f118cd1246015872b092230ec5a48ca32c8219cc66785810f131bcc80093a88ce71244395867313f600ac3958491169259043798ca3178e30ec3558aaf0b124b0cae48c928ce72d246588bc7194610b40a888310ffe3fb465e44918f121cac33989d9135a4e7c42886ed092127663c486b50b264bc44ec49fb871a50124ecc72b0f1219cc9cf88590ea6214441586ed13f6276459c8a9f04660544837841b1b8e41e49d1851f02124e1c504814d030a3bea4ecd39f10a220ac376943114e6572454e4673a73e214c37686ab176e192c3399155177d119e32595bb08cd19ce35a859325e219ca3c4c72b00561e244ec89eba73e214470f86ed20dd27663c489eb273e2144326823313b11cae015872b19a927ee3bd94372ab1275e3a68db68e5700ac5e0872b135a275a395c02b17821ae4376872b29f24ea24ebc02b13ad1246a7d906e88cf16042a092eb0986109c2cf85a309224fdc23349f99962328c02c8cce93d74e7c42887f913d60e342ca89f916762ce4a688fed1fa61c024fccb85171a161459049eb9bde)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8e43034baf8d463cac76f4b9ba00a26124fed15123090d2e1a586a888835154220825c88274d8c22c84130ad5234636888d092a325444fe4a47845e105a4a8ca47023a585c04b965513bd18ee31d863d12a1266625c89989727086c6f14b8198f607ac5094b0383c22c0a5bfc25d2ae6021a5bdc6af19552d9e3568d52944f0a0486883df072621e4385411b82361b5c5134b61a906320a5afc38f26612d764d8931b15912d5ea68881d24d12c9e9f0868d26f122762d186c30dda22748eb872e96472d8c2148b6096431b443588d4b068d2c76002903b052a433a586c6ed1139102680284089613054c6624a5394a639440f18afc95ff233472e90f495f70c4c1d58ff529312afe08b8abe95f315249944a4f8852293a0ebc6a30d4e075a56dc42919292b5e21393a12b752b0e21e850695831bb405c4ab99a02531a527c44b0d8e44043fe8835149e1c4255ac31321a114d629a86c10896168c5fa4a9189863692540c53509a6168c9954a5989962a022e0c5c123c92956a7b805c8abf16ac2af4a4f8ca25642521c9d70ecd278e13f81649113023c053466f9f3e191c33781a885bf133416f89e282cb16440b28888838b071473c90f6838b07040e29136945f009c7cd40898db6022452141838b56325a02bc18300ae4a4a0c4c5f300f625e436d8063145e062431b4a2f90d20e34a1283030b2a080c12b866b0d321a5c8b1810d29a6009c83d827f011a198c87284f108fd25e62f988df847e018a45ac64d29fd225e54c858718bd21261378f588ccf08bc333468585020f4a31cc2871d8d18a61ad8ffa87c73c841f1889680f717cc03d45dd885254a21acc1fd06b113bea0d95f710510e7e2958a4085db0a041ef4189825e1d9c32e823f050209f41528f89245e43e44bf93e515ea0f5203dc18900f60bb4560418980f60bb46388c470d7e017436f88510f560624097826f2506317494e823e8313311c35f86df10a220ac02e822f193e13bc2ef86f72c7617ec20d88510f561d7c6418429192a3a4c2c992ab149e155c0c442ed80f60bb4a7d8c470d7e017411786f30dbe21443d5906f176e0e7c09787670cba0c0c94e826f1f1248bc62e830d21f218a41b2439f80f60bb4a7d805d045e1bcc62386bf0dbe21448378bb7071620ac427928f0f56327c2ef85fb06060e7c651945d2216386c15c8c5d04de0c349778364873f0c0c64d8c8315f610a43398c95275a3262176c5dd00f601741cf885105da320c6fd884919290e7e36d939f19460e7c11f45dd80f6311c35f805d045e1b6cb1d85dd193e04bc94e839f04de317465191470dbd1776a5885df2c76276464a8851105656642fd44ef80ba08bca608ab90f1113662848493808e45c408c42ed93b208fa03dc07b0b12192c125c05d045e1e2203dc07b155e2a5c35f864b0496017411786f305da0dd6a7d93a885db1ad402e822f29821e2455586391b8d092e5508525154501ee02e822f0c964e7c428882b05da17fa02ec02b00f6327402e807b0056092ca7e8493196e33242958e832b060dd2249c02b00c601ec56b824b00ba25e452a86ed0dde335446f8cc0849701ec01594f9005601ec125805d1dee32dc35e93a906eb1bc466a946b18cd0aa618c8ab48497092c56d85890056018c03d805d18a233546fe8cc10dde559a125cadb0b123bdc02ec05d0c9e01ec031802b04960aa41ba84d9062601ec01588b5092207c48688a65092513665fb8ed11b890dd6015806300f60c4c1ba939f10b61f1c33386f700f600ac5488c3109b230921bacdad17ee36f442090d0855300ac03d824b00c631ec1ba807b00562aa41548a2e86eb319c1cb84ee849701742ee8ad683cb14ac983405d95ae193c03d802b03ca01741258063005601ec68f8aa906ea0aa43424a2f996e532466443759a3e0dd4342ca590db913be65b91c519910dd65178703109e216c628928f0f8e4c5c0aa8d391b262b0a154c85b0f8e33545638cc8849712445e041e580c600ac03d8ad714aa01763278ad715b613bc015807b0496335446c805d0d0a0dd4154405d9a3e1b7c42d87c7109e1e7c42887ab18a2319c1ca928323720f741ed821703ca01741288cd0849713bc1258aef870e28d2125c02b00f6347c36f885b0f8e213c3cf88510f5613bc51783dd07b6076c0f28c5118ce3d548dc86ff277601ec015866504963e4256dc02b00f62aa256bc063005601ec63d4acb8dda35fa52acc512bba29947a092db0726505c66a4a3583e21a14747966c8d0b0aa484886a50026119a2eec02b00f62aa432784ef146a319c509822d03c258c466a44ef805601ec5e041dd885a13ba03dc07b0bba1a140ee466d8b2645722eec66d00f6018c54f85dd092231c45db939f10b61f1c50481e1262a2ce2336cdfb0cd928d618982a88cdb01ec0ee866d0d090aa69689091272a43440f882a9001e07540b78dc92c9e11ec68548b5a8d630ea395cb751bb51a161168ca28cdb01ec0ee80631dee4e7c326885b0f8e17741898c71176e199e868904503e1177603d8063153e31c462e8a0903c258c2149c081052501ee03d81dd28d6077403d831315de37ec2c4864b155e371c9cf885110560bb401b85f71572177436b8d0285db109c54e42758bda337203dc72b15ae0a2c336807b00562dd203dc64b1596199c03d85750b12371c45b88b5155e) (ReplayFast.packedGroup 6 0x129a1b3c0ad0bce01e405e947d017e505c31a800b068e452c0bd82890046554a0bdcb4d291d00c6a0b8635001618bc9b18367045e1814018817b267e1e6423f80ad26de0d6c37a886b17691bd69b1886b085e539c37a8b7119fa375c7618dda8deb193c37a463b95123bdc571417b8c6a0d6c1b38605282e2b3c31a800b0c5e4d8c7fd863b26de481456c8fad16b22ac443589951e0612ccad08f6102f63d3236cc679054a4db231dcffb0c6a505c005862f0d6602ac05480ad08fe00940f782d90db2252a0f7c387050207ba018c3670c0a505c567862f26c618d44a880ad08fe1064182835b1ff6264c0188677027217d431d40318c6a3fec005895f00722b645a5924322ca47d4923924520b648848c9803100a20b0c43349938c6a181407093ff12bd25461b386030c0a505c5678635001618bc9b1807926de48144a8933f0f3211fc05f80bd097651f49e7804712be19f406f8c91263e398455d8b1704a22a0a4afc86b192125461b3936f0c0a505c31793630c6a25441ab895f10d634247088b791b22507c706495fa6de505c31a800b240a19ec70d863a92a3505c31a800b144a0c0c1c593e50c7a3e2433e966721f10d9ea0b8635001600ac20b8965015a019c8c0836712be2f8c1ab863b96963eb21b3c417282e18d40058965015a4604033851504de02f405f92ad083600ac567862f26c611bc35989510c7600440118a4b027a0d6c08c89df0e0e264c17484fb0b260d9a4efc35b165a3c0a4c9c70706120fcc3d4931f13bd0d9e57b8aad06ce2cac040864f0932264c14f4b2ba93637621b3cc2d187e2f5461a836717cd254620b94170c6a002c4b280ad00ce02f4205802b159e2cac0078049086e04f41ad966112a12d3605680bf070a525a595c0ad017e43b4a4b4acf8c6a002c31786b3162a179c20b89650816145405f80bd159e1e1436c903e962b180c55c8acf004a05bc0b980a9240a2b661c3963d050219e415c4acf88fe119c6bc4ab9a67e0fe4a86847e94c330f46374991a0220c8c824473fab1215b2253d31f15590c7618e8607255e449433e431d82724dcc33e431ba7ca0e2c4fe41b78c5e4d8a0d9c05300e2129c39f40f7836e06cc07b8b1485cf4a6463d4283a16604fc8844115959e29840f18dbe814f34d40538f470dae290a053c1890bda3dd432e8767025e1ad42f986db04b626441ab8ab9014e045c27f92d9022a009c141828704521d34210941910d613342658e190f31045608b92d9022a1974097825b15720d5c2f68f750ece1ad42f98029048610448ab951f280a0e6c7fc8d3115b1029e32e812f04b62ae40c486db0be60d5c3b385970d6a142420d951b0f163f3420590991a3200fc1738965017e029c140839b00361c1c5958e2b0d01029e09780a7242a0a22173c7670cba1ad42f6812f04b62ae42cb85092a361e2c7e6831d0da6346401f909906360b9c36d835704b65924a028ff915b31c1c316cb4d1f590c7631686a925660c6c18e4ab98d3e45824c8c5972a0e4acc316869f15be140c3c58ef28c7718eca9b48779f663ee42ad8f4c8e9734dc69c8e64848308743b6874b253e34c4120800b0c06508c32f83b10c82164499f879908fe006ca2e4241843a1d2c94f94290eda0904009804700860c6c0d688770f3237ca43bc84d1efe19f2426c65d0c6d1d2e3b6874b0cbe1974af4474b8eda08fc38b800a8a374e543528ed489031a3c56c9560889b21e4a5f403589a61b042bf85a30a42531c55c95cd10e621d443b87f9100a20844d8851b0b8a00d4426844d0e95104e29085a30afe134ca6395cd10e621dc3fc88212b0a51ca159c6af298505c61c38ceb07160d5cb1c838f0dfe0acc3a684e908b64d042098459015a02f469380131a2605c40a9935b090245aa159cd211a6634242258b5507160d5c1c786371a260acc4c891cd1a9647e4673958b2669352e1328fb1224a48924c8cd211a66112c1c5835716aa0acc8e685eb04be47e41328fb101da4892159c2b30c0a417c927848b1f6204e492b47d1815602a41e543e390a2213c405928f07c510ce4c887d10e66437c11984329a6f34e473a4c25a7b604ec00780a9256d069e61281a704ca3e3c2888f32834f3df42888f30834b069c69b81a5028a3cba69bcf0f1e25347e68f9123224e403c09691209a5347a491f82652419347e0a18d1e984b30942888f369a3f463c8199189025a462a685cacd14ad3406a1e94ee99e74f6cac4800f004a2b0a678c2ef1af5300ea348cf693bb25c487c49d593ba2752514cfa3295d27d60e98735260228a47d18c011806149c4fa4a2983b61cd49808fa3297a28a2673c25b10fa0ada66ec94b08fd2c8e5918b689877500407c80649863019406e940e8e4702ac3914c2f99ee1b9c9c14c259f1e470a172d5a905ca4c3256ac1b519fa2dc456a8dcd1bae3ea46e74c1f84a204a483e433f88b61164056833e982b1b443754bf980a63ec25fbd4430e212fd622c925897df154472295db023a585c871485f90be517a0ebc69f03ad2ea687090db08be43724f4d32327820ae2168cb7917522e5c59689e905a10b2657082c9181106c6274845b288606c2164c2ef0545085e10b82c9272d2f662618e2682ff088c108845f02fe453c0bf902b212d2f5ea2b825d28aa02ac8c2437ba8ae22541bd4bd187160fb44fe45eb8bd6)) (q (ReplayFast.packedGroup 6 0x27f43ba92d70c7a121a183c1f52a5d046e18385d30b1a15d4b2d8cc5194232bc648811b09aa07743fe882f0cba56ec66b43078192174c2c685950dfe596c2ec81db19a62ab46628ca1195e324426a842502361f945e293ff0cf218144fe952f27a24acc0da411bacb6174c2ca961681931764b2d85d30b2a0dec064893b06b20d7c08d40c9860e321c33c80c90bb2174c0fa830706fa18ccb2d84390b1a16542ba86ff0746047433183a7034e095453b8b731d8a3b4a1d3d3350da22dfa0d3c1a71f450e8e0e78137004649ac0e781c702764ca439a96371dca0af474889f5166d0df619285d8860f17640fa965b08720c1a1bdc6352cb6292c317926b0ba6165437f85d90cf232441bd9609207a04d415e84fd19422d1c5568bc51f463e3c04084631e150dee2ec8c910c0e17a41f78307864a33da168c53126550a0e19f8459004a4f6c7a241ff8a4e148450841c78d5a2dea0decb1d215d05a60088e9a82bf1bfc1f385d68237047421c805d16b6585c86d40df823a497c53a90e2806b402c016823f00c6046c47d828529320e141d580350c7a065c1898d551dc605a446680df201600b411f828715f60f5c08881bd02be47ac0e394051cb9071e08e9617217d06f676591c90e02159c8a583f522ea476c23f90050506296a0cbc67d200e0fea0afc361063e057c16984b112ae1c147e1415f85a60d8418f8ecd0e02159c8a5910f038e0e8c3dc87bb02be12bc95991e082bf0b4c189865727fa065a08dc0df11f600d431e863f201600b411f88cd050e52641d5838506262bec1eb831f015a02f424e94d3097211ec031811b02de04441fa800f256e0c1c72e91eb037a476a06fc8fb006a18f431f900b005a08fc142828706263554a4c83ab070a2bec1eb831f02be07fc24e94d3097212cc03189030222037c1bd81bd23d6479c168917c86f745d48ed91d905a316fc66641bd86c20b4c0cb883d0f6a0e8c1d381bd22f5065e16986590cae1c1430491e106f6183c8db40df81be065c76488e083ff429c0ff80c0806b0c4c6aa9499075600d40af82d10cc2017c771943285a30e1447d828706261d9c1bd83ab10e2190434e837c806b0e1447d828706261d9c1bd83ab006a1a741be8348806b0e1447d8313201600b411f82851aaa52641d58afb0c82198401a81691e463b8c06083fb01b20b4201ac3850626402c01688cd1aaa0eac57d803507560e1433088fb050a5264489867907f50c1e11f940505a30474031961702223c5201ac23f060e0fec1ac80d900c639740888f84805b233447d8285050e0c4c6aa900b29320eac1c28afb0be6179ca11800b0bca1d9c320837b0ca2198433b867907f6073448983591dca036401a8607109600b451e85531f464fec4bb8d8109fa3c3414a8faa805b163c01680f10aaa08f67d182d0806b194418f933f047a0fe4023804b130205bc9d185552a5e321c0da8dd31bb6375c01a8dcc8bcb0e14a1194990ace402c20c88fb050e0eac96783130f0a17941bd817a822304445a3487187560e141899410822304445e2483989620b1c0df82f104f104963258124892b091c24a43298d8a0ca4b0588388e6f4be4a5f437d870a0df2394c39d1e510df61898b8706f908861c2828106062f6c70d8c0510d228bc021822125ba4394b2789bc8deb0e4c3948c048a331ab464644fd9f063e042318f7c87cb14c47c14367a7ca19ec33b83fb26da4a0410e80bb108605b498f41398c6a04e40ecc02b192104e6a0b8635001618bc03c860503b2324464986b906ce08ec11c838717ae43447cb847d02710d9e6418a9d0b12074c47a93a886131814a0b8635001618bc3598239070e2f5cb368b15134200c20ecd4170c6a002c3598c9119262a7464185891dee23d436c81d907164f9438088711f1228720ecc62f0c06505c64986351922320c0058a9d0b12316c77b88f50472378c9cf885b0f8e213c94786b318de2984b18960f2262076c645865103b24db42c6826f282e00c40bd863500162c544d0862f094e214464987ab191231bc62d83e51539076638085d7055619dc7e84139806205eca0b863500162c544d0823b0c0a18bc9b180790d662d9437a83670cee442c09c936d114e09bc1558701143a4f9427e84cd20ee501406081d9066639144ca830924c113f650e84bf061616644a884fd0a31129e36f939f094d14666c0873689fb13f44c2931f0a3e1b8c42887ab15362abcabe8a9889fb15d427e8cef0a3248a493292ed1bd525465569005263d0d9e0bd86f50db200c4a0b86350016180c302862f06ce21c618d863d245d0d9e1b380a9062e513a1b3d36300f24dbc1b391850c7a19f239bcc89192631bc62d948515390d9e37f82010cfa19441b387371cba064c64847378bae1cdcaec436786ce064c433cf1f19251bd603c803102f608ec23c8b64894f1aec7074367832a0c266448c870b56324a0cac35f10d505ee01894170c6a002c03c841908fe179c05f80ad017a51f40ca8ab902f650fa0cac03108321e6423f8367097602f405680bf282e18d400583c30d6600ac20b8067032a2d340bd914b271a05bc97194051cba19f4184887101be13ec51e8aff034a41d46b891aa832b106423f80ad082e019c01580310f320d9c2f38079017a51f425d80bf282e18d400583c30d6606541448a4b0cfa0c2443880df0a02) (q (ReplayFast.packedGroup 6 0x534c266867726da4e149e781390832522c16a9404834703f401885e729a651dc35982570346133433b936d270a04e445d82df05aa59b4a02907708fe588c0d28a06834700c431a94770cfa517432881a306b24f941c98c91079e324a0d1c43b034600c433e865128ba1acc12b8c870c6a18bc2f384411daa386c9da830926b60c4caeb44419922129c427928f192654b46c689a31aa110ee0d18239006251742f3820128ee1acc2c6966d0946138496488b3254204e20d1c63503b103f631a81a32cf203f21d7c5e729a60ebc39c440b8c6a15421b9ca8308ea0cf207ec1a30c6a00c431785e729a6116ca3b83730cbe19dc00585d706b215441d8802b0c0e5824279840b29de15ac07e863d06be0adc7dc80b11e725994613440b8bce181c015865f0c5e1454a2b835f1f721c1c5cf43b18c0a06521b9c6b30e024db41b982ab279d0dce2f3803129a618d4317845b0056335c015863526da515c1b9833d089632ea1b9c02b0c6a2d1a16acfc9135e181caae840b08aa10ea0d1c5e70062534ca3b81a3069e0b5422b88bb14424db21a7c5cf019219f216ac1a30062179ca6994770d661c0422b85d30cee4db41a7891305aa4fa42b6845509c20874a4542d58cee4e1416a936c869f18bc2e9867726da515c9c281a3114e05ec453936d050a4fa4461843b069d068e0d185d4869f179c9e7860685ab179c746847f0c0e0aac20c41a3806216340d1834f270a55742f38635006218bca69845b06be26520d1c6ff0c6a00c4a2f83fb03460b541a7c67701910b562f394d326da592c77441a3876a0d6a018c96f0bce1acc0188303083218d4317867903460b549b68011001e0d3c01a838511c259b4831817b07620dca16ac96f060610642f386b30cf61104a4585931b2900c64b785e705aa00c433d867926da1104303840b0876164ca0282a72602175a220c67926da1b649e7403192de00c42f382d50cf619e491b93010036411c3b74031802225bc2f382d50d66110433c877326da0a9c018966d21421dba220c5e70c0e1b643b940318c5e18d4007801112de179c16a86b308a610dc22086790ee64db4153966d0ede02f44f4944f00611dbe2f3847f12ca106436c8606875f0ebc804473f8e0e277a39dc01b29a51ce6a13933f08fd1cce33b84508e63029c02e465b99ae2e5c2258b788cb333e4a72463f81de2cc22f2d64319a916fe97d8a1289fb096481a81e705cd0d0e1a1808689e317b46f344c9a22e1c52083d3a52b12041a263c38d13dd13161c293468973211c3b1911c895f585c85c44a99a2a406216dc10b1891015e3e580570d3e13c207bd40101ed07b60f6928b05b512961ad849e8947179c76a82390476424c23e802887c713541f1449f84a2000a245c39307320e5c5008ab51405120e31a8a1288eb2c142258ae088e7006c38f8ef088a3483c7dd4405a72230ea1bbc1d11e59059e2c8816685b30bbc1cc901285834fbc39f41018eee04dc080850684ef2cf41198bba8393165402e41bb93020b64aca41b999ae50ec52890e282eb219480e879681fb03f49ea40fb899e03d62c98438805f18dc33d802e81a3047408c80fb0a05013607a8d3c80073e2c0018064805f18143834003800606ec8fe92010b7e0132001d201000647e40689049009a01ac02981bb23fa00bc53381c9037647f4251802f1f16036c8f882c5058247d48f681b90fe61fc43e987e30c7a47ec203848308a212a4239851722b6155c888837702e906e601781bb037247f20e4d2030392101210ac55712c907260358053037647f4251802f01860b1c93b87ef0e7609dc0e484ae8373030c2644003a402000c0dc91fb1f16036c8f882c7058212e490141b9837647f425181b90fe21f8c10a8405a3e2036c7c54215858e480c0dd91fd285e10148fb41b9805e06ec8fe80c3098a120c82480d5128a47c2001c003209203460688f8a8007000c026d17f01b23e2a001c06b037647f490084a3009a1f2424f80030e9a47ec2418474809b00bc0dd91fd01861fbc26284830e9a47ea017c1bb23fa02b401791ff08ca118c8fb886d23f100be02681f5009a02b4901802f10da47da017d201037647f425280c31f16036c06880d923e241248bf848b005e16fc9d9404d837647f40618f8b23f2036c06880d900a6128422f91f1209245fc8fb806b009a1ccc10a9203058e06e49e64215a402036c8f880d1209200fc0dd91fd01b245fc02687312726085439c87f50942030c2df84c6842b06ec8fe848323f6102c31e843d23da181410a91ae809b00fc017848323f6102c026843b09fe430a017c02f272246ba026c43d009a18148d744b98c7a47b20ddc0dd1f1506e60dc81bb095f456c4ce9110893b5364441416782ce196a243c38f057a0ad404789e282d70094a8d93a308fd045608a8a2c824f05ac09343e79dca2f8a183c6ed29e1046e3b786368193174c2ca85d9019201740ac830702360f9c24e8005090e43ac879848b190512762e985952cb60472243c0c90db6596c72243e78ba61654064805d2cb60e9a183c5d30b2a032402e965b074e17642e98595019201749ff83068237596c2e98595074503262e985952cb6176406493ff07ce046c1d1ca9d1d8a321208dc0c902361764b2d85d327fe0f9c2ca86ff0746320a1f3c307074f181421c43a38c6a19e421c8869047e) (ReplayFast.packedGroup 6 0x2144664833d11be33341648c6519160d6465f93ad193632a407894d086b31fe435596590bba2a9c7a38ca886030c0419ec64b19350c0601b8ccc85bf1bbc37c87b12c2a0c849ce85ad04324e5a165c4a30929080e117805c83fb1ba47d0410588525942060d3a520ad015ea6e8b04800337f4a388057000207f47d382051d460302000d047099a015c1658001282d015e16588cd1306163405f80ad017a080c82384b31f4a12dc02b8104840719d405e80ad059623344c1858d0406041404b84bb2a9a205c38b869f1a020fac1f68023001e563c40983f900ba1cfa165c9830b1a0b2c70482df0ad611ec2c689830596382416f856b28e20e2c38086950e2a1c4423b8fa70c7a0c0482380d705710b7e34f84e307761c52165c58d29de1a649644285a5720fac3d3423d850a284c0ff8279047a285a142ca0903fe18bc50a8635142e00ac16588cd0fae0a12165c031142218d450b8a072512180c5028ae903fe18bc50a89750cbe2e4ca0b824104fa0a0415883c9050b27942528a0083ff0b2c50c82df067a0a140ff42df85960d6450c42cb94120b2c5088031142609e41428a168597281c50c82df1426551c0d18a0705be284c1658635142d0b2e50382df14261aac36d86b9005608bc9b489d305be284c376836d13e63fc41b382ca86db37549758a050b3e4eb45074367942e09e4509803114221944a958a0c86b3285c13c8a13067b00c40ffca0b141a07fc70f8a11140e201c42c833d268a285a19ec633142a14d421484828613284416fca090b0217cc3768309142609e43198a16850b18cc50a8a13047a286450686ed1412192c35686b1140e109c1428a0b0b2615243808fe10b124d5c22389d2850b2824213823d14321bb432584d30a4616149f042798db609e416f8a19050a0b564668188850b1b6c13c82df143227cc32685f3067a16fc3c44279850a09e450c83591bfa2844504833d141a3b44325921f14050a1650786ef04f2286450493570c96236483f93a884f30d6436d82d51406281424586ed111a222c142939f29424eac428885b096206fc3e393bf14120b1c065864b16ce518413c43598312233450c835906ce283a1acc1890592233450c8a030de20d640c485f3119a28649cf8859104221443fc836d072652842cf8a07142217744ec8a0a86db48bc25f907b06060e2c44793e503b603842e38c05142209f40fe8b7686cf4eb45058a09025716140954359a73e21444478651079e0e4c9f2835914222d9c504423d847a281c50495bb105e215c56294b1142d0cf6504858126ae37f45084309ab82285216fc9f3142e1ae432686ed273e4ea416f8851142a2824a18858513a6029c50542df93e619345048a172b66281a16aca171412192c94e8a1528fe5304216822f1416017443193570c963bdc50b42c9806a0622142ca17140a122c1e7423d8c6628520ecc093222e0fea0d1c635001506563179409149649aa09cc33327b5046e1d1943b0896283207ec6c1202503962f48606819339248e9404384c2515ca7240318192046c021803129ee163431a8d728063046c064804329ee1accb368635047a002c01e8047006219dc2e8936d135e391488f8a751e4d00c608d80c9008653dc31a8031007a51dc33e83590aa20d7c7228fb68087010c2f380c90236012c31a823d001600c4317803d045e04e400994d308b651dc23f93850cee03941ac835f10d610bc0d18bb481cb179c06480130062534c23f93850cee18d42ec96790bad010e2f380c90236012c31a823d001600c4317803d008608bc09c94d308b651dc0ec82850cee039402f9047075e065407e428583b2032431a80310c5e335c2f3811b047a002c01e8047008604e4009800f29a61acc9b693850cfa11fc25f966d29ee26bc6488285263e0dc41b38390850b522457e8b0515e211d49e2423d8236032400985e70062534c35989750cbe4e1423f9417135e59b20ecc5e70062534c0ec897528ba197c26688bb0e2d0766064811b009600f40238635001607642e885cf0a163914b0b8f2683b3179c064811b0c6a002c01e8043045e04e4018862f29a6116ca3b867d06b20ec407ec0fd16f1046e09c80c90c6a0044018862f0bce534c22d802b0c0e378c01f8045086e046ca2e800b1c8a154411e411b8192179c3038045009200fc31a80310c5e00ac66b80111bc604e400794d308b61acc33b8e8d26da1634b3681d9050a046c6fe800a850b0dcc98f8371236605b20ecc6b30bce181c746966d0b1a19dc9c2936d099a032421b8045009200fc31a80310c5e00ac66b80111bc604e4a69845b1176505c00582c906e60a1447081d885930e441f88bee827300c4064823b0bce181c02282b704fa00ac31a82bd2c722f8c01f841b0d66095c79594890c5e335c0098fc10022378400794d308b60b2425f8677270a076465d931f289604e4225833d0fb22e420ecc5d1200e0762164c0c9047600c42f3802b1e5618d433e855106f507667228e7a81934b6406441a3963e18ec25388570f02214c35581d302be37a46c3415f8b12193c39240fd83a637646048ae11b2202041778ea9059103260d180fd0c6a179c06481390c8e4f3c0ec40c9834618d401882d50cfa057c2a880c882bf50142c9803128ba179c10094d30bae057caf5836d06de022c22a8e7c85ab068c07e85e70062)))) (q (q (ReplayFast.packedGroup 6 0xe2c7a3820b26aa1a8c2a48ae527e6596c956939a8813102431341a99e8e06a41c5876704160a9e018863683530e2c7a3820b00623d1c1c5963704160e1c37f91ad0c7a0a9c33e85d1118606a455b439f8a8a16041cf45ad8b4222940a0966a8b43514c78c453f9a3e4644894813f21a914d637487068a5f14a456045158b3e2a4a24ec49d2aad0346068850a869f17341a744ed9676042c53944a7884e2b6a252cff30479126e02490050232540c3009602891700c45a144838a763f7223bc477171a32a43198b8f09062cda23bce1f0da215349948633166e37fc0798477091627c45d38b571715122e5a185a31ea210a43fc8535103a48ec4f6448395ae2df223bcb3716c62c8c5b48b6b149e14d45b742cba8ee0b2a16cc6c505b111d63eb8ce688d710945484447871e22220eec58503b90abe34e82ae883b162420e4441871e46a20e0c64f19bd04e607f8138810b0704042443b8d5a528a21bc53b1fd510be3778d06855f1a5c157442b871e3d4a20ec64f093510061988b8687930e5c24043a18626128c9da4319863230121b7c2810d3610041dd430190d205ba17cd5e11a5909a6302918117c509361ac821704ea33345a080f3189e06241ad8cc90c5e332c128836e81e709d410b830104ea33341e48ccb0d7628445a0821706b2322c2a386dd10ae1e043ee80f30ca248bc25f846d08d6106c3078a4704d103ce1ac82170716101413a8ccd0d6603cc9178899199e002c1e7839312fe1e1c9f240f384ea33340158359042e0e2ca11857504ea28445a08ccd0792322c2a3867719961aec36e88570f0221443fc86b307ae0a2c496892f045e1814301826d04d2093c12683a1195215547f1952f1f6e3f3c067898120a210ac20e82f91e8a1e6c0798720874309d46668359042e0c0c1eb828b125a24bc9d68f47197e2a9c46686632016534c6678c65079e3c7c1d08153072616b43ce93e50186244c7ab43c98c5e09d410b8301860233221d8c7d7012a2f6a1b9c3eb2b523d747ca814502863c5c9eb8f3286df3fec1b3d5a900050cf627d843884eb18cc1d88cca842f05f4665836f06b205f4665821711b2333c64d929d18ca1bc4097826f0d5a192c13a8c4f0e8e1ec437c94fb1ad60e3c99880a7199909d664d864b02fa332c46c8ccf04ea35ac319964484eb05f466586d71936192c356893106b2085c35a88d9199e4a7463286f1025e09bc3b385ed18f2163c26d8d0308fa09d41858adf2afa147c3d687b110a61be49a294fb16be333210bcc9b02fa332c70f8ca90c5e3324325842d0c660dcc666417d8c1231e41ac828b125a0d9c66786c1076233346c48851109e216c3d5928f0f3e1f1c0be8c4f245a27043288653067a3194a9c93bf250646e40df80cb042d0cf61ac82812c7a17d491b8cc91a5e1a8c03d936b0bdd05f60be86f70c120ec41b38ccd1b12216c3e3884f251e21443fc87ab199e1b0463c835907920f3c9978f4b07b61944329865501960cf4140842e867b4db419e8cc8885f31940df8ccd199e31e4496892f04de55f41b48311029e10bc0bc8153197e56bc22a84ed195110be49781bf125a1d049ae94cf02ad05f630483b106ce33346c4885b0f8e213c94788510f561aac66786ed18f224b449783c9079e4cbc32886530caa10bc6329539277e1f9c0df82e901961d049ae843704de55f41b4831102fa3a5221bc35920f64db46648c0529820e3c101442f86b20c4cb1e8cc90cce53021e4c35907262ad46f543bb870e1a121b3c3670763326c31a8c8b199232d42ef88c910621f7c213844b252e08f21b3c22d06cd0ebe18586a886cf182411383ae86b30d9c6658307199a2efc31a8cc919162d042ef88831052206c1e483b10c8219441ac8cb487630c1c666863519920d9c6658bbf1682220c4198783047e40d435285f1085e0ec4174826904920944627835315f65314383929f28020eea217c307199a18d4664836719962efc5a0888310661e0c81a842e87930c1c666863519920d9c6658bbf1682220c4198783206a0f24217cde918f10f261b38307199a18d45a08cc919962efc43d83b105d20d9c1838ccd26c62efc31a823f206a2d04665824904a2313c1a9965d0e0e500431e83bb851e410a1d8c307199a18d4664836719962efc5a0888310661e0c81a826c86df18bc6644367860e18cc66643598d8e3d92183c36f06b20d9c664807b177e19341838ccb0d7651ac63286f106e90d9e1b7836712ea59fc1dc802a86cf0dbc18386db06ce332c4ba946b012a0ebe6278b4106ae127a1b3c359060e332c35d8bbf18ca1bc464d94fb0c9e4ea21accbbf06b20c1c665836706de0dee4ba824100550dbe66786ed060e332c35d8bbf06f60dbc664864d06e90dee5df86db06b20c1c665800b06cf0d9c66443598c9e326a183c6ab177e24b4497862f199219341ac8c4f00f6062435f817718f20dec66786ed0732029c70f8ca92b061cbc183933b0eb214fc41c437b95ea0d663178cc9177e2d0481a83590c9a3cd42d08c790726588467843598c5e40d45a08bbf1992193436d8ccf273e21443c8812f06b209bcad38c7886e703c4297436f99362efc66786b90dda1b6c355800b154e248c0af43019936192c2f98ccd119a0d646678ccb28c20c04553842d135a32a21b6ce1f1ded0d9e81a94c086b3333479a8ccf273e) (q (ReplayFast.packedGroup 6 0x323c29890850252314a0dec5311e4d04b611e80c1025a4e3c08e86b1034a0fc4958412d818204740c08105265204b4a0081bd19ee08f41d181a507ea05641029436837b5004aaf918104be03541d381a6825b0474994812d2abe097c11e80c1131206041d38224825b08f40de811d0302041499493910fae33dc0968c1f19fe149c0ec41bd8182047411e818126520df467b82250746096c43e8475037a2ed2096c14528760944094911b222a444c806812d2231131e112823c895303bc82b8f0517690a16082823d049a14b414292291fcd0f9687a9141027e46aa172c105018208f4126852d03024ca41fa8209050a4ffc4099229136a34a2139c0930ba907661d18f268303041411e82e50b4212a41c5853f04e60764263853f047a041499483e5025206041928f4489534ca45989329020a09cc263853f0b4216b411e8129163606042549437203112a60408b388303421488181a503c60604a0084a904e916b6ac493db01261f3c03f85068b434ca4082823d274a0f9409493871e8914fe1398a72898f08f413984ed023a041499484c7166229cc094908527b604ec049853e83b34ca49ed809303b21f3a29fc7cf001e4faa263c23d020a149c59d4273847a041413982e58a622cda139c63505ca10e41c6827285cb0b949948373071a1ac489d909504a90dce9ed94e106e50f969948b3086e7003c70a42e5a652041411e81291661041659e863302090b6e31d823e844b06941fa83e483b34f6c0ec800f211508162d0825f04c211d40088dde83e7351c15e4005800a08fc0f990ad217a42ec78090b5216e04b44ea41f384b203bc12881f282ff025411295a92c8d0436302804b021a08fa0a2ca0105b62a5a082c1050479050622c9341130904166438cb9020a4ca40bf8c4b04a208144c48065067e30949c780ab01b209849038145028243ea102c10901824ca4358820504be0984011802727b606941f882090dce504c8318726840b3e540a281411eba024c799417f990e32e408280c1265205fc10282e5200a11640b4825f06e609446254373990e1ac434d86e709350b963588f270a861b9c68e82511e2e0984a8982090349081664380ed13125004032938727220cfc612938f01560364130853f040a09441328d1d0a8642f2102d0c921961194862417f990e0414551817f197203049948c4b04a20dcc1028f171e3a0b9404a8225197a591c6b24205a65232e46258251020a08145dd887b006232da102c11d0b264d0a0bfc989280201949c392d9067e4e3c0548205001e05fc6e48c30898b26249c3850a820b04143198cb887df3e8c0a285a087cb16b47d1427784ee32da184d40126de0af214ec3ef1fbe48ba141c2bd007a351a082d32918960944304838d0d6218d465b887b17760ec42028f952a8e23e412640c1a652597c060810518962cf4141838d0cea127a141c0c10c6a041465b85df167a4ca46258251190e249c95c86eb0d3a597c342823f177609dc522864d0d9220a4419881b0f2a3e74328864304de025414e91b505d2118438384c52361041606081052cbe4ca41848b31166e0a0c11e43098c6a0304082965f265208f4263824d2bb611ac184823f0cce127c62280ef07c9199e12f81690d89131eb2f93290b6a131c0609329093e199a141c129089614c4141913d274a43ba362c25f04c2004405592b71e35131e33a95a904c221f4263469790d250d2342c38b1ff6486c34b81d114620f52262d125026a1a1403384c507f91a6e7c68f9484c7116422d802704c51a5e110934288d71ac4964921b06060d3a184c0ed00ca30c4102945e8183597c647965f0d2e11ac9948c53061232b42c986eb0d3e4d549948c31018208f2235d65f08d618d4668446bacbe09d434b846b0a52323a235d65f0d2e4ca462992b919b2327c34d864b0d5a11ac13a469b8c961ab413a8581071a08f4296889c88d72aac2c1889d11e20e146344309acbe32e4994965f0dd61a7c08292b919b2314c1848aab18a6139c11e811d0252272429390850b4616ac9f7824d29de330a184c4d3020a576c13a85a313621fdc40192f304790416082965f061250ecb2f8105191e0c2465692b919b21a6caed827508d6327a34dc1050d2f597c65c43098c6a1bac084869f26520c242834685a24a04d41ff41058dd6042434f9329020a141c31a8309aa36262469d823c820b0c24082965f26521a14001825116751a16312809504be004401190fc8ceb56a443e83f686130c2408292b9197a19d413a8b4909a618d46498cd51f324f7ca6d467586124ae427395db14e90c2608286eb061219d4342823d0a4e04a424f951122691a16aed852114e519d618495db15461486085823c8613139c70f83090c6a321c65b8429196e1bb471c864b192d0c2613a85210b464982082c6850212597c99486351896314c6228c5108960c24624867509a6148c214858709d604143fe43098c6a1bac34f932926aa141c184951b131234ea342d2b92652315a33ad65f2652312c54b8c532bb609d4333c635188a314456b8c468c77500401e810c8bd34ca4319830317c60ec4a008fa28bbb11642e3cf451fce145c7eb41a9841606a42ee85c700623d1c2f480492ad117a62a4965b28061a8c9cd45dd8b8e3d1c802838b041658dc0d485490ed611fa2e6ce651ada0e5c6d645c78352) (ReplayFast.packedGroup 6 0x7b60428ca92b62387c12585f30c9651fc2418c071c064a74004408586da01641b68537010a01ec12585f303da2dd4395800917fe33f41cc81670e3507b61b6842914be1a3429b86e310a220ac2fd822f010a216c3e388591042387c0f6884f0f3e1eac26a8691042601ec1258c0f071e343c7aa8253046e0eb47688d58846f01ec1cc83cf0b4a270c96d85a72baa4b9c32881db05d208dc83d8165130d0eb671e929d1ac1094e03d8a5f0a6e1b8c428885b0f8e2164410884f0f3e13543418253072b31745db816719310db664a8395010a092c2f98b75001230041b6929d1bc90e5670f8686810b02140c48c71031211146394089a3de0f8c93f408583120214a99807b04962fc46d58d970c9616041ca8da902ce34fc3788088872b1bbc04281891b56365c2c0864b2a66022651585452a1d02160428089020f34d403d4085811201ec1258107010a3d1c5ef4085820e021437883951a3a2d9c50f88510a8a1b8a1cac6f1010a192c35f93610499041e042864b020e1bc41d6824c828f14cc0948d22820f310463280850b02192c03d80890312092c0a3810700f6029c5f2410798ca165c36d838f06ba08f408381291d7a3a0a0a3d4c9109e200c03d947f083608f40f59577028e04249d18f4717c10216044848709563174a58884f0f3e21442ef86bb00f605dc12580851e8e2f3a042c7ab0d560e54941961123725594580914509ae4ef40424487890e12ae7118d0f1ab20e5449f8a40890f022403d80a71aba344471889a90479111635e85248113387c03d824b0112192c340842d090e1bbc2228bb902ce329a222c64b0d0210b422244879c3e559c38c4445aa964e6462f4089849602243718851109e216442d879f10421f1c2228487049a552c64a8c4718ba094c3328849193d121e222824b1da22eda222cca301121b8c427928f049a311ca918c9687c7053c237851a86db192c03d824b0d5652c4a3f94c110a2216c429842d045e1eac3e3836d1842346c1c78f551ad2059c8298e4a873f0e3c0b38d990b3e0f8c3528a9284a71eac1ca91b90b624a0c0f6825307b50dd632881db05d241ec0b2c38f0b22121c335816485ab14ac9a288591042168c344884f100654ac43782d3246222a45a884450955092e1ba824b0b422abc1ba82d504960e7c2d485ad1c7a16042db8851139e34d46c145b7a99239a22d6c0a705a916a61cf82d506ea092c0538e7e873f0dd416a824b0c9a1aac1cf8ca32962214442989cf18da218c8298cc6873f0dd412585a886eb0dd4031828b0be608fa1bac3750d721bb4326928686eb1ae436f884f251e193437693a906ea09342c08c5d0b7216dc9f843758d721bb432683750c9a0b54126839f10c634121cfc39f1ded0b5612589eb13f1092e126864d24ca1b8c428885b10561eac3e3824b0b5a387c2c082d5014e34d462e8c9f283639bc623823d0daa489a16ac2d51d9d16b693286e310a2273c125864d2a861bbc33f85ad18c60e2464c88c71446329a2d6c2d504961644733424b8c9a53ec12545a18b4208bc0bb805c8b4319343c4858304990ece1d989ee8a7f4d1c1fe44c9801a5892263c3b30f1d12f690888b689532bc46cf81e71c650fee18189fd24350fd65848c6a87cb08bc6a2427f804e17c413f82da87b30c0c18d4373a9ea090a172d21b065e4f9216dc6432c56191a07cd40101f24ada142c867192108163d4823c837703cc11e8ae903c62a6a0dacb6d1506079c5d14181801e008c9dc417fa44a49141ec919682b3177c45a412d85c219f2082c5bf11ee43c411984ec81df572c3658e6a8183086cb2640058c6618d40608105025a056411e81b526520014612940101de04a480c8989271e44ec55e913e81832b1431a80c1020a04b411e81b526520014612940103020b6c5f180ef02520944886911b206a179412d89b902fe57cc5a78bb081df0014a0082db17c60414096823d036a4ca4612818101de016c8869387064a477c28b83e4800b18d400241b58a5a09d2002c159087205640968105265200140da8a4d0e4609842ee80c102b206049488a2f098d06d64bf813a800b05640c0810501824ca435881b527de4e9409c93db01260dcca708c2f0046003c012820501320e8c12f8459000906d6082812d02b22934994823d036a08fc517829d19ee42947a241b5847a04140968159149a060499485e909523e0a0acc9ad03764e440dd815900961814517843c82b303043738635265204b40dd823d17361dac358885d0a0e33cc35381a5258e056487c828508fe06d46414285a58e43e460141bb847a0fd40dd876b26520b94283958905090b9699493a50ed606ec142c12d020a4ca412692290a5a45040948a9703c646ac172828487eb06ec096876b020a262411e824d245214b47f3437d8b7a1702139d0350b7e078c12c41bb8302041406093290d621b343d394b32a6213241f486250376069c4c480c10f4e0fa408293290d9a13240c094b30c4a1ac4a9881bb034e4e1c28386a30c0e2dd20ddc4bd0c4606ea112c1a5047904b6060812d0b261ac4a4f412d825a06f63588e00825b0304994812d2716024c13985d90dfe19ec1fd412d8c660414994812d00b61d3422d82632682116427480ad00264d6c11e811d15aa06f482b8144840b0474a1d823d037a323a096c11d020a4ca4096943b047a))) (q (ReplayFast.packedGroup 6 0xb4034806d00de24cc04f86b30bce08ec11c83a109c224349ce893d06d61b541d740a180d601bc86b409d8fc2028448f402d805a026404e939f021e24f204ec099018a1afc04e40c5805a0312087c8cd1221031636f8098813b00b448880990312253431794b1126d00b64888851005a027406293ad12661e44035806f11de193444f82a0818b24cc48f87e112360286038806b0c964eba04ec85101421ad4428880b00da01c44d6810f006a2334499809d280a03144ad896711da3192087c099031224ca050c80b013d027604c838b11de193449e809d1ded00b6050802d021e0b2c428880b0d6623842ba806d00e222ac494410f8bce026436d81870d662384036806b00de0f0c0c68419021e0b6c2b3901e821f063404c86db030e0f0cb3f86b311c218f412d862f036e043c8cc856702f5043e036806b204e043c817418d81321b6c0c383c30bce59fc320808b205246641c2867915e5061eb3f800a8143243442880a10d6600c446680c5813221443d580f30de2202c3af88530d5601b4038806b00de24f447689290b6622dc2c1818b06d2076c1c993e511de057c48d409f80da01c404f40a18f5601b403789090806243204fc91f237a24a204dc11d0d6a031204cc0991222026c47788dd05fe01b4035806f05de028404f829f0dee062c3b187c52629028617f893903ce09d40508233006224ca050c2ef05fe01ac037829b05f6027e3c987c32629026e0c388b70136063404c806d00e201ac4948911049a24940f384d71011026e0c6818701360276494857d116d026e49c809b0d9a01a404e85930a92418204ec06d00e2027c3ae9305013a0634494409f855a061c036806b116e062c11b81e1113502768de856309ae265a04dc09b030e236c04c896d031a26ec036807100d626cc26b880903c222ba04dc93904a609d4018818d125224e417f818d13161ac448d8363056626ac2be828b0136027404f80a100da01ac356864b038e0db416f876505a2062c38081e10b26226a1b1c06d00e2135c04c806b1012244417dc1e104790b461c38958856702644b54253830e22dc04c818d00da01c40358253137625b40f3880909ae26ca129c18d00da01c415692110eba4c144768928831b063449e8939030e026400088b7122209d490881e70ec61f1491c41c780e201ac325842d05661fa4308418d855a06341b186ed127201b403782d10b0648443ae8765251e4e049ce82fb06da094c0e3896084a7063416882cb04a50db63568cf4838f1bb435892ab253a3c8c49b86c106da1a941899237038e194437c922d0c9625321b6c28106d90bee358895505024aac94e89370d820bec352836da72a43442b3839328f6191217dd2371daa19442b2922d29d62502168c2d1030e231416588d7031a01c494e893705f62302168c18705a206321b1c187070e0ab412982d1917a0b4446587b10899094e036806f24221d743b29381104a4e744ac8ac91121063604c89110dda24e40c38253070e0b2c1b1898d137e192c46985890d5a01b4038806b10221be43f487650932063420d842d02124e8c65443638b1a1c9a129c6ed1272061c12988bd18ca00c44b089530c662554a43893684a701b4037939d0f5e1d8c3d6882312720d8c319891504a6246a1b1c1870132244425e8933069300c412642ff830e22da168c187013201b403788bd273a22fa156c0991221061e49c809900e20ab416882ff0692061c4db88ff130e193c69a899b06c625ca0c3c2ff05a209d42bb8d350dde01b403888ef1236247c327818686930bfc1c4933085ff244456282d100da01bc486893d273a0e5c3d587bf07b654e417f82ef120a07ac44342ff91d64c8444242d196be0b447a38e1f123e24a403680710dde46f4356880f2a4e246a168c63512650ab6a8b8099122223bc0358031126618cc49b85df0bf22372129d5bb126d026604c8939000a152448f86b104a6380445b4253846e1d843fd823d0e7a249211bc58700da01ac1b64187a54646f204cc237013224e4494806d047a249448a84d70b364afc406880505a218cc49b409984a624e411e86b10132139c70f85b304ea22dc036806b03c6042c0c387610ff626c4492409981320e14791891e82db0944096c4ed0479026615686b1000a1ba437285b300da01ac04c816d069204b481084e30d4646642b4943d0c8219e41fe412d80660bfc391812c869301ac037904e82db50dc8c3853f012d02662d9806d00d601bc04c904f2926457a04cc5b30f1a026405d83b50d2600ca04cc78d00da01ac04c960106921a4c0b6803320421dec100409980da01ac30f929f09c600440b6809920410ab631a86b10b6600141c58303275a1ba4319921b1ff60fec19281d11462515c1ea82ad0e0e11dc47442ad80da01ac43482ad02da4082129c23704a624e21b6c5210319094e35885b3116e160c036806b00de08f40f1818b0eba4e04aa7890d06d60c344668908846f09d44e3421383d64f7201bc07b010a1ad42cb92a70426192c125807b010a08dc6038427006e029c61942378426092c0428581046e1a1c5e64237831217cc11b8d4f16ea2fac4e18c0a846f01ec2f9823704a600242d78c0a84a7160434342378be62dd2109c24b176e01ec7a3808483db1a8c26f84db09ba09fc23384470051021670f8085195207b46e982131c45) (q (ReplayFast.packedGroup 6 0x4bac40f87db24fa106c20b40a180aa18d401580312a020e4c05080c3021a2c645898af1160a130c2948a48821b00c402a8635005654041c980a1018605c43178cd7021a079c0be41719b3e37046e588551b5e130c524410d8062015431a802b07260284061862f19ae0f740be8cbb0f8a20843de928f0e1614a46a48e3e818736447028ae11c22321c0f395a2814308b4017c63500aa0d5c018862f264e028431a802b19ae0154017912500ce4d649578135070e05c433e81f50fa2000c1288b6d0cb605fa017c0a1005618d4317803100060be401780c3071e083c09840c3806200ac31a862f0142000c17c802f19f601540da93410186083432d91968187196c92b402f8006335c128802f1a12344c2618fb4814318bc2f5825f0c6a01541ab802b0006335c045c0a1168d015601886b307160c0c12080550c6a18bc0d180c30cfa022c380859904d2154c5cd829d0219022e18180c30cfa090431a8055006207d4045810d8ca20e2c20285532a5e3604142408b8482179c01881a300aa1acc1c587010b323cac8dd827f175e02a4055810d0116181421a8be316ca3b9435493e50672486a086c3030186198433e40c3860619dc1d2803121f2486c33b808b00aa00c435990f927ca0ce41978cdd2709022e31a8629018648bc045824100620a049c2934711a9034e1ad885e818718d41ad8241011618f417081a300aa3fec90d909d03a2146c1ea408b8062093402a824106060e2c1eb828b17b60ae4a00862f076218d40d18605240a0c6c5e8910b01864d1c1c9867d01164ed4328846f21d20c2c0698b37188a321c6c0810d19ae38441288328821b3c7c4548cc681a719445d68e610c1a064c16180511cba06fc0e483cf0b3a331a02ac6690d660e2c0698a31048246ec02a8bdb07f6289411d82390c0602a427082cb01160f5423e81aa80ab04340ca93ad0c6a486c06980310cc201545cc41958cd20e2c06993ad00620fac1b58353066e101408e949504790436018922f12fe043490d922f0cd21acc1c5870101a628c412091bb0bce0b2c9f4938507aa0c742b2823b035504361c586b3006248bc4bf86690f0d034e1c5866907b24f947fd93ad060600c41b1835301e2152c202811d258e082487c867d0c5e0654a21863d06f6034c5f1810d2a5e07621bdd2bb12263c1c2b9436b8c6a0d6a1b1c6350c510c765f1958b082d090646686b325920c0c12085e729a618d450e840c84830c0ca2e421d9e8e01a20dcd303188504c670f8b3717222e5c5c48cfb0cb64f12072c43501c902c60588b1a80d3179c4ba81b92cfe01a41dc860680d3179c32f81b92cfe0c744668069135a468c4ba86b3282e4a7c01193c9289604c422a955c82630fb41f481310a0208120dcc069037208b42f18975282e50ac22a41b980d2468c20c89750bce181c39d93cf29ee11fa034c9750bce01a40dc860680d3468c20c8fc100d106e6120959f00d3102c4ba85e700d259fc0dc8607043a4a7ca0b41b9806218d420580692cfe25d4317945903725174525877283731c8caaf828880d300c4116865f0c6a0d5c4ba862f012a000c8d193630372335c0788068837318d4018837b01e225d43178031045a02548d193630cbe1b6c1ab800324b2498c30781b8865b18bc46f832d047e0174a48839307820b7c42d87c710a20d8c646836b1b3a555c5c2436b85be21443fc843719550d8e41582032c7617fc0a88b370bca2cec77a8b38865b2f045dc8bbb088a2eda183d3911312181a17fc2df10a21aac3f38ef70dde331a17dc3a90f6e0a3a16fc22d0dbe1af49cf8cbc82eb08fc02e402d805a05d2027c02d009d0b460169570856700b4a0e42ad805a253a150c02d0e390a7e0168744853700b43a04291805a4f32147c02d0e850a0e016872084a700b43bc4237805a4d220e4c02d0f39065e016934a82c305842f98b75166e08cc0cb8253280905860cb86b502c207242f98b750e02094c398823682c305841178197280a08dc2f98b7504a7164c35a86db19262ed41c789d925562a7463792f514c2243a11bc64d2439065e64287b3190505862f9812f0ece197410e8a2f047e090c155827d054a011ca02867d2c961e64851966d0d320584a7783a303aa065c75b40b7816e0972101c4a72899071e0e3846a83fb500414141c78dd200120dbc005065906363748fd6830f0edc3d3417b8a9200120a1c301293104ce0fe8faa824f067414782912381043ea00838b01da4e4415e40c596a62eac5ca8ba1025237c42d186911c8d02861288c54813f192c217409d8502049c9ca40998d5e04ca044d0d105020e4c1ef951480df32845568081178901b67b881431e9101ae224844f190d01a6b3b9258805b026401688510dbe1af4492402d811201b403486b50f221d7c04c806b00de23bc016839b006224cc3268203054100b6477802d01320c1c12584bd013a24ca044c06d00d2202c3af802d07ae02643368217097a059c4928089125102761c4820e80e30b2c9da406980d2246a036c7ab005a01b4037890d273a58441b4893d12120e4ca2d40698fc21e4404c86ab00e201ac037809d123e1614034809f0056241c327829f092e1f9c17484bf0dda51744e5409f8f2208bc05088ee80d301a404c802b126501a6062880b0f5600b4034806f1266242404f928309462432062c80b0f56) (ReplayFast.packedGroup 6 0x1f1c9d583e107262ad45de82ef167d061e5528cc503ce061c0af82df10b658c43e38ac7198d061e0bf9631198d057e0a480f700f634920a4c1e30292061c66282df021a331c37688532c0a2a945de815f1931078e02a8cc1030e331408681491b8e326432582fe830f07940a48aa5047a09340f1824d06a6061caa2919f03db0c947dc41e582920024002854906a6061c0ff811d20063c6c02d8989271e2ea20eec65109e1052e21685fd03b905260a48cc500f63304b028c4d0062093402a8bbd021a331c3768aa51932057c42986e104790526002851f029615245528c4d047a329c6598a370e7a04a440087550291052e659814b158a331a0ecc6351981052e002851f04ea2a94626823d03c62b24094881f0ea2052a0e9c2331bd1072606e8700832b0e7418687ad0f62214c3d18879268a0cac72d4185a73e216c3e382672baa25f20bed46f15d905861df8300824b38a4615864d1821042e02e8ed1047d03de18f807b18f603dc0ce8175063e01740928ed1021601ec0be8cb72bba079463341258cbe0004a0282ab14b217ba07bc0f7063e01ec66a410b863e03dc03d8cd515ea334207bc0f707321afc36f83cf2942213c42d879f0f8e0f6c16384b1073205540df80cb0cae1eec41f829f055a014419340f78db6182431b40dd82c203dc06e806502c103de07b81250cf903de0e4819502c2049437d86b30dfa1ac435a9391280203dc15e9617030a042a0e4c32502c106560e48161032a036409286b30dfa1ac418488df06bd06560e986b5001206540ec8fdb1dda3a1412641d982c2037425b84ce83a7058437d938f0bad072633b81c903ea3b720e4c0091dc21acc35a845f08723b6a0dcc4650011061635a811c82c31ac435a81610d621ad472241258cf21acc35886370d2a04948b041618aa23a7a092c67b0c5603b435980090d6a3a7474b845f14c5042e0888eb481ab0e5c3ac408982162d72004c0090c66323c0b081d3166e02240e4860918de002431a800526860e2c1818bdb03fa515c29a4089966e002431a8519191a0f5c0e48185190e035404485a303b2085c37f838714c2049464140d5990e147c0048635191a177c1eb81c90112168c0ec8217071e15241d18b611909022600486350a3232341eb86c1039206140dc8c4501122984753872e8113245c00486b125562ad418992d103e20efc9ca811701aa271454e8089049906e600486350a3232341eb81c903720c7c128839903560ca462d830b03e20bf41dd41d980121ac42d185ab042e59b464441d3801218d464685df030a002431a8c8d045e074c75393c283a30c4c04441c9801218d40c281d3191a2cdc0ac8bb483732b14004418582c206145da857500121ac49539148836b1bdca2484ef202621d413288271d7d06ae2ef839d061a1b04128872906521e843d29565106a144c30b41858aea002431a8c8d0bbe2cdc0d594b90e4e31bc1c495ed0bf2061454e41ab83562cdc0048635191a06d41eb8a61093906d662280090aea1ac46378701071a2a7456e858715f232120d5cb37001206ac31a8c8c835715d400488831df220a43cf872918de52e462d41638dd2472a0b0c0090c6a46fa064c0c923a9045e046808f156a0c4c67c93952c9e058c51c4009835632345ba8c91022e062421080090d6a0dbc7488c83190a074c4958c86822f06ac64881170d560b7c42981d302c21c947538c8c82c32b740b08c90822f32440d58161036a0b7c4288c8d16ea074c08b82c903722ffc5b38c06837332440b38553257a0d7c9fa4117992206ac64681b902c206d416f884f251e21440e98bb5071e154ca128c8714fa07b408b898f049a54145b3840f2c6a1caa0dccc910356058416f8853191a1aac0e98e1f1d4e1c920b0c161191906d6646824b02c3058411e41ab835600bc5da41ab992205fc005828b02fe00c46498add11ea3bda004cc8d001200dc1cd807a833b0214ac641958a7633a2042c08502e300c45ba40858daa065404281710d9a3bf40ce86d5021a1adc34e824d26be05fc1378cc118a231ec36e866510b6319c3e392f7158e2aa20cec17f0daa1adc34e86dd10a2214c405819d0d3a32dc32f9272833b04347178d2b1b7a414c9af85c904de3b443328c6483271a743508192832b387c3668caf0d9a32ec12686d319ae0654650419b8bbe1a2a0cacbd91921064e868870f246d05fe017806882e31b340784127833a049c1469054821b1f5402a810c82631bbca3c410d80d21f52061cf690b8900be01780550186091c165963d15b2424c7688663240a02a40f740c3805e015401880c312ea197ca0b82a504fa51744bf82b08187068c31a80c300aa0d245568c7f18d6336c0f387371975030e02a81a3069218bc0618d8910b61f1c42c8821109e4a3c0868c7118de32040cd8688821b0434649960f153904362a0810d1baa583c651410d955e52fc55140c398ba316454c8d0d18b502860dc8b34805f18d43178031005600bc050838f041e002c3348a4b026203c42a586d5078e2fdca0a825d01863e8c33c896319221acc67b949b0c024b8c1978f2481874d6420b40a1805e0284a2d86350056336c01880550c6a00ac3178cd702fa18d401580550062030c2548d9f1c4a1cdc24a8d5e818718d4015810d01863242086c02b0c6a32ea061c6350c5e00ac66b85290b46))))) (q (q (q (ReplayFast.packedGroup 6 0x5e606e86a882cb586c54c4155a2f6450c2ad9176828f1ddc09b84df0a11049607b812500560e9c07b862f0056179c092802f267e3f5436d80310012152c183835b1329049607b86db00120494034862f0bce00ac99f8fd5028e250c42193cf043e394c16d41478c0a4cfc2f393a305b64f3c01e814706b621aa0a3c6770f324e12092c02f01ed03e6a00886a81ef03dc00481250db603e421c81470a7610a40c2414781f2312406e86db001203dc0a380f9087204941ae819d02ca00dc03d8399094e490c1cd83cc828f03e407b819d2bca1b8c4288cb129a2328a07cc0dd01ee00dc03d80f904ae58ea07cc00901ee051c07c939f10b61f1c427928f10a21bb42738165006e16d403d8177031205e462389c3073248b4258823d176e24642a3906f02aa0f6c72182d10306162a0c4c00901ee051c07c939f10a220ac427879f251e1eac0b2807b11921a3c0c4800710c60f2411e8c4107324c4c630414781ba03dc0b2803700f6095c0ca807b0c9a192c166860b1a6a2f740a38c0e832b037407b80370002001c03d8165001206241cd823d18ba311c0a38c968313109c2bd868081f30374af280f701f200dc03d8257000e1bbc5f4848c81f3049407b807b006e218c1e686db06ba05942ca95e5058225744d382e9225603e48e493911f5903e61178fad28022afc71a94cb071e03e20c2c35d2cc5059607b8009024a05e45e4953302c905e606e80f700f6095c01b41658dba2fb4428882b18e2109c94c85fe81ef049463d8c51196e08f40a38c6701ba04940b2936501ed05960ce8cd5047a31440048f09033a05e442887f902ca32ac5e08437193905960928c7b01ba049407b80091e1206740bc885b0f8e213c94788510ff2575491692db05d219440ed81eb20f605940038cab0ee2095c30c4179a68a350a0a4c4db0b1e017412284d8824b00240c48c51024a237c086818919aa4e7c42887f901ba0e2cb3680070312276464e95631955049606e810d19aa4e7c427928f10a21fe43d58935049a15040928aa911be0e2c1818673000e4eb43808cab193a4a242128f6f02f221141108c66824b03741c689ad139a32ac00395631939032e1cc82d91ab633c2003c12518ee032c562800681970524065823d000e00140c2854d198e313413a8cb30e9234d46314185800e06f40a4415790d60022065c0070c6a032c0048cc11932109cadd88310ffe055c4718ca725ca32ca0abc0091982032c003815719322be41268ad71965055e63b8125824a07640034125800e2b146638149167e04940ab8c63030a545c5de418583a61dfc611415781ba0e6c0a4412581ba001c5628cc70dda05243198cc3024a2ef49538f470aea326421d8ca6824b001c59f8ac5198e1bb46b58158819756ac00340a3822e4b4202cc5430011001e0a48007198e067410e8cc11912331402c86bb0dbe214441595bb193101660a48007198e33140ce80590292001c663819d043a3302003ccc502921c0c00380a3001634940658d75024a39cc3968b9c824b331405181f1000e0524381800b019634946ba830d1b6a0e64097826f032a0d92065c0dd03e2028c0a48703198a001c0058db51a4a0e641cd8e6d238a396a051c0dd198a001c0a4803704ae2ef466281f1000e028c6268c77167e0bbc11981dd0309028e06e8cc5000e052401b839b18c501660538cc2800f331416f885b0f8e213c9478857106a21443d5831f0d7207c40a4817700b204940518bf311fa2f84b1893bf13464fc40df82c7019612c410b8291272e1d5c003821902ae0c82051ccc505be0524381800b1982028c42886ed11c641ba092c0dd0292028c02c8cc505be214438186ed0d560e6c70f800b024a1f9a051c20f03e231dc02c8bbd198a05240f280a705be216c3e3884f251e215c41a88510f560c7c35c81770c9a318c661823d184658c49df89a327e2194ca6081e9014606fc175821683cb1c0c0f28cc0841f03749b2814880b3037402c8f3f0291016606e802f198a0b7c0f88149041e095c11c8db51a8231cc6d98059073d08e6107802f18c609fc0a4838f198a1ae414086f51569085e1cb957d06d21a3c188830f02ae1d6c9ae883f04a60a6c32b80530c2d083e0178cc505be213c94788510f5620ac0f88cc118ee329c1cb8481294a32620f8ccc503e2083c0c4897905be214441581491e8e329cab58c98841f33140f881491986029c65382790f6632620f8ccc1198a04340f2c00b029107769cf88510f56408c0ee874683c7109c0044149829208f20c3c85b0f8e21443d59539277e4b34abe4149829200220afc0dd255505260a48cc50a8e057c660805d1b8e326411786f323c5057e018815e82df3c9ca0092d900ca0c946188271001e02a46e4414982be05245528c7703c232cc0c3854902dd061e659814918ee2a940f0818702df329c0b794d70e79061e0c3815f182a32cc298814918ee2a940f08593098a4b54b1b8409031a112cad54187996614c40a48c77154a07840af8c4d0252061c2a48d15226a1b9c0db4187994e28dca5b873c82df329c51b853d0299057e0af8ac503fe00240a4820b02be2a940c3824d03ce150c96a940125b24e1c032800f015205bc13886e90225061e0a48c7682bf052463b824d198a2a940f3818718c6078c0af8c4d02fe331c91495ee83c70b7ca35885b198e) (ReplayFast.packedGroup 6 0xe3c02e409d848e099c155805c809f18bc098804f049a18bc01b809d0b4632da04ec19d0c5e0272027c62f05be17b436b817909a204c40ce8e1f006e29940a18859104221443fc86090ece15a49ca8acb0cba09342e184bf245e550c0278e571c761224275404f90b220842e285c3019a213c401928f006e1ae4a06932f05a653cc32b85cd107e013c28e414390a2202c01b80070e9637dc2ae41318bda1b5c0bc84d105be214440580371a06001ca8c876711b211bc086c74b0ab9042e1ad8712813b00dc66a409981322d240bf809c81330274017809d0e061b6c005810b013216d45c18a7114f2193c77b410ba73e214404c86ed0d56123c58d409d806e2d0a04cc24d006e122a031c17f034500de04c803700c6042c02e406385be214441580630c960272083d4990b1e37d40e68142813b08bc098407ba746001a031c06301320274083810d070e042c03d940502c236846cb8d9b10822ad20b0c2c90219042e0858062821b018c04c8f4700c60264083809d18e24eb462e800700f60b7c428880b1946325c54f8dc70abd041e04e810d18e1027604e80630132328c1168f4700f5027604c939f109e216c94787c7013a041c0cf824c820f091c54f95d10479027662e80630132041c55a839329420f3c328907b0cda02740038fc72add02761898eff10c6295404e40638132018c01bc037048e01ea031c09902fa091c0318187045e325437982df10a21aac32582f480c705f416f88511056061c117819d01320b6c1238ca305be21440318187045e20ac0be82db18e2213c94787ab02c231741e482030bf5058604c85f3070e0c4c55a939504ce05820bec2df10a220ac0c3822f00c605f416d8c71030e08bc16f8851105605f416d819d1946061c0be81bf030e08bc16f8851105605f416d809910b6072c18980f305da2a7a0e5c2df10b61f1c1268c5d2c1e2a7a0dfc2df10a220ac11782db013206fc126853705be216c3e38c5d17964efc4d1953906ea001a0dfc099071e0b7c428882b05b60a2c1b0831301e614541ca417d85be21440c3822f02f9061e04c805d048e061a0cfd4bf192d061e0c3819d013201740cf82df10a61aac0039675037e328c35582df10a659d462e8063192a03cc6388537179506fe04c80a300b9061e04c805d071e095a0becc950de62d9c6544063801202641c582df10a21fe44158063045e07242ba84a70bf605f4346862082fb20ac2ff812b8c963252085cf47013325e404c40c38ad6001a053c455000d026608581bf045a58ec04c80a7047a05f40618bb318e204ac63e417d99462f1c66c812b83c65492061c0c3025617cc00480f70a8e109c16f947f253621444278c690f564a3c1e4412b81862edc48c8c5d193e0e5ca5894c12a4a1274b1894a1079e08d411881df03d212c432a8009030e0a4420f831105410266b1d80c3013231c462e8ca3072e0b8459c4099839602640958c7281331bb406186ab02fa1efc3e087c70fce214c04c82df18be0b6462441cb9962111465e417d837e05f477b8585177106fe2f980f682fb030c16f8ef710a2213c2c2882b251e317c48e93f1277e268cb1884b105e20bac0df828f001220fcadd865682931aac3f38ef71d11042e03d82df10a220ac02e822f0216192c098c1e30bfd042e03d805d045e1bcc16f8851105617ccb1d941b176e327c83786d71b8e20646fd40c38262092c061824d1c3e16042bb8583000e218c54540c38be604c401b824b0292030c0e5864b05be2164410810b02fa30643058ac9181d072e09881490c96092c60940c38292192c098824b182605242f9860b02920be40038131006e0b7c42d87c710b220843a9831f06c22fb42a292e1127e556c0f58213019e0b14061953b0396167417d42f9826200dc2f994911caa2fb489c860a829304c401b82df10a2092c3558ef70fce1e24377822f000e01741e0949113fe30dc89c8bfc8263085c2f9810b05f204c42f981488263001c180807b05be21443558a872c7604c2180c2f900f619342f981491b8e0bfa17cc2f90c9a01ec02e822f05be214437986ab05e90be603d805d045e1bcc16f88510be6306c54682f929a227dc5458947181d0be6606954285eb37ec3f342e1a73e216c3e39557176d0b6e32588b885b30e6416c800705b61eb443a908d0ab24cba16dc6bf12450b6635f8923073215d43d68875211a1d1c898814f04de19442b686a30c850a6614c818e85af469c93842d18a460022166c31302ce4e5408b8007029e386c99687bf0f7a202c9479371106d0b2e26a857f09090b1e1c681c885831b9437480bb0cf618cc0438706857f4954928855b22cd0ae631a8438856333dc00440f581ea176a10ec21d00150ab6a4880068003000400340dd81ba434a14fc0dd2b390a7606e92a68537037424d428d81ba0d0a142c0dd096909fe06e834a83af03740eb408781ba021a13ec0dd1b4509e606e894a84eb03749c1426981ba1872133c0dd2cd9095e06e89cc84a703747e5424781ba095a120c0dd068908ee06e95928473037415f422981ba0b5a05ac0dd0169039e06e80e68443037430f403381ba00ca10fc0dd2a25086606e9412842f03741cd420f81ba537a0f8c0dd20ed079606e92c883bb037447041d981ba4cda0dec0dd0451065606e904a831303741f9418581ba0bd20c1c0dd2581)) (q (ReplayFast.packedGroup 6 0x91c0b38811105e01c4015417f80aa0604017930b019a099c0bf824d0512091c0be83970dda07bc0b3808d10c2205416f9612851300bc01580cd0dda07bc1c3929d02be085ca0282d90aea28d416985df07c9099e133824d02ff05fc100426784ae01540c0802f261603340f78267048e0e1c0b3817d072e20520bfc58104ae01540c0802f261600ac06686ed03de2d9c0bf42579e8603320bfc17f102907be12b81ee84fb4c5404142578402192c017802a8497092c170802a849701a4005808c845f01540f7c08f0c9e08020eac5a30459064e034800a82ff21cc1c98397245a05f455a817482cf08042c4808c810b16041264069958a021446c80690c6d04be6388c9f188e3be45db4117847e082c4c48f7909fa3d82042d58d0daa064c042410ba32e1ba48d2410796862f04ac08c7a81df08fc96f898901471ea42df8f788117060c1b94085958a08040bf88d905b200ac985864b0116044402a8085010605d40be81810de22c2a045c02b0c96236416c85df02e209340be8581147d02160b88e1f1e8e092a038c8c90011017e09782d880bb02141408ed1014604bc16c838701163bfc1df8313070201c40a7802b0bbe017470d92d1060a3b9c117805f0c8a11bc23d800704ae0aac2b088ad1019017602e83871e460174768828101163bfc08b8491062601c41c383bd077e0154a8540a3810a0e4c02a808b1dfe0c4c038802b0c96072c0df812503d2168c51382cd033d022e140812f05b201541ab95a901150176085849500563b4417081d5010a0154140812f05b2042c24a8387056a0ba477e8e1f0726041c02e8167014501760158efd1c3e10ec02e40a3850204bc16c810b092a00ac2ef8387056a0bf415d80850726015405183d31dfa0c2c18980ef0199042e768810a83cb130c004410b8502021401781d500560b8408541d58dda0332085c12f05b200ac11785df1c3e0b4c6a24107a552072a077c00705560a24077882c80bb32a4639903700b9022e0458002810b0a040428107070e057c01882b5021621a49fc410b870e0c62083c08505022a12042c38704ce001ca02803100aa021405e83bf03aa0d5c08382bd08720afa083c38704ce085c018847f145e28d2042c085070e085c518805501a502160188387078a0214a128ee6810b1d3ca02808481a70e1c1338217006207bc4348a3480ab034c181805527ca0d3c0f24055820e0c0c33e80551099041e06991bb0996133426383030716034c13e84cd230a132c1ad8ffb1176486a069c09f07161554078840501a60a3c08e8f2681a70e2c04f80f10aaa10140e4805528820af47e7409fa75a3d1c06989d9020e23340038055013e00aa069c38b280a0e2c181805501a619f431b862303920e2c0fe800906b6526c27d886a81a70c0c06980e10215034e181862905ca0bac06981dc85d74df49a384ce85cb015441d409f8d5a0334100808d02fa027c11642e18c96080213dc52f0011041e0ee805511f652641d5827b27ca041c96381cd07cd00ae0158cd2811700ac045406f805601ba077c02b01dd0b7e01583f480af00ac02b42db805612ba16cc02b19ad0446015811085ab00ac52942d3805640e2164c02b1add0af60158b5a855700ac72e42a580564f2a150c02b1b090a460158c38851f00acb0b42898056538a135c02b2a39095e0159520849700aca804249805624ea116c02b1975084e0158c16840300ac65041e9805638920e5c02b1b3d06fe0158e32833f00ac578419d80562c4a0c3c02b152906060158c7e82fb00ac6354175805631520b0c02b195d05260158c34828700ac5fd4131805630fa092c02b1c7d04360158e6a81f300ac74040f780563962079c02b1acd03360158cda813b00ac56840998056309a047c02b178902360158aac810700ac5a3407d80562db202ec02b15f9013e26d8006806f0c4c0bc402b80561b6c027800b006d013e11681248033096c12f95a9003100ae0158037806e19c2015c02f02ea00ac0bf80370062362442c882106b200242a0804f178e2edca5492ea809f049401b800902fe00c46c488591042213c401885106b253ec027805d1dee193c64f8c951502377202ec03106b200242a0817f006e362442c882100ba001c16a859f25d6325a02ec6b90dda00c41ac94f7279e4db4328952b1bba4d9c551404f8a82328c557864f0106375417f81491962186c6404037806e18bc07b4037809e0c4c36b8a43006e18bc097865d0ece091c04e80f900b900de0278315062617b401b812f05121c8c10040378c5e013c086812f019a1d9c32e82df10ae1e0436b8099006e02340e481310492023c07c80f300f903e651782a50f3219f2047c591041502363b3865d009e1b5c2f683311d7501f609780cd0ece01f40278317062a017415e808d011e114c5b2841108f2133c07c8008806f0b7c42b87810dae02640988249006e03ce174826a806f013c31786d7021a00dc0988331025e03340e481fd01e62e047b041318ece19742f68eba821b1d9c32e8303245e3e2487c82e4809f013c36b862f021a290c11f821700b9043636b85ed02f21d9cac6846f09a20b7c428880b006e04c468180072a320432098c6d70bda05e4ac684d105be387c0a1832d1485013e02785ed0dae05e4098866f019a091c3b381c900ba09e40c090628263027409740cd8556) (q (ReplayFast.packedGroup 6 0x17c0e3822d02fa0bac16c80f7040200ac0f1823d00d2033402f81c702fa01540c08397045a0f340ba835d248604a4a8d93db2255017e0bf808f011a080401581e306061bb4031829102ce014c01586ad00ee20440ac88a3105e128401688e704de519c02f407786061bb4031829102ce00ac04080530d5a015437c815911461fac3e387650942101c0c5818f038603ac03b823504620a0c04e83e100f9027616280cf036501de35688a31fe20a8c6a280cf0bc222c2031c30300c61bb4148805502ce00ac356802110221fa41828c75013a072c9f6808103c6030c237861080c71bb4148805500561ab40a18213030e427c11e405782ce1bb413d80571141015601089ad040201540158021013e08bc0f1830a80ab18bc02a80f10042018c03b83f9008e087408c407781e200840c980e508b2018c03481dd00620b6476b822d05d628f4100808f02ce193c126806f03ca3ab405c80cc80c70084078803100c6154c16d406380c603c401080f300ee03cc03480f1006203e44c48a3d1fcd03ce07880310aa5018e078806302ce01a40108031267e51b41fc86050c06116403d80f901e6080ca55803d03aa0ac428f81ef045a0334100824d00de07947588ac083ab19dc086938482c30bac86040f3804203c4302807b267e509c0ea9669183a3f42078c0f10042027c14840f18042027c088806905b200ac2ef89ad03ba059c9e1402180d203cc0ed800b05423bf40f780cd02c2093407880210b3e0b2c10040218042076c15e82c683b7047407981db051e387c0f7854f01e242ac75c82d5269a0a920edc1db01e6387c77e806903de0b4a010c069030203cc18e8021049201a402e808f019a3bf40f78e1f0dda1f9c3df831b02f90c761268e1f1dfa07bc04681e705a503ce0b08efd01e6080218dcc230105052e03480cd02fa00040a5823c81e701a4079414b81aa052c0ed85d7049909261c4831a82b3056412487ea8637508c0e342e5804e0b92077c23f01de267408982591ef102c638380b0821f0014374817b271e50040878325270e0194076939125b20ff405483ff0022003c4d683851fee4a7c0898127151e09648e74319a5aa3dac17c8f66862332e42d58d8e861f3ebc17f8fb0861b0aac0af419d81020672185c16700d200ac13e81dd8dde0a8415a81dc85bf540c28142c9839a433213ec1112589092e17390350bca18fc27e847082ef016481a4153830a2e6a0a5c1eb01a903de3b3836102fe1b5c4eb40f380ba03342c281ef00021c943fd8811105e070407981530062085c0be8595005607bc0008811105e21849c0928f058e06041e485f681e700c401580f3030200d4088814a81e709f41cb821702f900860108177049500860c082bd0b2a1bbc2cb8efd0616080403480f30016008407b8c6505920b2a07bc3970199008601080cc81e7165c77e830b00160af40798c7301ee0e5c010c5750e5e0084377857510c24a3c397868305bd0c2e034859501f20af216fc575254a1c343288f4e801701a400581c685a70334126822d01e22c320e3cd35038d01e603c82de838f085c01581c71c3e03c411682d302c244043fe882f02a2020a101c029050e43f432381d5897659a20e3c17f011d00568448014816702f405680b31331058e0ea8a3a806b071c153803500620a3c0028105047e23dc14784390406058a153c595058d00d60bd803500aa00c40158201022208fc0f191cb13123de201ac17b054e05ec02a835b0dae00d452140c3809e030a184d133027e466a061c2b501850c1e046806f03ce3a92182d30b04f90b6e02782b50a0901b60368fe884d70384b3d80a6821b12ccb3440f984d603e42cd810c852715dc2bd81be849311bc3b382d8848b168c1748e408383080401881e30055056e018930b0056000425f820103c6228a0a9c27d030205fc0e08245097e023c0b3808d00d200c426584cd019a00ac100806f0ef6078c20e87ed0eca063c0c5828f029e0924053822d02a616ac0be815b20d5091613e818102fe080403782930b26175ca1b80310056078c12283f10391091682e82450222410a149c06f052650dc16d429382c200040b381ef0bb2147c147934d045907060bf808f011a076c100803100560a4c2eb85d90556164c28f816105a61dc43fe882f0fd20704237876705b2220c0414293806200ac0bf806f040200040b381ef097e078c45040018dda1bbc00080cc84fb05fc100827d011e059c04680690062033401586ed06da1e54149808284fb09f4376830380d2033213ec17f011e023412681e703de421c3df827c801311a4004430188da002217fc45f00110bee260800885f3118c00442f58a7a0022178c46100110bb6298800885d7112c00442e98a520022172c55709c90b8e2ab929282e7155c0b940078ada001a170c56f000d0b7e2b88006859b15cc00342bf8ace001a15ec591000d0ad62c7800685571634003414b8c96052a0e3c1c700a90a360ed837c84ff18d43c5426784ce56a210ec6350439099e171828c84af0c5c13f41d58be628ca0bfc06900bb05fc32881d500ba17d20eac267049a07542c0820083ab0334017930b00aa06040be8267049a095c1cb81ef03aa1cba133c17d005e4c2c06686ed00aa07bc123816710c24e040c087e710e60f241334289ab820022133c20103de0334376802f2616) (ReplayFast.packedGroup 6 0x3bc10c80030312031c3838f791f723e8481a85e5095a169c78182c3052a065a03cc0010c66002c00288cd0da2262427f84f3135a05ec31a80ef0412021c03c86a52a36057203cc001047e1b440bc8eef0102029a005c0010016043c03c800b27224e1c44940798002001400580ed0dd226b40bd83ff06ee0fda005c001001601ec31980050dd226b403c81570e9a116c22c80bd004a433443b4079800205ec4d68a6900020014374921b0106000403c80050dd2486c0bd800b00f601a431a867b299a517c0a387a90b7e00e48e9407980020014374863309d201a433d83fd2b5201e2041c76d0001002e0348001135a05ec002800b258e18cc80284590dd243e40ab400b8002001431989ad200a11640b486e902ae002c12f80798002001437480030c6626b40bd851f0c6a19ec33b921b047e0ff43838393047a3de403c8fbb04e6183c085400b800200143748633135a401422c815702d205ec57d86350cf6486c11f83b3299a097409187071f72029c1888b43167a3de4005964281033de47dc85e50b3e40d203ec631000101e665c8ba10a5a031201cc0392c1a29aa01cc5ab007101be79c8fb108a2144465c40619f7a3efc1788fc480bf10fc0ab405d964a2cbc5248b2880970ae400040478322082a01dc0010c66116a01cc59f14ad00360008635001900868f091e905f23e149c791e4801b0004010800d0dd61a7c28386d1274a00142cb859304164e1c252400d8002008400680050b2e164c10582b51736011c283803905ee468431380ad017a016c04b90a90202069401d40478002165c0108b9b001a00142c9820b092613dc0b4863308b2011c9c382b112fe19ec3bb8031047a01060bb80e88073000401085070b2e2e6c00680050b26082c15a8041271e00e403280a9015a42a408096690076017411f8aa304b20bb44798155027e443201dc001047e001410585bf1e0200ea020c0010a0e165c00285930416017c08082248043000400285970b26082c2808021008204e44c48224808b18cc00040418002140427a80210dce0614561803f001a165c002878b2a36164c10582b50c66011c020899d271604dc38f80450479011e2c980e70452501c4b440418002001410582248077011c4ed40218002546c00285970b26082c37586d127b62624252400d801a000401784f7004200ec37f82bb005e165c202804b0479008601784dd0d460ad49c8804100420ac202ec22304e20bc41084041800213dc01dc6330281003627a800d0b2e08f400080050b26082c280898900ba0692017c5030a0e263c006802f00aa431c37f867b03e500be283898f005e000437586cf270e0102017c0010076141c373802f016900ee00085030dfe141c4c7800d00761a743678607008201840fe40418562401422c403b8a0e4e1c158803b04d209d201dc507001a263c352809a801b000456f8013001a141c01d80410c661162006c0010c660032023c155051a0b5c8f4855b22b1003656f803f001a011a031c59f1979011e9a08597008e018c11e4047800200142cb85930416140411240418092011c02082b10cf60de2031c04b00560154037800f15be04dc15a897f00c501be02e82b112fe040202ec001087a546c9ed86d102a60ccc37540558c6a0002025c0010c6a00043198054808b00043d3804500964c7c03782ed00ba3e8c53f40558056015400080110d461a7c002820b01360694129805f0f16142a037c001000a31d4126805904e2499c2cf8b0680c70004002820b00c60934566831880c70bb402e824c80bf13d44bf82b080ab000434f802b000a082c0db86eb00aa057c3e684f7066e069202ac0010d3e00ac002820b009e01a40db8edf0dde137c3518173156601540d28253015225fc1589181263e2a8c176805d15d62c3c1448b1080bb166c7f340558002001427c804700820ac4b13872312fe0f443bb8f0680630004002820b145100aea028387005600042c9817b158a15243198635156e1e2ca8d869f0d4e3b7c11c81b7008a587cb138f072b7e108c2ea402b80021524a018b9b05621a8c0278021821a4e6a005c2eb0b563f62000c17f00aa0604000803100d20334005802b00420ad4027864902ce01540f7822d0402093403781e500c60c1c1068eae80af01d403c400b8016000403481a3006203e402b805f0c9e02640c3805d0291017e0348001006203e40f481bf033e0176361824505d2207c402862f02c20b6202bc0690262193c092400b845a015c005808f00be0174181820100d2000401880f9000200c416c8a6f07860bac775907300c6067202fc5750492059a02ec62f0001015e181817d045a0e5c4bd808d0057064c000c17f0522000402b82930dde017401540578002017c0bf81c704020c0c126802b03c60a4435681e500ad017e0bf829100d20a84010804f000200ac02f951f083609f400080850401017e1488069054200ac0b3805d8402078c13e40098e9a030a000c069019a020404e805d011e000403e800901ee17b40888083019605d2004c081047a08b417681c1013a017c01582d928ce20c43ef8008813b00847a38290800300040be40818002059c010859300fa01a401586ad011a07bc02e808f02b6052a000c17f038e059c01586ad0002023410081c1011e0564041407d80aa060203bc2e91619018e0f2827a80bf)))) (q (q (ReplayFast.packedGroup 6 0x3eba040c34d068e0c4c0bb406d80224b640004039801a1312000c0010072009c00880551a6a10f40404001800200e40568027008a508406c806900aa03d421f82b10cee02dc1c3838900da035404c8131066a035a00fc023003e004451c82870c85026602a80ad004e0114a1080d9007203d405b8389070e02ac00080990086035a04cc0d9007202b401380452842015421f82b10cee01a407a80b7071201b406a8023002204841c3823f01560dc406f89a504c20cec04c40df807202dc1c480ad004e0114a108055087e0ac41c380d90cee01a407a806d0002076406bc23f149a00c205bc0270072004431c80ad004e0114a108055087e0ac406b8001002200e49ec80690262044406a8335055102c635780b480db04440918131149a037a000c0ad004e0114a1080e300020ac2030c2f91f6100e60088027003e03c45b281110152008c03481390072086c4804039808a02b4013942101e200e4030806900aa04e408880d5087e0ac407180d70022008c08f80d900da515c19d82b70133069452685bf02c64772036c011004e007c5b281110152008c48040618022009c00f80f116ca04440568045284203640118061016e06f40c1953501e90186011806100720b92030c0d905564bfa01cc00d08ae00340568027008a508406c80a9004600440348055000204e405882b100c2142c040813705c6038c33b8441047e008404c806d01d2010438292670299008602a823f00d200e42df802081e3036403480a9015603c4011813d036503d626680f5056106ce03c8fad1fe605620d8c5e5029a0964818863e81b3009c056862700aa03620d5cfe51fb20be47f340d981c203643c582b082b7166c126408f808a023a0a5c14b2ba6056a002c005049504be002812e800309fc0004117800a045a0d4c3190001034e00280d2820f001408341a3858200020cfc0050c590676002961e820700140814115800a0452050c005014104ce0998000832f00144ee418d831a00020c9c00506fd06460028422831f00140fc418b800a06ea0c4c00508e5061e00281b083032344000417f800a342a0becb21000105ee0028d2e82f300146714177800a57aa0bad5c7000105ce002961882cf57f40004165929200020b0c0050e69056e0028ba482b300144724155800a45a20a9c00513a1053600282e6829700146704149800a279a0a3c0051599050e95c80008037001400d4141800a1c7a09cc0052b7d04c600295d6825700144b84129800a4dfa092c0050721048e373800082331b9400041118da20002087c6cf000104360028c72821700146384101800a2a6a07cc00507a103de00283cc81e700146de40f1800a0f2a077c005040d03ae002820a81cf001463e40e5800a31ea06ec6e900010356375800081a300146e240cf8a92000205bc1d9016d0336732859f1cbd00ce0198a7a8197001463a4047800a011a062c2f52ba60c0205cce1d167102d60198aa08163003402782df05b5026e15585d2811b0004002831700461b4412e834d24ba581a03bc0691691015e11e8fb5064a4e1c96c806521c2003c05481370611002603b809b000a0ad4027805700120214015820b13c2023404e409fa0da000204ed2d50001026e000863500ee026c15a804f156d026e00080050a92082c4f085e5047e1ba48b94077800201dc16d807b13123d1c02a85e5047e1ba47bc407780020ad422180010136152403b409b847a02660848099049a07ac04b4099969202340a687530f8a2f1c98a8097800a3202047c00d268249ea046c08d14ba0ba4535408d85da0164731408593124e1c03d4083800200142c985490c6a2adc34f86a709be013c0db961f01061cd4164965b08ae037421181a906a2010c1c8408383ee0002040c00d01a101e6002835480ef0014006965b04d61752019c00518e6329403b8033195201e487f8c4880f301a4658403380022b146588077189200146398ca5073200cc3568b3b008a32b477c81ab1772317c1868dfb15ce3252019c033000101de59d8005000201dc6548c730c6a08f40f08081195600045628cb1000a31cc6fd823d03c2329437685ab00fe2ee4186807918bd02060008635158a37ec65280811956020c53a807902c9020e0008ac519620014639823d18be0bb40a6959b2ba102060008635195601dc6548001062618d4368863304ea0204812823f0002008437491d2810300041898635156a057c9ca8aef077e21a46e44077800200146fd8ca518e616d40f382e9023a082c2a690ab1d8201a431a8a750d8601dc39b85a313f60744b0d407fa0de561a03cc0050dda1ab4639812b01a901764c4938f00ca4b6486d90e1015a004c17f942121b900d643b82e080171b043618cb8800b000400286e90002002c02e811d000a153401a807921b63c6c02d938f21ba0bfc87040798002002c02e811d000a153401a89891e350176000800b000a0a9c2a640338c6a32aa005c001000a1ba400589ad0066017403f4033806601760008005001613ec9a14033808a0004005800500f24abc25f84fb09e626b40bd851f00d218d411f86e50cf652e401983fd0726099c1108707024e53a402e40338002001400584fb297201e495784f3135a05ec1048087006602c203cc0790002002c00289890c664d045fc8635047e01a427d84ff09e626b40bd83d70dca) (q (ReplayFast.packedGroup 6 0x2c007854d000a17cc00982b500f6001c04581c9008e0664485809f0346054a009c0110006003c33b84e90012044439180871f72114418840118022000c3518de303ad0046001800f0cee04440088023062a0574a2b90fc801f000c004800b0a9a0444009800f0046009c18a845902ba055c27980868027002c2a68009000a17cc05f818f08b6055c96f84f300262674029866315a6045a009c00b0be6055c96f8204801f015c001800902220974007834d02fa0c4c0c9802908b60c3a007c00304ba003c005854d001200142f9899d0026009407f808d08b24e5469a811702ad004e4ce8137017a029c22d81571a3221da007c00b0a9a0024007801308b2055c014899d026e029c43b80bd042900a600580050be64b7c0018009022202041024019800604440ae8313015204e4aa940098006044403292d9015602a4008800f04ba04dc0ae80e3068d001602a823d19a2001473280d10016153400c815b001100166688029019603cc17585a3000900a6005854d19a2000c088851f003200a472f80cd03d6013c05382b5010a027404581cd1ef203ac0c7812b085609da014c2eb02b6030c04293631f6100660f6919f03d6397c17580059f72016c92d4003800a002c612800302aa4fbc022805500d24e9488b813b27b65424054800f01fe21a433b867b0e0e2d24064819f133e49e49bd81b0800700140228019000a002c612805727de56240228055061e013408c821f0006024c02980291f9a044c19e85d72ce60b72029c057061e51040d680071f9a21da016c87f02ad00a643b82cc8033116422d8025017a04f200bc2bd0539001602280171f7200a4126801700a601dc00280a1012e089c0014005802e001402e802d00d2336465e849f13520064636402d80d229b424f95a9003200b202ec06918ad014e2d180cb19722cf4625825107320184001403d84aa3eba01dc157130219f200bd387002e001401d805500d24e3c02b940113124b64008801304be019405580a9015a04c4215942100ce18fc8e682ff2395005e0028325002d00ee02a9401007a08fc9b9838f27b1005e02a9401035a005c11e898900ba0954896813f2329005e4c48d350ed2005c03240058052014c075804500da016ca00938701da01944c4939125b24e3c04280c7015602a40078057219a01a402a826102260714098800305ba00ec02882fb20ce473c1678265000a0a2c11b406d808a002c029802901d601b40b4900509fe097c22c8157013e1ccc08a406d805203ac102406780060944005910700760c8c4c88175086644ba029c02900a50186ad48fac80a715340054029808a014c0b88029067e116c0bd8fac8053002c067802900c20514a1d805300ce01b408d924502da0d9a036c00b019e00a40b88a1b1f5a04c40c840678016033c0148061028a50ec033816d0005019ea00809528a226e409382b721e1018600580cf0052047402e800b019e00a408e805321b205c4098819100c1014e00580cf005204740b8805300ba3c6a030c7a903fd014e53a8145073200fe0808521021900ee92182ff248900a6014938f064a233a014c2170016033c0b880290ba200ec0bc81590f523ee479c92910a2e46847d8403b82e203dc7d6402d82b23eb2014c029008a05c407b93411f62040c7d640298016015c187817101ee033c08c829f08b201f47d6814b1f5d002e0168053001619ec02284e900de00a401d82eb00aa4e3c26584cd047e026407d84390f16175405b825f034e2d1201dc053001619ec06a869f008a13a40378055271e08fc04c926f007500a6029800b0cf6035434f804509d201bc92c8061005201549c7823f007700fc59e402980160114274925b24b2035434f806f0076143c07485ab225e173c9f780068017011402a805701b200b402980290136002c037803b028618fc0a683992cb6095421c924324a605ec17c845b249d002e016805700a60364014809b00de00ec00580550c7e053413b839900ce4c5c80b887317822f0c097882b0bbe01c2014d36f28da4cfc1fc803d00da00a204dd1d105f206e48e693412395019e2d5809a80a701bc0228053271e015c06080f501b6449417c81b900cd030602a80d7018200b206bd36f007a01b412140c1a8020de46184053808a014c0a180d900ae13a404c80550cf619dc06a802d2c961a7c26580fb08721e2c0af837301ee1c1c0cf405380a601bc672825b00aa0114060826328024cd4b2b958b0131014e037805308e90186a00809900c2035a033d2b72816493a01dc03b00a7043c06a403b828633640a18b4900a6019c05f80ab00aa00ec06a811104be1e2c00892b7013302647db406780ce0984037c11101a9019e0a18b4900a7000c128814301aa044462b402d80a600b49c7805700ce06e406f40679312014e0168055008a035406c811100ae19dc2748099264e25fca8d813d00dd00fe06581430e0e515c1338475024e3eb45e98399185100b6022814300aa035408880f5245603c433b81f50c4a015c92c84a101b2014c17f925300ce00fc09a806d0262090c8ce92492c5e00b207ac67b00ae036406d9125256e494c00982ff17e903c67db938f0cf903a62d582ab0ba9038e18980f881b3038c06c93411f61038e7db81b91f5d037e92a85bb0499036617c8fb681af49bc02b40b7801a06ba04ccfb105e2) (ReplayFast.packedGroup 6 0xa4006801d004e00cc218899d25a611741c1899f0092062420b823d00620bb400982771eb500760058009003a008c010818b0351008600e8023001e05a4015801f8d46137c9f3801f0cf6000c0048029001a0154022815f004201046f1803080570094014800d0536140a011c029001a05ca00ec00f02d2000c0058313004a02ec1df8351008a0972007c0090052003400182db003a008c0e6899d001e006e0d2801a8047000c005801d077e02ec1898025004601140e7804306a1008e014800d0a16000c0058313003a0efc4cf90690122005405e865903120b6c00480230066067498f8055004209647ad83ef02a5008e001800b077e02ec189802506a20114021401d8052003428284df05b60024001813701de06942ea801b82be008200ac00300d200240148075003a01cc05280af002a04dc26480ef034a4c7c44040118052003422b400f8052003428284df05b60b242ea4009805200e2001c0690052003400185030a0a0044011400380520034005800f271e04443538285005a038400d800301de02bc01581250391000e00d82470016044400786a7050a00b400d81fb02ca0114014938f00aa19dc11f8009197209dc7c380031979002602a938f001216fc17685c68013015411f938f001100b60148023801a175400d400980123e0a00fc2b5009e00a400f400f801e059c126401b849a003e014800f001a1314aa3801b009e007e16d8adf014e07240cc930e803716d411e8f6d1fce07ac0ad80ca801f16d4022812b064a116c014800f003606ac0118062803716d40cb40078016000e11e802f0006015417682770ca21824003823f008e00f40168f7b0e0a3e12001c02f005219440018055008e16fc11f8f82800f08ac189801a800700bc014865100aa011c11f803700063e0c0038bb10466319a003c651008e015411f80291f061824189801b007e09da001c651008e00bc0148609009a0c4c00d803f0006012c3078393000e3e5200dc025082a065433e801b2841001e00f9457006a378c32294e50dfe0e243518ced000e2c92026cb33006f00bc02a823f005218241b0822b009a0e5c0a6803723bd0136304822b0ca2011c014804b80063f14307802d1f2900be304804b0ca200bc0268047047a00a430480571fae183c7ca802d00a63f1202bc2f500b2093412380830169014e1cb80ca809b011c11e80290c120132017c651008e08f40148609005e013601f804b88b64c940594047a71e03b433e402f805e015465b402f8ca200bc91b8c60805f1944017864505023182017c6a50d4608f4014870308de00bc6308ab5272a0ef41df815f029e0afc069800d0a7240b4652402f8836078cae9802f1c2500fe17582ed1fad00f67b9860f1ef900ee072819b021500de17580ca8007063400140358802000a019c33b000500b619a8002805303740014027866e000a012c1110015004602a80108047059c0ad81aa8033059c075401189f2003455b81a10391003e16d8047014d002e03c800280133df42868f84800f002c0b8823d0012001c145811d0162015411f801100662d2417a86ed14e6161c0f0800f00320a5c14a90828033000c06e90bc801f161c0f0800e80230a2c02a823f047a0024003811d05de004412c82331956078417a94bb2629004685880ed1e29002e11e8009000e04740588e1f01d6015400580191d66004200cc003031601e2008c28b047e426c98a807f04b240d43df81070ebe0a62005c00b1c3e0524759800f87c21efc8378b4280170a2c11f8e1f01620bbc0a48eb32136096481a8297052a12e2004c23d021a001c08e80030202002417a80dd02dd0026080824d019602240348096800f00fc022943b00aa04b4177828b11ee041444188330f0609b2002c00301ba0ac2001c0690006002c002818100aa0114004800f0022008c78d8157023a55ec94886970cee172c26581f1048e3de47dd81990bca00d47dc96690e0a001c7d688950049004600280550006060421c8010801f011422d8459264a003c1208026802300140018011008a002402a818100790046001800500160114004811100222674011801928ae0d0413a81570cee172c265803504f259a432186a3000d006600c802300060014022800900aa06043838a2f047e116401d82470cee1144a1d4023800a000c0c0804a803300440028003008a002402a81810cf600640a08187005a04da00cc003000a19ec0088045001201540c08111048e0bf4a1d80190682097413a805e803319ec02b8679008a002400c830f08b64c940134019808a00249a08450802300140018181008a00240848011048e2484a1d800f055e008c014801908a20d1c0138a21040900a600180050302011400494570096055c33b86428023003c002800300160114004818100521744008400f80060114088845b001e09d2014c055047e011400480a2804f000c0888025006e02f40c980268047008c0018111041e225412b4005808a0012013c253068d00960eb80028027032c0bf81471605003e189800e8023012c0ab400f800602fc0c9817c800b003c4bf8005001e004400580090be608f496f81290f52546c09b40118016003c004854d000a17cc008899d014e21dc2598013026e1ddc0b540138012002c0078011133a1534053887701522352008c00300120444008823b0626))) (q (ReplayFast.packedGroup 4 0x26000800500aa32ac11e8527196d00160008069008a00246588cd92ba6002c11e82f5000a1ff4417800c800b00040348cb10ee253b4002400daad6328a005c00100d2002465895d30006003c5e3400980020114001800900162ee4656800d1105002e004800b047a011400195d305ea003c5e185df0d82001c008963b0bed004611e8003105220c494787ff0e121dc4a768393072e2a1c1568bb0801f0544006c77d03a5002600080450012345c000823d195a574c17a86ed164e192c64f40098016000c3768009001a0e4c1cb8289156a3172006c0010d82177c0038003289221d4413861300d61854127805110f21f1c3ed8009047a1bb414480fd07ba0bcc0f581df0566093412380c50169002600386c1000600241cb81b4801300042ba815f18be225c2bc8016800b005c557400380aa000c02280e68007000411e810d05ea00ec06540018006004c007800101c234d400c400180520024009800f000202a40068003003600443bb8015000a140c69a801e802b002c009800f003600a40048001002a000c189802509f201240c28d630055006e01480090026003c054800d004a000c16d85050baa1a8c129801a802700a4047400f800634d4001800b062600940078169002601140c880ef02c2073c6d84013801e000c00583130012) (q (ReplayFast.packedGroup 2 0x2d243768b3d05a2134c05c40038006001402a804519a1000e01480010006001c177800b049a002400280551782091c55488f7023a05ba003c00b049a05c43048009000a015466a8007001a4904099867713120cfc91e923305fe48d2006c67901da3fa2005c001000a0154655806919aa32dc00384130479) (ReplayFast.packedGroup 0 0x100d201540018b3b1686)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37299 : (runProg 6 (evenMask 217) (s37299,get4 s37299 0) p37299).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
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
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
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
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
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
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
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
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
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
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [57] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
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
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h64 h76 h84 h90 h100 h102 h107 h111 h116 h117 h120 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37299 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3715,Z6896,(R u1 Z5 1)⟩,⟨Z799,(R (R (R Z4784 u26 26) u76 76) u90 90),(R (R Z7594 u28 28) u111 111),Z799⟩,⟨Z1659,(R Z5248 u100 100),Z1659,Z1659⟩,⟨(R u116 Z2589 116),(R Z5687 u100 100),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨Z267,(R Z3976 u76 76),Z7045,Z267⟩,⟨(R u117 Z1058 117),(R Z4916 u84 84),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1925,(R (R Z5351 u26 26) u90 90),Z1925,Z1925⟩,⟨(R u57 Z2939 57),Z5852,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4224,Z7196,(R u65 Z428 65)⟩,⟨Z1222,(R Z5021 u107 107),Z1222,Z1222⟩,⟨Z2180,(R (R Z5445 u100 100) u107 107),Z2180,Z2180⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z6720 u4 4),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨Z663,(R Z4516 u102 102),Z7417,Z663⟩,⟨(R Z1498 u125 125),(R (R Z5140 u84 84) u102 102),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u62 Z2362 62),Z5579,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3512,(R Z6801 u4 4),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3762,(R Z6922 u28 28),(R u65 Z30 65)⟩,⟨(R u65 Z847 65),(R Z4812 u76 76),(R Z7688 u28 28),(R u65 Z847 65)⟩,⟨Z1717,Z5276,Z1717,Z1717⟩,⟨(R u116 Z2644 116),(R (R Z5717 u102 102) u107 107),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4016 u76 76) u107 107),Z7073,(R u7 Z309 7)⟩,⟨(R Z1101 u30 30),(R (R Z4942 u26 26) u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1984 7),(R (R (R Z5371 u26 26) u90 90) u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2957 121),(R Z6015 u4 4),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4276 u26 26) u90 90),Z7240,(R Z491 u90 90)⟩,⟨Z1355,(R (R Z5062 u84 84) u102 102),Z1355,Z1355⟩,⟨Z2243,(R Z5479 u107 107),Z2243,Z2243⟩,⟨Z3321,(R Z6741 u4 4),Z3321,Z3321⟩⟩,⟨⟨Z690,Z4568,Z7455,Z690⟩,⟨Z1569,(R Z5173 u84 84),Z1569,Z1569⟩,⟨Z2406,(R Z5607 u102 102),Z2406,Z2406⟩,⟨Z3574,(R (R Z6829 u4 4) u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3824,Z6942,(R u65 Z66 65)⟩,⟨(R Z913 u84 84),(R (R (R Z4850 u76 76) u102 102) u107 107),Z7729,(R Z913 u84 84)⟩,⟨(R Z1763 u102 102),(R (R Z5313 u26 26) u90 90),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z5753 u107 107),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4075 u100 100),Z7096,(R u71 Z333 71)⟩,⟨(R u7 Z1132 7),(R Z4967 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2035,(R (R Z5391 u26 26) u90 90),Z2035,Z2035⟩,⟨(R u57 Z3029 57),Z6333,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z550,(R Z4327 u102 102),(R Z7287 u111 111),Z550⟩,⟨Z1381,(R (R (R Z5081 u26 26) u84 84) u90 90),Z1381,Z1381⟩,⟨Z2259,Z5513,Z2259,Z2259⟩,⟨Z3386,(R Z6758 u4 4),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z716 7),Z4652,(R Z7512 u28 28),(R u7 Z716 7)⟩,⟨Z1592,(R (R Z5202 u26 26) u90 90),Z1592,Z1592⟩,⟨Z2472,Z5636,Z2472,Z2472⟩,⟨Z3616,(R Z6850 u4 4),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3873,(R Z6995 u28 28),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z968 u84 84),(R Z4881 u76 76),(R (R Z7763 u28 28) u111 111),(R Z968 u84 84)⟩,⟨Z1820,(R (R (R Z5331 u26 26) u90 90) u107 107),Z1820,Z1820⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z5800 u107 107),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4136 u84 84),(R Z7132 u28 28),(R u71 Z369 71)⟩,⟨(R u71 Z1171 71),(R Z5000 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2126 121),Z5421,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6550 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z629,Z4399,Z7337,Z629⟩,⟨Z1447,(R (R Z5115 u84 84) u100 100),Z1447,Z1447⟩,⟨Z2319,(R Z5541 u102 102),Z2319,Z2319⟩,⟨Z3454,(R (R Z6783 u4 4) u28 28),Z3454,Z3454⟩⟩,⟨⟨Z770,(R Z4750 u76 76),(R Z7549 u111 111),Z770⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5227,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2516 57),(R Z5665 u100 100),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3661,(R (R Z6871 u4 4) u111 111),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3733,Z6901,(R u1 Z18 1)⟩,⟨(R Z806 u76 76),(R (R (R (R Z4788 u26 26) u76 76) u90 90) u102 102),Z7614,(R Z806 u76 76)⟩,⟨(R u65 Z1689 65),(R Z5256 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,(R Z5696 u100 100),Z2613,Z2613⟩⟩,⟨⟨Z271,(R Z3984 u76 76),Z7054,Z271⟩,⟨Z1070,(R Z4925 u100 100),Z1070,Z1070⟩,⟨Z1936,(R (R (R Z5355 u26 26) u90 90) u100 100),Z1936,Z1936⟩,⟨(R u57 Z2943 57),(R Z5958 u4 4),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z440,(R (R Z4255 u26 26) u90 90),Z7206,Z440⟩,⟨(R Z1229 u84 84),Z5029,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2187,(R Z5452 u100 100),Z2187,Z2187⟩,⟨(R Z3233 u64 64),(R Z6725 u4 4),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z675 u30 30),(R Z4524 u102 102),Z7436,(R Z675 u30 30)⟩,⟨(R u126 Z1536 126),(R (R Z5146 u84 84) u102 102),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u62 Z2368 62),(R Z5588 u100 100),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3521,(R Z6807 u4 4),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3775,Z6926,(R u65 Z34 65)⟩,⟨(R u65 Z854 65),(R Z4828 u76 76),(R Z7692 u28 28),(R u65 Z854 65)⟩,⟨Z1726,(R Z5284 u107 107),Z1726,Z1726⟩,⟨(R u116 Z2648 116),(R Z5726 u102 102),(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4030 u76 76),Z7077,(R u71 Z320 71)⟩,⟨Z1105,(R (R Z4946 u26 26) u90 90),Z1105,Z1105⟩,⟨(R u7 Z1992 7),(R (R Z5375 u26 26) u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6057,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z503,(R (R Z4283 u26 26) u90 90),Z7244,Z503⟩,⟨(R Z1363 u28 28),(R Z5066 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2247,Z5487,Z2247,Z2247⟩,⟨Z3333,(R (R Z6745 u4 4) u111 111),Z3333,Z3333⟩⟩,⟨⟨Z695,(R Z4596 u107 107),(R Z7476 u111 111),Z695⟩,⟨Z1579,(R Z5185 u84 84),Z1579,Z1579⟩,⟨Z2412,(R Z5617 u107 107),Z2412,Z2412⟩,⟨Z3589,(R Z6834 u4 4),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3835,(R Z6961 u28 28),(R u65 Z70 65)⟩,⟨Z917,(R (R Z4859 u76 76) u107 107),(R Z7737 u28 28),Z917⟩,⟨Z1771,(R (R Z5317 u26 26) u90 90),Z1771,Z1771⟩,⟨(R (R u117 Z2771 117) u125 125),Z5766,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z338 7),Z4084,Z7102,(R u7 Z338 7)⟩,⟨(R u7 Z1141 7),(R Z4980 u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2055 u56 56),(R (R Z5397 u26 26) u90 90),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3033 57),(R Z6362 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z570 u4 4) u28 28),(R Z4336 u107 107),Z7299,(R (R Z570 u4 4) u28 28)⟩,⟨Z1389,(R (R (R Z5087 u26 26) u84 84) u90 90),Z1389,Z1389⟩,⟨Z2280,Z5519,Z2280,Z2280⟩,⟨Z3415,(R Z6763 u4 4),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z723 7),Z4672,(R Z7522 u28 28),(R u7 Z723 7)⟩,⟨Z1598,Z5208,Z1598,Z1598⟩,⟨(R Z2480 u64 64),Z5646,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3620,(R Z6856 u4 4),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z194,Z3877,Z7003,Z194⟩,⟨(R (R (R Z994 u4 4) u28 28) u52 52),(R Z4887 u76 76),Z7804,(R (R (R Z994 u4 4) u28 28) u52 52)⟩,⟨(R (R Z1842 u4 4) u52 52),(R (R Z5335 u26 26) u90 90),(R (R Z1842 u4 4) u52 52),(R (R Z1842 u4 4) u52 52)⟩,⟨(R u120 Z2859 120),(R Z5810 u107 107),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4155 u84 84) u107 107),Z7147,(R u1 Z389 1)⟩,⟨Z1182,(R Z5004 u102 102),Z1182,Z1182⟩,⟨Z2151,Z5426,Z2151,Z2151⟩,⟨(R u116 Z3117 116),Z6639,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z641,(R Z4422 u100 100),(R Z7356 u28 28),Z641⟩,⟨(R Z1471 u30 30),(R Z5121 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2339,Z5550,Z2339,Z2339⟩,⟨Z3470,(R Z6787 u4 4),Z3470,Z3470⟩⟩,⟨⟨Z775,(R (R (R Z4759 u76 76) u84 84) u107 107),(R Z7561 u111 111),Z775⟩,⟨Z1637,Z5234,Z1637,Z1637⟩,⟨(R u121 Z2541 121),(R Z5671 u100 100),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3675,(R Z6880 u4 4),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3746,(R Z6907 u28 28),(R u65 Z22 65)⟩,⟨(R Z810 u76 76),(R (R (R Z4792 u26 26) u76 76) u90 90),Z7637,(R Z810 u76 76)⟩,⟨(R u65 Z1698 65),(R Z5260 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2633,(R Z5707 u100 100),Z2633,Z2633⟩⟩,⟨⟨Z294,(R Z3995 u76 76),Z7060,Z294⟩,⟨Z1082,Z4931,Z1082,Z1082⟩,⟨Z1945,(R (R (R Z5361 u26 26) u90 90) u100 100),Z1945,Z1945⟩,⟨(R u57 Z2947 57),(R (R Z5991 u4 4) u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z465 u26 26),(R (R Z4263 u26 26) u90 90),(R Z7217 u28 28),(R Z465 u26 26)⟩,⟨(R u57 Z1254 57),Z5037,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2198,(R Z5459 u102 102),Z2198,Z2198⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),(R Z6732 u4 4),(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z679,(R Z4532 u102 102),Z7440,Z679⟩,⟨(R Z1547 u90 90),(R Z5155 u84 84),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u126 Z2384 126),(R Z5596 u100 100),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3528,(R Z6812 u4 4),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3782,Z6932,(R u1 Z42 1)⟩,⟨Z871,(R (R (R Z4838 u76 76) u100 100) u102 102),Z7706,Z871⟩,⟨Z1734,Z5292,Z1734,Z1734⟩,⟨(R u116 Z2694 116),(R Z5733 u102 102),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4048 u76 76),Z7084,(R u71 Z325 71)⟩,⟨Z1116,Z4952,Z1116,Z1116⟩,⟨(R u7 Z1997 7),(R (R Z5381 u26 26) u90 90),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6089 u111 111),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z518,(R (R Z4288 u26 26) u90 90),(R Z7251 u28 28),Z518⟩,⟨Z1369,(R (R (R Z5073 u26 26) u84 84) u90 90),Z1369,Z1369⟩,⟨Z2251,Z5498,Z2251,Z2251⟩,⟨Z3372,(R Z6750 u4 4),Z3372,Z3372⟩⟩,⟨⟨Z701,(R Z4614 u107 107),Z7493,Z701⟩,⟨Z1583,(R (R Z5194 u26 26) u90 90),Z1583,Z1583⟩,⟨Z2425,(R Z5624 u107 107),Z2425,Z2425⟩,⟨Z3596,(R (R Z6841 u4 4) u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3859,Z6976,(R u7 (R u1 Z100 1) 7)⟩,⟨Z926,(R Z4863 u76 76),(R Z7742 u28 28),Z926⟩,⟨Z1787,(R (R Z5321 u26 26) u90 90),Z1787,Z1787⟩,⟨Z2825,Z5772,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z361 71),Z4094,Z7112,(R u71 Z361 71)⟩,⟨(R u7 Z1148 7),Z4989,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,(R (R Z5403 u26 26) u90 90),Z2083,Z2083⟩,⟨(R u121 Z3048 121),Z6435,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z605,(R Z4374 u100 100),Z7303,Z605⟩,⟨Z1393,(R Z5095 u84 84),Z1393,Z1393⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R Z5524 u100 100),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3434,(R Z6771 u4 4),Z3434,Z3434⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4733 u76 76) u84 84),(R Z7527 u28 28),(R u71 Z739 71)⟩,⟨Z1603,Z5212,Z1603,Z1603⟩,⟨Z2498,(R (R Z5655 u100 100) u102 102),Z2498,Z2498⟩,⟨Z3644,(R (R Z6860 u4 4) u111 111),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3881,Z7018,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1025,(R Z4904 u84 84),Z7833,Z1025⟩,⟨Z1873,(R (R (R Z5341 u26 26) u90 90) u102 102),Z1873,Z1873⟩,⟨(R u117 Z2865 117),Z5822,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4192 u26 26) u90 90),Z7158,(R u1 Z401 1)⟩,⟨Z1196,(R Z5010 u102 102),Z1196,Z1196⟩,⟨Z2162,Z5433,Z2162,Z2162⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6699,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z649,(R (R Z4480 u100 100) u107 107),Z7364,Z649⟩,⟨Z1481,(R (R (R Z5127 u84 84) u100 100) u102 102),Z1481,Z1481⟩,⟨(R Z2346 u125 125),(R Z5558 u107 107),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3488,(R Z6792 u4 4),Z3488,Z3488⟩⟩,⟨⟨Z780,(R (R Z4767 u76 76) u84 84),(R Z7578 u28 28),Z780⟩,⟨Z1644,(R Z5238 u107 107),Z1644,Z1644⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z5675 u100 100) u107 107),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3690,Z6888,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,Z6913,(R u65 Z26 65)⟩,⟨(R u1 Z828 1),(R (R (R Z4798 u26 26) u76 76) u90 90),(R Z7648 u28 28),(R u1 Z828 1)⟩,⟨(R u65 Z1704 65),(R Z5267 u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2638 u52 52),(R Z5711 u102 102),(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4010 u76 76),Z7064,(R Z298 u102 102)⟩,⟨Z1095,(R (R Z4938 u26 26) u90 90),Z1095,Z1095⟩,⟨Z1949,(R (R (R Z5365 u26 26) u90 90) u102 102),Z1949,Z1949⟩,⟨(R u121 Z2952 121),(R Z6003 u4 4),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4269 u26 26) u90 90) u102 102),Z7222,(R (R Z487 u76 76) u90 90)⟩,⟨(R u121 Z1279 121),Z5056,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2209,Z5471,Z2209,Z2209⟩,⟨Z3317,(R Z6737 u4 4),Z3317,Z3317⟩⟩,⟨⟨Z684,(R Z4556 u107 107),(R Z7447 u28 28),Z684⟩,⟨Z1560,(R (R Z5164 u84 84) u107 107),Z1560,Z1560⟩,⟨(R Z2396 u102 102),(R Z5600 u102 102),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3546,(R Z6818 u4 4),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3789,Z6938,(R u65 Z62 65)⟩,⟨Z897,(R (R Z4842 u76 76) u100 100),Z7719,Z897⟩,⟨(R (R Z1759 u100 100) u102 102),Z5301,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u117 Z2757 117),(R Z5741 u102 102),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4060 u26 26) u90 90),Z7089,(R u71 Z329 71)⟩,⟨(R Z1126 u118 118),Z4959,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2016 71),(R (R (R Z5385 u26 26) u90 90) u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3019 57),Z6155,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4307 u26 26) u90 90),Z7267,(R (R Z543 u76 76) u107 107)⟩,⟨Z1374,(R (R (R (R Z5077 u26 26) u84 84) u90 90) u102 102),Z1374,Z1374⟩,⟨Z2255,(R Z5509 u100 100),Z2255,Z2255⟩,⟨Z3380,(R (R Z6754 u4 4) u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z707 7),Z4624,(R Z7502 u28 28),(R u7 Z707 7)⟩,⟨Z1588,(R (R Z5198 u26 26) u90 90),Z1588,Z1588⟩,⟨Z2458,Z5630,Z2458,Z2458⟩,⟨Z3612,(R (R (R Z6845 u4 4) u28 28) u111 111),Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3863,Z6988,(R u71 (R u65 Z126 65) 71)⟩,⟨Z943,(R (R Z4870 u76 76) u107 107),(R Z7750 u28 28),Z943⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5327 u26 26) u90 90),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R (R Z2849 u53 53) u56 56),Z5788,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z365 71),Z4100,(R Z7128 u28 28),(R u71 Z365 71)⟩,⟨(R u71 Z1163 71),(R (R Z4993 u100 100) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2099 57),(R (R Z5411 u26 26) u90 90),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z3069 u107 107),(R Z6535 u28 28),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z623,(R Z4387 u107 107),Z7316,Z623⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5102 u84 84),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2299,(R (R Z5533 u102 102) u107 107),Z2299,Z2299⟩,⟨Z3446,(R (R Z6776 u4 4) u111 111),Z3446,Z3446⟩⟩,⟨⟨(R Z754 u111 111),(R (R Z4742 u76 76) u107 107),Z7534,(R Z754 u111 111)⟩,⟨Z1614,Z5222,Z1614,Z1614⟩,⟨(R (R Z2505 u111 111) u128 128),(R (R Z5661 u100 100) u102 102),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3653,(R (R Z6866 u4 4) u111 111),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3886,Z7038,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1049 u53 53),(R (R Z4910 u84 84) u102 102),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u117 Z1909 117),(R (R Z5345 u26 26) u90 90),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z5837,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4218 u107 107),Z7182,(R u65 Z421 65)⟩,⟨(R Z1206 u56 56),Z5014,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2171,Z5438,Z2171,Z2171⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6716 u4 4),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z653,(R Z4489 u100 100),Z7407,Z653⟩,⟨Z1490,(R (R Z5136 u84 84) u100 100),Z1490,Z1490⟩,⟨(R u62 Z2354 62),Z5566,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3503,(R (R Z6796 u4 4) u28 28),Z3503,Z3503⟩⟩,⟨⟨Z787,(R (R Z4775 u76 76) u107 107),(R Z7590 u28 28),Z787⟩,⟨(R Z1655 u128 128),Z5242,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2582 u52 52),(R Z5681 u100 100),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3708,Z6892,Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3716,Z6897,(R u1 Z11 1)⟩,⟨Z800,(R (R (R Z4785 u26 26) u76 76) u90 90),(R Z7596 u28 28),Z800⟩,⟨(R u1 Z1663 1),(R (R Z5249 u100 100) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2590 116),(R Z5688 u100 100),(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨Z268,(R (R Z3978 u76 76) u84 84),Z7047,Z268⟩,⟨(R u117 Z1062 117),(R Z4919 u84 84),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1928,(R (R (R (R Z5352 u26 26) u90 90) u100 100) u102 102),Z1928,Z1928⟩,⟨(R u57 Z2940 57),Z5868,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4226,Z7198,(R u65 Z430 65)⟩,⟨(R u120 Z1223 120),(R Z5022 u107 107),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2183,(R Z5446 u100 100),Z2183,Z2183⟩,⟨Z3211,(R (R Z6721 u4 4) u28 28),Z3211,Z3211⟩⟩,⟨⟨Z665,(R (R Z4518 u102 102) u107 107),Z7419,Z665⟩,⟨(R Z1499 u125 125),(R (R Z5141 u84 84) u102 102),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u62 Z2364 62),Z5580,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3515,(R Z6802 u4 4),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,Z6923,(R u65 Z31 65)⟩,⟨(R u65 Z849 65),(R Z4813 u76 76),(R Z7689 u28 28),(R u65 Z849 65)⟩,⟨Z1718,(R Z5277 u107 107),Z1718,Z1718⟩,⟨(R u116 Z2645 116),(R (R Z5718 u102 102) u107 107),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4020 u76 76),Z7074,(R u7 Z317 7)⟩,⟨(R Z1102 u30 30),(R (R (R Z4943 u26 26) u90 90) u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1986 7),(R (R (R Z5372 u26 26) u90 90) u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2961 121),(R (R Z6018 u4 4) u111 111),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R Z4278 u26 26) u90 90) u107 107),Z7241,(R (R Z492 u76 76) u90 90)⟩,⟨Z1358,(R Z5063 u84 84),Z1358,Z1358⟩,⟨Z2244,(R Z5480 u107 107),Z2244,Z2244⟩,⟨Z3322,(R Z6742 u4 4),Z3322,Z3322⟩⟩,⟨⟨Z691,(R Z4590 u107 107),Z7457,Z691⟩,⟨Z1574,(R Z5176 u84 84),Z1574,Z1574⟩,⟨Z2407,(R Z5608 u107 107),Z2407,Z2407⟩,⟨Z3575,(R Z6831 u4 4),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3825,(R Z6949 u28 28),(R u65 Z67 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4852 u76 76) u102 102),(R Z7733 u28 28),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1764 u100 100) u102 102),(R (R Z5314 u26 26) u90 90),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z5754 u107 107),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨Z334,(R Z4076 u100 100),(R Z7097 u28 28),Z334⟩,⟨(R u7 Z1135 7),Z4973,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2041,(R (R Z5392 u26 26) u90 90),Z2041,Z2041⟩,⟨(R u57 Z3030 57),Z6334,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z553,(R Z4328 u102 102),Z7293,Z553⟩,⟨Z1385,(R (R (R Z5082 u26 26) u84 84) u90 90),Z1385,Z1385⟩,⟨Z2260,Z5514,Z2260,Z2260⟩,⟨Z3388,(R Z6759 u4 4),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z719 7),Z4654,Z7515,(R u7 Z719 7)⟩,⟨Z1594,(R (R Z5203 u26 26) u90 90),Z1594,Z1594⟩,⟨(R Z2475 u64 64),Z5637,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3617,(R Z6851 u4 4),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3874,(R Z6996 u28 28),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z969,(R Z4882 u76 76),(R Z7765 u28 28),Z969⟩,⟨Z1823,(R (R Z5332 u26 26) u90 90),Z1823,Z1823⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z5801 u107 107),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4142 u84 84) u100 100),(R Z7133 u28 28),(R u71 Z370 71)⟩,⟨(R u71 Z1172 71),(R Z5001 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),(R Z5422 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z6559 u28 28) u111 111),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z631,Z4400,Z7347,Z631⟩,⟨Z1461,(R Z5117 u84 84),Z1461,Z1461⟩,⟨Z2320,(R Z5542 u107 107),Z2320,Z2320⟩,⟨Z3456,(R Z6784 u4 4),Z3456,Z3456⟩⟩,⟨⟨Z771,(R (R Z4751 u76 76) u84 84),Z7552,Z771⟩,⟨Z1633,Z5228,Z1633,Z1633⟩,⟨(R Z2530 u53 53),(R Z5666 u100 100),(R Z2530 u53 53),(R Z2530 u53 53)⟩,⟨Z3663,(R Z6874 u4 4),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3735,Z6902,(R u65 Z19 65)⟩,⟨(R Z807 u76 76),(R (R (R Z4789 u26 26) u76 76) u90 90),Z7623,(R Z807 u76 76)⟩,⟨(R u65 Z1692 65),(R Z5257 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2626,(R Z5697 u100 100),Z2626,Z2626⟩⟩,⟨⟨Z272,(R (R (R Z3985 u26 26) u76 76) u90 90),Z7055,Z272⟩,⟨Z1076,(R Z4926 u102 102),Z1076,Z1076⟩,⟨Z1937,(R (R (R Z5356 u26 26) u90 90) u100 100),Z1937,Z1937⟩,⟨(R u57 Z2944 57),(R Z5962 u4 4),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z453,(R (R Z4256 u26 26) u90 90),Z7209,Z453⟩,⟨Z1235,Z5034,Z1235,Z1235⟩,⟨Z2188,(R Z5453 u100 100),Z2188,Z2188⟩,⟨(R Z3234 u64 64),(R Z6726 u4 4),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z676 u30 30),(R Z4526 u102 102),Z7437,(R Z676 u30 30)⟩,⟨(R u126 Z1541 126),(R (R Z5147 u84 84) u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2370,(R (R Z5589 u100 100) u107 107),Z2370,Z2370⟩,⟨Z3522,(R (R Z6808 u4 4) u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z35,Z3776,Z6927,Z35⟩,⟨(R u65 Z856 65),(R (R Z4829 u76 76) u107 107),(R Z7693 u28 28),(R u65 Z856 65)⟩,⟨Z1727,Z5286,Z1727,Z1727⟩,⟨(R u116 Z2649 116),(R Z5730 u102 102),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4042 u76 76),Z7078,(R u71 Z321 71)⟩,⟨Z1107,(R (R Z4947 u26 26) u90 90),Z1107,Z1107⟩,⟨(R u7 Z1993 7),(R (R Z5376 u26 26) u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6063 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z509,(R (R Z4284 u26 26) u90 90),(R Z7248 u28 28),Z509⟩,⟨(R Z1364 u28 28),(R Z5067 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2248,Z5488,Z2248,Z2248⟩,⟨Z3337,(R Z6747 u4 4),Z3337,Z3337⟩⟩,⟨⟨Z696,(R Z4599 u107 107),(R Z7483 u111 111),Z696⟩,⟨Z1580,(R Z5186 u84 84),Z1580,Z1580⟩,⟨Z2413,(R Z5618 u107 107),Z2413,Z2413⟩,⟨Z3591,(R Z6835 u4 4),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3837,Z6965,(R u65 Z71 65)⟩,⟨Z919,(R Z4860 u76 76),(R (R Z7738 u28 28) u111 111),Z919⟩,⟨Z1773,(R (R (R Z5318 u26 26) u90 90) u107 107),Z1773,Z1773⟩,⟨(R u62 Z2789 62),Z5767,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4087 u107 107),Z7103,(R u7 Z342 7)⟩,⟨(R u7 Z1143 7),Z4981,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 Z2064 120),(R (R Z5398 u26 26) u90 90),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z3034 57),Z6366,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z571 u4 4) u28 28),Z4340,Z7300,(R (R Z571 u4 4) u28 28)⟩,⟨Z1390,(R Z5088 u84 84),Z1390,Z1390⟩,⟨(R (R Z2289 u100 100) u107 107),(R (R Z5521 u100 100) u102 102),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3424,(R Z6764 u4 4),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z725 7),Z4691,(R Z7523 u28 28),(R u7 Z725 7)⟩,⟨Z1600,Z5209,Z1600,Z1600⟩,⟨Z2491,Z5652,Z2491,Z2491⟩,⟨Z3632,(R Z6857 u4 4),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3878,(R Z7006 u111 111),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z995 u4 4) u28 28) u52 52),(R Z4888 u76 76),Z7808,(R (R (R Z995 u4 4) u28 28) u52 52)⟩,⟨(R (R Z1843 u4 4) u52 52),(R (R Z5338 u26 26) u90 90),(R (R Z1843 u4 4) u52 52),(R (R Z1843 u4 4) u52 52)⟩,⟨(R u120 Z2860 120),(R Z5816 u107 107),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4163 u84 84),Z7148,(R u1 Z392 1)⟩,⟨Z1184,(R Z5005 u102 102),Z1184,Z1184⟩,⟨Z2157,Z5429,Z2157,Z2157⟩,⟨(R Z3120 u128 128),(R Z6641 u111 111),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z644,(R Z4435 u107 107),(R Z7357 u28 28),Z644⟩,⟨(R Z1472 u30 30),(R Z5122 u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2342 u111 111) u125 125),(R Z5552 u107 107),(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,⟨Z3471,(R Z6788 u4 4),Z3471,Z3471⟩⟩,⟨⟨Z777,(R (R Z4761 u76 76) u84 84),(R Z7565 u111 111),Z777⟩,⟨Z1638,(R Z5235 u100 100),Z1638,Z1638⟩,⟨(R u121 Z2542 121),(R (R Z5672 u100 100) u107 107),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3677,Z6884,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3750,Z6909,(R u65 Z23 65)⟩,⟨(R u1 Z814 1),(R (R (R Z4793 u26 26) u76 76) u90 90),Z7639,(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),(R Z5261 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2634 u52 52),(R (R Z5708 u102 102) u107 107),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4002 u76 76) u100 100),Z7061,(R Z295 u102 102)⟩,⟨Z1086,Z4932,Z1086,Z1086⟩,⟨Z1946,(R (R (R Z5362 u26 26) u90 90) u100 100),Z1946,Z1946⟩,⟨(R u57 Z2948 57),(R Z5998 u4 4),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z466 u26 26),(R (R (R Z4266 u26 26) u90 90) u100 100),Z7219,(R Z466 u26 26)⟩,⟨(R u121 Z1274 121),Z5040,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2200,(R Z5462 u102 102),Z2200,Z2200⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z6733 u4 4),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z680,(R Z4534 u102 102),(R Z7444 u28 28),Z680⟩,⟨Z1553,(R Z5156 u84 84),Z1553,Z1553⟩,⟨(R u126 Z2386 126),(R Z5597 u100 100),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3531,(R Z6813 u4 4),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3783,Z6935,(R u1 Z43 1)⟩,⟨Z877,(R (R Z4839 u76 76) u100 100),Z7708,Z877⟩,⟨Z1735,Z5293,Z1735,Z1735⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z5736 u102 102),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R u71 Z326 71),Z4056,Z7086,(R u71 Z326 71)⟩,⟨Z1119,Z4953,Z1119,Z1119⟩,⟨(R u71 Z2007 71),(R (R (R Z5382 u26 26) u90 90) u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6111,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z519,(R (R Z4291 u26 26) u90 90),(R Z7252 u28 28),Z519⟩,⟨Z1370,(R (R (R Z5074 u26 26) u84 84) u90 90),Z1370,Z1370⟩,⟨Z2252,Z5501,Z2252,Z2252⟩,⟨Z3373,(R Z6751 u4 4),Z3373,Z3373⟩⟩,⟨⟨Z702,(R Z4619 u107 107),Z7495,Z702⟩,⟨Z1584,(R (R Z5195 u26 26) u90 90),Z1584,Z1584⟩,⟨Z2426,Z5625,Z2426,Z2426⟩,⟨Z3608,(R (R Z6842 u4 4) u28 28),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3860,Z6978,(R u7 (R u1 Z101 1) 7)⟩,⟨Z932,(R Z4866 u76 76),(R Z7744 u28 28),Z932⟩,⟨Z1788,(R (R Z5322 u26 26) u90 90),Z1788,Z1788⟩,⟨Z2842,Z5773,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z362 71),Z4095,Z7122,(R u71 Z362 71)⟩,⟨(R u7 Z1149 7),Z4990,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2086 57),(R (R Z5406 u26 26) u90 90),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3055 121),(R Z6455 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z609,(R Z4375 u100 100),Z7308,Z609⟩,⟨Z1427,(R Z5097 u84 84),Z1427,Z1427⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R Z5526 u100 100),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3437,(R Z6772 u4 4),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4735 u26 26) u76 76) u90 90),(R (R Z7528 u28 28) u111 111),(R u71 Z742 71)⟩,⟨Z1604,(R Z5213 u107 107),Z1604,Z1604⟩,⟨(R (R Z2501 u111 111) u128 128),(R (R Z5656 u100 100) u102 102),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3645,(R Z6863 u4 4),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3882,(R Z7019 u111 111),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1028,(R (R (R Z4905 u26 26) u84 84) u90 90),(R Z7837 u111 111),Z1028⟩,⟨Z1893,(R (R Z5342 u26 26) u90 90),Z1893,Z1893⟩,⟨(R u117 Z2866 117),Z5823,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u1 Z402 1),Z4200,Z7163,(R u1 Z402 1)⟩,⟨Z1199,(R Z5011 u102 102),Z1199,Z1199⟩,⟨Z2164,(R Z5434 u107 107),Z2164,Z2164⟩,⟨(R u62 Z3181 62),(R Z6713 u4 4),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z650,(R Z4483 u100 100),(R Z7401 u28 28),Z650⟩,⟨Z1484,(R (R Z5128 u84 84) u100 100),Z1484,Z1484⟩,⟨(R (R Z2347 u111 111) u125 125),Z5559,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3498,(R Z6793 u4 4),Z3498,Z3498⟩⟩,⟨⟨Z782,(R (R (R Z4768 u26 26) u76 76) u90 90),Z7582,Z782⟩,⟨Z1646,Z5239,Z1646,Z1646⟩,⟨Z2560,(R (R Z5678 u100 100) u107 107),Z2560,Z2560⟩,⟨Z3691,Z6889,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3757,Z6918,(R u65 Z27 65)⟩,⟨(R u65 Z840 65),(R Z4799 u76 76),(R (R Z7649 u28 28) u111 111),(R u65 Z840 65)⟩,⟨Z1712,(R Z5268 u107 107),Z1712,Z1712⟩,⟨(R u116 Z2640 116),(R Z5712 u102 102),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4011 u76 76),Z7068,(R u7 Z302 7)⟩,⟨(R Z1097 u30 30),(R (R Z4939 u26 26) u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1950,(R (R (R Z5366 u26 26) u90 90) u102 102),Z1950,Z1950⟩,⟨(R u121 Z2953 121),(R Z6006 u4 4),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4271 u26 26) u90 90) u102 102),Z7223,(R Z488 u76 76)⟩,⟨(R u121 Z1280 121),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2210,Z5472,Z2210,Z2210⟩,⟨Z3318,(R (R Z6738 u4 4) u28 28),Z3318,Z3318⟩⟩,⟨⟨Z686,Z4559,(R Z7448 u28 28),Z686⟩,⟨Z1562,(R Z5165 u84 84),Z1562,Z1562⟩,⟨Z2402,(R Z5601 u102 102),Z2402,Z2402⟩,⟨Z3547,(R Z6822 u4 4),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3821,Z6939,(R u65 Z63 65)⟩,⟨Z909,(R (R Z4843 u76 76) u100 100),(R Z7720 u111 111),Z909⟩,⟨(R (R Z1760 u100 100) u102 102),Z5302,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u117 Z2758 117),(R Z5742 u102 102),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z330 71),Z4064,Z7090,(R u71 Z330 71)⟩,⟨(R Z1127 u118 118),Z4964,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2019 71),(R (R (R Z5388 u26 26) u90 90) u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3020 57),Z6175,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4308 u26 26) u90 90),Z7268,(R (R Z544 u76 76) u107 107)⟩,⟨Z1375,(R (R (R Z5078 u26 26) u84 84) u90 90),Z1375,Z1375⟩,⟨Z2256,(R Z5510 u102 102),Z2256,Z2256⟩,⟨Z3382,(R Z6755 u4 4),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z710 7),Z4647,Z7503,(R u7 Z710 7)⟩,⟨Z1589,(R (R (R Z5199 u26 26) u90 90) u107 107),Z1589,Z1589⟩,⟨Z2459,Z5631,Z2459,Z2459⟩,⟨Z3613,(R (R Z6847 u4 4) u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3864,(R Z6992 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z964 u84 84),(R (R Z4874 u76 76) u107 107),(R (R Z7751 u28 28) u111 111),(R Z964 u84 84)⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R (R Z5328 u26 26) u90 90) u100 100),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R Z2851 u53 53),(R Z5790 u107 107),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 Z366 71),Z4119,(R Z7129 u28 28),(R u71 Z366 71)⟩,⟨(R u71 Z1165 71),(R Z4994 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2115 121),(R (R Z5417 u26 26) u90 90),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3071,(R Z6538 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z625,Z4391,(R Z7322 u28 28),Z625⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5106 u84 84) u107 107),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2310,(R Z5535 u102 102),Z2310,Z2310⟩,⟨Z3447,(R Z6779 u4 4),Z3447,Z3447⟩⟩,⟨⟨Z758,(R Z4744 u76 76),(R Z7536 u111 111),Z758⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5223 u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2506 u128 128),(R (R Z5662 u100 100) u102 102),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3654,(R Z6868 u4 4),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z247,(R Z3903 u84 84),Z7039,Z247⟩,⟨Z1051,(R Z4911 u84 84),Z1051,Z1051⟩,⟨(R u117 Z1911 117),(R (R Z5346 u26 26) u90 90),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z5842,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4220 u107 107),Z7189,(R u65 Z422 65)⟩,⟨(R Z1207 u56 56),Z5016,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2173,Z5441,Z2173,Z2173⟩,⟨(R u126 Z3205 126),(R Z6717 u4 4),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z654,(R Z4491 u100 100),(R Z7408 u111 111),Z654⟩,⟨(R Z1495 u125 125),(R (R Z5137 u84 84) u100 100),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u62 Z2356 62),Z5570,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3505,(R Z6797 u4 4),Z3505,Z3505⟩⟩,⟨⟨Z788,(R Z4778 u76 76),(R Z7591 u28 28),Z788⟩,⟨(R Z1656 u128 128),Z5245,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2584 u52 52),(R Z5682 u100 100),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3710,Z6893,Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3719,(R Z6898 u111 111),(R u1 Z12 1)⟩,⟨Z804,(R (R (R Z4786 u26 26) u76 76) u90 90),Z7599,Z804⟩,⟨(R u1 Z1666 1),(R Z5250 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2602 116),(R Z5691 u100 100),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z269,(R (R Z3979 u76 76) u84 84),Z7049,Z269⟩,⟨(R u117 Z1064 117),(R Z4920 u84 84),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1930,(R (R (R Z5353 u26 26) u90 90) u100 100),Z1930,Z1930⟩,⟨(R u57 Z2941 57),(R Z5953 u4 4),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4227,Z7203,(R u65 Z431 65)⟩,⟨(R u120 Z1224 120),(R Z5027 u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2185,(R Z5447 u100 100),Z2185,Z2185⟩,⟨Z3231,(R Z6723 u4 4),Z3231,Z3231⟩⟩,⟨⟨Z667,(R (R Z4520 u102 102) u107 107),Z7428,Z667⟩,⟨(R u126 Z1530 126),(R (R Z5142 u84 84) u102 102),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 Z2365 62),Z5586,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3517,(R (R Z6803 u4 4) u111 111),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3764,Z6924,(R u65 Z32 65)⟩,⟨(R u65 Z851 65),(R Z4825 u76 76),(R Z7690 u28 28),(R u65 Z851 65)⟩,⟨Z1723,(R Z5279 u107 107),Z1723,Z1723⟩,⟨(R u116 Z2646 116),(R (R Z5723 u102 102) u107 107),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4022 u76 76),Z7075,(R u71 Z318 71)⟩,⟨Z1103,(R (R Z4944 u26 26) u90 90),Z1103,Z1103⟩,⟨(R u7 Z1987 7),(R (R (R Z5373 u26 26) u90 90) u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2962 121),Z6041,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z496,(R (R (R Z4279 u26 26) u90 90) u107 107),Z7242,Z496⟩,⟨Z1361,(R (R Z5064 u84 84) u107 107),Z1361,Z1361⟩,⟨Z2245,Z5482,Z2245,Z2245⟩,⟨Z3325,(R Z6743 u4 4),Z3325,Z3325⟩⟩,⟨⟨Z692,(R Z4592 u107 107),Z7470,Z692⟩,⟨Z1577,(R Z5177 u84 84),Z1577,Z1577⟩,⟨Z2409,Z5615,Z2409,Z2409⟩,⟨Z3577,(R Z6832 u4 4),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,Z6953,(R u65 Z68 65)⟩,⟨(R Z915 u90 90),(R (R Z4853 u76 76) u102 102),(R Z7734 u28 28),(R Z915 u90 90)⟩,⟨Z1767,(R (R (R Z5315 u26 26) u90 90) u100 100),Z1767,Z1767⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z5759 u107 107),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4079 u102 102),Z7099,(R u7 Z336 7)⟩,⟨(R u7 Z1137 7),Z4978,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2052,(R (R Z5395 u26 26) u90 90),Z2052,Z2052⟩,⟨(R u57 Z3031 57),Z6335,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z559,Z4332,(R Z7297 u28 28),Z559⟩,⟨Z1387,(R (R (R Z5083 u26 26) u84 84) u90 90),Z1387,Z1387⟩,⟨Z2261,Z5515,Z2261,Z2261⟩,⟨Z3390,(R Z6760 u4 4),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z720 7),Z4666,Z7516,(R u7 Z720 7)⟩,⟨Z1595,(R (R Z5206 u26 26) u90 90),Z1595,Z1595⟩,⟨(R Z2477 u64 64),Z5642,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3618,(R Z6852 u4 4),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3875,(R Z6997 u28 28),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z971,(R Z4883 u76 76),Z7787,Z971⟩,⟨Z1829,(R (R Z5333 u26 26) u90 90),Z1829,Z1829⟩,⟨(R u120 Z2856 120),(R Z5806 u107 107),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨Z386,(R (R Z4143 u84 84) u100 100),Z7145,Z386⟩,⟨(R u71 Z1174 71),(R Z5002 u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2131 u107 107),Z5424,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u116 Z3105 116),Z6587,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z632,Z4404,(R Z7353 u28 28),Z632⟩,⟨(R Z1469 u30 30),(R (R Z5118 u84 84) u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2326,Z5543,Z2326,Z2326⟩,⟨Z3458,(R Z6785 u4 4),Z3458,Z3458⟩⟩,⟨⟨Z772,(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),(R Z7558 u111 111),Z772⟩,⟨Z1634,Z5230,Z1634,Z1634⟩,⟨(R u121 Z2535 121),(R Z5667 u100 100),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3668,(R (R Z6875 u4 4) u111 111),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3737,Z6904,(R u65 Z20 65)⟩,⟨Z808,(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107),(R Z7627 u111 111),Z808⟩,⟨(R u65 Z1694 65),(R Z5258 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2629,(R Z5700 u100 100),Z2629,Z2629⟩⟩,⟨⟨Z287,(R (R (R Z3987 u26 26) u76 76) u90 90),(R Z7058 u28 28),Z287⟩,⟨Z1077,Z4927,Z1077,Z1077⟩,⟨Z1939,(R (R (R Z5357 u26 26) u90 90) u100 100),Z1939,Z1939⟩,⟨(R u57 Z2945 57),(R Z5978 u4 4),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4259 u26 26) u90 90),Z7211,(R Z461 u26 26)⟩,⟨(R u57 Z1248 57),Z5035,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2194,(R Z5454 u102 102),Z2194,Z2194⟩,⟨(R Z3235 u64 64),(R Z6727 u4 4),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z677 u30 30),(R Z4527 u102 102),Z7438,(R Z677 u30 30)⟩,⟨(R u126 Z1542 126),(R Z5151 u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2377 126),(R Z5590 u100 100),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3524,(R Z6810 u4 4),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3778,Z6928,(R u1 Z40 1)⟩,⟨Z859,(R Z4833 u76 76),(R (R Z7694 u28 28) u111 111),Z859⟩,⟨Z1729,Z5290,Z1729,Z1729⟩,⟨Z2665,(R Z5731 u102 102),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z322 71),(R Z4046 u76 76),Z7082,(R u71 Z322 71)⟩,⟨Z1108,(R (R Z4950 u26 26) u90 90),Z1108,Z1108⟩,⟨(R u7 Z1995 7),(R (R Z5377 u26 26) u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6073,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z514,(R (R Z4285 u26 26) u90 90),(R Z7249 u28 28),Z514⟩,⟨(R Z1366 u28 28),(R Z5071 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2249,Z5492,Z2249,Z2249⟩,⟨Z3339,(R Z6748 u4 4),Z3339,Z3339⟩⟩,⟨⟨Z699,(R Z4600 u107 107),Z7489,Z699⟩,⟨Z1581,(R Z5192 u84 84),Z1581,Z1581⟩,⟨Z2415,(R Z5619 u107 107),Z2415,Z2415⟩,⟨Z3593,(R (R Z6839 u4 4) u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z88,Z3854,Z6967,Z88⟩,⟨Z921,(R Z4861 u76 76),(R Z7740 u28 28),Z921⟩,⟨Z1779,(R (R Z5319 u26 26) u90 90),Z1779,Z1779⟩,⟨(R u62 Z2790 62),Z5768,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4088 u107 107),Z7106,(R u7 Z343 7)⟩,⟨(R u7 Z1145 7),(R Z4982 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u120 Z2076 120),(R (R Z5401 u26 26) u90 90),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z3045 121),(R Z6390 u111 111),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R Z572 u4 4) u28 28),Z4347,Z7301,(R (R Z572 u4 4) u28 28)⟩,⟨Z1391,(R Z5089 u84 84),Z1391,Z1391⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),(R Z5522 u100 100),(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3425,(R (R Z6769 u4 4) u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z733 71),Z4692,(R Z7524 u28 28),(R u71 Z733 71)⟩,⟨Z1601,(R Z5210 u100 100),Z1601,Z1601⟩,⟨Z2493,(R (R Z5653 u100 100) u102 102),Z2493,Z2493⟩,⟨Z3633,(R Z6858 u4 4),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3879,Z7011,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z996 u4 4) u28 28) u52 52),(R Z4897 u76 76),Z7814,(R (R (R Z996 u4 4) u28 28) u52 52)⟩,⟨(R (R Z1844 u4 4) u52 52),(R (R Z5339 u26 26) u90 90),(R (R Z1844 u4 4) u52 52),(R (R Z1844 u4 4) u52 52)⟩,⟨(R u117 Z2862 117),Z5817,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4182 u84 84),(R Z7149 u111 111),(R u1 Z396 1)⟩,⟨Z1187,(R Z5006 u102 102),Z1187,Z1187⟩,⟨Z2159,(R Z5431 u100 100),Z2159,Z2159⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6674,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z646,Z4467,(R Z7358 u28 28),Z646⟩,⟨Z1475,(R Z5125 u84 84),Z1475,Z1475⟩,⟨(R (R Z2344 u111 111) u125 125),(R Z5553 u107 107),(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,⟨Z3472,(R Z6789 u4 4),Z3472,Z3472⟩⟩,⟨⟨Z778,(R (R Z4763 u76 76) u84 84),(R Z7568 u28 28),Z778⟩,⟨Z1640,(R Z5236 u102 102),Z1640,Z1640⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5673 u100 100) u107 107),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3679,Z6886,Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3752,Z6911,(R u65 Z24 65)⟩,⟨(R u1 Z817 1),(R (R (R Z4794 u26 26) u76 76) u90 90),(R Z7643 u28 28),(R u1 Z817 1)⟩,⟨(R u65 Z1701 65),(R Z5263 u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2635 u52 52),(R Z5709 u102 102),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4006 u76 76) u102 102),Z7062,(R Z296 u102 102)⟩,⟨Z1088,Z4935,Z1088,Z1088⟩,⟨Z1947,(R (R (R Z5363 u26 26) u90 90) u102 102),Z1947,Z1947⟩,⟨(R u121 Z2949 121),(R Z6001 u4 4),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z473,(R (R (R Z4267 u26 26) u90 90) u100 100),Z7220,Z473⟩,⟨(R u121 Z1276 121),Z5041,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2202,(R Z5464 u107 107),Z2202,Z2202⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),(R Z6734 u4 4),(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z681,(R Z4554 u107 107),(R Z7445 u28 28),Z681⟩,⟨Z1554,(R (R Z5160 u84 84) u107 107),Z1554,Z1554⟩,⟨(R u126 Z2390 126),(R Z5598 u102 102),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3534,(R Z6814 u4 4),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3784,(R Z6936 u28 28),(R u1 Z44 1)⟩,⟨Z883,(R (R (R Z4840 u76 76) u100 100) u107 107),Z7714,Z883⟩,⟨Z1746,Z5296,Z1746,Z1746⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z5737 u102 102),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4057 u26 26) u90 90),Z7087,(R u71 Z327 71)⟩,⟨(R Z1124 u118 118),(R Z4955 u102 102),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2010 71),(R (R (R Z5383 u26 26) u90 90) u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6114,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4292 u26 26) u90 90),(R Z7253 u28 28),(R Z540 u76 76)⟩,⟨Z1372,(R (R (R Z5075 u26 26) u84 84) u90 90),Z1372,Z1372⟩,⟨Z2253,Z5502,Z2253,Z2253⟩,⟨Z3375,(R Z6752 u4 4),Z3375,Z3375⟩⟩,⟨⟨Z703,(R Z4620 u107 107),Z7497,Z703⟩,⟨Z1585,(R (R (R Z5196 u26 26) u90 90) u100 100),Z1585,Z1585⟩,⟨Z2454,Z5626,Z2454,Z2454⟩,⟨Z3610,(R (R Z6843 u4 4) u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3861,(R Z6982 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z938,(R (R Z4868 u76 76) u107 107),(R (R Z7745 u28 28) u111 111),Z938⟩,⟨Z1791,(R (R Z5325 u26 26) u90 90),Z1791,Z1791⟩,⟨Z2843,Z5777,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z363 71),Z4096,Z7124,(R u71 Z363 71)⟩,⟨(R u71 Z1158 71),(R (R Z4991 u100 100) u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2089 57),(R (R Z5407 u26 26) u90 90),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3057 121),Z6509,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z620,(R Z4379 u102 102),Z7309,Z620⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5100 u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z5530 u100 100),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3439,(R Z6773 u4 4),Z3439,Z3439⟩⟩,⟨⟨(R u71 Z745 71),(R Z4736 u76 76),(R Z7530 u28 28),(R u71 Z745 71)⟩,⟨Z1605,Z5220,Z1605,Z1605⟩,⟨(R (R Z2503 u111 111) u128 128),(R (R Z5657 u100 100) u102 102),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3649,(R Z6864 u4 4),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3883,(R Z7031 u111 111),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1046 u53 53),(R Z4908 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1894 u53 53),(R (R (R Z5343 u26 26) u90 90) u107 107),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2868,Z5827,Z2868,Z2868⟩⟩,⟨⟨(R u65 Z415 65),(R Z4206 u100 100),(R Z7167 u111 111),(R u65 Z415 65)⟩,⟨Z1203,(R Z5012 u107 107),Z1203,Z1203⟩,⟨Z2167,Z5436,Z2167,Z2167⟩,⟨(R u62 Z3182 62),(R Z6714 u4 4),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z651,(R Z4484 u100 100),Z7402,Z651⟩,⟨Z1485,(R (R Z5130 u84 84) u100 100),Z1485,Z1485⟩,⟨Z2348,Z5560,Z2348,Z2348⟩,⟨Z3500,(R Z6794 u4 4),Z3500,Z3500⟩⟩,⟨⟨Z783,(R (R Z4772 u76 76) u100 100),(R Z7588 u28 28),Z783⟩,⟨Z1649,Z5240,Z1649,Z1649⟩,⟨Z2566,(R (R Z5679 u100 100) u107 107),Z2566,Z2566⟩,⟨Z3696,Z6890,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3759,Z6919,(R u65 Z28 65)⟩,⟨(R u65 Z843 65),(R Z4800 u76 76),Z7654,(R u65 Z843 65)⟩,⟨Z1714,Z5269,Z1714,Z1714⟩,⟨(R u116 Z2642 116),(R Z5715 u102 102),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u7 Z307 7),(R Z4012 u76 76),Z7069,(R u7 Z307 7)⟩,⟨(R Z1098 u30 30),(R (R (R Z4940 u26 26) u90 90) u100 100),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1977,(R (R (R Z5367 u26 26) u90 90) u102 102),Z1977,Z1977⟩,⟨(R u121 Z2955 121),(R Z6010 u4 4),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4273 u26 26) u90 90),Z7232,(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1282 u90 90),(R Z5060 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2212,(R Z5474 u107 107),Z2212,Z2212⟩,⟨Z3319,(R Z6739 u4 4),Z3319,Z3319⟩⟩,⟨⟨Z687,Z4560,(R Z7449 u28 28),Z687⟩,⟨Z1566,(R Z5166 u84 84),Z1566,Z1566⟩,⟨Z2403,(R Z5602 u102 102),Z2403,Z2403⟩,⟨Z3550,(R Z6823 u4 4),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3822,Z6940,(R u65 Z64 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4847 u76 76) u100 100),Z7723,(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5306,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u117 Z2761 117),(R Z5746 u102 102),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z331 71),Z4067,Z7091,(R u71 Z331 71)⟩,⟨(R Z1128 u118 118),Z4965,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2022 71),(R (R (R Z5389 u26 26) u90 90) u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3021 57),(R Z6195 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4311 u26 26) u90 90),Z7274,(R Z545 u107 107)⟩,⟨Z1376,(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),Z1376,Z1376⟩,⟨Z2257,Z5511,Z2257,Z2257⟩,⟨Z3384,(R Z6756 u4 4),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z713 7),Z4648,Z7506,(R u7 Z713 7)⟩,⟨Z1590,(R (R Z5200 u26 26) u90 90),Z1590,Z1590⟩,⟨Z2461,Z5632,Z2461,Z2461⟩,⟨Z3614,(R Z6848 u4 4),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3866,(R Z6993 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z966 u84 84),(R (R Z4875 u76 76) u107 107),(R Z7755 u28 28),(R Z966 u84 84)⟩,⟨(R Z1817 u107 107),(R (R (R Z5329 u26 26) u90 90) u102 102),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z5794 u107 107),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4127 u26 26) u84 84) u90 90),(R Z7130 u28 28),(R u71 Z367 71)⟩,⟨(R u71 Z1167 71),(R Z4995 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),(R Z5419 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6542 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z626,Z4393,Z7326,Z626⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5108 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2316,(R Z5537 u102 102),Z2316,Z2316⟩,⟨Z3451,(R Z6780 u4 4),Z3451,Z3451⟩⟩,⟨⟨Z761,(R Z4746 u76 76),Z7542,Z761⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5224 u102 102),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2507,(R (R Z5663 u100 100) u107 107),Z2507,Z2507⟩,⟨Z3656,(R Z6869 u4 4),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z261,(R Z3939 u107 107),Z7040,Z261⟩,⟨(R u117 Z1053 117),(R (R Z4912 u84 84) u107 107),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1914 117),(R (R Z5347 u26 26) u90 90),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z5845,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z4221,Z7190,(R u65 Z424 65)⟩,⟨(R u120 Z1212 120),Z5019,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2175,(R (R Z5443 u100 100) u102 102),Z2175,Z2175⟩,⟨(R u126 Z3206 126),(R Z6718 u4 4),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z656,(R Z4506 u100 100),Z7410,Z656⟩,⟨(R Z1496 u125 125),(R (R Z5138 u84 84) u102 102),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u62 Z2358 62),Z5571,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3509,(R Z6799 u4 4),Z3509,Z3509⟩⟩,⟨⟨Z794,(R Z4782 u76 76),(R Z7592 u28 28),Z794⟩,⟨(R Z1657 u128 128),Z5246,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2585,(R Z5685 u100 100),Z2585,Z2585⟩,⟨Z3712,Z6894,Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3722,Z6900,(R u1 Z15 1)⟩,⟨(R Z805 u76 76),(R (R (R (R Z4787 u26 26) u76 76) u90 90) u100 100),Z7608,(R Z805 u76 76)⟩,⟨(R u1 Z1672 1),(R Z5251 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2611 u118 118),(R Z5692 u100 100),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨Z270,(R Z3983 u76 76),(R Z7050 u111 111),Z270⟩,⟨(R u117 Z1067 117),(R (R Z4921 u26 26) u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1931,(R (R (R (R Z5354 u26 26) u90 90) u100 100) u107 107),Z1931,Z1931⟩,⟨(R u57 Z2942 57),(R Z5955 u4 4),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z436,Z4231,(R Z7205 u28 28),Z436⟩,⟨(R u120 Z1228 120),(R Z5028 u107 107),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2186,(R Z5448 u100 100),Z2186,Z2186⟩,⟨(R Z3232 u64 64),(R Z6724 u4 4),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z674,(R Z4523 u102 102),(R Z7434 u28 28),Z674⟩,⟨(R u126 Z1535 126),(R (R Z5143 u84 84) u102 102),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 Z2367 62),(R (R Z5587 u100 100) u102 102),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3519,(R Z6805 u4 4),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3773,Z6925,(R u65 Z33 65)⟩,⟨(R u65 Z853 65),(R (R Z4826 u76 76) u100 100),(R Z7691 u28 28),(R u65 Z853 65)⟩,⟨Z1724,(R Z5283 u107 107),Z1724,Z1724⟩,⟨(R u116 Z2647 116),(R Z5725 u102 102),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4024 u76 76),Z7076,(R u71 Z319 71)⟩,⟨Z1104,(R (R Z4945 u26 26) u90 90),Z1104,Z1104⟩,⟨(R u7 Z1990 7),(R (R Z5374 u26 26) u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2963 121),Z6043,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z499,(R (R (R Z4280 u26 26) u90 90) u107 107),Z7243,Z499⟩,⟨(R Z1362 u28 28),(R Z5065 u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2246,Z5486,Z2246,Z2246⟩,⟨Z3326,(R Z6744 u4 4),Z3326,Z3326⟩⟩,⟨⟨Z693,(R Z4594 u107 107),Z7475,Z693⟩,⟨Z1578,(R Z5182 u84 84),Z1578,Z1578⟩,⟨Z2411,Z5616,Z2411,Z2411⟩,⟨Z3579,(R Z6833 u4 4),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3833,Z6955,(R u65 Z69 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4857 u76 76) u102 102),(R Z7736 u28 28),(R (R Z916 u84 84) u90 90)⟩,⟨Z1768,(R (R (R Z5316 u26 26) u90 90) u102 102),Z1768,Z1768⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z5761,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4080 u102 102),Z7101,(R u7 Z337 7)⟩,⟨(R u7 Z1139 7),(R Z4979 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2054 u56 56),(R (R Z5396 u26 26) u90 90),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z3032 57),(R Z6338 u111 111),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4334 u107 107),Z7298,(R Z569 u28 28)⟩,⟨Z1388,(R (R (R Z5086 u26 26) u84 84) u90 90),Z1388,Z1388⟩,⟨Z2262,Z5516,Z2262,Z2262⟩,⟨Z3413,(R (R Z6761 u4 4) u111 111),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z722 7),Z4667,Z7518,(R u7 Z722 7)⟩,⟨Z1597,(R (R Z5207 u26 26) u90 90),Z1597,Z1597⟩,⟨(R Z2478 u64 64),Z5645,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3619,(R (R Z6853 u4 4) u111 111),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z3876,(R (R Z6998 u28 28) u111 111),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4884 u76 76),(R Z7791 u111 111),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z1839 u52 52),(R (R Z5334 u26 26) u90 90),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u120 Z2857 120),(R Z5809 u107 107),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z387,(R (R Z4154 u84 84) u107 107),Z7146,Z387⟩,⟨(R u71 Z1175 71),(R (R Z5003 u102 102) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2136,Z5425,Z2136,Z2136⟩,⟨(R u116 Z3106 116),Z6615,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z635,Z4419,(R Z7354 u28 28),Z635⟩,⟨(R Z1470 u30 30),(R Z5120 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2330,Z5549,Z2330,Z2330⟩,⟨Z3469,(R Z6786 u4 4),Z3469,Z3469⟩⟩,⟨⟨Z774,(R (R Z4755 u76 76) u84 84),Z7560,Z774⟩,⟨Z1635,Z5233,Z1635,Z1635⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5670 u100 100),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3672,(R (R Z6878 u4 4) u111 111),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3739,Z6906,(R u65 Z21 65)⟩,⟨(R Z809 u76 76),(R (R (R Z4791 u26 26) u76 76) u90 90),(R Z7633 u28 28),(R Z809 u76 76)⟩,⟨(R u65 Z1695 65),(R (R Z5259 u102 102) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2632,(R Z5701 u100 100),Z2632,Z2632⟩⟩,⟨⟨Z290,(R (R (R Z3988 u26 26) u76 76) u90 90),Z7059,Z290⟩,⟨Z1079,Z4930,Z1079,Z1079⟩,⟨Z1940,(R (R (R Z5358 u26 26) u90 90) u100 100),Z1940,Z1940⟩,⟨(R u57 Z2946 57),(R (R Z5990 u4 4) u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z462,(R (R Z4260 u26 26) u90 90),(R Z7212 u111 111),Z462⟩,⟨(R u57 Z1253 57),Z5036,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2196,(R (R Z5455 u102 102) u107 107),Z2196,Z2196⟩,⟨Z3255,(R Z6731 u4 4),Z3255,Z3255⟩⟩,⟨⟨(R Z678 u30 30),(R Z4528 u102 102),Z7439,(R Z678 u30 30)⟩,⟨(R u126 Z1546 126),(R Z5152 u84 84),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2380 126),(R Z5591 u100 100),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3525,(R Z6811 u4 4),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3780,Z6931,(R u1 Z41 1)⟩,⟨Z864,(R Z4837 u76 76),Z7699,Z864⟩,⟨Z1730,Z5291,Z1730,Z1730⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z5732 u102 102),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4047 u76 76),Z7083,(R u71 Z324 71)⟩,⟨Z1110,(R (R Z4951 u26 26) u90 90),Z1110,Z1110⟩,⟨(R u7 Z1996 7),(R (R Z5380 u26 26) u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6081,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z515,(R (R Z4287 u26 26) u90 90),(R Z7250 u28 28),Z515⟩,⟨Z1368,(R Z5072 u84 84),Z1368,Z1368⟩,⟨Z2250,Z5493,Z2250,Z2250⟩,⟨Z3341,(R Z6749 u4 4),Z3341,Z3341⟩⟩,⟨⟨Z700,(R Z4602 u107 107),(R Z7491 u28 28),Z700⟩,⟨Z1582,(R (R Z5193 u26 26) u90 90),Z1582,Z1582⟩,⟨Z2423,(R Z5623 u107 107),Z2423,Z2423⟩,⟨Z3595,(R (R Z6840 u4 4) u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3858,(R Z6972 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z924,(R Z4862 u76 76),(R Z7741 u28 28),Z924⟩,⟨Z1782,(R (R Z5320 u26 26) u90 90),Z1782,Z1782⟩,⟨(R u62 Z2792 62),Z5769,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z344 7),Z4092,Z7107,(R u7 Z344 7)⟩,⟨(R u7 Z1146 7),Z4986,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R Z5402 u26 26) u90 90),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u121 Z3046 121),Z6419,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z599,Z4348,Z7302,Z599⟩,⟨Z1392,(R Z5094 u84 84),Z1392,Z1392⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R Z5523 u100 100) u107 107),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3427,(R Z6770 u4 4),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z736 71),Z4702,(R Z7526 u28 28),(R u71 Z736 71)⟩,⟨Z1602,(R Z5211 u102 102),Z1602,Z1602⟩,⟨Z2495,(R (R (R Z5654 u100 100) u102 102) u107 107),Z2495,Z2495⟩,⟨Z3642,(R Z6859 u4 4),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3880,Z7012,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,(R Z4903 u76 76),(R Z7824 u111 111),Z1023⟩,⟨Z1871,(R (R (R Z5340 u26 26) u90 90) u100 100),Z1871,Z1871⟩,⟨(R u117 Z2863 117),Z5821,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4191 u26 26) u90 90),Z7154,(R u1 Z398 1)⟩,⟨Z1193,(R Z5007 u102 102),Z1193,Z1193⟩,⟨Z2161,(R Z5432 u102 102),Z2161,Z2161⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6690 u111 111),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z647,(R (R Z4478 u100 100) u107 107),(R (R Z7359 u28 28) u111 111),Z647⟩,⟨Z1476,(R Z5126 u84 84),Z1476,Z1476⟩,⟨(R (R Z2345 u111 111) u125 125),(R Z5557 u107 107),(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,⟨Z3473,(R (R Z6790 u4 4) u111 111),Z3473,Z3473⟩⟩,⟨⟨Z779,(R (R Z4766 u76 76) u84 84),Z7572,Z779⟩,⟨Z1643,Z5237,Z1643,Z1643⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z5674 u100 100) u107 107),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3689,Z6887,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3754,Z6912,(R u65 Z25 65)⟩,⟨(R u1 Z823 1),(R (R (R Z4797 u26 26) u76 76) u90 90),(R Z7646 u28 28),(R u1 Z823 1)⟩,⟨(R u65 Z1703 65),(R Z5266 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2637 u52 52),(R Z5710 u102 102),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4008 u76 76) u102 102),Z7063,(R Z297 u102 102)⟩,⟨Z1089,(R (R Z4937 u26 26) u90 90),Z1089,Z1089⟩,⟨Z1948,(R (R (R (R Z5364 u26 26) u90 90) u102 102) u107 107),Z1948,Z1948⟩,⟨(R u121 Z2951 121),(R Z6002 u4 4),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z484,(R (R (R Z4268 u26 26) u90 90) u100 100),Z7221,Z484⟩,⟨(R u121 Z1277 121),Z5049,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2207,Z5466,Z2207,Z2207⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),(R Z6735 u4 4),(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z682,(R Z4555 u107 107),(R Z7446 u28 28),Z682⟩,⟨Z1557,(R (R Z5163 u84 84) u107 107),Z1557,Z1557⟩,⟨(R u126 Z2393 126),(R (R Z5599 u102 102) u107 107),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3545,(R (R Z6815 u4 4) u111 111),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3787,Z6937,(R u1 Z45 1)⟩,⟨Z887,(R (R Z4841 u76 76) u100 100),Z7718,Z887⟩,⟨Z1758,Z5297,Z1758,Z1758⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R Z5738 u102 102),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4059 u26 26) u90 90),Z7088,(R u71 Z328 71)⟩,⟨(R Z1125 u118 118),Z4956,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2013 71),(R (R (R Z5384 u26 26) u90 90) u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3018,(R Z6130 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4295 u26 26) u90 90),(R (R Z7254 u28 28) u111 111),(R (R Z541 u76 76) u107 107)⟩,⟨Z1373,(R (R (R (R Z5076 u26 26) u84 84) u90 90) u100 100),Z1373,Z1373⟩,⟨Z2254,Z5508,Z2254,Z2254⟩,⟨Z3378,(R Z6753 u4 4),Z3378,Z3378⟩⟩,⟨⟨Z704,Z4623,(R Z7498 u111 111),Z704⟩,⟨Z1586,(R (R (R Z5197 u26 26) u90 90) u102 102),Z1586,Z1586⟩,⟨Z2455,Z5627,Z2455,Z2455⟩,⟨Z3611,(R (R Z6844 u4 4) u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3862,Z6986,(R u71 (R u65 Z125 65) 71)⟩,⟨Z940,(R (R Z4869 u76 76) u107 107),(R Z7749 u28 28),Z940⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5326 u26 26) u90 90),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R (R Z2848 u53 53) u56 56),Z5778,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z364 71),Z4099,(R Z7125 u111 111),(R u71 Z364 71)⟩,⟨(R u71 Z1161 71),(R Z4992 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2095 57),(R (R Z5410 u26 26) u90 90),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3059 121),Z6511,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z621,(R Z4380 u102 102),Z7314,Z621⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5101 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2295,(R Z5531 u100 100),Z2295,Z2295⟩,⟨Z3443,(R Z6774 u4 4),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4739 u76 76) u100 100),Z7533,(R u71 Z748 71)⟩,⟨Z1606,Z5221,Z1606,Z1606⟩,⟨(R (R Z2504 u111 111) u128 128),(R (R Z5658 u100 100) u102 102),(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,⟨Z3651,(R Z6865 u4 4),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3885,Z7037,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1047 u53 53),(R (R Z4909 u84 84) u100 100),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R Z1897 u53 53),(R (R Z5344 u26 26) u90 90),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z5830,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u65 Z418 65),Z4216,(R Z7178 u28 28),(R u65 Z418 65)⟩,⟨(R Z1205 u56 56),Z5013,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2169,Z5437,Z2169,Z2169⟩,⟨(R u62 Z3191 62),(R Z6715 u4 4),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z652,(R Z4486 u100 100),Z7405,Z652⟩,⟨Z1487,(R (R Z5132 u84 84) u100 100),Z1487,Z1487⟩,⟨(R u62 Z2351 62),Z5565,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3501,(R Z6795 u4 4),Z3501,Z3501⟩⟩,⟨⟨Z784,(R (R Z4773 u76 76) u102 102),(R Z7589 u28 28),Z784⟩,⟨(R Z1654 u128 128),Z5241,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2581 u52 52),(R Z5680 u100 100),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3707,(R Z6891 u28 28),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3760,Z6920,(R u65 Z29 65)⟩,⟨(R u65 Z845 65),(R (R Z4804 u76 76) u107 107),(R Z7682 u111 111),(R u65 Z845 65)⟩,⟨Z1715,Z5271,Z1715,Z1715⟩,⟨(R u116 Z2643 116),(R Z5716 u102 102),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4014 u76 76) u107 107),(R Z7072 u28 28),(R u7 Z308 7)⟩,⟨(R Z1100 u30 30),(R (R (R Z4941 u26 26) u90 90) u102 102),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1981 7),(R (R (R Z5368 u26 26) u90 90) u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2956 121),(R Z6014 u4 4),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4275 u26 26) u90 90),(R Z7235 u111 111),(R (R Z490 u76 76) u90 90)⟩,⟨Z1341,(R (R Z5061 u84 84) u100 100),Z1341,Z1341⟩,⟨Z2242,(R Z5475 u107 107),Z2242,Z2242⟩,⟨Z3320,(R Z6740 u4 4),Z3320,Z3320⟩⟩,⟨⟨Z689,Z4564,(R (R Z7450 u28 28) u111 111),Z689⟩,⟨Z1568,(R Z5170 u84 84),Z1568,Z1568⟩,⟨Z2404,(R Z5606 u102 102),Z2404,Z2404⟩,⟨Z3572,(R (R Z6826 u4 4) u111 111),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,Z6941,(R u65 Z65 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4849 u76 76) u102 102),(R Z7727 u111 111),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1762 u100 100),Z5312,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u117 Z2764 117),(R Z5752 u102 102),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z332 71),Z4071,Z7094,(R u71 Z332 71)⟩,⟨Z1129,Z4966,Z1129,Z1129⟩,⟨Z2030,(R (R Z5390 u26 26) u90 90),Z2030,Z2030⟩,⟨(R u57 Z3022 57),Z6219,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z547,Z4316,Z7283,Z547⟩,⟨Z1377,(R (R (R Z5080 u26 26) u84 84) u90 90),Z1377,Z1377⟩,⟨Z2258,(R Z5512 u107 107),Z2258,Z2258⟩,⟨Z3385,(R Z6757 u4 4),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z714 7),Z4651,Z7508,(R u7 Z714 7)⟩,⟨Z1591,(R (R Z5201 u26 26) u90 90),Z1591,Z1591⟩,⟨Z2463,Z5633,Z2463,Z2463⟩,⟨Z3615,(R Z6849 u4 4),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3868,(R Z6994 u28 28),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z967 u84 84),(R Z4876 u76 76),(R Z7759 u28 28),(R Z967 u84 84)⟩,⟨Z1819,(R (R Z5330 u26 26) u90 90),Z1819,Z1819⟩,⟨(R u120 (R u117 Z2853 117) 120),(R Z5796 u107 107),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4128 u26 26) u84 84) u90 90),(R Z7131 u28 28),(R u71 Z368 71)⟩,⟨(R u71 Z1169 71),(R Z4996 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2119 121),(R Z5420 u102 102),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6543 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z628,Z4395,(R Z7333 u28 28),Z628⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5114 u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2318,(R Z5540 u102 102),Z2318,Z2318⟩,⟨Z3452,(R Z6782 u4 4),Z3452,Z3452⟩⟩,⟨⟨Z764,(R Z4749 u76 76),Z7548,Z764⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5226 u107 107),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u57 Z2509 57),(R Z5664 u100 100),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3658,(R Z6870 u4 4),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z264,Z3942,Z7042,Z264⟩,⟨(R u117 Z1056 117),(R Z4914 u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1919 u102 102),(R (R Z5350 u26 26) u90 90),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z2938 57),Z5846,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4223,Z7195,(R u65 Z427 65)⟩,⟨(R u120 Z1217 120),Z5020,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2177,(R Z5444 u100 100),Z2177,Z2177⟩,⟨(R u126 Z3209 126),(R Z6719 u4 4),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z657,(R Z4510 u100 100),(R Z7413 u28 28),Z657⟩,⟨(R Z1497 u125 125),(R (R (R Z5139 u84 84) u102 102) u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u62 Z2360 62),Z5576,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3510,(R Z6800 u4 4),Z3510,Z3510⟩⟩,⟨⟨Z798,(R Z4783 u76 76),(R Z7593 u28 28),Z798⟩,⟨(R Z1658 u128 128),(R (R Z5247 u100 100) u102 102),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2586 u52 52),(R Z5686 u100 100),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3713,Z6895,Z3713,Z3713⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37299 ok37299)
