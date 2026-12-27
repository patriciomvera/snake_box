import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s40677 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375389) (lf 999900283486847014) (lf 57349)) (node (lf 11476983971) (lf 1026940571136852058) (lf 11476983971) (lf 11476983971)) (node (lf 15369543813) (lf 8412580083304722071596) (lf 15369543813) (lf 15369543813)) (node (lf 15504007363) (lf 108860778963014) (lf 15504007363) (lf 15504007363))) (node (node (lf 1400971) (lf 3178833) (lf 1400971) (lf 1400971)) (node (lf 59926672416805) (lf 426008) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027366541) (lf 1053962166686400564) (lf 14027366541) (lf 14027366541)) (node (lf 66527500738601) (lf 738667313829806092) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5570224147) (lf 3408255) (lf 5570224147) (lf 5570224147)) (node (lf 1466531) (lf 10469408796) (lf 1466531) (lf 1466531)) (node (lf 51132995624981) (lf 109964048269376) (lf 51132995624981) (lf 51132995624981)) (node (lf 1144045712696787118) (lf 891806193835098154) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 88521223397525) (lf 1053936877918584843) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691372703) (lf 426024) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101304989) (lf 139652204838996) (lf 15101304989) (lf 15101304989)) (node (lf 1941725) (lf 828759097855049740) (lf 1941725) (lf 1941725)))) (node (node (node (lf 1335431) (lf 3457321) (lf 1071965575314260038) (lf 1335431)) (node (lf 125905692565667) (lf 15301640199) (lf 125905692565667) (lf 125905692565667)) (node (lf 15503794375) (lf 8412697176895033917484) (lf 15503794375) (lf 15503794375)) (node (lf 125909316706469) (lf 1103478675661520916) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 11611119757) (lf 3162463) (lf 11611119757) (lf 11611119757)) (node (lf 1062944631225090188) (lf 1053958868151468056) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6375989323) (lf 15435874356) (lf 6375989323) (lf 6375989323)) (node (lf 61030076801067) (lf 882786899952435220) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 46732801155093) (lf 109960223064088) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015777091763) (lf 8633977032190565351452) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728663) (lf 8486529200181396406336) (lf 1728663) (lf 1728663)) (node (lf 111830139851395718072385586) (lf 936853185225162814) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6375612447) (lf 128649974415367) (lf 6375612447) (lf 6375612447)) (node (lf 106115691389105) (lf 1008922871206674472) (lf 106115691389105) (lf 106115691389105)) (node (lf 17114603743) (lf 14630715482) (lf 17114603743) (lf 17114603743)) (node (lf 140204310257855) (lf 828753600833699860) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 9463472261) (lf 3506485) (lf 9463472261) (lf 9463472261)) (node (lf 127005875298467) (lf 17046683659) (lf 127005875298467) (lf 127005875298467)) (node (lf 13490512009) (lf 126455380754476) (lf 13490512009) (lf 13490512009)) (node (lf 65427854647335) (lf 1103486373316771876) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1302663) (lf 3457383) (lf 1302663) (lf 1302663)) (node (lf 16040468655) (lf 15704342552) (lf 16040468655) (lf 16040468655)) (node (lf 1712209) (lf 8265096208204882935862) (lf 1712209) (lf 1712209)) (node (lf 1071986469458493610) (lf 1044917586049695766) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 84022336846697872777953286) (lf 954848892238331932) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653869361651826838) (lf 8634085118581622439964) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101239497) (lf 9371954905720602493000) (lf 15101239497) (lf 15101239497)) (node (lf 2007269) (lf 5682263784414951669772) (lf 2007269) (lf 2007269))) (node (node (lf 1318945) (lf 1026920777309929483) (lf 1318945) (lf 1318945)) (node (lf 4765294659) (lf 1035953265466703912) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401457348688) (lf 9371981942711529554020) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326211) (lf 828753601236353050) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1237127) (lf 3547567) (lf 1237127) (lf 1237127)) (node (lf 10994466657705893576714) (lf 123151745089560) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13893198019) (lf 1008911876090232884) (lf 13893198019) (lf 13893198019)) (node (lf 131407143297191) (lf 134703463465030) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11879456909) (lf 3424633) (lf 11879456909) (lf 11879456909)) (node (lf 106114751783085) (lf 774704901304713244) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107603027) (lf 1008906380142968886) (lf 6107603027) (lf 6107603027)) (node (lf 69826438324303) (lf 999887087334047776) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10537361555) (lf 119852807553035) (lf 10537361555) (lf 10537361555)) (node (lf 1564735) (lf 94561490010152) (lf 1564735) (lf 1564735)) (node (lf 999920078253801626) (lf 9371927890719907987540) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 1693419988264583272) (lf 6272586616372495335436) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1008894837821505680) (lf 13422911560) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 55531042054213) (lf 981879282806980652) (lf 55531042054213) (lf 55531042054213)) (node (lf 17248821457) (lf 134699570757644) (lf 17248821457) (lf 17248821457)) (node (lf 3293455) (lf 828755800930730020) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 548875) (lf 3522845) (lf 828759099868315690) (lf 548875)) (node (lf 15235113123) (lf 119855828107354) (lf 15235113123) (lf 15235113123)) (node (lf 56629748359235) (lf 8265042159511796252716) (lf 56629748359235) (lf 56629748359235)) (node (lf 8634112179769926238370) (lf 134705073684574) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 9887580933094851559428) (lf 3293521) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11068532859376786292772) (lf 1026920777309929496) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1062970472298791108) (lf 1026943867054456884) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 13282196222757367775272) (lf 855760904141651980) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 14161191059) (lf 85770966892555) (lf 14161191059) (lf 14161191059)) (node (lf 1387172460461703188) (lf 8043600157037493141532) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12544308438262509879316) (lf 116561118134336) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 958563) (lf 936845488643768368) (lf 958563) (lf 958563))) (node (node (lf 121506572230805) (lf 11543863340) (lf 121506572230805) (lf 121506572230805)) (node (lf 12819292335) (lf 981884780365135912) (lf 12819292335) (lf 12819292335)) (node (lf 1826911) (lf 123159932829786) (lf 1826911) (lf 1826911)) (node (lf 14093884496544902529118) (lf 936849886958714892) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1597579) (lf 3391789) (lf 1071984267011932264) (lf 1597579)) (node (lf 1026915284114751620) (lf 15435874315) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1646665) (lf 981879284820557868) (lf 1646665) (lf 1646665)) (node (lf 130307497435301) (lf 1103490770289606676) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 647179) (lf 3342687) (lf 647179) (lf 647179)) (node (lf 3288719399) (lf 1026940568519524376) (lf 3288719399) (lf 3288719399)) (node (lf 7449862223) (lf 128650914381876) (lf 7449862223) (lf 7449862223)) (node (lf 109412288167125515646877738) (lf 999880490264281108) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 83418980732527781374738436) (lf 123154362794008) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015777091735) (lf 8265096193911231774748) (lf 105015777091735) (lf 105015777091735)) (node (lf 2023623) (lf 128655746220096) (lf 2023623) (lf 2023623)) (node (lf 2007219) (lf 999906878543347780) (lf 2007219) (lf 2007219))) (node (node (lf 6375596055) (lf 425991) (lf 6375596055) (lf 6375596055)) (node (lf 141300197744817) (lf 14227767336) (lf 141300197744817) (lf 141300197744817)) (node (lf 17114587355) (lf 125359358771296) (lf 17114587355) (lf 17114587355)) (node (lf 1153061708849987774) (lf 855785094202769428) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 10000375941) (lf 3522871) (lf 10000375941) (lf 10000375941)) (node (lf 1035927981061849222) (lf 774704900767711256) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15638012101) (lf 11543707692) (lf 15638012101) (lf 15638012101)) (node (lf 128108608643271) (lf 1103478676869480486) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1695903) (lf 3391851) (lf 1695903) (lf 1695903)) (node (lf 12819226791) (lf 774704900767809564) (lf 12819226791) (lf 12819226791)) (node (lf 1513254010252492816) (lf 116560447045686) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 7315742821) (lf 891797397742075930) (lf 7315742821) (lf 7315742821))) (node (node (lf 12282159251) (lf 10470088732) (lf 12282159251) (lf 12282159251)) (node (lf 1515702) (lf 8486529180390187106332) (lf 1515702) (lf 1515702)) (node (lf 52232909840411) (lf 1026930674257133640) (lf 52232909840411) (lf 52232909840411)) (node (lf 8121147495) (lf 6272559594774731063308) (lf 8121147495) (lf 8121147495))) (node (node (lf 53330676293661) (lf 100064618807350) (lf 53330676293661) (lf 53330676293661)) (node (lf 6644359235) (lf 1144039658134208552) (lf 6644359235) (lf 6644359235)) (node (lf 1585320401323032608) (lf 15301804132) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3514795) (lf 828752502127362080) (lf 3514795) (lf 3514795)))) (node (node (node (lf 900799099506311300) (lf 3162439) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11611234467) (lf 954857684640038936) (lf 11611234467) (lf 11611234467)) (node (lf 15772246211) (lf 109959216431156) (lf 15772246211) (lf 15772246211)) (node (lf 8781695141208057757862) (lf 134706147819630) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 14026940553) (lf 3539321) (lf 14026940553) (lf 14026940553)) (node (lf 97318457409680) (lf 8264916049926136627228) (lf 97318457409680) (lf 97318457409680)) (node (lf 6107586579) (lf 125356540198966) (lf 6107586579) (lf 6107586579)) (node (lf 13503516619794991923246) (lf 792723703497883684) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14698111123) (lf 327691) (lf 14698111123) (lf 14698111123)) (node (lf 69823216672815) (lf 1008900880973791272) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510321755) (lf 9371954912317672259668) (lf 6510321755) (lf 6510321755)) (node (lf 1007723) (lf 7231844329804901122060) (lf 1007723) (lf 1007723))) (node (node (lf 1008911880453062800) (lf 981901273039798283) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 13490495683) (lf 11543150636) (lf 13490495683) (lf 13490495683)) (node (lf 9445746397716005126304) (lf 134700241846294) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3227927) (lf 828759099465662500) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277089) (lf 909828291610361904) (lf 77978150488493595035746308)) (node (lf 29140078370853) (lf 1035951068658057312) (lf 29140078370853) (lf 29140078370853)) (node (lf 12027736542807803314182) (lf 8265096202707324796972) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 59930162274341) (lf 1103472078054785036) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 95117487743109) (lf 3424597) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318390292621) (lf 1026926274868150296) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062970471896088716) (lf 123153356161076) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 128108541542600) (lf 1044912088491556876) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 12013756563) (lf 126452897726475) (lf 12013756563) (lf 12013756563)) (node (lf 30239992635415) (lf 9371765730346996776988) (lf 30239992635415) (lf 30239992635415)) (node (lf 14295916693) (lf 8634058116775067467840) (lf 14295916693) (lf 14295916693)) (node (lf 974931) (lf 107764488667204) (lf 974931) (lf 974931))) (node (node (lf 990879889489084564) (lf 116557292929076) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 17114325151) (lf 100063611633704) (lf 17114325151) (lf 17114325151)) (node (lf 12913153249393756454942) (lf 8634103167064992415834) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 141304358953199) (lf 7674521155976508391444) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 7158066364012550996100) (lf 3211569) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 15704342539) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 8634085127377715462188) (lf 57729796874309) (lf 57729796874309)) (node (lf 9003074083391570215076) (lf 1103512760522489876) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1187979) (lf 3490145) (lf 1187979) (lf 1187979)) (node (lf 4228243499) (lf 1026943867054456856) (lf 4228243499) (lf 4228243499)) (node (lf 16040730831) (lf 139646433427508) (lf 16040730831) (lf 16040730831)) (node (lf 130307900334251) (lf 738672811387944982) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 954848892909928580) (lf 1105944) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015642841239) (lf 954848890963263516) (lf 105015642841239) (lf 105015642841239)) (node (lf 14967005335) (lf 8486457146985404858440) (lf 14967005335) (lf 14967005335)) (node (lf 1859795) (lf 999907978054975558) (lf 1859795) (lf 1859795))) (node (node (lf 12819112095) (lf 9060679732) (lf 12819112095) (lf 12819112095)) (node (lf 141300197695649) (lf 1035947767908483112) (lf 141300197695649) (lf 141300197695649)) (node (lf 17114587343) (lf 126458870415456) (lf 17114587343) (lf 17114587343)) (node (lf 17249067201) (lf 1044936278552674324) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 13221666949) (lf 3277119) (lf 13221666949) (lf 13221666949)) (node (lf 57727112241189) (lf 1008892084880637976) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027399305) (lf 981884780365135924) (lf 14027399305) (lf 14027399305)) (node (lf 131407277777063) (lf 1103509463463952426) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 2214731789) (lf 3309935) (lf 2214731789) (lf 2214731789)) (node (lf 1450033) (lf 954848888546983964) (lf 1450033) (lf 1450033)) (node (lf 15101206735) (lf 8412697182392592056374) (lf 15101206735) (lf 15101206735)) (node (lf 1941739) (lf 747685508200841248) (lf 1941739) (lf 1941739))) (node (node (lf 1261025489527685140) (lf 85771236081692) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12819259547) (lf 9371972895929856196636) (lf 12819259547) (lf 12819259547)) (node (lf 104576584816600607743361050) (lf 9371999941716876279880) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 7986798647) (lf 7231790286609372577804) (lf 7986798647) (lf 7986798647))) (node (node (lf 87046201075363972919820304) (lf 12885426187) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15235326147) (lf 15704342568) (lf 15235326147) (lf 15235326147)) (node (lf 17248821471) (lf 15436021862) (lf 17248821471) (lf 17248821471)) (node (lf 3195149) (lf 8560081971703559094304) (lf 3195149) (lf 3195149)))) (node (node (node (lf 109960827576452) (lf 3293511) (lf 109960827576452) (lf 109960827576452)) (node (lf 15772016811) (lf 1053936877918584856) (lf 15772016811) (lf 15772016811)) (node (lf 8634058124478159274122) (lf 1035944469373550644) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1908841) (lf 1103509465611436106) (lf 1908841) (lf 1908841))) (node (node (lf 7674638256168252833928) (lf 3391869) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1466419) (lf 774704905868115996) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 9371981917422762115126) (lf 14295916691) (lf 14295916691)) (node (lf 131407411994799) (lf 1044925282631090212) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 18143888236557) (lf 819749693805658123) (lf 18143888236557) (lf 18143888236557)) (node (lf 11732696719620923834398) (lf 1144008871808172072) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 6510321693) (lf 1026937271326900308) (lf 6510321693) (lf 6510321693)) (node (lf 958573) (lf 7305649320498383061004) (lf 958573) (lf 958573))) (node (node (lf 6644080675) (lf 14228185172) (lf 6644080675) (lf 6644080675)) (node (lf 125908377182403) (lf 8043600165833586163756) (lf 125908377182403) (lf 125908377182403)) (node (lf 6778806339) (lf 134701584023594) (lf 6778806339) (lf 6778806339)) (node (lf 3408153) (lf 828755801064947750) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1335429) (lf 3227943) (lf 909831590682116158) (lf 1335429)) (node (lf 55528894308389) (lf 123154362990688) (lf 55528894308389) (lf 55528894308389)) (node (lf 13490512067) (lf 116559775957036) (lf 13490512067) (lf 13490512067)) (node (lf 107598678076771388835266596) (lf 1103509461450686476) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 11611021453) (lf 3391835) (lf 11611021453) (lf 11611021453)) (node (lf 97318390243469) (lf 1144019866924613656) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465223) (lf 15301640244) (lf 5436465223) (lf 5436465223)) (node (lf 61030211084363) (lf 747678911131074580) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 29139004465171) (lf 9060024344) (lf 29139004465171) (lf 29139004465171)) (node (lf 11437512784544503578662) (lf 105563585773596) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14295802005) (lf 8634085138372831739968) (lf 14295802005) (lf 14295802005)) (node (lf 1007667) (lf 122058139828318) (lf 1007667) (lf 1007667))) (node (node (lf 1302559) (lf 119852807651339) (lf 1302559) (lf 1302559)) (node (lf 175926223028272) (lf 981894675969933352) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025195727) (lf 1035947769116541018) (lf 123710025195727) (lf 123710025195727)) (node (lf 141304358887615) (lf 828750302298767380) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 4630618117) (lf 3375413) (lf 4630618117) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 1106040) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 110514274869385) (lf 8634103141776224976940) (lf 110514274869385) (lf 110514274869385)) (node (lf 61029942616103) (lf 1103509462792863776) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1695889) (lf 3424613) (lf 1695889) (lf 1695889)) (node (lf 7449600047) (lf 1053967664244621336) (lf 7449600047) (lf 7449600047)) (node (lf 14966972615) (lf 8265042165009354391606) (lf 14966972615) (lf 14966972615)) (node (lf 131407411765419) (lf 882787999464062998) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 116558702747780) (lf 774704900767711243) (lf 116558702747780) (lf 116558702747780)) (node (lf 7010591510958326464662) (lf 8634058096983858167836) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568218308758) (lf 119860189937736) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 991349) (lf 1044949471886901328) (lf 991349) (lf 991349))) (node (node (lf 14966579355) (lf 900819990092513334) (lf 14966579355) (lf 14966579355)) (node (lf 1153027620231119008) (lf 1026943867054456872) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 53332690051153) (lf 15033368672) (lf 53332690051153) (lf 53332690051153)) (node (lf 3227907) (lf 828759098526138390) (lf 3227907) (lf 3227907)))) (node (node (node (lf 188423) (lf 3408193) (lf 188423) (lf 188423)) (node (lf 1333122667058085924) (lf 85769960259608) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 1663051) (lf 12214255668) (lf 1663051) (lf 1663051)) (node (lf 131407143526567) (lf 1103496269726875696) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 5436088337) (lf 3391859) (lf 5436088337) (lf 5436088337)) (node (lf 91880723694654925561987088) (lf 1053928081825529884) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 15101206673) (lf 9371927874227233570870) (lf 15101206673) (lf 15101206673)) (node (lf 1941677) (lf 882793497022201888) (lf 1941677) (lf 1941677))) (node (node (lf 10404098780955983101962) (lf 109960223064104) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12752142490) (lf 9371999917527620468764) (lf 12752142490) (lf 12752142490)) (node (lf 122610245001371) (lf 8412697198885266473044) (lf 122610245001371) (lf 122610245001371)) (node (lf 2023655) (lf 8191020978444014092300) (lf 2023655) (lf 2023655))) (node (node (lf 123705863938193) (lf 1053952273028038728) (lf 123705863938193) (lf 123705863938193)) (node (lf 15235375299) (lf 139646433427496) (lf 15235375299) (lf 15235375299)) (node (lf 141302345490593) (lf 1144042956669255786) (lf 141302345490593) (lf 141302345490593)) (node (lf 3162383) (lf 1044936279357980704) (lf 3162383) (lf 3162383)))) (node (node (node (lf 352267) (lf 3162443) (lf 352267) (lf 352267)) (node (lf 26941055131685) (lf 119852807651352) (lf 26941055131685) (lf 26941055131685)) (node (lf 14832722117) (lf 1144030862041055284) (lf 14832722117) (lf 14832722117)) (node (lf 66527500755017) (lf 666609719791747084) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 3422724115) (lf 3506557) (lf 3422724115) (lf 3422724115)) (node (lf 3691405331) (lf 981870486713958428) (lf 3691405331) (lf 3691405331)) (node (lf 14698569923) (lf 12214796342) (lf 14698569923) (lf 14698569923)) (node (lf 140203773452463) (lf 891803994811842598) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10478164982626875818004) (lf 981879282806915083) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12953575599) (lf 119852807651368) (lf 12953575599) (lf 12953575599)) (node (lf 1810651) (lf 9371981933915436531796) (lf 1810651) (lf 1810651)) (node (lf 2105581) (lf 7453232280287582666764) (lf 2105581) (lf 2105581))) (node (node (lf 11208532131) (lf 1144030862645379156) (lf 11208532131) (lf 11208532131)) (node (lf 125908377215173) (lf 100067101294636) (lf 125908377215173) (lf 125908377215173)) (node (lf 15772459235) (lf 134702926200894) (lf 15772459235) (lf 15772459235)) (node (lf 3162395) (lf 882806693175001126) (lf 3162395) (lf 3162395)))))) (node (node (node (node (node (lf 548869) (lf 3391773) (lf 1044936279760633894) (lf 548869)) (node (lf 12013854883) (lf 14630838362) (lf 12013854883) (lf 12013854883)) (node (lf 125908377182341) (lf 8633941012189639344172) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007331) (lf 114358337052752) (lf 15504007331) (lf 15504007331))) (node (node (lf 1663115) (lf 3211601) (lf 1663115) (lf 1663115)) (node (lf 59926672416781) (lf 8053489688) (lf 59926672416781) (lf 59926672416781)) (node (lf 15906513037) (lf 14630469684) (lf 15906513037) (lf 15906513037)) (node (lf 57731139051561) (lf 747674513084563468) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 10134659219) (lf 3441023) (lf 10134659219) (lf 10134659219)) (node (lf 1466515) (lf 85769960456220) (lf 1466515) (lf 1466515)) (node (lf 46734814781461) (lf 900825486644019264) (lf 46734814781461) (lf 46734814781461)) (node (lf 1144045712428351662) (lf 936842190108885034) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 88521223397517) (lf 11543085063) (lf 88521223397517) (lf 88521223397517)) (node (lf 140200686117047) (lf 8053489704) (lf 140200686117047) (lf 140200686117047)) (node (lf 1810645) (lf 1144030862041350228) (lf 1810645) (lf 1810645)) (node (lf 140753864851676) (lf 7305703363693911605260) (lf 140753864851676) (lf 140753864851676)))) (node (node (node (lf 1597575) (lf 3195179) (lf 1044946176573243466) (lf 1597575)) (node (lf 125905692565637) (lf 15301927012) (lf 125905692565637) (lf 125905692565637)) (node (lf 15503777987) (lf 8486484153190006341676) (lf 15503777987) (lf 15503777987)) (node (lf 130307766132933) (lf 134702523645972) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 6346382602072256233604) (lf 3244383) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062946280693858444) (lf 14227767320) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449731147) (lf 126451891093556) (lf 7449731147) (lf 7449731147)) (node (lf 61030076604459) (lf 891794099207192596) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 29139004465157) (lf 116557292929048) (lf 29139004465157) (lf 29139004465157)) (node (lf 101717107957927) (lf 109961632350236) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827015) (lf 8634103152771341254720) (lf 1827015) (lf 1827015)) (node (lf 2023669) (lf 1044939576282251326) (lf 2023669) (lf 2023669))) (node (node (lf 4228112411) (lf 128651921014836) (lf 4228112411) (lf 4228112411)) (node (lf 106115691389089) (lf 1026937269984591912) (lf 106115691389089) (lf 106115691389089)) (node (lf 140202833862863) (lf 139652607492186) (lf 140202833862863) (lf 140202833862863)) (node (lf 140203773386943) (lf 8191102047635353419796) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 10000343173) (lf 3522869) (lf 10000343173) (lf 10000343173)) (node (lf 127005875364007) (lf 17046790270) (lf 127005875364007) (lf 127005875364007)) (node (lf 128106595147913) (lf 128654404042796) (lf 128106595147913) (lf 128106595147913)) (node (lf 108203214782563847118798918) (lf 1103503965503078436) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1433735) (lf 3211625) (lf 1433735) (lf 1433735)) (node (lf 11745452199) (lf 1144042956669141016) (lf 11745452199) (lf 11745452199)) (node (lf 53331750412361) (lf 8412670160794827784246) (lf 53331750412361) (lf 53331750412361)) (node (lf 1062978719843958954) (lf 720660611901685786) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 10256524826167014998022) (lf 981870486713761803) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 9076653868811560468630) (lf 123155772080156) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15034122440) (lf 8486529204579442917448) (lf 15034122440) (lf 15034122440)) (node (lf 2007253) (lf 5903624713299868942348) (lf 2007253) (lf 2007253))) (node (node (lf 35736342732825) (lf 12214919222) (lf 35736342732825) (lf 35736342732825)) (node (lf 5033730115) (lf 1053967664244621352) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401457348640) (lf 128658162139236) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3350935) (lf 7453250302382673575962) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1368199) (lf 3178821) (lf 1368199) (lf 1368199)) (node (lf 10994736874783047434250) (lf 128649974317080) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14698537163) (lf 1026926274868150324) (lf 14698537163) (lf 14698537163)) (node (lf 135805189808295) (lf 134705074077790) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14026940557) (lf 3449251) (lf 14026940557) (lf 14026940557)) (node (lf 106114751766673) (lf 6715389547731715719196) (lf 106114751766673) (lf 106114751766673)) (node (lf 5704933443) (lf 9371954895824997842998) (lf 5704933443) (lf 5704933443)) (node (lf 69826438324271) (lf 1044923083607834656) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 120407060603027) (lf 126452897726504) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823350956087) (lf 819749693805658152) (lf 69823350956087) (lf 69823350956087)) (node (lf 990912328639266970) (lf 8412724220483030745172) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 206716307161204) (lf 828747003226963980) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1008911880453079196) (lf 109960223457352) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 55531042021381) (lf 1008900880973856812) (lf 55531042021381) (lf 55531042021381)) (node (lf 15101206689) (lf 81372988219412) (lf 15101206689) (lf 15101206689)) (node (lf 3326223) (lf 7231889378995314442276) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 286739) (lf 3178785) (lf 7305703380186586021930) (lf 286739)) (node (lf 8338730055520019054755) (lf 1144034161180262490) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630151028807) (lf 109962706092076) (lf 56630151028807) (lf 56630151028807)) (node (lf 1876069) (lf 134705744773224) (lf 1876069) (lf 1876069))) (node (node (lf 9887652990688889487364) (lf 3342673) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11068532857727317475340) (lf 12214255640) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 990906280788394124) (lf 1035951066443415604) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 128108608659657) (lf 891789701160681484) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10403111059) (lf 100064618266635) (lf 10403111059) (lf 10403111059)) (node (lf 11363716796102272647188) (lf 8264961085922410414108) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12544308434414017740820) (lf 954868682172563520) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 958547) (lf 1044931879700856880) (lf 958547) (lf 958547))) (node (node (lf 88521223348365) (lf 1144008872412823596) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819292319) (lf 1008906378532012072) (lf 12819292319) (lf 12819292319)) (node (lf 69825498701915) (lf 1008926171352268890) (lf 69825498701915) (lf 69825498701915)) (node (lf 14093884496544902529086) (lf 8560145011103226118156) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1335443) (lf 3457325) (lf 1335443) (lf 1335443)) (node (lf 125355399856260) (lf 15436177510) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535120453701) (lf 9371927868729675431980) (lf 44535120453701) (lf 44535120453701)) (node (lf 9003074085041039229124) (lf 1103496267847827476) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 647199) (lf 3375457) (lf 647199) (lf 647199)) (node (lf 4228259887) (lf 1053962166686400536) (lf 4228259887) (lf 4228259887)) (node (lf 14027448523) (lf 1144042956669141044) (lf 14027448523) (lf 14027448523)) (node (lf 109412288176132714901618730) (lf 1044916486538067988) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 117108525670547) (lf 125351036649479) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107859607) (lf 8412670146501176623132) (lf 101717107859607) (lf 101717107859607)) (node (lf 1630359) (lf 12885884992) (lf 1630359) (lf 1630359)) (node (lf 2023651) (lf 1044942874817134660) (lf 2023651) (lf 2023651))) (node (node (lf 6375858207) (lf 1105972) (lf 6375858207) (lf 6375858207)) (node (lf 141300197744801) (lf 116556286296104) (lf 141300197744801) (lf 141300197744801)) (node (lf 14967070879) (lf 1026943868396666976) (lf 14967070879) (lf 14967070879)) (node (lf 1153061708313116862) (lf 882806691967041556) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 11074117765) (lf 3162431) (lf 11074117765) (lf 11074117765)) (node (lf 1035927981531652230) (lf 85765396856856) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13490495625) (lf 139649520484396) (lf 13490495625) (lf 13490495625)) (node (lf 128108608643239) (lf 134702523793446) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1695919) (lf 3441003) (lf 1695919) (lf 1695919)) (node (lf 16040452263) (lf 85765396955164) (lf 16040452263) (lf 16040452263)) (node (lf 1513262256791076880) (lf 954863184614424630) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 7315742765) (lf 909811796251590682) (lf 7315742765) (lf 7315742765))) (node (node (lf 12282224791) (lf 10469212171) (lf 12282224791) (lf 12282224791)) (node (lf 12886417590) (lf 8634103132980131954716) (lf 12886417590) (lf 12886417590)) (node (lf 104576584825608357357961290) (lf 126457259802696) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8121147447) (lf 6493920523659648335884) (lf 8121147447) (lf 8121147447))) (node (node (lf 53328528744465) (lf 1144014369970962486) (lf 53328528744465) (lf 53328528744465)) (node (lf 13356277955) (lf 1053968763756265512) (lf 13356277955) (lf 13356277955)) (node (lf 15101321437) (lf 139653278580836) (lf 15101321437) (lf 15101321437)) (node (lf 3547567) (lf 828753601639006240) (lf 3547567) (lf 3547567)))) (node (node (node (lf 900799099506311300) (lf 3211591) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 129204227498147) (lf 981879282806915096) (lf 129204227498147) (lf 129204227498147)) (node (lf 15772377291) (lf 981901273039798324) (lf 15772377291) (lf 15772377291)) (node (lf 9076843046387410583718) (lf 1103509464806129726) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 11879587985) (lf 3187075) (lf 11879587985) (lf 11879587985)) (node (lf 864788446912544912) (lf 8412490002516081475612) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1745107) (lf 1026920778652483638) (lf 1745107) (lf 1745107)) (node (lf 13503584176538449985582) (lf 101166076723236) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 8043492070650799079562) (lf 1138728) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 69823216672799) (lf 1053936877918584872) (lf 69823216672799) (lf 69823216672799)) (node (lf 6241869909) (lf 8486529211176512684116) (lf 6241869909) (lf 6241869909)) (node (lf 1007707) (lf 6272631652368769122316) (lf 1007707) (lf 1007707))) (node (node (lf 1335331) (lf 1026937269984591883) (lf 1335331) (lf 1335331)) (node (lf 125907571876035) (lf 94566053478444) (lf 125907571876035) (lf 125907571876035)) (node (lf 1859683) (lf 134700912934944) (lf 1859683) (lf 1859683)) (node (lf 3277079) (lf 7305703376888051138596) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1106053) (lf 3326241) (lf 936849889374634032) (lf 1106053)) (node (lf 24741763391493) (lf 1053965467167572064) (lf 24741763391493) (lf 24741763391493)) (node (lf 12027736546106405347334) (lf 8412670155297269645356) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 107598678076773038304280644) (lf 1103475376589717516) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 9731940485) (lf 3490133) (lf 9731940485) (lf 9731940485)) (node (lf 130304007577771) (lf 1053947873035026456) (lf 130304007577771) (lf 130304007577771)) (node (lf 1062970472298741900) (lf 1144037459110920244) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 15638249672) (lf 675621317093015572) (lf 15638249672) (lf 15638249672))) (node (node (lf 14161240211) (lf 1105931) (lf 14161240211) (lf 14161240211)) (node (lf 34638307581975) (lf 7379562406379015110684) (lf 34638307581975) (lf 34638307581975)) (node (lf 117112149942421) (lf 119859653066816) (lf 117112149942421) (lf 117112149942421)) (node (lf 974899) (lf 108864000294982) (lf 974899) (lf 974899))) (node (node (lf 990879889489084556) (lf 116553870114827) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 9371810785588483047582) (lf 1008911876090232872) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 12913288357932668928030) (lf 125358956118106) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 141304358953183) (lf 828747003763834900) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 1089541) (lf 3244337) (lf 1089541) (lf 1089541)) (node (lf 56628540153895) (lf 128651921129578) (lf 56628540153895) (lf 56628540153895)) (node (lf 1477237857751474244) (lf 123156845821996) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 9003074085041038983332) (lf 134702523662358) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1187975) (lf 3514795) (lf 1187975) (lf 1187975)) (node (lf 7449468971) (lf 1053965465221333016) (lf 7449468971) (lf 7449468971)) (node (lf 13893198023) (lf 8412580088802280210486) (lf 13893198023) (lf 13893198023)) (node (lf 130307900137643) (lf 747680010642702358) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 116558702747794) (lf 1138712) (lf 116558702747794) (lf 116558702747794)) (node (lf 100617327796375) (lf 9371900838335818137628) (lf 100617327796375) (lf 100617327796375)) (node (lf 14161600663) (lf 8634031099575349706824) (lf 14161600663) (lf 14161600663)) (node (lf 1859763) (lf 1044943974328762438) (lf 1859763) (lf 1859763))) (node (node (lf 14966595743) (lf 139647037456436) (lf 14966595743) (lf 14966595743)) (node (lf 141300197630113) (lf 1053962166686400552) (lf 141300197630113) (lf 141300197630113)) (node (lf 17114587295) (lf 128657893703776) (lf 17114587295) (lf 17114587295)) (node (lf 17248821441) (lf 1071957876316946452) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13221798021) (lf 3309887) (lf 13221798021) (lf 13221798021)) (node (lf 57727649128487) (lf 1026906483658555416) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107132035209) (lf 1008906378532012084) (lf 128107132035209) (lf 128107132035209)) (node (lf 135805324288199) (lf 134702523875376) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 3288473613) (lf 3342703) (lf 3288473613) (lf 3288473613)) (node (lf 35737416622125) (lf 981870486713860124) (lf 35737416622125) (lf 35737416622125)) (node (lf 123709085573321) (lf 8634058111277509328950) (lf 123709085573321) (lf 123709085573321)) (node (lf 15906726061) (lf 792721504474628128) (lf 15906726061) (lf 15906726061))) (node (node (lf 153933775577110) (lf 9060122664) (lf 153933775577110) (lf 153933775577110)) (node (lf 12819194011) (lf 126454307012636) (lf 12819194011) (lf 12819194011)) (node (lf 104576584825607806998102042) (lf 13422755912) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17114783975) (lf 7305577262904345001996) (lf 17114783975) (lf 17114783975))) (node (node (lf 106113677910173) (lf 954873081225707592) (lf 106113677910173) (lf 106113677910173)) (node (lf 13624729795) (lf 128650914381864) (lf 13624729795) (lf 13624729795)) (node (lf 15101321377) (lf 139653412798566) (lf 15101321377) (lf 15101321377)) (node (lf 3244301) (lf 909828290536620064) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1138699) (lf 3342663) (lf 1138699) (lf 1138699)) (node (lf 15771984035) (lf 11543085080) (lf 15771984035) (lf 15771984035)) (node (lf 14027415749) (lf 1053958868151468084) (lf 14027415749) (lf 14027415749)) (node (lf 66527500755045) (lf 1103509466014089296) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1204243) (lf 3416479) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 9371720694350722990108) (lf 3691421747) (lf 3691421747)) (node (lf 1794259) (lf 128655075131446) (lf 1794259) (lf 1794259)) (node (lf 140203773485263) (lf 1071946880395362340) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 15944730714125) (lf 900814488306286603) (lf 15944730714125) (lf 15944730714125)) (node (lf 96114251527134608588390430) (lf 100059182432296) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6241820701) (lf 9371972926716181774420) (lf 6241820701) (lf 6241820701)) (node (lf 893021) (lf 7453223273088327909388) (lf 893021) (lf 893021))) (node (node (lf 2886000675) (lf 14227767307) (lf 2886000675) (lf 2886000675)) (node (lf 14295834821) (lf 8264961094718503436332) (lf 14295834821) (lf 14295834821)) (node (lf 6778806307) (lf 134701986676784) (lf 6778806307) (lf 6778806307)) (node (lf 3424537) (lf 828759099599880230) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597573) (lf 3260711) (lf 1044939579503476798) (lf 1597573)) (node (lf 55528088969221) (lf 1144037459715145824) (lf 55528088969221) (lf 55528088969221)) (node (lf 127007083520195) (lf 954857687056285740) (lf 127007083520195) (lf 127007083520195)) (node (lf 107598678076773038304034852) (lf 1103469879568367636) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 95118293049477) (lf 3440987) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577741) (lf 13422362648) (lf 130304007577741) (lf 130304007577741)) (node (lf 6376005711) (lf 125352379449396) (lf 6376005711) (lf 6376005711)) (node (lf 61030211084331) (lf 792714907404861460) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 46732801122323) (lf 9060122648) (lf 46732801122323) (lf 46732801122323)) (node (lf 11437512784544503578646) (lf 864776898415689756) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9003002017000365523092) (lf 123158187999296) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 811091) (lf 127555697967208) (lf 811091) (lf 811091))) (node (node (lf 2214846491) (lf 125353386082356) (lf 2214846491) (lf 2214846491)) (node (lf 175926223028256) (lf 1008916274136809512) (lf 175926223028256) (lf 175926223028256)) (node (lf 140202833862875) (lf 128657491050586) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304358756543) (lf 7305631310497920057364) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 2483200005) (lf 3391797) (lf 2483200005) (lf 2483200005)) (node (lf 88859811120685952419553286) (lf 983051) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027399367) (lf 125355869110316) (lf 14027399367) (lf 14027399367)) (node (lf 57731273252903) (lf 1103475378200330276) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1302667) (lf 3457381) (lf 1302667) (lf 1302667)) (node (lf 11879702699) (lf 15301640216) (lf 11879702699) (lf 11879702699)) (node (lf 16040714439) (lf 109963377180726) (lf 16040714439) (lf 16040714439)) (node (lf 129207851638955) (lf 891795198718820374) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1237015) (lf 85770967089180) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 119857237147676) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843413) (lf 9371927884122838220872) (lf 1843413) (lf 1843413)) (node (lf 958565) (lf 1071971069651173456) (lf 958565) (lf 958565))) (node (node (lf 12819095703) (lf 954863185621057590) (lf 12819095703) (lf 12819095703)) (node (lf 1153027620231053472) (lf 1053965465221333032) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 53332690051105) (lf 139653010145376) (lf 53332690051105) (lf 53332690051105)) (node (lf 3252619) (lf 1044936278686892054) (lf 3252619) (lf 3252619)))) (node (node (node (lf 319495) (lf 3440961) (lf 319495) (lf 319495)) (node (lf 1333122667527872550) (lf 1144000075715018776) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 12175256455500754599946) (lf 100063611633716) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 127008828350631) (lf 1103509463866605616) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 5436219409) (lf 3252619) (lf 5436219409) (lf 5436219409)) (node (lf 11215841098488869093392) (lf 10469310492) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 123709085524113) (lf 8412724203990356328502) (lf 123709085524113) (lf 123709085524113)) (node (lf 1957999) (lf 891800696276959264) (lf 1957999) (lf 1957999))) (node (node (lf 85232590831888008332066826) (lf 109955994943499) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12752076954) (lf 10469965852) (lf 12752076954) (lf 12752076954)) (node (lf 120410684874907) (lf 8634058127770183745620) (lf 120410684874907) (lf 120410684874907)) (node (lf 16577781943) (lf 8559955859918876213260) (lf 16577781943) (lf 16577781943))) (node (node (lf 123708011454621) (lf 13422362631) (lf 123708011454621) (lf 123708011454621)) (node (lf 8338874188302428700867) (lf 819749693805723692) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101305041) (lf 17046683768) (lf 15101305041) (lf 15101305041)) (node (lf 3211535) (lf 8560226086891635212320) (lf 3211535) (lf 3211535)))) (node (node (node (lf 614411) (lf 3195211) (lf 614411) (lf 614411)) (node (lf 26941055131661) (lf 123151745187864) (lf 26941055131661) (lf 26941055131661)) (node (lf 15906463941) (lf 1008926169741606964) (lf 15906463941) (lf 15906463941)) (node (lf 66527500754985) (lf 675616919046504460) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5570207763) (lf 3539325) (lf 5570207763) (lf 5570207763)) (node (lf 1499315) (lf 1008892084880834588) (lf 1499315) (lf 1499315)) (node (lf 14698569875) (lf 139650191573046) (lf 14698569875) (lf 14698569875)) (node (lf 1144045712696983758) (lf 936839991085629478) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10478164982626875817996) (lf 1008900883591462956) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12953575583) (lf 123151745187880) (lf 12953575583) (lf 12953575583)) (node (lf 14832853149) (lf 128657088397396) (lf 14832853149) (lf 14832853149)) (node (lf 2105565) (lf 8560036924712169029644) (lf 2105565) (lf 2105565))) (node (node (lf 11476967587) (lf 1144030862041055243) (lf 11476967587) (lf 11476967587)) (node (lf 125907571875973) (lf 819749698234925100) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369789635) (lf 134703328854084) (lf 15369789635) (lf 15369789635)) (node (lf 3244315) (lf 891813892429758502) (lf 3244315) (lf 3244315)))))) (node (node (node (node (node (lf 155659) (lf 3440925) (lf 1071957877524906022) (lf 155659)) (node (lf 15235080355) (lf 14630469643) (lf 15235080355) (lf 15235080355)) (node (lf 8412670170696942895236) (lf 105564659515436) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15772442819) (lf 134704134160464) (lf 15772442819) (lf 15772442819))) (node (node (lf 1155085) (lf 3244369) (lf 1155085) (lf 1155085)) (node (lf 59926403915789) (lf 139646432870424) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832672909) (lf 119854821228596) (lf 14832672909) (lf 14832672909)) (node (lf 66527500509225) (lf 792710509358350348) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10403094675) (lf 3473791) (lf 10403094675) (lf 10403094675)) (node (lf 29140480991253) (lf 1144000075715215388) (lf 29140480991253) (lf 29140480991253)) (node (lf 51132995510293) (lf 8043735284817523802176) (lf 51132995510293) (lf 51132995510293)) (node (lf 9372022478413690945710) (lf 101166882029616) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 121506840682651) (lf 11543830572) (lf 121506840682651) (lf 121506840682651)) (node (lf 140200686117039) (lf 139646432870440) (lf 140200686117039) (lf 140200686117039)) (node (lf 14832803997) (lf 8412724223781565628506) (lf 14832803997) (lf 14832803997)) (node (lf 2089087) (lf 8560081960708442816524) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1204363) (lf 3244331) (lf 1044949475108126800) (lf 1204363)) (node (lf 94569074278532) (lf 15301640203) (lf 94569074278532) (lf 94569074278532)) (node (lf 15503843527) (lf 8634058105779951190060) (lf 15503843527) (lf 15503843527)) (node (lf 130307766132901) (lf 101165002874900) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 253969) (lf 3277151) (lf 253969) (lf 253969)) (node (lf 1433647) (lf 116556286296088) (lf 1433647) (lf 1433647)) (node (lf 6375989319) (lf 1144040757645852724) (lf 6375989319) (lf 6375989319)) (node (lf 109412288176133265261609034) (lf 909808497716707348) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 46732801187861) (lf 116557561364504) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107957911) (lf 900805695434719260) (lf 101717107957911) (lf 101717107957911)) (node (lf 2023647) (lf 125357211287616) (lf 2023647) (lf 2023647)) (node (lf 2007267) (lf 891820487486259268) (lf 2007267) (lf 2007267))) (node (node (lf 6375596059) (lf 128649974415371) (lf 6375596059) (lf 6375596059)) (node (lf 141300197744825) (lf 1035944469373550632) (lf 141300197744825) (lf 141300197744825)) (node (lf 140202833862815) (lf 1144034160576233562) (lf 140202833862815) (lf 140202833862815)) (node (lf 1153061708850118878) (lf 7453250299084138692628) (lf 1153061708850118878) (lf 1153061708850118878)))) (node (node (node (lf 11074084997) (lf 3359031) (lf 11074084997) (lf 11074084997)) (node (lf 819750800901554310) (lf 139647037456504) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14027399365) (lf 1053936878858616876) (lf 14027399365) (lf 14027399365)) (node (lf 108203214782563847118798886) (lf 1103509463061299236) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1695879) (lf 3309929) (lf 1695879) (lf 1695879)) (node (lf 12819226795) (lf 983064) (lf 12819226795) (lf 12819226795)) (node (lf 53331750363153) (lf 8486457137089800208438) (lf 53331750363153) (lf 53331750363153)) (node (lf 1071985919098699946) (lf 765696608175472666) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10256632915856606773254) (lf 1026906483658555403) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12886417590) (lf 1008892086491807772) (lf 12886417590) (lf 12886417590)) (node (lf 1794139) (lf 8634103157169387765832) (lf 1794139) (lf 1794139)) (node (lf 2023543) (lf 6051198665889813790732) (lf 2023543) (lf 2023543))) (node (node (lf 53328528777241) (lf 12214255627) (lf 53328528777241) (lf 53328528777241)) (node (lf 5033746499) (lf 15301640232) (lf 5033746499) (lf 5033746499)) (node (lf 12986944728738600452128) (lf 1053967665184194660) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3416479) (lf 909828290133966874) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1630343) (lf 3195205) (lf 1630343) (lf 1630343)) (node (lf 11745468587) (lf 327704) (lf 11745468587) (lf 11745468587)) (node (lf 15772278987) (lf 12885426228) (lf 15772278987) (lf 15772278987)) (node (lf 9076870068535266394310) (lf 134705745166440) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10805715081) (lf 3473785) (lf 10805715081) (lf 10805715081)) (node (lf 864788446912544912) (lf 7822194192156302082076) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5704933395) (lf 8486529194683838267446) (lf 5704933395) (lf 5704933395)) (node (lf 69826438291535) (lf 1071944681372106784) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14698127515) (lf 327687) (lf 14698127515) (lf 14698127515)) (node (lf 69823350956079) (lf 864785690750451752) (lf 69823350956079) (lf 69823350956079)) (node (lf 999919527894007962) (lf 123159530176596) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 206716307144808) (lf 7453178237092054122508) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 8265006124671624773776) (lf 1144024265575612488) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 11953940559313576148996) (lf 1026915279751774252) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 17248821409) (lf 134700107628564) (lf 17248821409) (lf 17248821409)) (node (lf 3195157) (lf 7305676355290286866468) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 548883) (lf 3211553) (lf 1044936280029069354) (lf 548883)) (node (lf 1351717) (lf 1144034160575987723) (lf 1351717) (lf 1351717)) (node (lf 12027628456416746422278) (lf 9371846803936382615596) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 59930162520133) (lf 134706147426414) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 9887652997286160605194) (lf 3375445) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11068532859376786243596) (lf 981890277923356696) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1062963874826322060) (lf 1053965465221333044) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 128108541542600) (lf 909804099670196236) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 12013723795) (lf 116557292929035) (lf 12013723795) (lf 12013723795)) (node (lf 1387172460461588500) (lf 8412535038512355262492) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 102762974726246480931749908) (lf 8265123235300205346880) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1007735) (lf 1071953477465129008) (lf 1007735) (lf 1007735))) (node (node (lf 121506840682637) (lf 100064618266676) (lf 121506840682637) (lf 121506840682637)) (node (lf 17114325175) (lf 1026920777309929512) (lf 17114325175) (lf 17114325175)) (node (lf 53332690034719) (lf 9371954915616207143002) (lf 53332690034719) (lf 53332690034719)) (node (lf 14093884496544902398014) (lf 7674737324360576057356) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1597587) (lf 3522861) (lf 1597587) (lf 1597587)) (node (lf 1026915284114751620) (lf 126452897874022) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259987013) (lf 8412724198492798189612) (lf 57729259987013) (lf 57729259987013)) (node (lf 9003074085041039229092) (lf 1103503964429336596) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 647215) (lf 3408225) (lf 647215) (lf 647215)) (node (lf 7449485359) (lf 14630469656) (lf 7449485359) (lf 7449485359)) (node (lf 14027448519) (lf 983092) (lf 14027448519) (lf 14027448519)) (node (lf 131407546245347) (lf 1071938084302340116) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 117108525670533) (lf 125353386082328) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669479) (lf 8634031075386093895708) (lf 135802102669479) (lf 135802102669479)) (node (lf 2023575) (lf 139650862661696) (lf 2023575) (lf 2023575)) (node (lf 2023635) (lf 909835985507401798) (lf 2023635) (lf 2023635))) (node (node (lf 10805829787) (lf 425995) (lf 10805829787) (lf 10805829787)) (node (lf 106115288670369) (lf 1144030862041055272) (lf 106115288670369) (lf 106115288670369)) (node (lf 140202699612367) (lf 9371972933313251541088) (lf 140202699612367) (lf 140202699612367)) (node (lf 1148553160883421374) (lf 891813891221798932) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 13221601413) (lf 3211583) (lf 13221601413) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 900805692213133336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128106595131529) (lf 1144008871808794668) (lf 128106595131529) (lf 128106595131529)) (node (lf 135805726957799) (lf 1103509463195516966) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 7600842271574581133446) (lf 3457387) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040583343) (lf 819740897712603164) (lf 16040583343) (lf 16040583343)) (node (lf 12396644407632502259728) (lf 9371900852629469298742) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7315693613) (lf 936833394015862810) (lf 7315693613) (lf 7315693613))) (node (node (lf 819742003734659206) (lf 10470121500) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1573049) (lf 125354795368476) (lf 1573049) (lf 1573049)) (node (lf 104576584825608357357961242) (lf 128656283091016) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8523800679) (lf 828743704692031500) (lf 8523800679) (lf 8523800679))) (node (node (lf 53330676293657) (lf 900825487650652224) (lf 53330676293657) (lf 53330676293657)) (node (lf 13624713411) (lf 15435874344) (lf 13624713411) (lf 13624713411)) (node (lf 123710025212113) (lf 128658296356966) (lf 123710025212113) (lf 123710025212113)) (node (lf 3383707) (lf 8560036935707285307424) (lf 3383707) (lf 3383707)))) (node (node (node (lf 109960357789828) (lf 3227975) (lf 109960357789828) (lf 109960357789828)) (node (lf 15772000427) (lf 1008900880973791256) (lf 15772000427) (lf 15772000427)) (node (lf 129207314800843) (lf 1008922871206674484) (lf 129207314800843) (lf 129207314800843)) (node (lf 9076870068535266164902) (lf 1103509465208782916) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14027071633) (lf 3219847) (lf 14027071633) (lf 14027071633)) (node (lf 105564995960976) (lf 8633850931400998748188) (lf 105564995960976) (lf 105564995960976)) (node (lf 14698586323) (lf 9371972910223507357750) (lf 14698586323) (lf 14698586323)) (node (lf 140203773485287) (lf 891802895300214820) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1286173) (lf 9060679720) (lf 1286173) (lf 1286173)) (node (lf 11732417495893667069982) (lf 11543085096) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6241869853) (lf 8634103163766457532500) (lf 6241869853) (lf 6241869853)) (node (lf 1007725) (lf 828752500785184780) (lf 1007725) (lf 1007725))) (node (node (lf 2617548835) (lf 1035944471588290644) (lf 2617548835) (lf 2617548835)) (node (lf 14295802051) (lf 1144008871808237612) (lf 14295802051) (lf 14295802051)) (node (lf 6913040483) (lf 134701181370404) (lf 6913040483) (lf 6913040483)) (node (lf 3293463) (lf 1044936279626416164) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1138821) (lf 3162407) (lf 1044936280431722544) (lf 1138821)) (node (lf 55528357437477) (lf 15033491552) (lf 55528357437477) (lf 55528357437477)) (node (lf 12027736546106338197510) (lf 8486457131592242069548) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 107598678076773038304280612) (lf 1103478675124649996) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 95118293082253) (lf 3539285) (lf 95118293082253) (lf 95118293082253)) (node (lf 95119232770189) (lf 12885426200) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 1035953265466703924) (lf 1695823) (lf 1695823)) (node (lf 15638233288) (lf 720657313366802452) (lf 15638233288) (lf 15638233288))) (node (node (lf 7748434236364146507923) (lf 85770966892568) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633159703) (lf 8412580074508629049372) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832804037) (lf 981890279936835648) (lf 14832804037) (lf 14832804037)) (node (lf 1007715) (lf 111063023550538) (lf 1007715) (lf 1007715))) (node (node (lf 990878240020267148) (lf 116557561364532) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1581121) (lf 1026926274868150312) (lf 1581121) (lf 1581121)) (node (lf 12913288357382577569822) (lf 9371972930014716657754) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 141304358953151) (lf 7453178241490100633620) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1409392645) (lf 3309873) (lf 1409392645) (lf 1409392645)) (node (lf 56628540203047) (lf 128652189565034) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490512069) (lf 1008900882584829996) (lf 13490512069) (lf 13490512069)) (node (lf 1892455) (lf 1103509462121775126) (lf 1892455) (lf 1892455))) (node (node (lf 1302673) (lf 3375461) (lf 1302673) (lf 1302673)) (node (lf 4228243495) (lf 15033171992) (lf 4228243495) (lf 4228243495)) (node (lf 14966972619) (lf 105565330604086) (lf 14966972619) (lf 14966972619)) (node (lf 131407411962059) (lf 792716006916489238) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 116558232961156) (lf 9060679704) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015642742935) (lf 8265123215508996046876) (lf 105015642742935) (lf 105015642742935)) (node (lf 16577716423) (lf 116561655005256) (lf 16577716423) (lf 16577716423)) (node (lf 1728691) (lf 936859782294929482) (lf 1728691) (lf 1728691))) (node (node (lf 10671579287) (lf 139646432870411) (lf 10671579287) (lf 10671579287)) (node (lf 869299194036617376) (lf 14630469672) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 9371954918371161129118) (lf 1053965466160939104) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304291655872) (lf 8191246162823429537812) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 7231862348606289805445) (lf 3326271) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727649128485) (lf 1053928081825431576) (lf 57727649128485) (lf 57727649128485)) (node (lf 15638012041) (lf 1026920777309929524) (lf 15638012041) (lf 15638012041)) (node (lf 128108608413863) (lf 1103489672657010736) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5435957261) (lf 3482023) (lf 5435957261) (lf 5435957261)) (node (lf 35737416605737) (lf 1008892084880736284) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101206729) (lf 119858981978166) (lf 15101206729) (lf 15101206729)) (node (lf 1941733) (lf 101165808287776) (lf 1941733) (lf 1941733))) (node (node (lf 153933775577108) (lf 3489988619) (lf 153933775577108) (lf 153933775577108)) (node (lf 12013887643) (lf 128653330300956) (lf 12013887643) (lf 12013887643)) (node (lf 122610379350171) (lf 139651399532616) (lf 122610379350171) (lf 122610379350171)) (node (lf 2089207) (lf 7453151215494289850380) (lf 2089207) (lf 2089207))) (node (node (lf 123705863954589) (lf 1008916276754251848) (lf 123705863954589) (lf 123705863954589)) (node (lf 15235342531) (lf 983080) (lf 15235342531) (lf 15235342531)) (node (lf 141302345490641) (lf 15704457322) (lf 141302345490641) (lf 141302345490641)) (node (lf 3260685) (lf 936849888300892192) (lf 3260685) (lf 3260685)))) (node (node (node (lf 106507) (lf 3457353) (lf 106507) (lf 106507)) (node (lf 8633859947400709554314) (lf 94566053412888) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15906513099) (lf 14227767348) (lf 15906513099) (lf 15906513099)) (node (lf 57731273498697) (lf 1103509466953613406) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1543675923) (lf 3441021) (lf 1543675923) (lf 1543675923)) (node (lf 3557187619) (lf 819740897712701468) (lf 3557187619) (lf 3557187619)) (node (lf 1728707) (lf 1053942376416755766) (lf 1728707) (lf 1728707)) (node (lf 140203773485231) (lf 792724803009511462) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 18143888187405) (lf 954857684640038923) (lf 18143888187405) (lf 18143888187405)) (node (lf 11732696719070564040734) (lf 105557411659816) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15101305051) (lf 8634112170965712289876) (lf 15101305051) (lf 15101305051)) (node (lf 1711434936395595868) (lf 8781388846397831544844) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 3422871587) (lf 14228217940) (lf 3422871587) (lf 3422871587)) (node (lf 15369576645) (lf 8412535047308448284716) (lf 15369576645) (lf 15369576645)) (node (lf 7181492323) (lf 16443179144) (lf 7181492323) (lf 7181492323)) (node (lf 3490073) (lf 8560081975002093977638) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1138823) (lf 3309863) (lf 1044942878038360132) (lf 1138823)) (node (lf 55528894341157) (lf 1035953267681312868) (lf 55528894341157) (lf 55528894341157)) (node (lf 13893181639) (lf 9371900847131911159852) (lf 13893181639) (lf 13893181639)) (node (lf 128108474425541) (lf 720657312494387220) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 10537246853) (lf 3473755) (lf 10537246853) (lf 10537246853)) (node (lf 1062946280693907620) (lf 109959216431128) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7449747535) (lf 1144039658134208564) (lf 7449747535) (lf 7449747535)) (node (lf 59930565173323) (lf 101165002981396) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 29139004497941) (lf 9328558104) (lf 29139004497941) (lf 29139004497941)) (node (lf 11437512780695877238806) (lf 9371810766343270563868) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1827027) (lf 1008911877701107776) (lf 1827027) (lf 1827027)) (node (lf 811059) (lf 130854232850542) (lf 811059) (lf 811059))) (node (node (lf 2214846487) (lf 125351036878859) (lf 2214846487) (lf 2214846487)) (node (lf 1441187619047604256) (lf 13422362664) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123710025195679) (lf 1053962167626055770) (lf 123710025195679) (lf 123710025195679)) (node (lf 140204310388959) (lf 8781370836397368541204) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 4630683653) (lf 3424565) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 1138808) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912455614601) (lf 1026915281094344748) (lf 114912455614601) (lf 114912455614601)) (node (lf 56631493189671) (lf 1103478676735262756) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1433739) (lf 3506533) (lf 1433739) (lf 1433739)) (node (lf 11879702695) (lf 1144039658134208536) (lf 11879702695) (lf 11879702695)) (node (lf 16040845519) (lf 9371846809433940754486) (lf 16040845519) (lf 16040845519)) (node (lf 1071986469458690250) (lf 936831194992607254) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 30238247673875) (lf 85771235524636) (lf 30238247673875) (lf 30238247673875)) (node (lf 9076653869361651925142) (lf 981870488727535644) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1745097) (lf 8486511190180933402696) (lf 1745097) (lf 1745097)) (node (lf 958549) (lf 1071984263790706792) (lf 958549) (lf 958549))) (node (node (lf 14966579351) (lf 981884783385329718) (lf 14966579351) (lf 14966579351)) (node (lf 1153027619828400288) (lf 15033172008) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 53332689952801) (lf 1144037459111116896) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260675) (lf 828750302701420570) (lf 3260675) (lf 3260675)))) (node (node (node (lf 581639) (lf 3506497) (lf 581639) (lf 581639)) (node (lf 1333122667527872548) (lf 105557411561496) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 12175328513094792527882) (lf 1144014369366392884) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 135805726941383) (lf 1044931878828441648) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 9731940489) (lf 3375481) (lf 9731940489) (lf 9731940489)) (node (lf 11215908654132681342992) (lf 85769960357916) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1008921229322158224) (lf 8634085132875273601078) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 69826438324327) (lf 909815094786474016) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10404368998033136959498) (lf 116557292929064) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 11946770586) (lf 139648446742556) (lf 11946770586) (lf 11946770586)) (node (lf 999920078253867210) (lf 119860995244116) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 2023607) (lf 8781316788803793485836) (lf 2023607) (lf 2023607))) (node (node (lf 123708011454609) (lf 13422878792) (lf 123708011454609) (lf 123708011454609)) (node (lf 1613893) (lf 864785690750517292) (lf 1613893) (lf 1613893)) (node (lf 15101304993) (lf 16443179131) (lf 15101304993) (lf 15101304993)) (node (lf 3244303) (lf 8560289137286418513952) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1155211) (lf 3244363) (lf 1155211) (lf 1155211)) (node (lf 24741897609229) (lf 125351036878872) (lf 24741897609229) (lf 24741897609229)) (node (lf 13624713357) (lf 1026940568519524404) (lf 13624713357) (lf 13624713357)) (node (lf 57731273269289) (lf 693631317556019212) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1812127763) (lf 3359103) (lf 1812127763) (lf 1812127763)) (node (lf 12282388643) (lf 1026906483658752028) (lf 12282388643) (lf 12282388643)) (node (lf 1744981) (lf 1144014369366933558) (lf 1744981) (lf 1744981)) (node (lf 1144045712696983726) (lf 1044926382142717990) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10478164980977407000588) (lf 1026915279751708683) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 17114341567) (lf 125351036878888) (lf 17114341567) (lf 17114341567)) (node (lf 15101305045) (lf 9371999948313946046548) (lf 15101305045) (lf 15101305045)) (node (lf 2007277) (lf 828755799320117260) (lf 2007277) (lf 2007277))) (node (node (lf 12013838499) (lf 1026940570868416602) (lf 12013838499) (lf 12013838499)) (node (lf 15369674949) (lf 9371765739143089799212) (lf 15369674949) (lf 15369674949)) (node (lf 15369789603) (lf 108860778913862) (lf 15369789603) (lf 15369789603)) (node (lf 3277083) (lf 909828290939273254) (lf 3277083) (lf 3277083)))))) (node (node (node (node (node (lf 286731) (lf 3490077) (lf 8560145025396877279270) (lf 286731)) (node (lf 12013887651) (lf 14630871130) (lf 12013887651) (lf 12013887651)) (node (lf 1630279) (lf 8043681230626878980140) (lf 1630279) (lf 1630279)) (node (lf 15772442787) (lf 114358337101904) (lf 15772442787) (lf 15772442787))) (node (node (lf 80999653353768227677749252) (lf 3260753) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11068262641749675245580) (lf 1008906378532012056) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 15906414733) (lf 1144034160575987764) (lf 15906414733) (lf 15906414733)) (node (lf 13282128667113555558440) (lf 101164466110476) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 12013707411) (lf 9059893259) (lf 12013707411) (lf 12013707411)) (node (lf 1387172460461703204) (lf 7822239228152575868956) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 12544308438262509879364) (lf 8412670166292385923136) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1007733) (lf 891809492369981488) (lf 1007733) (lf 1007733))) (node (node (lf 86322065875085) (lf 11543085067) (lf 86322065875085) (lf 86322065875085)) (node (lf 140200686117023) (lf 954863182198259752) (lf 140200686117023) (lf 140200686117023)) (node (lf 1810589) (lf 8634085152666482901082) (lf 1810589) (lf 1810589)) (node (lf 69826438225983) (lf 891813890684928012) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1335435) (lf 3260715) (lf 1044957171689521246) (lf 1335435)) (node (lf 125355869642914) (lf 15301959780) (lf 125355869642914) (lf 125355869642914)) (node (lf 8486430125394151096454) (lf 119858310889516) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108474179749) (lf 1103486372243030036) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 385035) (lf 3318163) (lf 385035) (lf 385035)) (node (lf 3288719403) (lf 1144030862041055256) (lf 3288719403) (lf 3288719403)) (node (lf 7449731143) (lf 15704342580) (lf 7449731143) (lf 7449731143)) (node (lf 109412288176133265261609002) (lf 936830095480979476) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 46732801122309) (lf 119855827861528) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015777091751) (lf 8043735265026314502172) (lf 105015777091751) (lf 105015777091751)) (node (lf 1826967) (lf 9371972915721065496640) (lf 1826967) (lf 1826967)) (node (lf 2007251) (lf 936856483760046148) (lf 2007251) (lf 2007251))) (node (node (lf 4228112407) (lf 128652189450292) (lf 4228112407) (lf 4228112407)) (node (lf 106115691323553) (lf 1053958868151468072) (lf 106115691323553) (lf 106115691323553)) (node (lf 14967070927) (lf 8634103170363527299168) (lf 14967070927) (lf 14967070927)) (node (lf 1153061708850118846) (lf 828759098391920660) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 13221568645) (lf 3408183) (lf 13221568645) (lf 13221568645)) (node (lf 1035923583015338118) (lf 85764591550488) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912455598217) (lf 9371999926323713490988) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407277777123) (lf 1103512761596231716) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1433759) (lf 3359083) (lf 1433759) (lf 1433759)) (node (lf 16040452267) (lf 139646433427480) (lf 16040452267) (lf 16040452267)) (node (lf 12396644407632502259728) (lf 8634031089679745056822) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1941613) (lf 101165405634586) (lf 1941613) (lf 1941613))) (node (node (lf 10671546515) (lf 10469212167) (lf 10671546515) (lf 10671546515)) (node (lf 12886417590) (lf 9371954881531346681884) (lf 12886417590) (lf 12886417590)) (node (lf 52233044189259) (lf 125357748158536) (lf 52233044189259) (lf 52233044189259)) (node (lf 8523817079) (lf 6124985642184786214924) (lf 8523817079) (lf 8523817079))) (node (node (lf 35736342732817) (lf 12214951990) (lf 35736342732817) (lf 35736342732817)) (node (lf 5570617411) (lf 125352379449384) (lf 5570617411) (lf 5570617411)) (node (lf 1585320401457250336) (lf 9371999957110039068772) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3449251) (lf 1044936278955327514) (lf 3449251) (lf 3449251)))) (node (node (node (lf 79174032212100) (lf 3227973) (lf 79174032212100) (lf 79174032212100)) (node (lf 129204361732267) (lf 94561490010136) (lf 129204361732267) (lf 129204361732267)) (node (lf 14698504387) (lf 13422362676) (lf 14698504387) (lf 14698504387)) (node (lf 9076870068535266394278) (lf 127555697860712) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11879456905) (lf 3506553) (lf 11879456905) (lf 11879456905)) (node (lf 105564995961004) (lf 8043555121041219354652) (lf 105564995961004) (lf 105564995961004)) (node (lf 6107586627) (lf 8634103147273783115830) (lf 6107586627) (lf 6107586627)) (node (lf 69826438291503) (lf 747687707224096804) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14698143899) (lf 1105960) (lf 14698143899) (lf 14698143899)) (node (lf 69823350956063) (lf 981879282806915112) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810525) (lf 1008922872817385556) (lf 1810525) (lf 1810525)) (node (lf 1040507) (lf 828750301761896460) (lf 1040507) (lf 1040507))) (node (node (lf 1008911880453079184) (lf 981901276059746388) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 11953940565910645915652) (lf 1053936877918650412) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 141302345375905) (lf 81372988268564) (lf 141302345375905) (lf 141302345375905)) (node (lf 3211543) (lf 7453250307880231714852) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 548899) (lf 3244321) (lf 855785096081817648) (lf 548899)) (node (lf 55528894275619) (lf 1026943869403299936) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217785703672605851654) (lf 8043735273822407524396) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731139018789) (lf 1103463281961631756) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 86321394720901) (lf 3391829) (lf 86321394720901) (lf 86321394720901)) (node (lf 97318390292645) (lf 1008911876090232856) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062970472298791052) (lf 15033172020) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 15638249700) (lf 936825697434468364) (lf 15638249700) (lf 15638249700))) (node (node (lf 14161207443) (lf 123154362793995) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 100066027552796) (lf 1499191) (lf 1499191)) (node (lf 12544308438262509764628) (lf 8412697187890150195264) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 974947) (lf 104465953783870) (lf 974947) (lf 974947))) (node (node (lf 720662262378037388) (lf 109960223064116) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 17114325167) (lf 12214255656) (lf 17114325167) (lf 17114325167)) (node (lf 69825364451407) (lf 8486529214475047567450) (lf 69825364451407) (lf 69825364451407)) (node (lf 14093884496544365527102) (lf 5903633724897170210836) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1597603) (lf 3178801) (lf 1597603) (lf 1597603)) (node (lf 125355869642884) (lf 15704580202) (lf 125355869642884) (lf 125355869642884)) (node (lf 57729796874311) (lf 8486511174787770613804) (lf 57729796874311) (lf 57729796874311)) (node (lf 9003056068993060733092) (lf 1103509461987557396) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 81605370723245044590002182) (lf 3440993) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 119854821228568) (lf 3154468903) (lf 3154468903)) (node (lf 14966989007) (lf 17046683700) (lf 14966989007) (lf 14966989007)) (node (lf 131407546245291) (lf 720658412878430230) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 85771907383428) (lf 126452897726488) (lf 85771907383428) (lf 85771907383428)) (node (lf 105015642841255) (lf 116558702215196) (lf 105015642841255) (lf 105015642841255)) (node (lf 14967005383) (lf 1144019866925072448) (lf 14967005383) (lf 14967005383)) (node (lf 2023603) (lf 936857583271673926) (lf 2023603) (lf 2023603))) (node (node (lf 10805829783) (lf 1138740) (lf 10805829783) (lf 10805829783)) (node (lf 141300197695665) (lf 1008926169741606952) (lf 141300197695665) (lf 141300197695665)) (node (lf 140202699612319) (lf 8634112177562782056544) (lf 140202699612319) (lf 140202699612319)) (node (lf 17249067233) (lf 936849887495585812) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 11074183301) (lf 3244351) (lf 11074183301) (lf 11074183301)) (node (lf 26940786663461) (lf 981870486713761816) (lf 26940786663461) (lf 26940786663461)) (node (lf 15638077641) (lf 954863182198259764) (lf 15638077641) (lf 15638077641)) (node (lf 131407277777095) (lf 1103478677137915946) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1187857) (lf 3285391) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715651750) (lf 864776894657396764) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027448521) (lf 8265123229802647207990) (lf 14027448521) (lf 14027448521)) (node (lf 15906726117) (lf 738678308946083872) (lf 15906726117) (lf 15906726117))) (node (node (lf 18143619768341) (lf 85770967646236) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819259563) (lf 1026906485001322524) (lf 12819259563) (lf 12819259563)) (node (lf 104576584825608357357895706) (lf 1053952272021405768) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8523800631) (lf 7010429357724455305228) (lf 8523800631) (lf 8523800631))) (node (node (lf 87046200935750735069642768) (lf 12886007872) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14161584323) (lf 1144040757645852712) (lf 14161584323) (lf 14161584323)) (node (lf 15101321425) (lf 9371999958209550696550) (lf 15101321425) (lf 15101321425)) (node (lf 3178765) (lf 7231916398394055458848) (lf 3178765) (lf 3178765)))) (node (node (node (lf 109960827576454) (lf 3260743) (lf 109960827576454) (lf 109960827576454)) (node (lf 11745452195) (lf 1026915279751708696) (lf 11745452195) (lf 11745452195)) (node (lf 129207314768067) (lf 1026937269984591924) (lf 129207314768067) (lf 129207314768067)) (node (lf 9076870067985174806694) (lf 1103509465343000646) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14027202705) (lf 3375485) (lf 14027202705) (lf 14027202705)) (node (lf 105564995944592) (lf 94568469331996) (lf 105564995944592) (lf 105564995944592)) (node (lf 14295916739) (lf 126456051843126) (lf 14295916739) (lf 14295916739)) (node (lf 131407411994831) (lf 936838891574001700) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 18143888236565) (lf 94561490010123) (lf 18143888236565) (lf 18143888236565)) (node (lf 11732696719620923899950) (lf 94566053412904) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 6510321749) (lf 125358553464916) (lf 6510321749) (lf 6510321749)) (node (lf 1007709) (lf 7010501415318493364236) (lf 1007709) (lf 1007709))) (node (node (lf 2885984291) (lf 14227767303) (lf 2885984291) (lf 2885984291)) (node (lf 15369543875) (lf 7822239236948668891180) (lf 15369543875) (lf 15369543875)) (node (lf 7181475939) (lf 134701315588134) (lf 7181475939) (lf 7181475939)) (node (lf 3326231) (lf 8560226089090658467876) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1204357) (lf 3211559) (lf 8560145030894435418160) (lf 1204357)) (node (lf 29139809902597) (lf 15033171979) (lf 29139809902597) (lf 29139809902597)) (node (lf 113812943986883) (lf 8634031084182186917932) (lf 113812943986883) (lf 113812943986883)) (node (lf 107598678058756990325784612) (lf 101164466003980) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 10537279629) (lf 3359067) (lf 10537279629) (lf 10537279629)) (node (lf 130303739125925) (lf 105561169854488) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436465227) (lf 1053967664244621364) (lf 5436465227) (lf 5436465227)) (node (lf 1925227) (lf 738671711876317204) (lf 1925227) (lf 1925227))) (node (node (lf 1220629) (lf 85771235328024) (lf 1220629) (lf 1220629)) (node (lf 11437260579116744491030) (lf 8633941003393546321948) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14832803989) (lf 8412724209487914467392) (lf 14832803989) (lf 14832803989)) (node (lf 1007699) (lf 114361558433872) (lf 1007699) (lf 1007699))) (node (node (lf 990879889489035404) (lf 119855827861556) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 35738356162593) (lf 12885426216) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321435) (lf 126458467762266) (lf 15101321435) (lf 15101321435)) (node (lf 141304358887647) (lf 6125039689778361270292) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 2483134469) (lf 3326257) (lf 2483134469) (lf 2483134469)) (node (lf 88858040197222780681601030) (lf 983047) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128106595147973) (lf 9371954890327439704108) (lf 128106595147973) (lf 128106595147973)) (node (lf 61029942616135) (lf 101165808181280) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1433745) (lf 3391845) (lf 1433745) (lf 1433745)) (node (lf 7449468967) (lf 1144037459110920216) (lf 7449468967) (lf 7449468967)) (node (lf 16040714443) (lf 8043681236124437119030) (lf 16040714443) (lf 16040714443)) (node (lf 131407411962027) (lf 101165137199126) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 954848892909928580) (lf 139647037456408) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802505322663) (lf 8412697168098940895260) (lf 135802505322663) (lf 135802505322663)) (node (lf 14966907031) (lf 8265123239698251857992) (lf 14966907031) (lf 14966907031)) (node (lf 1108019663920054450) (lf 999913475613114448) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12819095707) (lf 139647305891892) (lf 12819095707) (lf 12819095707)) (node (lf 1153027620231119024) (lf 119854821228584) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1843297) (lf 9371999954911015813216) (lf 1843297) (lf 1843297)) (node (lf 3195139) (lf 828753600967917590) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1105927) (lf 3350935) (lf 1105927) (lf 1105927)) (node (lf 10920940892388331929636) (lf 10469212184) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 8560226109437932765320) (lf 1053942375476805684) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 131407143526599) (lf 1103490772168654896) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 3288604689) (lf 3359091) (lf 3288604689) (lf 3288604689)) (node (lf 35737416605713) (lf 1026906483658653724) (lf 35737416605713) (lf 35737416605713)) (node (lf 14027399313) (lf 981884782378696758) (lf 14027399313) (lf 14027399313)) (node (lf 15906676909) (lf 855771899257929760) (lf 15906676909) (lf 15906676909))) (node (node (lf 1269787) (lf 100059182333963) (lf 1269787) (lf 1269787)) (node (lf 12752142506) (lf 1053928082765594652) (lf 12752142506) (lf 12752142506)) (node (lf 122610245066907) (lf 8265123246295321624660) (lf 122610245066907) (lf 122610245066907)) (node (lf 17114783927) (lf 7674512144379207122956) (lf 17114783927) (lf 17114783927))) (node (node (lf 106113677893777) (lf 1035937874518523976) (lf 106113677893777) (lf 106113677893777)) (node (lf 14161633475) (lf 17046683688) (lf 14161633475) (lf 14161633475)) (node (lf 123710025113761) (lf 139653681234026) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326221) (lf 999900283084193824) (lf 3326221) (lf 3326221)))) (node (node (node (lf 221195) (lf 3490121) (lf 221195) (lf 221195)) (node (lf 1417261) (lf 116553870114840) (lf 1417261) (lf 1417261)) (node (lf 14027415693) (lf 116556286296116) (lf 14027415693) (lf 14027415693)) (node (lf 57731273498665) (lf 1103512766159634536) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1812111379) (lf 3473789) (lf 1812111379) (lf 1812111379)) (node (lf 3557187603) (lf 954848888547082268) (lf 3557187603) (lf 3557187603)) (node (lf 1728659) (lf 9371999931821271629878) (lf 1728659) (lf 1728659)) (node (lf 140203773452495) (lf 101166210940966) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10477894764999764770828) (lf 981879285827190828) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12953575607) (lf 116553870114856) (lf 12953575607) (lf 12953575607)) (node (lf 14832853205) (lf 126458065109076) (lf 14832853205) (lf 14832853205)) (node (lf 2105589) (lf 828753600296828940) (lf 2105589) (lf 2105589))) (node (node (lf 6644097059) (lf 116557293224020) (lf 6644097059) (lf 6644097059)) (node (lf 13490495621) (lf 8633895976193365557292) (lf 13490495621) (lf 13490495621)) (node (lf 15504023779) (lf 12349145211) (lf 15504023779) (lf 15504023779)) (node (lf 3522841) (lf 855785095410728998) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1204359) (lf 3326247) (lf 1044943977549987910) (lf 1204359)) (node (lf 55528894275589) (lf 1053967664244621323) (lf 55528894275589) (lf 55528894275589)) (node (lf 127007486189767) (lf 8265123224305089069100) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108474425509) (lf 1103472078591655956) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 11610988677) (lf 3490139) (lf 11610988677) (lf 11610988677)) (node (lf 1062946280693907596) (lf 1026937269984591896) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5302214727) (lf 1053968763756265524) (lf 5302214727) (lf 5302214727)) (node (lf 61030076801099) (lf 855765302188163092) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 46731190542357) (lf 100064618266648) (lf 46731190542357) (lf 46731190542357)) (node (lf 11437512784544503480342) (lf 8265042150715703230492) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1728711) (lf 9371954901322555981888) (lf 1728711) (lf 1728711)) (node (lf 679987) (lf 891817188951375934) (lf 679987) (lf 679987))) (node (node (lf 4228128799) (lf 126452897726516) (lf 4228128799) (lf 4228128799)) (node (lf 175926222913568) (lf 981901273039798312) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101321423) (lf 9371999951612480929882) (lf 15101321423) (lf 15101321423)) (node (lf 140204310388927) (lf 828752501322055700) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 4630814725) (lf 3473717) (lf 4630814725) (lf 4630814725)) (node (lf 100617059360931) (lf 17046757502) (lf 100617059360931) (lf 100617059360931)) (node (lf 15638012103) (lf 9371972904725949218860) (lf 15638012103) (lf 15638012103)) (node (lf 61029808136231) (lf 134702523777060) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695883) (lf 3359079) (lf 1695883) (lf 1695883)) (node (lf 12819243183) (lf 15435874328) (lf 12819243183) (lf 12819243183)) (node (lf 8781650092566125297862) (lf 8043735279319965663286) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1071986469458690218) (lf 999881589775908886) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 30238650343447) (lf 954848891969896476) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076626847213796245654) (lf 8412724189696705167388) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843401) (lf 123158724870216) (lf 1843401) (lf 1843401)) (node (lf 958517) (lf 5534689831825006821388) (lf 958517) (lf 958517))) (node (node (lf 14966841503) (lf 1008906381149601846) (lf 14966841503) (lf 14966841503)) (node (lf 1597507) (lf 123153356161064) (lf 1597507) (lf 1597507)) (node (lf 53332555735073) (lf 126459138850916) (lf 53332555735073) (lf 53332555735073)) (node (lf 3318163) (lf 7453223280784909303834) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122439) (lf 3522881) (lf 1122439) (lf 1122439)) (node (lf 1400875) (lf 116553870016536) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385788735498) (lf 981890277923356724) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 135805726941351) (lf 134702926594110) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10805715085) (lf 3408249) (lf 10805715085) (lf 10805715085)) (node (lf 11215908654132681310224) (lf 1144000075715117084) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1728595) (lf 123157516910646) (lf 1728595) (lf 1728595)) (node (lf 61030076833839) (lf 936836692550746144) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10671595675) (lf 116553870016523) (lf 10671595675) (lf 10671595675)) (node (lf 104465551409306) (lf 1144000075715772444) (lf 104465551409306) (lf 104465551409306)) (node (lf 999920078253867162) (lf 981901275053113428) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 1693419988264583272) (lf 6051225687487578062860) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 864779649745649808) (lf 13422362635) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 55531042021443) (lf 954857684640104492) (lf 55531042021443) (lf 55531042021443)) (node (lf 123709890896033) (lf 134705744666728) (lf 123709890896033) (lf 123709890896033)) (node (lf 3260687) (lf 828753601907441700) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1269899) (lf 3342667) (lf 1269899) (lf 1269899)) (node (lf 26941055082509) (lf 128649974415384) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906513093) (lf 1035947767908483124) (lf 15906513093) (lf 15906513093)) (node (lf 66527500738633) (lf 720652915320291340) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3422740499) (lf 3383707) (lf 3422740499) (lf 3422740499)) (node (lf 12282388627) (lf 1053928081825628188) (lf 12282388627) (lf 12282388627)) (node (lf 51132995625029) (lf 8633977051981774651456) (lf 51132995625029) (lf 51132995625029)) (node (lf 1076488969238724782) (lf 101166479376426) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10478164982626875768844) (lf 1053936877918584839) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 106115691372719) (lf 128649974415400) (lf 106115691372719) (lf 106115691372719)) (node (lf 1843421) (lf 14228062292) (lf 1843421) (lf 1843421)) (node (lf 2007261) (lf 7305676342096147333132) (lf 2007261) (lf 2007261))) (node (node (lf 15235063971) (lf 1026940568519524363) (lf 15235063971) (lf 15235063971)) (node (lf 14295801989) (lf 8043645201829859950636) (lf 14295801989) (lf 14295801989)) (node (lf 15772475619) (lf 134703463071814) (lf 15772475619) (lf 15772475619)) (node (lf 3326235) (lf 936849888703545382) (lf 3326235) (lf 3326235)))))))
set_option maxRecDepth 524288 in
private def p40677 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x462e150918981c20bb28c3c2192095461615e82e8a30707e41155181858e1c128a6c05f008a01aa3efc0c9229902be3ef80aea2ff0114834517d888601aa8bdc0ef22f312bc06651578022455c3e95177a226022a424c14d002e21228bac0790f7545ce25e85388f7f1efc05750ed855e43b28b8c0ef22d945be435887b91da21ea8b6c08105760332238c08308e145ae5e68bd10dba2f5a8b4c063057a03328b2c1a300ee45928b1c0b901960ba2436c4bd22cd1f7605787dd11b621b48b1516785961c028b2c0fd06261eea34fc69f0f99458e31f8414a2c316dc2c9515f81720bb28aec8810991456e25b8700a2b30b1c38047e38fc602ba8abc8db0f7145563c38374a2a702d406382e8a2a316f42f3514fa21a104a3ecc7d9015d08be1178238a29b031c38048d991e62364390514b872e0b7a8a4c5bd09991efe3df823aa28f1e1c1b94851919e21428a2c0b5018e0bb2172c27705c943ee00880af21f61eda433c8db10cd450e0fd829e90e7215c439514187420bb2889d113015d44fe0258295227b07ec11247db8fb602ba2f3c0af099a179c3ec513b95fe0e7a89cc3a10685440e0fc9102a1cb018c872426180f20982892c739224944de16a839e904f233c413512f81c244ba89ac0eb05d944ce44588570fad445603e80e10532445257fc8e110b51f0e3e1888a94ff44c453f8c73023e2bfa898d131023a048459651319542049452a512f85320ba2896c2bd04891d863b0912b8eea237c47988f0904323544105129884214e23b1c73909c215ac3b147c98f92224a872c2bd21c9449e84c85c2a24b1d1c3b0489991e62262470c8e311c11f863f080ae911f23cc44747c58f8a1dd2891c4b10e0123f647f88fd2199448625880cca23f12f42da510f81ba443a874c0b5017643a288ec0b90e01446e03081bb06520532033c0dd00cd422e022908aa23307cc31f823c9033236c40c414380b2050a3ddc0590f75445e39f830721961d823e8c8ed0fa1413687582da8f9b1c843ba904d11ad1e363e6878ca22b012c051482391da208a3dfc7bf1031441602d9104a2271f6447587cea223034c13f82daa21f01f402080a2a21b21cc3e1c0af0f861f8a885c7dd015d4426057840f0fba441e46d886c903b20744538870a20b07cc11c5065878a105216cc04520c9021e04382d910631f444768830906b12ac06647e991b61fa23dfc8db0fb91eee05787dd0f761fa40a2421b8f7e20d210bc21917d1084e109821b042e2f92881c2c900c60c9c1225101919e1ff287fc2c9067d21a64758868a1fb02bc3ee87bb10da103287dc8ed0fb5202e40581cea1f302bc3ee87bb0fd2050a87bc10302991fae3f588cf10351f9647687e4a0e3020c83850f58f7e2072879d0870a7143c648088c991e62322877c0e105d108be40e80af0f7e1f82113c227003208ba876c1f3046d43ae057882f11d61f62874c0490145439e03182c921cb07e4122406d80be01b2871c5190269438603182c903f2091a86fc7470f16437681d875ea1b7006c0178224a0af011c82b50d98e9a1e2c3e6c8fd0f9a23be4778774a1af039c174484981ca019a3e5c7cb1091435610182050e6d42962c390a48ec7142444987630f931f2447350d38ae207142e150d1812e124a867c7490cf21d7a866c747217d432e46f883b91e620ea3e3c8e10f8e216c1cc50c185a20e622e2c7750b8a430447850c983fe00c2863c74f0f1943160e6839a908b23fc42250c3911e430647988aca17f1d9c3c6483d907a0e6c3e3885aa17b23f447f8838a1770c24839c77520e620f285cc42307b542de39c87629123238c44850b582aa1fd63e487f4a167223444bc8ff112d42c61ac835b060209d2857c805215b238c41e50ab805600b430450a98b0e025c0ec8192a14f08241638274a14b075c04b8192a1471c9482950a1858609d284fc5830daa0ff4244509d8da215e42358488a137170484cc8e111c622ba84bc74f06c60c6284ac1fd03f60d72849c35906ba424604081fb058a09d2847c37d06b1423602f80e700cd422e02f845500d94226083812ea10f020c25983d308e14216097802b0455420e16d8815902a23ac417484b91d6212a840c7b10f0541fe05c80c903c141f60328759084d41ee4378653919e1faa324c4270c92194c39b5079817e031401850778e76186c83ac775117241ce47188f483ff07f40ff8736a0e312d4238506f897a0332836c57f091d41ae2c585c4a0d30394833c05f00cd01a6072805f089601a2450c8eb114107a62bf849283c707a405a81e2a0cb017c229806aa0c7175c25784dca0c3017c073806aa0bf017c226806aa0bb03ac1d682eca0b7131c43485e791d622022efc2c10e0517562f385df0f0517362ea85cd0f05416602f84ad087a109a82bc05f01d2111c034502d8eea0e6447888f310b11f1647a87c7107a23c43e288df2059415639390538b0e1e0a828c54b209f1dd444b904d91fe23ba825c7390ec21854824c8df116f23cc45b504785121dd441588d511ed411636c90438afe1e0a820c7350e5a06d40db833ca07f15a42a644db89a6136c066503d8e721d1c3b3866b0cde19c436d87610f1640ee46e903991fe23f281bc11302d540d639c86850ec940ce39c874b0ec540c627784f1006140be39c902d8ec61c4c183502b8d962f423afc7390ebd) (q (ReplayFast.packedGroup 6 0x46aa941c8ad115e223c470850925031c4485b527ba4f60c2293fc12d0a3549f62fe85fb006149662b89258a4f71c4c85b52798982170293bc5090a0e045c1ee81970926070426085c8a4eb13b42ae527382ca49c6279855ea4df15ac92741d995fe0e6a0eac1d903aa0332936c2cd0dfd49ae092817ca4d30d841cd526784da1afa932c80510122384931c7750e1a42da930c26d06ad497e0fd8274a4bb01ec03c9252a4b744ac85b5255a4aa201292cc07700ea05ee0e4817aa4af226c92ac8e1216d494e2f786a8a4a31ecc3c1524f89c21542926c7550f59492e02d8871220e43d488580070471492603d84a30fb1491e03e80df0199491600b8224a487161c85280cd00fa064a920c5790ac548fe23883cd03d148f6027822aa2f306cc0769178a0f70164471907b028948ee155839706d948e63a0822aa46f17fc35e52358b02065a919c2c109621bfa918c10b233148be03f85a30b36033400f816aa45b169c915c4f30ab948a636c8490a44f155c81b5225857e0ba2911c0e720bf011c82f4141834e0c4c0a0522189e615d42cb855ca43f035401c808aa3af1b3c8eb51a58c0e469232ec6570cba1cda90ec6090e6d486e2c28782a433039c90bc45100dd48561d98782a42712b42135211895e114426e520f826a48362c28192a41713842a552098a321012903c819046d4816073920388aa01ba900c0ef05d947fe24d87d88baf175c0f348d391a600ac09751fd8eaa1ebc2d087a8a3f7222c26651f98da21b0a81fc0e7207d47de88d91f5802e419a8f9c5f90c5547c62b487c0a3df1ec43d351ed8b061e0a8f5c39323d30bec1ae51e7857e0bb28f2c37b0199478e15f81bf22f541be0df906ea3c31c0c38091df8bfe1b0a8eec3c1081920360e780890fa220328edc3d10809476611c800f081d475625e91d4a0df0b3483751d78bf21b0a8eac7a3238d474e225806ca3a3113403651cf860e20ec42c8398a39b0e941a651cb8c6a1a4a8e4c3a50f05104640f88730821202e3ec880aa2bb1f648ae51c7859a1c0a8e2d0950449470e312822ca38307fc11651bf8bca1e0a8dec721107146ee0229066a37318ec8dbc3c1081d46d6369829ca36706ec87b51b18da21e0a8cec7a3059a0e4a8bed0750c3145de3138404a2cb1b4c14f514b8fa645263f48142a2331dd442f839a87a30f441e78736a1bf127426450c7859a1e641c950858f5e1d542d087a4a0cb211441c503f8086419a043c2a9049e034c01b827f010d23fe40d88fb8ca6051247cc1032361062e024818b23390d063ae834286730ce43978340903b2074207408780ea021a47bc07522ed08be02d822e8f7f016c3df478d8ece1e32324c0650c91098e158826291e7126c8a448f18556452a476c2b522c923ae02e911891c7128483248db809e421246ac06522f9234e027822491a31d9c86f48cf8ece431a355c7690d551aa63b486a88d4f1da435346a58ed21a922a9c76b0aa5153e3b5854e8a971dac2a546178e76185a30cc73b0c31056603b8158846f016c11b408b80ea022a0adc07702b5057603b815c88230174208440f80ba103a22ec07b08b9103602e840c882b017420a441380ba104a11ec05b047908e602d82388477016c11d414580b205120a0c0590281116e03d845a811301d4044408d80ea0232185c73f06150c2639f8308861b1cfc186450b8e7a142a287c73d0a1d143639e850c8a131cf428443078e7e0c1a22fc07b08bd1e263b387888aa31dac2a8454d8ed6153245cc76b207d1d9639c87648a0f1cf4283478b8ece1e2a3c7c7670f1d186e39d861a8c271cec30946158e7618523f9c8e30fe522ce47188b890f323cc478482991e620a2401c8f310051ee646d87b88fb323ac3ec486191d621e242fc86110bd210e4308842905b2184416480990c220223fbc8610fed22c645988b0913f22cc44f48939166224a43bc8b310ed201e4598806919b235446648c191aa230243ac8d510e922ee46a88ba8e4323fc39048c791fe231a45fc8ff117d215e42b88d29153215c454488b90ae222a453c8a711a1231645388c4914b233c4524811919e20423dbc8ed0f6d219647688648eeb23ec3ba48f591f21dd2478c8f10ee9235e47b87748f8323d43ba472191ae1c82008c7c100211ef63de80108f731ee400847b78f6e0042876c05b21d946c6027812ea34f066c8d3512d80c644b2853c081214d428604090a0a35f013c844506381da418a316c7410c5909160318244849b018c126424980c60922123c063048d092e031824a84eb020413a442780ca109a0a6c061029901be02f806e814701f4051462b8e8218aa319c7410c6518be3a0862e8c631d04318451b8e86146a035c05f00d540de03f903682d701fc0b55061808a418216cc0e905b101a60238068a35b1ebc3c151ab8daa1e0a8d4c1af21ef018487b51a780ee03dc0b78158a34b181401842cf8dea0b3a8d1c83f1057235441551a18a7a13728cfc3b10f061b54114519d81be01f405181e103be1b648cdc7b32085466603081af0299465e36c829c909301840d7884884c701e40d1826302b1019e020806100cd465612782daa3271b64244519180820374833437590a60dd23fec1b30ba60782131c7fd04c5463e2da882789e6158a3fec8270ff9214e453885290ff215c43f518d808a42323fcc8eb0ff1) (ReplayFast.packedGroup 6 0xf2401d801110e61052a0cc0c10166079c87d541780be01d403d8e8708fa3c52a0ac90721f1504e032805f1e2610bc78d541180ca017c755842f1d45503e2b785c2a81b0194030805f1d8210bc75d540b80ca017c771842f1db550263688a2ea80f017c78853fb80ca017c751842b1d4143ee02f93fa827b04fc09e90faa80b008c00986230809500e11594018dae1e0a9ffc1210a1d473e17991ce92bb4d64183495392a604844ae53fba7f63a74030805f27fb053c75b53fb80be3b5247fc8ff04794fe600f801302694b3e96788aaa7ef093c785422d8db208b29fac57b02ca06429f9c83b061127364ea8921039a27329f8c58703c14fbe06180b305d94fb61be83baa73b4e6c9ce53eb8af61e0a9f4c05f1d294f9e0318061071a4f9617d8342a7c7137478b53e1845e003c20a53df8dae18ca9eec06500c64f6e2fb866aa7b3004c010822aa7af031405984dca7ab419c00c8244a7a71ae435d8664a477067c91d53d1855208ba9e7c7310e6a082a9e6c2fb06b14f2e0f693ad856e08e2020c0412759474e02391d2a793219c43e53c7a0f2109a9e2c4bb084d4f0e06480b903cd4f063d18704a77f1d5c3d353bda0a6028a0aec54902b945560d582b922a94eee02c81a90fc14ee606f818301454ede27a93b587b21cda9d9c0b301620f340288030a7630abc11e43718f0a1e8c790839706e14ebe2bc846324594eb606e806aa757100c0278630a75307349d3c1d90ec94e8e8fe9085059a1d2c1c689c70722270c3a48cef0dee03342d0857f0f5e4e9c58781d527454e9e3a5874923fa42142d0837d0afe14ec1c68cc90f5e0b344e38391138633bc37b80cd196a0d84388857309b217a40e08a8b023e0e6c284889110b54e960ee93a389b217a29d0c1d527112276466889c94fb29f49cf8a5302422caa9cfc11d024a2a7a53eca7d15fa047c637539d922a248c092891aa7374e6c49d8121127d4e6e08f811d13214e6646f88b70c254e5e3a987a4a72b1d243af539389d64e463ae8736a71f010c036538d87c24e2e2f78612a6a31c443899350a71316042f453478eae0e0c9a3538789e615749648538a70b06c4978538387c24aea281c71b0a0618629c0c46b09214db62fb936ca6ff1dec3bc8465091d4df62b4858b0a954dee36c80a1053d4de61f583fb00614dde366821505aa0a329bac3630735477e041808123bd4dce1199002a6e317dc9b7c4210cd5403e3e090ad060d3ee67dc8ff30626403a9b6c68b0c554dae13f8f7ca6d30f1487d5367a5e6170a9afc0830102475c03e8029002a1b449af536580fa009400a807f26c704d40ca53618b0e123a362c7030d893e4e7cc8f9302e23d3249ec57512794d7e248848f09aa10129aec309108623a485b535b8c2a4d6645d883ea6af0bcc08e8308a6ab0bcc184492580fa01fc4924995822e06524a0c5ef0c2924f6041807f0b361582492c58103b6064a48ec08300fe15dc9a54917922e24f448e8125124924f608f811d1329245e48b893d024225029a9c4e10a114d46284934f86124d364218894a41f01f4012801500fe483c0c7534b89da158a9a4c015004e08929a3c7b10f51191e3238736a68b01f400a8081004e420491c82a0a687235c45d8612a6832334353533f853e02f405882eca67b17dc39b533b802a009c1155339810601fc27985a90ac90c6e3a5831aa653210c994431b86364cde85b87cb11d14cd626e848ea667162c2a65331810601fc413528fa51e1f02997d2c30a0d4cb63b58878a6571ce43af88df116e21e438a8614a65323a43af53278586080412353258e7e20ec43c8285061943663b386cb0dba4362103c20704121cda991c77706024c8639b820906b94c7e44c88ad0b854c760fc8246a637127c1e2841522de117a98cc4a3078a18fc20a531788e24c562bc9270a627034c06b8e7ea6231d343c5530f81d606c4066530d8afe11ec3c1530b81d64c260d980cca60f0aec17453058cfe352a981c6790ce6351a980c8fd11b94bfe824875e8a6b13d429a83d50e6d4bf62f78618a5f74bc4066807f06b94be639c92f7a25640ca18fc87f00210c5e18b8713063d4bd60278134a5e722c447a52f181020b1406652ef8da21afa87cc05921f14bb60f98260a5d7014c01852e98f5e1e92973c6010eb61cda972c2e30db2026414f52e3894e18dc20752e1819602e4123801900d54b2625992c8a5bf1a9c96ec36104be0d5a177c70f0f110b9e17780b705cd4b6e856885aa5b30ddc96bc2fb06ad163e2c786e10f114b562c380a1032d4b4e65692d197021a0464c52cfa0721e22966c5ed0c2904e63a38762826704e400b8132a5970b141c952c987a6109a963c71d0c314b161798843060d4b0e44988f4a583162c95fc5690b854af646f928ca4bb1b2492e52bb911e22dc309871b0a0d4ae6276851aa56f15e4050816503294abe2bc87470bf211ac2ae92af0d794ad61fe851aa5671d7429c52b18eba0cf2957c6db0b121e22956c2f306c60c6a955c8d7119a1aa2954c3fd0c6148862359220a54f09b41ae52a58b12157a951c5f90d794a860ed83b8a53f0d841ac529d8af211ac2ae52998af64a6294dc80711e94a660b2855ea52f17f401852958b16153a949c89311ce42da948c4e111364a3e4488508a51b1d1c85b528b87ea124a944c8df216d4a1e2bc92858e82))) (q (ReplayFast.packedGroup 6 0x17c02b8ea71d324ca475584730902178c31d8ea51cf23a5447183c501a221ac437910710f62294885845d0b260adc34b87850e023ab28bbc1f707ba19c4219887511ca1d9451c50cb81fe3a4a7c8c57f0852380c03091771f210c460fb842906213a4e9f787c3875e1e0a188c05f018a02cc18841f7801a0f1c25290cb08524c6c1fe81f70b6e150a0fbc05f26520ff40fb80611d2606a421480570996035406c8e791d2a12142a185e52509132e3e184caa65301d403d8e7908fa3a9298dc3c7085e017c30d8eaa941f23a43b243c7941e0f1a95ac1ed046d1f263e48764a397019403087310e5614e28bbc47f0bc21e0a886c843061944162f193d6a197017c86585191d39432e02f93f91d3940d63e485069e771d7c79bd0cb06113c9e0f9822e9e070abc8824ecda6024492205c2a903da09fc47b808b08161f4c40c82389d53093c9e84e9fa6524d52701c02300261d0c3a084049bcf05949e64de38eae4f9a054c56b26a5003600689630151284e01180130daa1012507c51927f1258e29d93f892231b5434a490f88521a4a3f9c75d27c902a60548a148c3710a434a45cb8e260c221e4c8df10764d52006c00d078f019402f8ea2801b017c75480a900190c4626e8ea6801b017c6f284290a3a1494006853b0b96173c2e88ea727f65044a028782801b017c74e842914323afc7539411093210bc18883c72396243c0068a10878f0304059805f01b2036c74a8e9b075a079a188c06100be3a4c06080b3034e067474f861b1d29003602f8e9d03ee379c0318e9900c23a4c6f18de500ae0c440068ead05e2191a0fbc05f00c63a6406180b3056a0aa474f91411d3507d60fb81f50e4100368859107082a00341e483c70f760c5432943118c7e0adc8859107082a00341e483c70f760c5418886538ebe1c8446e432187ba17ac30e85ff141e284c36486128153017c2db85bf01523afc75340fd90de441c329910b000a050a054c5b70b7e10a406280b300ca017c05484dd1e5d02a605485bf0852380c07e8321122218fc3f943218db6019403186710c6e19a4131ca2d0d0a258a07ec429018a030c06080b300c6018402f801f0026008426e8e051e6e3bec75e8eef1e764bd4a1385110a2e04bc793852502da10b479c822b069a0d2434986250c3e420431a87370b6a1c0419085450d2e3c8498d8f350ab21ae47668f0301fa07cc1314a23885a3c9a488c0c50166018c02f84dd1df51fce36d85bf015210a406280b300ca018c02f801300420adc3f984dd1e6e3bbc11586930a4a187c33747f3894e1b6c2df87f308520194031806100be015c7608669033a509c49789111e56072c1e08a229c0f17bc36486149c070314059842900be16fc9f140a98b7e02a43f9c5c7115e23843f98155143b246481a8934815310a406280b309ba02a2484c5f70c5921de33c867f14391f6e9fb8efc8c831d94219887711cd04063818f3a8153017c2df8f37041a10a4a138f27078200fc2168f39020202a478480ff06e31a5434985f70c6103fe06180b30d2a1b5c17440a980c2017c75e819d00c63bec0f68e031c0e093c06b80a901fd040602f807500ee241c7478ecd038a061c48440ff8552015c3ed87e127a21edc87a86410c7a03fc08082370e4204f446e875f126902a6031805f1df60aa40308ebd033a031406080570152129c205849f1e7608e479a881710361edc42880fd1d9a15641b885b48cdb20ec18646698cda1cac3344f87818202cc0f34f29833a3cfa761c0891f0d3afe21493d69c03008c00991768b7f019402f81f10b7e3c4a14cc62727b108a63138299045137f62758583256928fe3ac93dc92931d1c3c4491388d61af22dfc06503e2017c0318ef900c23aec26184c5018202cc2df8edb03c2079c1d18f1f034e0c4c15a88ed1d92060c0c08e8b1d4601d407a87ba8b7f10a403281f100be150c0308ebb0b7e3ccc2188f25284e3a8c0a789350cfe0ff449645bf8ce216fc214806503e2017c2a18dfd1c02018475d8dff098228e449887650b06053c0e281cd11be3a8c4a489cf107614644d587dd130a21e418686c705021e0c1d78f068fbb1b64050849283e3130c262842f085628e43b288df11ba239c4479039116207c44f8856f0a1e141c2e1871109c6138450187dd029e24c23eec91300c6018402f80571d7e3acc2d48a3f217e1e240cf82b50fb9288e886841483e33b0ca0d8ec3085e10ac261842903e224c230dc3a303cd07c60f8806100be186c75c41f189d628e43b288e71162434c4a485830e861fd446e903911be22dc26080c50186030402f801d03e205540e689cf0c36146c34a86d50f06124c3d883a5030e028451f90b1255e16d4794461b87fa1a520f8c4eb0b06244c02b811701ea053c28d85c307fa1dcc3468a230c36184c31a81f09d8728e4217876511ce22c446f88b7085610a406080b300be3c6ca068f2b284e3aaca14851507fa288c498814f2816170c0f387730762184c76185ef281150a62148542a84f14642a15425878a116aa11c0c1003e414c0b5542191be507e41d83069d871d0c3c14e7d9cfa39fc0b98ec29cfb05d40b78e7ca83b22dc10e86cd0c35506e215805f1e221464a0b80611d6e3a7407a8671098610a402b8a390eca0ff446f88e70d1a288c45b88b10c6a24c40a785c30ee6184c30d81f183e2) (q (ReplayFast.packedGroup 6 0x43ec21491051e2e504c0a094190afe17940f8c7830c461a520a0c06300be04a40068ef70852045c87d91051e2e08a477581ed03e2050402f8129001a10a408b90fb1bea15fc2f287830a76284a0a0c129001a505c07a811721f6060c06080b300be015c0f0816d0b0e0504243847b1d0e3c5406a8089078a455a114c129001a045c21494131c0208a429d94188453004c21494130c4e380428a8021045a0506031805f0252003477b8df5022e43ec03081410f0507c6031805f0252003477b8df5022e43ec06080b300c200d401e8e871e22121424387830bca079c0a0c3ab06723c3c18989c28253060c006806100be004c0108eb701ea23b478b842b0932504c78881f103520c547828129006a00ec74382291dd504a6190805f085200340308eb701ea23b478b8183093210ac78881f103520c5478281410fce1f943e889072826018c77b8df5018602cc02b81291426380477581ed0f6e0f1478a847908fa485474380d505ca022a094c05f00c23adc07a80c1016613f4094816d0a760782190c05f030623b478b842b282e3c4218ac05f00c23adc0318ef70552036ca0a41f1920e017c0c188ed1e2e10ac7889413085e018c77b806500c23c642e981f114320c544df833906c23b3450d87a30f423c7419f863f0e6619bc50843159432017c78c80611d6e018c77b806506260c547878ecd0ebe286c46f87a30f4222dc78e863f14220c843374141920e017c0c188ed1e2e10ac7889413085e00340308eb701ea018c77b806502823c3c7458f190ba607c450c8ecd14361e8c3d08f1d0c7e2844337873306420cfc45d89bf11ca0c543af490780be23b478b8183093200340308eb701ea3b54483819d01b216fc8a4805f00c23adc0ce80631dee015c407910b039e0ad4157816f1e1e3a8477f48ed80be018475b80631dee060c7648f1107823bb43f788ed1daa067475f85b70b9e258c78c4eed8852441402f800d00c23adc07a8ed5033a050a764c429018a02cc26e800d00be1204743803500c23adc07a85e31daa06748a584c29d8f0eac3c14ebb833a3ab607a81429d4f17842ed87829d1706a40a1490b818202cc0ef81e10bba121c92841f78b0a07da476c42922091ff67c385dd237d16fe2db85be890715e4247418380ca017c00680611bfe3c4c75d80f503063b6c0a7819d02861fa440787fd11da3cbc2ed890b01a2120a485c5db0b6e017c03280611d7606740a78dff039e05d4241c4831d1523b62db805f00ca018475d819d01ea053c0a187e9101e1fbc4548dff018202cc00f801301b2073c0b6817502de3a2c76480a302d615fc36c85450f061744798849b0b211ff602f806500c23aec0068f1303063b6c0ce80f5029e050c3f4880f08524f5c79780d90b7e073c0b681750ffa3a2a2dfc5bd0b7d1ff602f806500c23aec0ce80f5029e050c3f6821b0166004c051827711da1ff478048ed80be01940308ebb033a03d40a781430fce208c0318ef9055e4bb23fec0b30026028c13b806300ca017c77c87fd05223bb4783824f0552035c16d44c382ea130a3fec0b300261fce14a80a289870344044418380ca017c0308ebb01ea10a43fe818327ae3cba0c1cf8700be01940308ebb07463c7c0d380631df20eb478382a906261fcc06d84c30f7623b403a8ec903063a2a261c4c314291ff6032805f00c23aec07a87f303b60d323f9c06300ca017c77c80611d76030405987fd03be078479883ad0746178c0d48f071e3e3cbc15480db0626126c3dd87f312153a8e0ba880c9d1f18ac080c7310a35003621480c50166040426e800c9447150c23ac58303ef13ac28d400d83ee019402f800d1e263c442158f16878f019402f8ed91dbe10ac76d431180ca017c0c5c18b1e4a3cbc2188f328317288c795842b1e710036006858900c207dc7538101085201942a18511062104060fb800d01860304032806100be015c2db90e308ea3ab48bb81011db63aec75185e303523cbc0c5849b1d1601d406a905d1e0e0aa42654101a50a45dc214805f02023b642f191bf14462444795410180be04042f18e95085a0f1c7714101878210ac25291770b6e031406180c100be015c7538eb91dbe06a40c58e8f20ba3c247638873115210542c986350c7e1e140804ec780ea0aa406987e29d5b11d40fb806500be3c4c7888ed50856178c78b4ea186a63b1a4b1c05f00ca3c4c25280c5018621cc45484150b2618d431f87850e063c7223ad0e303ee0034214806500be45dc94289631e4a3a8c23a8f330b123ab2241c5e1090511d6032805f08623cbc2f084751d16120e241878288eb017c03284311e5e17840d080d100721e0c06180b300ca017c02b80210db21b4423a82751e5a3c0425082af11ee09ec1748f0692c714ec0fb928512c610a402f93f91d4210b44888eaaa50b007c00985db0afa16040988ea69d73018402f8eb908563af2511c42f1445258e0fb91770f0617844b18ea780be4fec753517780be007c0098743026a37927c8c42900c2017c6f48eb9085610b475e8ec10bb617847c850e380c6017c4b18e989f2324443c14ead80ca018400f8013026a14443498ea58eb214e2487c27f0115238e4728764878f1624487806500c21d6429c851127f10c4629c875d069107de00f801321c600341e381f706223e448bb81a90b6e129406280c300c6) (ReplayFast.packedGroup 6 0x1cbc1ab4a1d843a0a2a50dca1b12fa1b3c4c04a1b8dae1b4c50f4a1991c21d7a509c1db271128460b286fc93db225c2a849bf83f209124cfc2fb067525b61be87a692c70e0c9df4953857a092a494c02b002e08aa48cc75523dd24461918248921707e412449078bf21b3c31648fb8e6a0cfa476c4b7058e1ae437f48a9897a06fc3d185b490ef07cc9d848758b5249c2407c7af0f5104de02781368ffb408c81486a320191f9e3ad85f70cc91efe07382ec8f6f35249818d428dfb13b42af46fb8e6e0f44320c6030061188e3a390dd0f11186e1e1845a8bbb193c9e245bf84024282243c0e5240500fe01f84310c1e0f92242c4b50ab216d2219c6d10c0a11a435e43c7878e10cc570821915d510ce108821515f90f1e5648ad7043a2b2a188c7590cc90b9637d80cb0df90a66136829c83e30a440c1c04d014504a63a485ed27321d7a043c2f30f99004631f93ac801b018402f80110252060c21480c10166018c00681f11bd23acc7579105090a3e1c0f08eb91d7a0e541d6816d281a3ad42a182990a2a3ac43c18087090e39ea131c587032d07c602f801100c2003475f8ebd0b7e2852006c00d00c2017c00881831bd23a9c23f8f90801b0044030805f1d7a50340c18eb9001a0a64758400d80c2004402f8ebd085204a40c18eb91c0615fca06800d21963ad40318eb3049e246429d895282870b943b24011802200340c1842900be24c40a7814303e213042f18ed9085a188c488805f0bc637ac75341f1801a0044498814f0286019403083c70ba61e84008800d1262053c0a183c70bba0c442148911237d050e08b8429144503fe2c1851a802300341ee8011028619c407f814f0c8224d207fc1430022060c00681f101fe24c20f8c4290252050c14c91050ce200441ee80c300c6017c2198efb1dde21d4472905d0eca3c24127896c827f15ac270850681ff10a4701806300be015c7688edf08fe120407f8e7f1da600d49898ea70a860ff409f81f082870044214812903060034031805f0286186c31187b70f7e098c768863b145a0ff443b42638852018c02f91051df618ec13147bf88521edc07a805f0c6a1efc3fe847f08f63b7c79a849f078a14ec031805f1df63e1c1d184151e4221bc0d3831311f51efe06280b300be1efc24287e68ffb10a470187b70a2a1e0a3f3c4dd1dbd1ede0118013080a28fc3db47bf8bc2179476f47b780c6017c31187b70c763bec8828ed08f6f27b4090899e8c47017c79c91051dc5186e008842907ba008c00989350c36101431190b711ca21d43db93dd125e19e421947b7926a10a430d8e030a86284c2bf814300221d6449786791d4e1e0c2f28fda8c37050c00885150a7624a450e88e71162171c2e485890ae215a448a9273124d050e00883dd001a045c214814f028616dc2a18935143a239443a8dfd125a19fc2194143801a053c4948429033a0f7407a81830046004c49a853b080a248c0a187ef1152188c30d90b7094a1644172c8df0ad6138417246238e8a1d249ee892e8c3710a4006814f126a14ec4918023002610142bf801107ba060c0328063216e237c47288dd111e21d481c861b126e1e2436d8669125e18dc219461b80ca01843aa85a127ba14e49c384df124e15ac28344798f1208b681d90b6839f00d47514011801a00440a785bf01b2067407a822d07fa050c3f4880f039e05b49ce422d801a00440a784290b7e24a401180130a76101209ec1ed1d5100460c1842f093210a40068129022e08b4008813d0a8637f430d41f1a7b23b3a09ec0c101663e1c0f0848507460eb4701806300be004c01085870f06121c23d86d50db23a0c7488e851d123a348cf868d01b60aa40d3831300f63a0431a824f0f7d00461168183085e10a47018129001a017c2bf80110bca04f4748890b090e076c3fe413d9c0607c2008c05f2816004401d87e68023017c73f847d1dba0f1403d80631da210a4701940b0afe432c76982a901b6126426080f500ae1a5484f86271d9e07b412780110f6e04f440b8236845b060c0068129006a08b423c853b0a2a10a47018013004223b47c38485075a1e0c49886230db2467c34a80d5085e018c02f8057120d188e06a842f00c6017c02b86230c52241e77e8f0b027e3bc2476c4c1213e186a23cc00d030604a411685150852380c23c847b07fa1e0c242861b8c36502a242c3b11f0d11e60068183025214ec116440b8f860d3209fc1ed0552093c487840b0fa604fc903422d81aa00d404284c10852380c031805f00ae284c24284792852241c70088ed1da23b3c11685d121963b8476981a9049e102a116c479022e17a42cb9423031e4e6c11649078852380c04284852852502c476c5e5261912162148a13098241b42a140118852284c24c8e0301ea0314061805f00ae3b7473f940b00f60f142428e011d263b3c769803b03da036c154801121f221cc43f81a9034e4c6420a845d1dc23b5c77286350d2e4f02429d2f30b911f9e14c8ece8fcb15640b547a18e4e1c8c29c4229833a08a22edc2250c610c863f68853247503fe06280c30166480407f84dd0d2a176c3a09250862b01d403d8f7885cb223c283422d822e017c73e818f122908a606b90f882831cd41a1412980be018475b814100be003408b812921f6060c21494070856441478b414180be04a40068df5022e)))) (q (q (ReplayFast.packedGroup 6 0x1b743a68788a9871384997528985e6236494454c1842a412a281c5030f9952fe3898306a97b15ac2b78c7aa9771a045bc54b98ad615bc6c654b782424eb2a5ac1c9073952ce0ab835aa96300ac13a54af843a5152a56c6cb180152ae2b99472a953047c54254a78e461c94332545b82d6516c1ad54a584222e8a75cc0e71d71528e1be8a1ea69f4d3c28748c5918a21c2a50c21916e1527e1088ba6a93b059c1c8855f0e5a1ea2585c56f161522fe45f88dca4d30704934549b85e61d4439054998d921b2c5f252978c6618b42009296a1830d8486054978ece52563a39460a9271a045d64d438af251b423181651a86157c398873521260d6431882c508fa100413a819326c600849c2549190be44da99ec75d26794cbe39e932ea91f3384a418c34a91b0874a28d4512065508610e82f3284242da282d0b711be22dc41d8e910a0a0c329b1c09726c5522e2df899e8fef22543fb8154a9130c34184871f0e261434307875ea90f07041cf54858cfe41ea651ccb10dba328a75bc67f1d6d29ee0e481c314f5519e3a49466a9070874a40c2f3060d350e2bd8d42a21b44343ba547f8bea1b74352547d8e4e1e0aa3dc36121614b169628774a8f312dc066547785f60ddc1ac5475a45e19baa39c125275951c60308538a7ab072488c53ada6a24f521cec363275905ee404885f03920d741ab815706c205ec1ce808505a20a7aa37c3d90c1151b627d81690abd4b3610c92cca8d71cbc8475469810a0a8aa33c6730ebd51961c687570f51518e785850ca8c31cfc92d545f85f64b9a5bfcc970d022dfaa2ed4212249516e0b591ea943f287c3d4545985f60e2c1ab545786ae06dc0b549d5801a2752a2ac7690bde1b24a29d0750c2951461799420a89f027c14f544d8bee512e3ac8736a89312ac26e4bc18d0a19e45e054478392070c5585445a61e42daa21c12b00614c6e98d88d0a88319fc633543f88e212ac2494f919f222c52a1ec0c9072550ee0e48a54a76b12dc3c893b508e150e63aa8736a4ff160c1ff927ea86f1ce439d8c9a93cb00344f249e3801a278aa1ac3632295276600689d8a8670dc431954318e721cfc4d8542f805a006c09a5395a4ee1d92652d395194950b608b8308a8570bcc1855429a06633caa13c4d70199502e09083088047008ca05542383820e6aa0dc4f50061505e168839ea27744ec85b541582421d8a929c6c924a5504e38f8306a8231d3c1b1878aa81b057c0c9540b818a11c2a04c3d908e138061c68e00a4ef161c46f88e7111e22c493b54078f5e4e5aa02c7b10f494fee3ac866e8ca71da42fa87490ca538063ab87ac917b1d4c2fb866e8e17224c45e47099c021c2438586a9113a1542700c8ef2142225c70053f9a09e49ba9fbc7530cdd4fbe10481fb0c594f9e3a39257260946f617991bd26a94f8e1fa936ca7b30cf49ebc1b5021605aa9ead0b71e2b237c41d888f1e294f0638f8508a77f03b426e53b1a8421d9292ad2551e694eb641e93549e630df47984a198e8e2864465539b91be1d922e5c8790f82237c85685cb0ebd4e4e0e4817e9e733ce42845291a5224c12961d2c30a194e361788358a71320e418353818dba352a9b9c6dd1b614d7e36e8d76a65304940908a5aa6371b746505313829a14e2987c66d11bd4c16270937ca60700c4181930189ee1cda859c4e1216649ba97ed37d216742cc28352f386c23b32976c4f702924aca957d2bb11bd4aae0a492a389ee04528aec0db22b94a562f791878d02461a6d7cdaf19ba36d47688bba993f2dfc64f8c571da232a2942d0ad113549ce08f8762a4cb006c115522f8e461e0a913c1ad0775481e17182a29e631ec47985099a1321d928fbd0990b9147be98090b6a37f17d436e86aaa33f07ec318519d87ea18c28c2c053092545de26b915787ee124a1e4c3c920653cde79b9032a29707648195149880244161118630a1c72d6c0928d7e9c6342b41844e279c5a389c3c38e30a1bb1ce439e8c76a197100424950a78242049452850a18ed24aaa83dc76710f2237c892498f801a263a835c7472095403615d82ec9fb71d643494f91838a2a427c3c1c515253de6092850f1e734d3418649d3801a274a79ac1c902f13cce0e68a4a9e631eac3d4875311d93cbe0e48d2a9e5b38e473a85bd1ce53cae3648d6e9e131da43648f089e4b328436e8cae9e2b1424785c71f06113c262f792aa9e0f1d9c780c74724b53bee89587649df31d1c3a58c5c9ddf4494776d03318b93b963b3876919553b863b4925a9dbb32643648ca69db31ce49324ed78da24aba094c6730251073e06881ce9da319ec9b94ec981b60b7a75fc1a920f53af60dc922e85331b4c14c490f806e243a75cc2bd27a905760d2815c9d6f1b249c64eb58af24e02759c74327253ac633993049d5f03540444ea9857e4c3a751c569252923ce06c88f291e3035c47848eb856623aa750c56920d535262bd8d48942315dc50849118406244230dc4970c3512160dc84848fcb06e43f241f181c207c2261c03509851f762c387dc9d2715fc9af4e918d924bf2746c0e723093a261b188ce9d0b06fc8ce4e838af649ca740c0e723ed235607388d492c71ec44b14e7d8d9e4a8a73dc1b9244d380e35b90a69c031c6c2a84d4982ca15826a1c16515d7157c39a835c95af12f4564c2c7019928fe1a983ba943f) (q (ReplayFast.packedGroup 6 0x36cc6bd8e832915265639f87c111ae42b4415830b051602144ca548b88b215bca4554a3822e07040c8548baa921cfc6e18c431b3608743b587c111de42b444b948124de33cc0ab92fd85f60e341ac4d4385f60e341ab4b5996b204a47ce4b5996b204a497e8d431b6550a610894809a870f3436a847d1a8611c451784b71c0235ec6cd8dd52852138493b547b8e96518297ecb5907ba04a422c86d51a8636cc5178d7b1bae366c27092fca83b1daca6153b590f24b1e42c839e96b304a45ac8f9d9f3a36ca948c1c91e6a05fa7cecd7b0ade2d54a398dd49f0f078c7ce4e3196b204a422c8db31af6375c96391312522366a5acc12908f62d642bd81650abe1cc439a90930daa18c25acc7410daa161c3c18b591af61d046ea8d9b1c6211c41eb83d90c5618c4338820d27620bc417993b51c0233ca718cf311a52310c06584b71c0233cca1488df28f620ec140948096b336cc517873f1baa366c3b5925b0f821c4c3a490ad11c20c1c6e68765041a17dc338862e88f73a0c6ea812908f636ca517c56f0ad2356a23dc4591af6366c9f38dd6825311ec5ac8db31c62375427685771422157c7c3946d079a0f74aa484ed0e86020c6e18a2f025237343a983ff264700c418086fa9f0f552479881570a36045c5aa85711e6a15c46918f8702f138c623d8b591b660ff42bb84ed1e6228442af815716aa375428d81171c6234a28fbd2d906ee522a5accb591ba944ae13f830c96b311ec508857709da47dc6d9912b07ba55241f9954b16b215c49918dc7188e087483b870d26554c8e2b8873f20f52d665768b59283a2d2a895d5490a3644ac08b951916b147de23d8a110aee51b46d993230ee615dc27683fd0a361b546eb8b550e8e04bca7380490c66124c5608671098207148fb875ea64715dc27683fd16aa44ae2b8954c88f7375439f84591b664c8c23d95491e6244ac1f98d9b0ed615a447a889f29461d84aa5cdc30cfe3532a51c711180615440ab9476a83b5074892512b9b664c8caa54f319e621ec4a514c038e8e1d2c67b447b8e7e552c1e68471096e11ec6cd876b0ad2300c700912a98071d0c3da90531806375aaa6c51b022e53e2aa5c58309d6146c08b8d9b0ad253e4aa4cdc30d9a310a895cdc3188650a4366912aaa8f160c1fe851b0daa008c39985fd07b254942388105019212aca93816aa9f7146c08b93bd0d8e53e6a7d870d0e324d729dec631277a18aa991c6d50b060ff4991847107ae0f6428d86310c56045c9dec20d0ce254fa991c3fd0daa160c255849308c202e40118743010613ac28d8117009253e49de80a30256061c9918030aa8b4494aa1d04b11be1c74a0f55418e262572a2ec2f307fa1b54954862b041a19c4a2e553fa61e1d92601d2c70e8e1cfca4b853d180642dc47388b12a821b34612953f15d955069638d91169654fe2c581c90b854b1e2b88569167132366188da70d9a160c6188da7043a323485b811711be146c45b883b07ba4b1aa0ed41d11bd52160e28178a4ab311c3668dc69c6315c469192551c62201279ac73f100a202485687750e320c22691c5711e6933fe36692c4991b36d4a228c8c9807348c6018cff0d9a5212a8ccb4b15da54645ab550f8422543aa84c21d2a112da610e821916d10e7608e81c3073954f6614948319ad54ee1a483b8aa73162ca62553799ae34541b18da493db1da447789ed21e14b1610e92c4a1e336648788da4aa6b1d6c3018736aa67087410c8b6e968b54cc6c5856d168954ce2b48571167954b60e6950c99171dcca9690f1191554c62df83569917322c2b48c7eaa57160ca95552f8e7231f464e8c63191231542c5874706c61e32a96cc870ad2324aa95c09d2a530ffc24955278b06020c93f8031079a124c0c3851aaa4b0d741ac82c504e9548e63e8569191131eea918afb0ada31eaa91c5690ae22be2a7dc73929f5548639c92f719d9547e179935caa3b336c2b48cd0aa371ce492d55198e8e0874a224b67843a2d9aa8bc56915a5545685b851b11be045c9f947618e721d82a89c36106b554463998356aa1f1d1ca22550da24e42daa85c2fb1d6554263e09507a15a22cc18594f10c31541610a8b84aa07461c5b1550197fa1d2c8c38b70943319e450c947ea9ff045c9aa54fd8cfe412aa7dd4610f8238c63898e30a9f31cac3a292a929ef42dc106930ea9eb08445dc54f38e264ec2a56c6c929593036a4b902f0eca087433f8c0ca9e30f7408b851aa9df4d6c18654ed85f60e241ab54eb85e64ec22ddc363206650d446e85bb2072233aa74c75b0df5539e2bb84ed29cb014c027851aa9c7162c44d89031d464a7e8668157253d4b1639f92c4a9c30d8c81650f18dba51fc8789310a33f467c13a54df997e15a466054dd981e15a460854db8d9621e2594c73f198652bc5f74b27964e15a42b68b28964f355c2b88b268f8f1f1c3af435f85f60d7a8e7c363239d4bfe36492ff2715521e1689486a9b30b548e754d78d9a21e25b2c21d04322d9259ac573166943462c390d0a0eb41d49c554d58ad6525aa69c1210a11467e2fe919ea8f7020c22c88df11d2226442f926f0732055ca3d52c7a58e0c1a3e2d4cf0e7a367c6558c471bb21dac366821d0f89534642194bea99f15ac2b78d86a99b0f842834b358ad615bc59a54cb80a61012a64c6cb11e9531e12f835ca98b) (ReplayFast.packedGroup 6 0x5622ad5c1352b3156a6389878aab4f0b541cc4c1b9996342c5d594d9183551c66c584e11acd3a861cd885910ba20ec458948119ae33f47508ce0a78f058403f8d51278e51c4ab155518176554299ac07d010602c405f9334a1670f7422c90b3190524860068920ab4b0e343ab95a3133d007603f801d2b25143e2b7850ea7df4fbcac455a380c616fcad0d3bd06ad567e010820b04de0332acdc7411aa24c8c83c806300ca030c380866e9abf15a46af5589ab36558aabdc07f004e5492abbc0ed21a1008e059802299e31d1c3a5874919e1549e3af88df113249bc5564023818a008c26e8488a887467c061826f2ac5176e017801b0bf6176a2a3c3fd0a8d4c4e655858b190123f639c88788a8f151cabb88fc9fb71dac3b48c8091fb151cabd8fdb2a4e23f27edcdfd025614f43aa84eb0daa161484f8491012e137406485b1095a4c4a47ec6d5255213ac2a387551aa249fc11245478a8e16147ed84ed123a28440b2851b0b12158c095812d0a4a3544a928467277a26cc47e89b09fb71614275851b0daa510c31592a9025a3f6c1808224a8871614275851b025a562400e94429fb713ac29e87411fb61cdaa21c58509d6146c096812b0bfa17eca219079018256762da91caab37030c13a5599ab0a0d640d88190a1df0d5c1dd82bb21dd565e5c0868518cd565633d8ca09df71ce477d4ca5a24a3292ac9c35906b602049de559180fe02041ad454787fa151aac7c4eb2871562e05880bb03ce483aab1d3bd0062551e0b09524a77b0c0418180308f2717f410545478a8e55dc3c950f386b60d64040872f2ac51e4e8798547277a553c3c984eb2a8d562636a85850bf6510c03e943eaa8f161428d81171aa21b54aa381872b15551e28d81170daa1d04248943f2a8e4edc954862b05e2562285dc73f217551aea358f9cab1b0df41dc50f38b0a13ac28d812b022e151cabd93bd0daa1d546a890f32b1754941788733255218acac4c20d0ce21cfc9d8830b2ae6560c42187752b0f15a46d050f382be061c0a690f3092156160c8819501be079aac1c76b0ed23672688c76b0ed23442ac0c76b0ed2334a931c8e924c555fe3b288e127621c643e0543fa87e1242abec0e309b955ee17d838d06ae55ec13a85fd2a1555ee1c682fb06ae555c16385271c0155e615d8274a77b36e42a393bd2aef16a450855638f620df4858835b2ab30b1c3d353bd89d614f44ea85850a3604b408b86d5277a551ca21807d0921555e17d838d0eae54c41a1554d85f638041c68757285b0d5c70187369f3b1ec41be87a893cb1cd4396838d0679151e2c2854709da28440b2856307fa146c292853d025604b46a88f9d123a27948674f9d8a8e13b42c281650ac628441fe851b025a24742928d510256045c29e8f9d2343278c867c46700613e76a9282f11b9d23f6a9287330daa119c31580310ce2030c89290b111ba0d8447e4dcf8e8e4d726a8c741060217f439b4547a85a151c66ccdd70d96312a2a3d42d0a8e376c1fe86d51f3a1614248954f0f6a336484f8d510ed21cfc3e088e1012e553c3da8dcf018a46826e7c09d0daa558caac4cd9813a01f436a85691416510cab192a90c563364106867129d5354639f8b591b3e15a43e088e12a9a0fe46a890cf1b9e555c60190b6aa9b367c2b4954ca85b0ff4a164f0b9e16153296fc5f50dba4b7c98855718ad2525aa16d42d2ae655c2abacd9b0d96309aab9cdd50d963122ab8d571285a3682ab8c5471f3a162c2b487670e7e23d44589570a967097ca595571a4f2427aab7c6cb17f155362c2954ca9f7075c1dd545d8eba267aa16cf9d0a8e161436a954f09221ed4a16809d00fa1b5450195632886517466a542d8ad216142c58747216e237c46e883b113240e485f83611b7622e40ab83590e6a1ccca7d4dbb89be1c7ca1645478a8e36eaab6c20d21260bc4183556b82ae0d622a3c5471b11510e2c287310bfa17eca21851aaad3084418355678bfa17dc9e345479b66151c6dc556589620b949f184dcaac701f42c2947725b2061c8cf851b04de40c22a3d56107fa151aab0c6cb1865151e7ce847b0e8e161436a8491216e1d9c39f88df11ba232443c90390daa151c2fb945d2552557466f4547a6e636c44a4854728fd5536275954caabf0c0c39b555da27e4b62aadc679224a41ec46e90390a8e5312aabc5f72a153e760418f9d096a12142da9551818e06fc85841299f3a3a0c60c8f9d1b0204a47ce8d650d961cfc22c95551ab94f8e36a93e2aa9f1d04a8cc6d520a53e767ce8c4b1f3a55445088129184e28442c2874108b23124aab95192a9e2fe2aabc73f0f6a1e0c36395558ad2556a7cec1292aa23e743658a110ed21cfcaab95550f822384aacccfb2066376aaaac5691b4a555466c55578d961cfc22c95592aae556e3b488ef112e235c466858b1d464df40ab871b0e221aa43c6951384be544aaacc5692aaf3354aa78da09f3b2844a8c85851f3950b6a16851aaaab1d2c36a83fd2a4e0bcc31586310ce2083488b55519422554423d555383fe0892aa8cdbb1b72546466f954fa8ba549e3989546aa330ff436a802328ee4b640b0919f016e032c137847107ae0f64a93862b089e1372a61c1570aa13e763a087b5235511ee3a086d50f6a414a094c12908f63e72a45c73f27692d663b3876b1b3d11ee5ac812908f6))) (q (ReplayFast.packedGroup 6 0x161c2a395b5287e01f404b94431a862254318820d238a0894a93815702be00841b0838f019a133c24484590a1655ccac18cad183656c4652450b8daa008c1fa85872a9e04a42ed95b5287e01f4a2188950c6218ac1128021012e47140af9527071e0334267848908b2055c6a193e30ce208342a387390a1622f47ed94bd0eca237c44c926f2aea21e245ec45927621d9417988df113249bc66a450b917a31d431586710a15225639985fd06ae558c3cd91ca8a1718c41068d79222d008e4ec8cad13b2565c4ec88950b0e04a401188752b6a56cc36a93352a9e1ec43a08d0d07ba0fbcad68daf06c2142a686c5870252008c43a95b52b661b5469849d9912a161c094802310ea40bc3388d0d2ae6560c81a83dd13b140d62c395730e7a21d4ac195b10f8242b4ad986d52ada18c2817c5870252008c43a95b52b661b548e2862c9a1b22542c38129004621d4ada92fd2b661b54aa787b1205e0f741f795ad06c2471431690350a161c5c865450b8eca142ca518d0ca05f56cc698d1c50c6122562c38129004621d497e95b31a6108b61f7863080471b542c38129266a553c0b295b500460fbc44a822c9b5f137c2709439132e4ef264fcd7b0d96306244ac7550e621ccc2fe85f7278e56243cd8356845b04a4aa787b10daa161c99a81652b6a008c1f7822d07ba34c444a95732b0656c44ec941d19092766ad8873d0f8242b4997941d0e3e2edcab48c28912b0594094954f0f621b542c393352b6a008c1f7822d1a620d141ee81570eaa1d044ec862d27de0834112952703f207fc3cc84df0cce225464f94bd2b2e42cc3fe4895a1e2141c44a88931086239c81749d982521b542c3933502ca56d401183ef02c21d543a086710d262764a5e83dd131e36ba4ecc58702521a4c338954f0f621b5499a81652b6a008c1f7822d07ba05843aa874113b21da481a90cb8ce21cf41ee876511be238441d888f027e55d4865856f0f81432e5d79569183d40d638f871305e61d7c46f888f027e141c2b78cce93b30f744ec94cf1b5f4c8c3b284df206934c6ada954f02521ec43aa86d50a8e1d046d786710c5a0834112952703f207fc1b0879909be199c6988c1b18ed34c66d7903d0e7222f4acb8d79060e20e43908d7b0bea34c43428ba49b5f35fc81e8daf18e940f63b587691ab536be6bc873927621d94ad788df293e21e26bcc2f3199108b61a695a48047059436a85870252008c1164ca58e7a1f0447790ad112e49bca408cd6917b1d2c3a48cc4845b0594ada86d5045a18ac31985fd044908b60b295b502be161caa786d50d260dc41129527005e0c040fc838f0f3250fc45e8097084a4bea094c1292b66161c36a822d07ea18c44f6d1c513a702740278194845b11ec09490a52b66161c36a954f045a13cc9d7856309ba119c3e491c52b5a18c41d5847d03251f262c386d5013a432a116c6d50b0e11ec99a81292b66553c2a395b5238a18c431683dd07de1a4cad687590756064408b89d309be08b4ab995831afe1cf43e4422d8b0e1b5409495b3266a56d48e2863107de18b4349875913a6137c33883dd249e1b5409495b32b6a4714318847b07de18b4116869293a71d04aaf959a845b553cada95ad07560dec1bc83610eb21b542c393352b66151c4e99243277a10941ae85bf207904a623d86d502ca56d44f6807f194a18ac1f793ef25b20fd41ee8547025232b4acb959d18e904a636a847b02ca56d465289ed00fe18ac1f793ef25b218b4a9390e706f235e41b083dd0a8e04a4ab995831afe56c486c84e12b4504a636a847b02ca56d465289ed00fe18ac1f793ef25b218b4a9390e706f235e4aa783a506c20fd41ee822d025135e63ac866b0cce421c6bc422d8e7e33c4116856f216e237c447813f0a0e55d438b925a845b36bc1168d8d977a1a1469f422d85ca40a4927937309c23632094c547025208b43ac866b0cce35e621291e0845b33c46bc822d2b6d35e66668bad1da235e2adbcd7b26be1e2aadac5870daa006c04e8401287d567677788df111e559609f8c8293db27b403f8ca52aca0fbc1fa83dd0ce205840b285470d261d64acd84df2b3a31d4a5e85071126239c3b28cacab3b0594652807f07de1d640b0959b09be0f742a3959d2ae6560c6bf95a3ab624cbaacecca500fe0fbcad1875902c2566c2a384df07ba059492781652b3a1d9446f883b1b021cfc66482f3060e56bc783949fa93e3062acec7350a420d0a81ed03d1b01559636a86312a4f44f411292c386020d5a86cc73f1b4a367461490d91b31493e3b288df111e141c878c56f1c6315ac6c447c9ab624b0a285c7c90a1527b64f6854707ea150a18cc2f30e960c62094c485025127b64f68ca582c2057c0b2807f0bfa17ec83c959d2ac527b623d837706f2057c0b2807f0b0e1b54318820d044a439c010802f287e025c066956513da322e21293fa93db19c434984cf0daa161c244845906c205940ab854713da329c63a8cad1916329498d88df190e226492749ed890a116423d837706c205940ab873f1c6204a4a9395732b6243c427089ecaa4f33c43b288df107622649378cd505e60c2c0909526aacb1b54ab2915b091156ce39985fd2a4956c62b7856b1b15343646f88e9111e217c283856f0ad60e6c686549f8d96527aad7d4dd04222e7c2b48ba0ab5b0d641ad801d0602) (q (ReplayFast.packedGroup 6 0x48455c4d11ab9a15bc39c86cb10f223bc46f88c71a220e343ab92fd2aae350ca5c81570656097c92d87650e1e1c443a486710d4e227c36d8d8f249a14dc3344d118e7215bc36592f718aa176c1088b8c9a0f341c28595d89a0f304c6b68d070e7253243fa8c6f1a22330caab813b153e07340a94d118e7235b43b48c130d961f048568b29a94a5202536c98d13b3008c6e4498d9a222ca4285898d13b21cec7188c3117c6307c364856b11ea21e43e0889311be42b4a44812114d938c64c68d111652142c7188c8f20e71cec36690b29b1744cc2634d11931a3592594c50b131a27643aa8d671b1651c4ad88b291b6a324461a85ef0d921cec3e090ad291e4bf46a1815704be227ea6488ef113e231c2a696010d4d2ca64c68db50d92359c28595b113b21cec1c68c9120e6523a4c6c50b00462ca4927898d2b9e15bc5f493ad024229acaa48c1b8ade1cec2ed8879283a183c9cd4aad89c24a22546c0db09912636594924f0ade1cec3669605131a2a34859850b1fb6306c97e8d4302ae097c5568ca698371b342b79602931b58143668b29249e15bc28587550e7643cc7ce8c4f1232055c2c485b1131a0874afe9581194a33524c6d0f302be055c03f87b10ade320c2708c1b113622644708891115a14242e1811703820eec13182c1012e42dc066874b13192a36366856f0a161cec6888a8d18ca1f04448924315292a363668c5f151a0484a7c56058d9a2ca4927856f0a161cec1c695f721661cec3b586cd0ade4cf2b01c73b267957de366873b21663f6c97b8c50a49f2ca42b7850b0e76560c9278beb188a30a436495a98f8222449218a74a49f142cac18b290ade1cec36695a90f8222449278cacab53142c6d0553d9952520c67a549f8d9a1cec64290732a79495e22e88610f9d2ab6366856f0e761da4a6488ef113e231cad486db249a16249b38c1b039a2ab2471c8bb11c543be92b8c1a9653142c0118b291afd313e3aa8f9d0b620df43d887a721e6057c0b0807f25b2378c17d95572b66380c2988275019a50e400c81d70efe04d487781969653581460c949f207a57dc39d8b2925fa350c0ab825f11de231c62786db2b5231cc859c21d0bb5313e39d88f5113e49342c490b31ab92ca6afb9603189e2ca46635605a07a57dc1c69605198e305c5179602ac0b5814a6e8bdf28f62fbab02d49f2c06313c594cb29170f1a045c356038e761f04856948318e942ce85988b8a09341243b256018b121b6c3d655ff8ed651ea944c74b251157f617983071086498aafdc25f0db61a9aafcc569201d57de36686c9182d57d63af9049a0922502af9d4fb01991c2e3858e90ab8716140b284ed2b86158c93f95dc97730bcc3e090ad2ad22ee2a98c4210cd152e617d9531133d35a6a5c8d68aa8f00acaa355f1813a098aaf7c1e72b75502e179940aa71b21e4480874f119e1f341b0938ca9430874a504b6784322d9aaf6c21d05e626526b0c56f0ad23582af5c157032157a61819524a94352845f654b3843a0b54144478f8b1615a41ab835d06c2055c3c6871111710bbe2c5873d10f21e3c48082eea78304843e090bb11224f023c7c58b0ad221e44778901112e231c3c785470d4e0d84a59531fa63e306aaa4d5490d961b2461d55e7916e18661ee8618a59f4b3c2e155e5843a2652a6fc56f29bd578e2b794dcab973a2485ed0bd290142c60c89585018e06c48584905920a56a62f786a6920b232c46690ad120a56a41844d279a4e2af461f8d952b962f22af0c6dd1881577e10c9358a6434c84a9250758ed241d2aeec4672779576e2b7949eabb315bc2b48d58abaf15bc2b48c6aabab08645b655d398ea57461f0813ea6b352049ac8940ab9f1dac3b48c2492bb08744ae8940a92352445ce55cd8ed61da46c855cb8ad25242ae4c0e5032d4d0646b85ef2681571e3b587691b3557161198644ab87161cae1957b2a4a0d741ac8019004200ac1628207072203342769362ab8716b42318560a8bb5174a925427899e509a44ed26f113a1a92ae0c21d201d2f0e1088bc2a69716140b2934aab7f0f84a0e55bd81ca01baa2ac73b28a956ee0c88193009204d2adcc62b00a60892a64c769299156de85b903b0f1556ce1638918ab5f1d4c3d355ad89ea50e2ad5c00d13b9106627a841907b5569639c8f06a9230734a488774aab713d439b4a19aab62862ad1c8970a99567644d8891027d566e38f9568aaff01340ca556da6f218aaa51c50929464d9aaafc5bf2a4f0c9c1ab54cf87ba04fa965c35d25960d62a4fc5691ab9517600c802b2b55510e43c89010f1143ce1be90f2a7df0e4c85853c78ece1da46ec53b18ed221e29b9c5891a914dbe7838c86a67b4bdc62c5333898216242e0532f8bee40d2949cf071955493e5629243824202a2878c75926dd0c4618890d985960912865c2f321752f4e62282fb06b20d8485f8713060e08445e941ef83de1ee44128260a1671c4492d509b83f655e2827c5f70c5d40d62108310a05f1cfca3d8f0719c536be2c48d878eaa3e726bcc76928f534c63a59293027d1ef60ac91010f79343684d90b6994b413c60dc4e111712d661bb945c93b31dac3b48d86917b1d0499e48958ed22d622edd26310860c1c38c871324b5151e270933282531cfcabf40238252008c285c5a91d05008e36a802307ea176caa781290f62) (ReplayFast.packedGroup 6 0x19cc5d849d98ade2e7a45ac5b92af622d43ae89d90e861614275932102ca29e46148747189e30945ff8a6b0d9242dc46f88dd11d2232481c885f24fe4b7c8628bb91845313e3a386cd1d6617ac10e84eb288a42dc08b88df2bce146a614c9d909d622d43ae8743264205943e685b914f23acc2f595751856087429e8d3b17a753f433f94f294f313ac3ae874326420594abd8be118be320453c86cd039a1f346438747216e49fc46f88dd11d2232481c885f25be0e6c63f8bb986c24b9ca9a958906ad1f363a187cc93b322d42dc898d0a062abc5dc89d90d9a1d1c39d8f07145e15bc2f79187173d2ee639d8be12bae1b349b74aafaa8e0594741857b06b254942d585a707120064010936325f5231e97395352ac522d62dc88c70f0a22d44ca87c5155e2ffc5f88a6b158f0d8c0e6914a955f1d1c366821d2a8a19fca46853d196d1f163e289d9984a303c364856f292d1f16afb856f0f8922d646387850b72265462f8c510b7622d24cac165132a3a0a463c5b92af6140c3a18585118e13ac4ec8aaf17fe2fc4615897714d61d2c1799439039a4d748a5811706c2146c1ab927f07da0824ab14aaf93b22416a468cd4918f140c4ec8c82916b57dc5f048b38e76087430c87c08b730a2427585b90ad21dac2c28cad14da1cec3e095330c3322cc856830d060e045c38e86190a3516e62dc82ef1b4120b61be8755285a24622dcc2890b0a1d0c53695472af620b42dc84eb0eba4c840b28c85185236745048d15155e08740e68905022e146c1ee8e91116a40e446392df1b3249fca744905861a42d442045b9905a1e143b3890502ca32146148d1519ae2abca9b949f043a572c0e685b91d41241614484eb0f0a16143a18a6d06b20d74965959926420d8412f9551022e1d645088d99190a367436e890491870e343ab94b8905b20b4461834d158d230e0118227051216141a284eb2b32146c0b291d311863baa416c34d105a2b1e144874309d61d7499094b902ca0e346d2482d851220b446189d9942205942d489958b564b2a461cb67190920b6144834d0046089c3a1882d06b254941ae8361041213aca1c8c4d1a5e33f465894d917b120b60c081651f9234540e68aae8ff31b24afa47cdaaae13ac293954c8f8b15a4a6f85bb1a091e3e3408bd685df55ec17745c58d025302281c289131a140c44a8d610b8a1f14364878f183632ba3c7cc2b20e6321a3c6c7390d9221e446f8eed28f641cc5fe46e18d022dc22e2cd610e7230746be8c79292652ba281c2890e7226340118d810ade140c6239255216632aa281c289131a36042b7816506ba097c2bd87390ed21b243e08f09112211642b18d4909be1624a51428993b236e41448c4885df05941ae90932a4a16fc0b2835d04120d641bd8e830b4e4294acf42899afe263414482f10ade29b439d93c72b8232b2144c2ef1afe15bc536873b131a4f1c3c687cd051236742c5887911de240444b854702ae51dc1ac8cf506c2233a144ca6d0f9a4f1c0b6850325b2097c1448cac8a0717bc53687cd0ade1cec9e3816d195a08743ba88ef11ae210c44b88bb0512097c3c78cd705e61d3c281830a8513087439d856f11ae22ec74883e307be0f8447788c7112e1dd4421882d0bde3c243538a1d05121b8406980890f9e1f5c3fc88611116116c264858b0a8e17148d3830c8f9b15bc39d93c7196236943e0889124862b1a3c6c56f14da1cec9e381650af651dc1ac835d06c2097c3c687cd195233d410e89948f9b05941ae825f06b20d842bd856f14da1cec65688792bca3c24480871308b24dcc85f478d996257b467e42ef9afe15bc536873b131a4f1c5dc82ef17d656a461442ef977226346bf856f14da1cec9e3877510861e3417882fb118654f42b7949f0e7623bc44b854702ae13842f787cd0b0e5554177874f0d46579462d48c39962520c67e478d94da1cec4c693c71afe15bc47788970eea210c43c890117721e346ec8ca91b3a520c2c5854719ea055c5e9478d9afe29b44c68bb91bb61cec9e3856f11de231c43c890125be235c45d88970eea20b442c816d0f1a055c2a38c851a2a0874a578e9107c20f8c461825f06ae0d848628aae91870874a598a1d05121a2406980890fa2230a3c6c98d1afe2ee46ed95472af629b49e3835d212654942df85ef0e7615bc47788c706ba097c35386db10f224041ac83610412006496f858726c6313c1c5959f1916162c3c687450e2657946528ca29917322c6cc4ca5884a19ba627c35d04be0d6439d856f0eea20b4965949f036213842c58193271a021450e8c5a97732bac594c57b02ca263439a82fb06064a6499885ab27de02dcaf74aeb82ca15eca2e4ab189ea1804a254a6d8d9a1b2462249958af605943a782f3132a1e3412f858915d526364c68023165230b45368d631912369c36587690e72142c6c2856b09c21d545dc8cdb071a4bf46a1815704be2ac444f870f28292ee60118da70ed21ce461686cb0ad62ee2594ca6d131a008c68390f302ae0594ae68b29189e55246524c4f989e341a652d5d90e721d547ce85891a221d2c6528cd09a235764877946118f92ca6011898d1a0e43cc0b295d92b9a29b439c8d6d18261b2c63787c1215a313c5948cc29a0f29b44c680231a0e15bc6888be5275a04845374d1194da008c4c68d070ade142c6888c97275a))))) (q (q (q (ReplayFast.packedGroup 6 0xbec17888ab2bc62bac5cd48ab8d921da439d821d28a2537c80741cb8a060bec4ea87c5117624144a0830306021ccc178873511562f845f68bdb0b16072a455c90511761f144ea850305f60c0c180873305e21cd44c588ab18b2072e3a385ef0ed21cec0b68c832066237c46e88e71132236481c88b1135626bc54089ad135213a486694c50b1e170c1b4819f1942072c2a7c0af220205642a7845924fe00c4594c3ed2171262e455858b190524163e2878d0a060bec39787b106fa3e742c48905128315a46414905aa761b243b4873b185122ee4c687c513aa140c17d82f117d217bc3b4873b11561d1c2e28b7916ee138446c92bc915731743a585c517091f164ea850305f60c0c18082f10e6a05942bd856311561c6c08b812d0f8a05942bd856308b23a0c2c4850b11762ca42bd93311316433a45dc5ef0d920874a83830b28a2232c481883f24a622ec12f894106b619fc1b090cd0a7a32f23e2c7351d0605942bd85630e3604b422c85890a160c0c18089050f8a40cc17d8c58920b15ec99889b3219d22ae2bd85031d06169c2d585892662142c3c689d5120a05942bd87350ac6116417d830311552e6e2f786c917fa1d1ca8148abab7607040eb8b9b1156170c2b78c1d14d62fba455c8ad1156232481c925304be0d6c1b08379219a262c0664b9b8d921da439d821d26ce15bca288ccd16531d1c3e290b6920b05942bd85030e6a158c22c8e830b12142c4ea82fb120a2fb45ed8a6b8f8a40ca482c5030a16275417d890518ba1d1c2e28b72920b2754011874b14d51f1646f88dd119240e4929951321991e364ea850312f61e3448287c495d71b246bc49058b0a1b243b4873505e20bec482856911662fe436487690e6a0bc417d89050ad251ea482c585120a2fc43a58a1998be14f460347c5990615a4364876905f6580a3c6c50312f62754364876905f626343c68a190f8a15a4a4a8c1b18391f163e28c2a94331e344c6850312f62754364876905f60bc439d821d2bf21f146b095f68f1b140c4bd95d7131a275417d86c90ed21cec78087690f1925ee4bd8b28941f1ceca8449d5995a2754144850305e21cd462485850bde1b243b4873b043a541cac387c093ab0a242c2850306060c0439a81650ac61c6c096891d0a7a46824bdd58b0b0a0bec18183010e6a28440b285630a1616ac85893ef025a030c867471b8b0a146c23e81948a07140c6d9897b0a061c6c5b4830f15d62eec2f780232a9227543898747060e3144421867f141d27568c3904b0cfe14f45cd497b95d61d0c4bd84eb105a2eec2f7850300461614aa4871b13aa2fcc3a582f318fd275610e948d19c630c43a394fc92f72bac38d8503004625ec6da84eb191a1d1c3a58db70f9a33724bdcbbb0d922bac4ca871b0a0616143a1957b0e7613ac5e9874713aa307c4bd8c7f05e62fcc29e927f181228644638c2e98ff13ac63f49d58d922eec2f7871b17a61d1c5758503043a523482586730cfe30c427587432af614f493f89d5118e34f25e9caeb09d62eec38d85030b0a2f4c61b87cd17e61d2c1798c7f98be14f46044c5f8cfe4bfca78935c97a72bac5dd85ef0d921c6c281821d291a2f4c6284c5baa821852628cc310f9a14f46a04c318a7a32e25ffc7590e6e190630086409777140c6dc4b6b86c255ac2a64995942216a44ca4aeb8e36140c5758c31043a1b34144898d1b6e1d1caa2868117752bae57585ef0d920a2438d850316d61d1c8c38ba10d921da439d925b0ad631425b5caeb0512263438d850316d52bae1778aea96d730dc6b4907295d7140c38d8289131a1b245758bff16d531466ab8c1f043a14125ffc6c90bde1d1c8c38b6917421414a4b4b6b8e7630dc6b490b2932b1d0c276816526421d744ca4977955e265245ac74b0b891c6e2818c8e8b730fb428d450392ee22d42dc802317fe140caa48bb90b161d1c2b490b714f21c6c8c38b6a977315a439d8bb88a072ffc4bb88b50ad21dac2dc80230a0613ac2c28c0d188e55243e68c4fa8f62fda606c6cd11652ffe4bb88b50b7230345ff4c2983824d9a611ca79216d3036364957097ff140c3648977116a15a43b585b90e762ffc3e090ad11c214f46064bff8a0613ac2c286c912ee22d42b4876b0b721f344598bf90ad21b24aff4bb389c229e25cccb7f224929e646f88dd113240e494f854c8b8b17bc36485c494d717bc3648b8125a653024bbc8b50ad21dac2dc873b12ee2f9c36692f718ae29ac3e68f01195529ae4c6929292ef1b2445a85690ed616e439d8f0112ee22d42dc8a6b0f9a32ba535c6c90e7615a43b5933c945f1d1c8f749778d9222d42dc873b0a0615a478348b594f228bc3a188b509d620b4011954905de16e44bb8c251b3e08743a395450d022eca4bbca79004628bc3a188b52a9213ac17785b90bde25dc1bb92d90eba2d9ca1685bf11c619c433f868114d654c45cc48e391c618524bbca79116a0bbc517874309d620b401195490b7255ec5d8890517e225dc81988df11ba232481c92df18461d6439b86030c0249fcab14bb1920a30aa53cc8b50046552417785b917c22ec46404a2f8b7222d428182ef0e7629e45178c2517731b347834a798b7222d42818a790e8e0bbc39d86c90bde461c5cf856f1e0d2ec65bc82150d02412253cc2ef190217bc5f086cd0e8e52eca608b7894d7) (q (ReplayFast.packedGroup 6 0x56fa2c7c0230b7614fc2c745f186fa47f22ddc5971d05163e6d08d5307c2153c624821d1959153e385813e8a07210ca0944e982be5542177d5a311dd0a261c4838b2af6008c0b295252152008406684630b323522104c39102be0d620e5c38f2ab20d5a0d1c4d909a20332011c1a30396008c6d441cb8346008c0e582090ad215bc6c882891ad9082601181a30396371439c82091b8e552478342098396068c0118c9704120a24ae68dc52a921f34a3d8ce68513008c0d181cb1b8a325c2f882ef1329082601181a3039637144c68d6d1b8e1d1c1048ce705f60a246c884e10dc50a2617d8aae8413008c0d181cb1b8a30e464b8bc328a1072e14485690ace082417d82f10e6a072c0d180230a06153ca91951d140227f493f874b09d1153e17d82f10e6a059448e850b0ac61c6c08b812d0a9e1d1c9ae899b2bb9153e64e8f3719d9140e144856f0346008c6b744e989d24ef2144c0230412552417d81cb0346140c0e5820905f6008c14495490e5e1ce43b487b106fa3e742c48c292a75140e39c8f070a05082614481a300460bbc2a780230b760a24aa482ef0396068c34e830f25b21f34759820904ea0a941ca87690f1a1ef43a3858b216e237447388e1207222c4a7190bf0b1e170c2e0807b033e03641b68851144202ba3dec739193a30fc5e4877524b60844a68478d8e723c1c6ca469d8046068c0e582890b761d0c275882d0a061d1caa485f38e723b822ddc2890346008c2dd82ef2bb116ee4c682890396068c01182ef0b7651dc0ab87390be61d1c85b88df1076226434e858b0a8e22e46098c6f2b362e8a34ec76929b630822f9cc9d1ae652dc55e45bb85120bbc4c681cb0346008c28187390ed216ec2f986cb2932304c34e8bf48be7162c3a387690be6138461145f398de51ec66145bb8ed230843658cd128f631f2281c769187e1b2ca9042898396068c01182890be60bec4bd85030ad2547468785bb1b291a7627093e70d3a4a222f9c2890396068c011957b0be61dcc2b4878d0e8626542758d0f1b2a27f493f87470b7642dc66888df11ba232481c92df118e363a3c6c1a3004625dcaec45f38512072c0d180230be626543c694ad0d9630fc6108a6f0e8e162ca96478d8ed21ce478087391a4d140e3b48503295a1b2c5fa8c3f158e29ba2f9c2890396068c01189770be61b2c6098c3f184213843a386e38b16308a2f9c7690e723c0439c8c9d187e176c1088bc88a0754bc39c947b1e0e33b2144c1a30046142c2a78289131a008c0d181cb0a165524ac582fb0e5e0bc42c287390ed217cc43c877528f642ec42c884319662fd46688a89022e431418381cd21620d84a30839f02ae1c3c38885028be71ce497b8c5489d30fb4a8a4289931a1f341448023131a1d0caa4850b0396068c275875528724c842f5815709d2153e2b48d9289d31ce43b4887910b2237c274947b19662a240e690c524b6176c1cf83610e222fd4281c76904f2227a274d03319a10a264c687cd0a16072c39c87690346008c62a94992a464bda0e5c0231b92068e0d18db3039613a414485850346140c17d82f10be62fcc3a58c7e89d3068c6dc4289851226340d1850305f6072c2a785ef0ed21cec371821d09d25144660856b199d1b8e6088bf3155a307a2a7c1cb051226340d1850305f61cd40b2857b2532158c2c484590a9e17ce10e945119bd153e5f98a6b186d13a63648769205d072e64781a38346072c28182fb09d2153c2f885f30ad2334ca468c248be7140c0e581a309d2153c2f882fb05e2008caa4873b24c6210c183821d2b9e313a2f8c58505f60bc439a81650ac61c6c08b935d0a16300a2a7c4e9034616140e585030e6a29b462285f1278e17cc0e58a33146a068c2c2854f0a0517c627481cb188a140c53681a30b0a1cd42f895830be736742b488b28be3072c5198a350346140c39787292b8513a60e5873b19522f9c36684e919563b942f88c810ad23c022f8c5030396268c4d381a30b0a153e18183010e6a05942b1871b025a433a274c1cb0a062f9c3668ca905f6315c39d850b1fb632042b492f68347140c17d828903962634601873b02da13a4371854f112a1e346128c47130225fc60b8bf709c2162c94490b70be217cc46f88dd111e226481c813f0a12151c86683e30236068a3c6c8950d9a4b1467b8bb919a5153e28182fb03960a244c68c0309d2153c371c56f198e508460b454f8e6a4a642c481650af60bec6018303216e239c45885c3038256ea274c50305f60a240e5898d18060bc439d802302da26944d08cab17ce31cc77286cd0ade13a4640931309c22dfc77788df11ba223c44c88d9257640e428485470be217cc1f190cd01ee068e0d187bc89d3140c0e58289131a32ac39a802302ca15ec94c858918e615bc18195bb1732070489341cb8a060bec18183010e661cbc178873513aa1e343e281cb1156161445788bb09d215a45d88747143113a64828bf90bde1d1c3b4873b02da4a2485b88df11ba239c44c88c9207222c492e8c270b1613a42c78949219a170c2e086e32bc2067c06c8989130a260c2a749058bde1b24a8048bb8b0a17bc3648769117522be2f786c90ed21ec41be90f31f3a055c2c48905184e15a4a9d81c10b8622b4457889911c24a042a649058b0a22ee10e8a0f28a215a466a48ab931a072c3e289d50a06) (ReplayFast.packedGroup 6 0x449c5a381c3156d449e0e681c914b54476160915f0bbd43be254849d0b813c1e3678f06863b016402d831ca1bb11ac92050cf8aea166c2af50c58596092a85ec5732a3542e62bb887498b742e43878c5aa173550c3af50b58ae64eb2859c73f251142c624b84c8a0f71cec995870f0e1a514a839c7490dba1e22832c583092540be2798ed6a01f014c5fb50098e764d027f0c0612b26042c0184bc38e9e2f0a7dac63f0c72407a7d1c27104ca008a41ac1ad00fe03b441a4f9b81b60b6c264888b106d3e5e04082c301993e3e24f83c508193cde0d481449e131ae48ac4f078bf21afa37ec5770df924b6318892c945b17fc7504a0382ca1cd41ac49f18ade4eb24eed0af02f108d611a8644932305941ac493188b21af2446c12526a918f631e800d0a7a27723a2c56f2a1918f63aa87590eba1d142928931145a26c44e482f3142a29144fb9431018202cc032806300c2007c0098935026a048431e8a091d06253c0f09355038a20e47c78f9b1f2e40e431f8313262118f609087670b16490c2708fa31f6a18f444649318a4a1d543a2872f142a24c44c889b3216e239c3fa89f10ade3a0c4cb858b176527c648d8a15273a24ec0e28154926328543ae8931137615bca5b891e92631d1485b88df10763c1c7848a0311be223c4f8924312613c262928e829e0f4e749aa4f018eaa019403084f30b5214e2777c14f1dc53bb603180611dc31ccc395833e9d933bdc31f8f129d770bcc99b831c9d6b1b5c08086309d5f3a8413695109d431b4c9334e918cc22b1a718c2ad1d9137660a78eba966b1ec4ac649ab814226aa352c6c90d4922ae2bd88aa94271ecc5094b27966a2c9a6e2c6d9229136de364938a9b4f1b54954490f81a6243a6cfc6d11d6931fe2ba8c7e933715ec4cd4ca98dae32a2246c73f286d021e39f808681fb016407e448b891a1e042454d9d808a43226cccd9905071db41419325258d366643c87c110b242b4895839e9b2b1ceca6b4d9185c60b840664d3b8f5e15d469d4d8f808601aa6bec7530df21e9a6b6d2330f5535a607691209ac31e9c16381cb06b604440b541d983b21d7a6abc11d26b93506160930a9a7b0e1c1c280cc9a77166c2f44d2f839215c42e14d278b16233a68ac095240d3446023806c9a1f02dc88e4d07984a0ba2682c07d0106124267ec07f0106158a67bd2c92426122267ac149067d339e5758b8a99bb1cd4958401d80fe020405d80bd23d6007266bc5fb07e218aa669c56b2839333e399872b067932e632f8736996f076c91a4cb389c21432655c75b0cd52eee9de8585177600c2654c5fd044218b2652c1970326041497a4ca380620584ac94c9786c61f1a646c1610229322e2fd8c858eba556a640d59d260931fe2cb927098fb3b549fe8e9c98e70fc4277851a98bf13ac93f4c5d8eb24c0262bc07f01020d72628d00926d63f825fbc08317ed313e2da8485188b06fc1ac4c398ade172261bc34d067530c65758c2e9337058c4cd4c2f89e64e42614d18f0ac1309615d82c10d7d2e262fc862d1712308e029862a984300e47574c138e6607f4adc4c09a8ee0d22603c1b502160532601c02b24892fde1e6803090ab1ce483d46eb8dd6215c42a483d907a0c1a5f9c73f21b92fc6164824697cf12e42134be18e9e4ab25e9c46709112f0ea40906525592eee09581612b3125660068aad12b12ee63ad8aeb0e6d2ab65568eea976308445d1c2d5050d2e6e2178f129733147429281fe97171d749804b898bf21b0c89e862c95d70bf45754b7f864a1cda5bbc52d0a421cda329c7390ca52ab65568f0495d70bfc0184ac78596091a557c7472b6d11e63a38478955b093c77b4a6d8eba13dc17f873694d72e242c58b8a946b16243114a3381424d8250cc75d0e6a0cea507c051026928060a592b293fb041c084873693ab161c9454995932a3c124d5c5872451269e27a83da934b42f4a0849a38466425a4d0c0950325266e27d855e932b094c77b463d8c7a1c824c6c53d25e926164bd85f90da609b436180830d7e02842c3914926f611a415082c104420bb405980eb006205840c9497f8f3e1cda4bdc741130a09b42fc86d30d861afc25b897b12fe1cbc04180a10b0e45249bd8469054242049de85df27ba1a2c31384dd0925262e1bc91e484b308cc12c49858da626062c0925092ff0d5caa783a926f525ee04a82e3053d25de10e94ee928311648364461a0da48fc2309070920b1a045b648c789c215ac17748bb8eb2199a45cc7470e9633ea459c673194122be10e9544905b097c41648ab82ca158a282c505113f14ec011482d88b21aa23e6c0b7016a0e4a352c5ef0d4919d633a8dd08f8b19fc3408b9c8f1b006409a92348b1f0afc1c945058b1e008caa4878d0f9a22543e2882d0a0a329c6eb94d51b3520b66258747115d141639d882d043a176c2b585050e8e368a416ccaf19061d1c2b587610a7e51023e2c0231b0235ec60c8c750e8e08743e295f48f9b1e34aa4858f0e76008c9d195c70f9a22bc44f882d1156366a457cbe9184e22ae2b59460913f571c39d882d043a1414a30482dab8e320c2b5925a8f9b008c6bd8c1918ea17bc10e88e30f8b19fc29f8d348f7b0e348fe478d8b76008a38dc75b0ccd1c2e3b387691af91b8e1b183988d3b1a045cb458f94da008c2dd8d7f0a7e163c6ce8d4f0ad6))) (q (ReplayFast.packedGroup 6 0x3d32a77c4a708251a1e4628686a9d30c9c7a64f2780f23c9aa71c5271e7d0b66129824f1eb63d1473c94df05b23d5aa6fd1991eb6422c73c4e819d022212a6dc0d7034208baa4bc4731ea11a8ea4b8f491e06207c42b86e90d2e1a8c7aa94d98ab2421aa4bc4b9037e017c97880e51e860674a4b54d7894e12a47a994d58a463d62117c63904a608bc03c80771e920d4c7a0422f8552016c11787e1209a07ac0f988a704ee3d2437483530d2e0d3ca9254c59e7e14dc7ac54978a6e3cfa8ccc637085e126420991071f1b22145464e81a20e104a424c8491e8646640858f41034a23ae2938f589093066c6038f40903b20747ad8251231a3d1240eca270852488c7a8844308a63d4c7c6863f078220749118f5101ce01e415b805b0c7e23ac25383c1061e21247a18f4d1d023d3c037842908a6103ca4b8f568c9b18fc1e084a70829191e3268646886f10dc2ee54bb812a065a96dd5a725b655a2995c4eb26553e4e0b98f92a95f14a428f873697bf40cc6764aa794ba2a9a534c49300aa161c0994a6795d64ac2524ca4914ce2b940908ae094cf047408f8bde949329a4524812514cd52a62c38488a3071d048c1544b8036109a899d13309914ca61a692b0a6170d346fa520d868a399277acf1b1dd33bdc1288eea97270d740db8356932b265478d4a5da65252a45824a4794ba291a567c7330d6e0d72530c56f0ae22b4252eca5d039a07145674a5d9726070c56a4a4794c229740e48a469dcf16d461480cc8fb71f6c77a8ee71dea3ba26c7c0e91b1d2dd65ba8b6517293bd63ed825504a23bd2773c2531dcd3ce60738a43808e01aa513c0e700dd27d6275944a938f049498547f78fee26ba499c6d51265262603e807f2419253608e94f89267160c1fe8d048fef1fdc499807d00fe045c0c7894c926728f4499884311d24a34521835f2066271a499c08100fe0c24178835c8fef28f43fb94bb13c21a144b547f7a98a281c49989af147a020c03e8a270cfe278479c89890fee27d42c194ae8fef26bc49994c5140e07042b584e102421fdc28454c98b0246b279cc21d0a7a27d42b584e102423ce2a5dc6d5017602c4a5d83f509aa4fc4682494d926604744a653b58e724ed2a62c0bb0162531403f8c7f03c153162bd9330a98301f40409164a977020c03e83f5091530a605f80bb010601fc61454b38da6477aa57c3f3245152b636c9052a7ab15c49ea54a5a3c21b029b4c49f26d1528e36a933507ea3412a4fcf450c1e3d421afc08100fe0e341af51e9810201fc8f446c5817e02f404180810d895266883840ea92f21cc93352cb8ea617fc965549589e6159294bc6d5252d484e9649213091d524e36a862a8cdf17dc33741018b060ff40808da6a91f1b24aef548981321b6415082a304d203bca948030a9070a4415f835d036e0332a38c773258b1a049624b2b8ae215bc595546ba8ba09a4ad0545d806205a4ac9545388c616642ae4a3f947e0a7aa1bc6d905c236440d1846320d95026040808323ad441636b8403220928462fe82211b4d17863a086d70f060ff405087dd135612ac2f08a11287e50242778cd7089e1a4c26e80ed01de1d640c9829f20c70d5439b4a1187fa1f740508a1102ca064c29e906282330bdc08c8308a86315c443c5421a31a0ef2a0fc2cd0d7d507625b91c6a6c71d0c65693631afd4ff6072914ca7df119435e53e7916e507c38e8616985b2d4410c8ade97c72dec644821517c52da65b494f518594f7610c8adca7931c74183539b8e821a529c8c16528ed4e366c895f2a6031b34980538b84da4b62756c1a71d594dce07582a2a0eb1b2483a536f8e52315a9b5cb3102422c0a9b1c12115894d06210933d8e8248fa875c0db21d54cde3ad8342a65714e429e93c4917722ec9fd84210d29406e3a895c49f77400c7dd831320354c960d981ad28d54c4e1aa8e7b28594c462ff86ed0d7d4c2e2b990baa4371d0c90d466fa29219ba980c21d18b54bde134835ca5971bb433252c788421992962c21918b54aee36b90daa55b1bb44b152a98dae18b2673cce70061350625e8d409a9311ac6a452818eaa16cc3d44ef1897a12d491b4c4583723112333c7530dda199a3edc7db1de107462de81d0a47b07e491e48af8e8e1b3445749498b162522922c3c308ba4f241f247e58da609b41ad83570e6604443f286c282e74a040b99244a10709fc0699082a53f1b543195293820a04242af528b8b0a146a944c081058e35a2940c1752489499e0cf80d90fc5498e17286ff097a1ea280ad2631fda40541279002a4c7498c12a82511fe5498e7f482531fbd496e3d88d3d0f511c263b485690e11495639e857310f1493e00d806aa48b3d9c0b78f6282e705cc7de523f97ea48fc5ea5241978e2e0c10e8b6e9937084410a8c9a97eb49049228bc497b72f6c62a821117e92f6e10c821517b549163398bcca48319ec3408dbea47f372433b8dd08d071a0c6e4432d8496091c19690d4a46727f4097521783fe48f2100c2010ca2091a903c54502d547be22c855c9ec301e403b8f609f1b12742538f8ca1d70ab48758e30a3d7053c7a651e581d2485a8d0c0450456089436b862aa29308041618244a25726fc02280b720cd449eac281af0321347e0218134968f03940f34b1da496103c55bc009001e08ba54ccab71a3e2a640e28b1c956f) (q (ReplayFast.packedGroup 6 0x1e143cf87a30e6e3d640d280111eaa12842a480af114a1652424c025001e32e47a3810f021a00b470795011eb621247a9843f0c91212601280a7001e32e47a388491eba0b648a64849804a32e47a3800f2a023d6ca788f4f021e0434707864710923d24381810d021e191c9e886fe9093042c08694c680231ad4a7a400f801e39e48dd8688801f53c47a7800f1e9a0ca4424400f892a02e4a788f4f19723d1c02d810b1e8201dc1578017015e1f84885910121ea441ca4f8f5d2a0e12cc7a9863f2a2a003c00882d91e96540c1765515892a02e4207842900e301c473c550782163d0403b82af092a32e47a3805b015e44040798f5502ba23aaa4fc0f3097a12dca4f8f58aa03029c129914da29a3d2aa7ac4710af2157aa79c01f004a029c06791bb019a12c47ab54f182160d840868358997353c465c46638cb6198c39b4cb980560912157c2af054a00ac65c8244a93f05747aa4cb9855e32e47ae82b929e945c69188e7899730094152801f055e00b400b802b1c1e4ef427b8247056f196465c42af854a00940538f4705523d2c8a68f47056e3d7425b8f5509763d4c1e284bd1eb2007c8b88f57055e3d241548f4b056a3d3c05680f306a63d042a4815d0ff61ffc883887f0c363d4473c92232462541a8b8c2b71eba029c2589170a7a31e7c35b8736a5c712dc35a9316a2a306848a8524f893a0ae488552199ea6486431b84551eb548667a983c1093210a42079107110a23ca8eecf511ea60f0424c805d010610a48dd80a7096a47747ae92191e8639e402f80e72a1245a48b682bf1e8e3d247a7863f033e52641585219814e03ac2e9950103cd477605384b505824536a848e7891ab12ec05382c12a1200543fb88d51eb5450615480d7033a07b411c881b21ea22942918f5909364eec2de8f2700f63d247aa86b9210e15142c851218c6a18ec7ad84550d25418616680e72281111e7a381ed1ea6004440f881921ea21cc25382b70c7e016c01f8f430c9a10547a88009008e111c7ac91e51eae46ec9e887e0888f00fc7a181a12216033c0354373858244820dec0a7054a0ab4a848f4a835f09441298f4520c23d2a0ccd0f510ed029e0de8f57014e126c7ac81af0a463d4a053c4471cf2029c0de8f57237606bc7a983731e8e066405a8441229a289c7a2813d1e95029e0de8f5723760dcc7a38077014e3d040da81b71e7e001c7a751bb81b21a1a223c635035e3d4c73c8441035e3d4c06480b5249e109a0d7ce79035e46ea0ddc42b23b906be0de8f570932111c79f81b51e8201dc0cc83731e8e016c0d78f4301b206ec7a782b52216441c8dcc42908aa112c7ad91b91ea1111e0de8f570a5e3d0c06c849906e63d1c02d8199016a39e490c8f4f036e3d0403b844725c6442c8838413085201ba971c447037a3d5c2978f4324323d3c0df8f590b7a126406c83731e8e0aa47a592e30852416c20952e3944e39e2223ce7906e63d1c05a8446a43306f47ab852f1e86126406c8e7906e63d1c05a82b5000e111e31d92031eb506f60de8f4b243239e20ded2e31eb639e401f8f4306e63d1c0cc82530552035ca4f8429087a111c7a98f510c760f0458e84110379527e1b98f4725c63d6c1298e79016a01ac00d8017229a4b8c7ad9057293e030405d929717894b8e73c8453237702d4037423ba77a1cda0dec0ad06e63d1c31d84a504763d640de81bf1e7e0c4c7a7484b81ae1a1e7a1852f807e39e21b9ce79016a480c9718f5d237602d47ad83731ea618dc3434373a9e64b8c0638203048e21943ad865b1e963d347ae82ad007e3d0c18791bb0332383c19383231e9e1cdc1cb88f1105e212c1b987870a5e3d62a7ad4e91e9d4b8e8dd80b5018e4b8c1238e910c6a19447a98e790d0f3d6c833806f008a011c2148f51293e47941e08f5709321a1a971c0b525c553ce0638245016a53d28ddd1bb1cf14b8e00c90671cf146ee05a92031eb621947a5825523763d1282cc52b1ea523fe0048f49082a18d499348c5861e0912432c0e720ce3d6c0198045008e527c8f28f511eb63d5c21880e700de11047a9849907824b8c24bc86b10ca0f921e1c49707861172344d1e51ead121e21e924f20b100fe2438f5b01ca4794037917f1eae11047a28f53007e53ca005c8c50d11001e0d380590626001488587bb1032002c11e4005800a001c47f481581b60a9416482c51e8e3d24a6f82d91e8a3c0c40a9194a29f18d421484211ea601748a75513833a067c79f83351e9d2e2e1648e0f00560444a89873717161d64126551380560b2432c94e9049903c616884c103821104078515189364542a86c4430caa4b84213550980be039c06642b180f20ac4885517185520abc7a591711e914bae1e892eaa5c7103c97186350c763d747a38ac729eb006483354e381b610ac44290b0a7a30674a714201854a0a9c15482ad1e923d1c1008f5ca46310ac7a88047085201b282fc24f03da0aa424c805d01b602e425e84b71eb23d5403d92311e8606849e8910b0c76441c7ad8f8f0856417c7a8523180f6126402e94f51f1e21c488390f5221608dc0d481a5061e3cfc9188f40aa0f103c31d8f5aaa070e847a642039c1e081410194aeaa030eb47a6403f878253d424c840d078221ac432803e8d0f1a1c20754fd81b61332a7ac42b1cf253ce0348f50a32b09e48ca54f18656) (ReplayFast.packedGroup 6 0x1c7ad87f700be0014419882f1032492411c93cb1eaa07ac7a283d3008a00c2038c0071eb61fdc0de805f014e039c8b695091e920afc7818f4f10362144157831300e23cfa157cf03103621441b683951e06205c41181f304c209dc1734201807e3d0c00288f11e9e446c7a641df85521264217863b29fa2214883881923b1001e0038f5d03be3d4c22185dd003601b20efc0071eba48147a5820123ca3d5c8dd803f1e860c9479f819d00b2126422a8d1121163d447a2842b03be442c88382af064244847a341df80f2256c7a4824f1e8e19449934007a40a3d2c0038f5323ca3d5c1588f4705b2077a003d1e51eae12749028f4b040246ec1928f3f08863d342068f47086e01e403d80771e923d547a092c90c6a001c1a98f4e886f53548f28f57237612741928f3f00b248147a58201007e3d0c0ce85bd0995103670786552a1a244410183d5190a0922192c3251eae114c074806e864b23ac295849b064a3d2c9118f51082a46ec7a9842b0782416c2064373896e0b04a844325800a029c70783731ea63d34221806f029a01b405c8533064a006c324437386e63d4402391d0882b00fc7a185bd11d50dce24c842b07823d3401f8f43000a029c0a6911b061e3d3c206886f10a248ea190c499085646da158c455093248148e982af1e963d44883842b1f19077e7a991991eb611540ef94df088e3d120efd1991eb611540ef8833220e0abe24c806f23a601b405b8f51003210ac1e082470c6a103a0efc03f1e8638c447883951e9e3d341938346833300fc7a18499097a3d6491885bd29f905767a98f4703323d140ae8f5d233239e47ad8455088d0666154805d23761254a6f8f5d096e12f47aa8f5900f60f148b890fd03421a1a0aed05f1cf105162fc863082230534290852d16fd03ce1e58436814b15fc26e4071800a029c0a68537061e45547ac40118406091a007c0ef06e50016707802d00e23d4c4248f410222044c0028495094e129424f84991eba3d647aa8f570ab211c435a87370f3a173c24240058d0e02940798f5d197200147ac815d00223d1c0388f53001e3cfc02c82af002e06748858e79220e3afa079c01701e63d2c8468e7881e701c47a980111e8e18fc0028f59014a05740078f3f055e0b6455b819d0d0d02960088f4700e23d4c0078f3f055e02941588f5d0c7e001c7a782bf058a3d2c7a482d9102a3c0c7ab881f10e64c6432681de814b032c0088f47000a3d640388f53001e3cfc07980a52376212c7ab8f4b0a5e0b0415d81451eba3d243f6863f03310ac60088f47001e3cfc15780f3059a0b1c7a78f49034e0c4c8ba4011856200441618f4900f20abc15e8f4b1096003c79f82c91e9e069c00b8e79229e01b2008c2b1057a3d2c425800f1e7e0b247a781a705863d2403c8010856300147ac88491e82044c088800f1e7e0abc079802b1c1e05741588f5d056e32e4126830f0f76069c5c58f4e85630ac473c88491e82044c0388f53005a005c00f80250056383c12282471772192c7ad886523323d2a158c0051eb2007c01280a71eae12bc06680e91cf1077ea4b8f5482bb007c01280a7019e46ec06684af1ead001601580051e8e057416488c5000a3d1c0ae82c9001e3cfc0d488491e820abc07981df0f7601e42ca41df80560ac20aec0051e8e00ac0ae81df10963d2c15e82b18fd618d412341df9e9e077c0388f5301e6003c79f815d1e6e1fbc43987e9000a3d1c0d488491e82044402c82af00561eec15880091e9210541618635256209320efc0711ea603cc0078f3f02ba3cdc3f788730fd200147a381a900b20abc0ef87bb056223fa0efc8491e82044c707884b1e960af419686350fd505760028f47061e003c038858910923d04089802b1d4a0922002c00f1e7e001418990591e9d00161908f4b00e23d4c0ef8f5d0c7e05740078f3f03520abc07987eb000a1eea82cc3211e960c3c7a683a1069505760078f3f01e60aec15f8f491e9e0c4c0ae8f3683bf0c847a5800f1e7e06a44248f41055e03cc05382c129e632e43dd905906263d0c7a783a701d605840ef4cb990923d040168cb8a0b30c847a582c129e6003c79f81a9055e03cc87c87bb23d60c4c73c90611e9d0c860078f3f035201c47a98059055e005c4258e79007e3d0c19087e310e63afe8dc806c864301e47a488491e82003c79f80f306a63d3c18983211e6d32e603c807b1e923d5425b86b902d211c255bd24b156e1052424c025003e003c0ab802d002e4ef495147eb80e23d4c0078f3f01e6007c01280a7019e46ec0668f57095e12ac7ac8ebf1ea91e7e16494e9048901c673c80710842005c036470181d2148c7ab849b1eb114be0078f3f003e009405391e301de3d3c8b483131e8d01c601680710a5e109a2cac3531e9101c600b80b900e214be2208e7882bb1fac43b4011855e03cc01587bb061e0922007ce79001e02dc8fa400fa0b200447ae8849004a007c053800f019a033c65c8f4702163d0403b82af0c7e129c2978f430336492c9f040118022003c3818e0f0216043408785950e023d5432e815d1ea51c0635c835c8b2b0044007870082bb009400f80a7001e03340678cb91e8e042c7a082af01e6127c475805b00ee0694057910102b90046012801f014e003c06680cf29e23d3c65c8f4700b6042c7a08077021e0434157802d1c1e)))) (q (q (ReplayFast.packedGroup 6 0x4cda2c9c11f251d14de2d98a008a5f00b400d812e8a43148408f812116011486597811d18e912b60418063059651e2243c083096a4c22223cb5b023a32b221ec4d503d110de6d8858b1ba510b656386be883f1ecc95040a780c6029a20ac4ed0e8e146c1ee92fe88230bcc6ab440f850e468c183440d8dae18c21ebc0d720990f561b195a6877f1b4c13686c286e7367c1f683258062181c13982df88d647e216dc0a3016e038c84e827485b300c481883ed25150ac6059957701da403c24742af8da21b6401142a5ab62357c6b342398b0a02741ff8490846f1dac39e88c6845f1b64519415b8e661cac19d40ab81ae02aa001c49b01aa15240ad87ff220221fc3ea845b00060222101c77b032d080606c91fe83e71edc7588d5283d70b9438184b70d85066603e819883370384148930683330274651415d88ca03f6368923681e302dc12240a783f24baa052c5bd0b2501c62aa816a807f029426e80118db24942004d14921ca0a82002c0051cf1001e86a8246800b03c431a8005000e07cc7a54007800a03c431a80711ea600447ae80071eb61fdc02f80a700123d5c2589057019a3d4416582c7085a0f047a38f4904a610447814009800a03c431a80711ea600447ae80071eb61fdc02f80a7093210bc0ae82cb019a12dc0cc8f55110a0f14a4c400581e218d40388f5300223d740038f5b0fee017c0028e0f016e039c0748f4b1eae1264217819b1e8e197c00482551e8a3d3402289bf03f20c8c01882b725d60efc1eb8f51081e3d5488394e2801303c40038f5b01ce3d2c0748f5700e23d4c21784990c6a002479f8415007d00260038f5b01ce3d2c0748f5700e23d4c217849901e218d4004803f9d0253f2004c0f100223d740cd8f470cb203a47ab80e71e96033c31a80711ea6001c7ad803f1e86383c2db85bd1eb2002415382ab1e923d3c8a488a9065e30ba004c19d085e126402e80fd10d21f64004840e81fb06742178499105e0b7c0e680fd0825066e0388f53000e3d6c0748f57085e12640738f4b019e02e405b80f10c6a1fdc01f8f432a020aa40f581de81e301c47a980071eb61fdc01f8f4301e23d1c31d819b016e02e406780e701d254047a58f5703be0aa424c842f03d710547948b1c833701c47a980071eb603c47a3863b00223d743fb803f1e86017c053815d03d63d2a0aecf4700e200447ae80071eb61fdc02f80a704a6066c06684b102ba3d5a0cdc0071eb6094c0388f530c7600447ae803f1e860b1c1668f491e9e066c78141f380e23d4c0088f5d000e3d6c3fb803f1e86017c05381eb801e0b041b98f57019a3d548dd8499085e12f41e28f59081e16f482d41bd808e419a078c0111eba00fc7a182cb218a4c9c563931d2a263d2400c8f4520ce01e40388f5300ba001c7ad80cf01ce03a47a58f57054e09e412a8499209901c60088f5d037a01c47a38203158d01c60038f5b00223d7446a8f4b00e203a47ab81f31e8a095401f8f4303d6222410d88f11e9e221440c81bd109612ec70782a903da465416f82db046e3d241ca8277061e03c470187cd084e0d3cad641f3808a110403641eb837a001c7ad80111eba23547a5807101d23d5c42584bb03e6110421341bd800e3d6c0088f5d11aa3d2c03880e91eae212c3fb805f000a18d43308f470552094c0de8833106e2064445823903d607b47a28045006207ce1e583d31ea23d5421890b0837b06f47a480111eba23547a580071eb619847a38253055218d403880e91eae212c01f8f4304020b6c79f827703e645047a241f3808a44f20dec0111eba23547a580071eb619847a38253055218d4038884b007e3d0c78188191066080479f819d0e023c9a038c0111eba23547a584bb000e3d6c3fb803f1e86017c05380cd054a0b2c16382cd1e8e3d247a7825303e601c431a82390337206441988f080e300fc7a180111eba0b347a7819f058e3d2403c88d51e96001c7ad82cb1e8e094c02d82a51096066c7ab88f1106620bc40c87d921da126c18994c48023001c7ad80710c6e3d4c31c8f470c6a06f405b8010837b001c7ad80710c6a18dc7a986391e8e11040d7c06b25c2512a0cdc0e9090d01c6038868881570ab4885407180e23d4c0038f5b23323d2c51380711ea6001c7ad91991e9610bc8dd803f1e86112c7a883212432441c7ac888523ba42c47aa407180e202e425684b3015601c40038f5b033611040d792e11e8d066e5e684b3095a02e4055c41f1486122a038c0071eb61fdc02f800500e202ac7a5825304aa3d1c7a2804503f200c41e583d5234102ae03880071eb61fdc0de803f1e86017c05380e722da54248b48f49057e3d1c03c81f3103a3d3c02d81af1e7e067c21e83131eae08f48dd8819249d01c60038f5b0fee029c0388f4701563d2c0739168815701c47a38203007e3d0c3cf8f4f033e0e5c8f28f57093a3d5c4b4896521d501c60038f5b0fee06f401f8f4300e23d640d080ab1e9e066c7a5884b055e23c20cdc0711eb202ac7a78787007e3d0c0d084a9000e3d6c3fb81bd00be029c073916d1e923c0c793881b237622947ab843d22c21372055c4a9000e3d6c3fb803f1e86029ca6d8f4b057e5422038c0071eb61fdc0de803f1e8601c4055819f03363d3c3518f4080e3001c7ad87f7037a00fc7a180711e96212c15788f11e9e535c11742af80b6) (q (ReplayFast.packedGroup 6 0x26e294dc9e3139e070400689d7253626e24ebc06300c20ce47768361001a0194031839b274e216c33888e1195642dc3a489d6a537263c4acd03311d2217ca28839f041a0b444ac528f8a32283a490c06100be31f4490495980c6017c4ac527b80c6017c55652758e021cc494e49a183ae2682935c7350886493e139835ca4970144abf48d586fa564446a50139a7a0eda7c4d327133d3a3e36a83fd0b063a3a6a8c7411aa24c0a5f1c5fd03f218b25b4cb6917c53e06aa58dd481ab1a0c73240d381a63e2406d8f8081a7034c06a90128d071a0c3e2c7c51a8e1a145e246839aa61a0c5ea52498daa24228d0c1af0d11125e01c842b0782125c1904f6580ea01ec7b24d2d98960b54696512b85aa3122884d0310a35129e1e084a699cf321467344a780ba129c884444389f613e401841af808a419c05b931d089607e40d786510cb246820d7c443035e4922221d12b008a419c05b931d03f2110c1155249808a419c05b931d089607e432d91a0a4631b6421e469d9a4a1a7469544cd893a133290cc045045548263bc86c7071a350cafd87a6a3ff0efc25b8ea0a3eb012c11551f39bb647b665794ab1b0147ae6808b23039234fa8f1c51902654776369860704d61afa8ecc26d22c9474639f85732377049488644438d161f9a0d7c4432a1a195401781af016e091a56bc08115ad46e605a80c909b946de84e93332539468e3a191eca3330df41ab503ba06640eca0851958b5649c28bbd4a122eb2e1410a821917d93ed68148fb5200545c62908a57024a2a028b7c49d22b9458607784dc963b2c746ed514f893e45bc7c7514d8f624fb28a3c26d1e0d450669185712535448624781830911445e05086d9287d44463ab859b101d43fe9a680a8a0eb1cec83a50fd8e963cea418c90f106244422e5c7390b9543e61fa8f4ea1db0e7c89d88590e264fca875c7a91162162469750e58dda48da864c71d0c8542c657580310c0e3aca846c7490cf61d7a841c125199141863458908a0bf17d480d4b3387ea051257fcb1918ca047454a4aa787362bfc8924a5d94ba2a9c599811d18f1416e36488549e1732a4ab64a67817a2bac3ae90ff14cd20062b68179100a200485688971e1541661cd885910b620ec470927aa01f15ccad24a8395064dac08f811d18ed2a0e5528a59024a2a0a804c4a9055a06840e3904c888f111c5624fe38ae23bea7cbc56f15f5164e08e85730b261c7c85d4f798e66001a797c73305fe55b268cc0411a2247942494c899ef2327257ecc8915fa07246314b4195761b245604b178bee1a4a559cb171a322d040e18ab2963f2ad454a81c914ad2c4e6dc8f2f16b529365268b13039a2c7a185d34d06153e365a68c991ade51cc6e44f799ae652ac5a84f6182ae4a920c4c1ab031128ce3a68a329d6323c4758465f85fe197a1ecc3d925c5077e12981de9ebb15bca6649f58e8627d22ebc1b30bad2a3624e8a8c93ab1b544ea45058c1614127adc57324d5127e24f94249eb303bc55b40118afe00420ddc499037516e62c185b89eaf15d4a2946678bfe199a784c4b71e113d560318f96803b00a400e4f418afe3d02424c7af10913d4e2bb92749ea311446c74f4f8d9e47ca7a6c0751ec135861c78d609b3b017c6ce4c4f896a313a2edc73f0bb5306e3b58c1a92bb1b2c4ae4f4b8d924d6250ec6cd14393d261c295b2803b005400e4bd38af22f4a7a3c5b72bc53d162fd95668a8f15ac2a345af8b5e52727a1c2fd2a693d063d993a48127024c8bb4ac98d7a1b0c25d8ac89e7f013c86441898572451a038c1b9020a06240384f3787521e0a794c55920e123ee39688fa9e4f15fc36a84d51e070fd4244424b8592092a58bcf03038a073458b4f03a8762a4a2e0d09921a5152e2e0854b09821164a544ebfa55e1d92758d4ad00453a9639a872d1f3a155c8474e818c161a3a73cc6d906aa513c9de49bf859626fa718c7610ebe1c549cc486d8bee4f6c43686649c1f0734a07420b8482082a701c57f2359357e3ab92fd05f60e349ec4d578db2486a65cc4e126a6153408b95ea978317dc6d345938e7a164a5c5c6d90f052dfe3a09400963b374436e8dd4958f15e436a846707de124255bc4b109b9290e1279082946717d436e8644858f1b0c35e82c70e0525a628c881e92cb0144904495b81d6079a489c2730415001e19e833f0592001a488c73d251d23fe2c590d291e31b4482948eb8e961d8246ac37d076f0edc7ce41458d9e0512463c5a9118b13cc94e44c989321322452c6cd043a22dc41d93c90c29054e02c8152911315bca3048658ade1cfc9e042db8bf20b7c36a81451b3e07ec025829505b5212e32890c490931d4c2d188378dee1e92417c3f5253d208e3398749222d0ede3d883b9076e35043d3481f80a250bc202481d810a09ec628481b805600bc94b8404902f09fc13d8fe2902b15cc7bc47ff809a476a3f7c4930af211c424547ed8ea61ea23f5c193009206423ecc07b26d11eee3e087150c251ede084941a8f3f04140b547118b164b3a33ac6c308fa0a820f9c1f30cea19fc5e046758cea3722380c6d11225004639180108d47181c16f4689808a01b2343c6d304da0a82330c6c92011197ea3b92d906ee042c99383428c9b0ffc07f46498e221c342b9928e82a31d940a887f511cd177636c82a28b2715cc2c945958b7e) (ReplayFast.packedGroup 6 0x270e3668c0a937b2e2c47885049377195c29c49b3816652424d8c6d92101265e00680a125aa1f744d588350329259e2d49346929f00343a9884924b524fe10c85ed05e6526c9c4430b8ad61384090830b29a524ee05089ab032a1164a6149378da2439249ac6d901420a82493c0b31df5248e1369511077d246e20193ab0a350dce006837307fe367a38dca03115518f631e835321b91c1e25e918e8c7b1b4423582df0d8217fc8ea423ba53a1cc411d40b38ece02cc6aa423b8af211ac16f83530ac102ce31e823b0ed202cc699850b1642329c0928922847708ec31e859b1236203c396929c8477150c059c63d09da15dc059851b0476100c383804d0e3614ec28585a903c63d4c49383471c4a385c71b81751499249ea8586b51c0108ee3b489271a9e1c1c31e80b30e1a42dc3aa823a8e0f1da43868d4f0e0e42da493c63d09da24742bb80b30a360c941e685a91ea50c9600690dd02d20c923ddc9210e6d08ee2bb891d09da08ec74747078ed2351431e84ed0aee02cc28d83dd0ede1db438388df11c222dc7c087ba8477003446f88b711c2146c1ee87430ede1da43b687070ce21eec6a28c730806187411d4921801a4692059c1170c7a15dc27687430eaa16a485c8f5302ce248449180b30bfe418a491c76f0ed21db465394f91a9d24862d48755270e43dc700891f91da350a48dc71b071a0d14633863d0b521d54279850b07220e343b487190e1a246c08b90f702664d7429c90b91ea6353c96483530165246e006838d267216a43aa84f30a1637743b48e25123615dc85c946d06a2301c39b93870c9a190248dd1310a861ebc2ba80c30189245608f8178921b1bb451647458b364ba238dc76b0b8e34e231ec76b1a71171e2d48d86852b15e48d841419f3a1cb42ba81319e621572062c75524e2301c9c340c38dda4e5a060c6d30f0502ce2ff86ed0d7e1de49cb40658daa07a2031c76b20a10186075900c8043090438d401f841a5142009c58925e500364b395ab0a7e18f40098349001a018c03082fb06ee0d0a009c53f00420304059801f0026019429e813527e243ea032c0210ace14f448d8923126a51cc2c38914804314f4010405f849e37ba02bced51e3216f478b40218042015c032801f002604c402f8349273a3a72032c01f002604c4006806500c601843ae892125661cd49ce8343074a0e8487e8eec80af008429f801f002604c49ce80b3018207842c48a1500be015c4a78935038a3a5202bd39d018615bc02b40c3803e004c098893f124607149f44057a506015c9d6893a80af51cc869891a804314fc061802100ae378c4e14057801a070450a80c50182015c2c485b502ca51dc4dd89c91362272a02bc1c1142a3a0c0a089bb1392272c4de87470b161d12010c057001a030c0e0853f142a008449a8923126e1d2c6d787448043015c06181c10a7e285400680210e9640cc47388b1052a1d142c48e831b0e282ca0a89b2852b00344fc837d0529008600681c113ee29142b787b106fa1d5478080210f522824604858902ae4c7a02bca390a7e030c214903311ba239c81c88b1123e1d3c3c2800d0382285406280c100c6018402b85890b6a1d1485f85c708f20594486836106d20dac604916f06b20abc7dc87292429247e29f8a1501860704493903311ce22c496088df111e01940308e8313ce15bc48f84df0a1204844cb49278e9e24d449187450b12162c741892693631d1c3a24141801a0194031806112421d7495983a30281247e31e85388043003449a856f0f6207043aa8f01141200841d3891f0f510086031805f0026008455692390f0652b465c491f8b12170c456888f248626c214ac00d0f621d5478087a913ce162495f40c3801a14fc50a801f0026030c09a834921f624d4491891f052a2cd449b50fd802600848e18224939b1b4c35f4295a066237c44c819102ae151c9fa89268187007c0098135052a113c06180b300c6017c009802125aa0ba44e64295801a004c00f8135032e14fc31e91cb21fa0a5496c50fd801a065c93d90fd06ee0eea87ec00d00c6018414d87830e5244e487e527b801a018c030927b075e0ea419c527b801a018c030927b074a4f928e5c00d0026007cadd863d018602cc032806300c2017c01082e9044a1f6c8e583bb06861de43d887352566121422494a8a3970ddc0064f038daa3c0a776c06300be3bb474c824f1d35470e00980212472500a87ec06300c21ca4391833e9ddb017c74b4cb980c6017c0098021155a470c4ca49e38e86275e2be91ac939f15dc95c49cd844a1f6a006c34d001926e62cb9386931f0bcc87e495981421772497c7af2b5d00364c7800d12b2248a496c56b19710036006898f123500364c7800d139e26e429f863d142a13f4032806300c224d49ce892d0b1227343a3874b0e9224dc48f892f06723bb43d193fa939b15bc85b88df11ba239c4478899207222c44e689371e02249c3b584e1027e546c1ee86c70a9524b62b7873d00ca018449085392396247c26f84f30e960bcca289033124e083446f876b1a6221e446c83dd0c1a1b1c49649cd80c601845178e8906c20ce448f49b9801a263c29f893513e228524c7c00d003e004c4ac81350a7e50624acc53d00192486032806300c223ec959400da536248400f8013026a273c4c789e3001a14ec4e689d712b2))) (q (ReplayFast.packedGroup 6 0x4bca317d27d0ce20084436902b264e1fdc31783fb07d62bac1ab4bcfab4a546c3a48bcea6d71fdc1fd83eb15d6306c0a492b08c5f115c317852b199d40ae010932720564da696c834c979b2f345d45367a63e19ec991cd770ade36c2815d02b00421114436502b804221b493e86711e9e20bc36a94932646052493e8021041a1fdc773822320564d6633d8abf194235dc93b8db0a05740ac98fcbbd0ade2ea2815c5db20562db25e6cb8128e62b6a436c86d173a19ec6a5486d8d0a19e45e64021a4fa00840d7931e8bb7176cad28b84835f17dc3ad87f70ce210849ed8241035e306c9a9886d25d906be0d7862ea63f19c493e85f726b24aa436b862b05f64c7a9acd27d0bee1d6c3a087f726b2300c86d854309d64abc0298bb8a55f1d043fb86710c561e049575359a4fa17dc3fb8671209e150c1f889f505fa343a66ec53319b94bce96c92f29a1f17dc20192ea804349f401093e30ce217dc36b862b07fa150a010d27d27c619c436a89090bee524c0298473044a2e240108d0f156d335e3388cd70e821fdc31587310e564aba9a9c7410bf229b2216d32708594d363fb867118363b9c315534b82920d0a99ccaeb1d654c8e3999322a667100c7734c138e66304a991c72b2645304e609862ca6470cfc991833c865b0af4196532397c62fc20f2c0b90192079298fc5f70eb61d043fb867114da52bc05393daa15742ac5365269a4d2379a2b2c4430ac94c662758538a613074c1dc530796ce2de2981c0b5017216d22cac2fb06ee008ca3b92d927ae165297dc1d703214bce011945aa5e31d0c2768736a5d71d0c4fb8bb8835f06bc22b52e985a24ae2971c55d0efe1cda970c04905454b3e1c4838b01994b2e04f943e8dc31b8461f52bf823a070c7cc52b9853a47d414f47ff89121ffc247465b8e62196c29c4d0d8e8e15a42c58d0c99571cc42998caaa55f3cfc28d52a58ae652da7cbc5731f2d073e0e7828c8c93047c324527da4fa4a8e29f8682a4fb49f43408683177a14f45d492d324ee2992934d26927e94a869a384bd12c54a6e17d837727b251da93ec6830a7e49f46d45297871a379a944c241195549f664c927d0d054a0e25e8f18a4fb2aec93b927b8a7a35ba37bc6f90dee033293bc56f296d49ae36d8aaea4b71d9c3b48dc6a48f0e040664f8d97ea10849654b2b9ade3e345958573167d32f63418cbca41313d45ff4cbd99761c2465e88df1076351c63382f3060e08645ce51eb9a9a17bc8c38b9ca3ab262c6d749978b0e265a8e5c6411a8a27d28e1c0a10b0e064a8d2c7b303b60eea8c5c1251e7545ee9108ca6a2f3161c49d4cbd8ebe44943a58cbca2df1bbc37880cc93970bec0dc835893874f5c1a1494d86fa1d5c9a3896326264b62493c5710ec11c26493870913961d0c6a3894d0ace354c59185710ada34fc69c859b13624d1c6058cbb291a319a4a6c9c30e12354c5918c67129a2a6a8aed2630f4d270e49387b11386272a837c4eb17fd270e36391a2924f45746a3870920de078c8f5892713862724486826d03e61a346a183471fb1249e69f85711aa61a0c493516d8ea6190439b515d8e122c8a89cc1150c9a00c2898c7530dda1eb2893c15f1b211c2638489cb0e861ec42f88eb0a1f71d5c9044f9b8b6203324d9c549229d20de3aa85b1106d1c264e587091a8e340454d8c0b138614ec0118d3f136615a44298d3893671cec4d9485388d64d2a384cd0104ee272c0598d471aa62a6c39d8c670a7634fc0e690fb19760e3497e8d431bce055c12f826d1a7227246a68569258a1c2433093b52232214c9b384a105723e6a87dd4510e96083487d913aa21352049aa820d022e43f249bc46b126d43f696a948712b143ee1688958a093412465350f7a3160a72858cc07224d41be29d89ca9d4b06e42d4906e82633a94098506f9cf605ac181942c8283166c0a05051893606ac155915c801b00349355031801a442256bc00d15ad404e00690128887003422148d5801a2352673c00d19cd35460068d50a01b00348584f3f801a3cfa533c00d14cd2b260068ac89e1700347854f2f801a3cba1dbc00d076d39e60068e78890f0034243481b801a206a3dbc00d0f6d1906006864097ff00345ff4199801a06627dcc00d25d5003e006800e85b3003416c4f81801a520a798c00d286d3c66006938c9e030034a354bb9801a2ee2776c00d28b93b9e006927c9d5300347734e95801a522270bc00d2605378e006925a9bbb00349444daf801a56826c8c00d1b2134f60068d3c9ad300346b44835801a20d26a0c00d1a81328e0068ca2977700345dd4bf7801a2fda618c00d1861262e006898a834700340d14aeb801a2baa6a7c00d284d351600693bc9a6f0034ac94d33801a4c8a65cc00d252d1bee00686fa983700349bc4b35801a4e12590c00d22d9293600692f0948b003497d4a39801a3aa250ac00d248d075600681d4941700348bc4a09801a41ba501c00d22f5033600680cc89b7003426d4031801a00c24fbc00d2061272e4e58d3493cf070c1cf49cb9aa6279c2c3850b13ee272c2b5856f1a6d272e6a98d4713ee0abc2858d3f1a7213846338c1b1386272c4e449f992423a824fbc00d23fa0e441c787af0b4242146a389bd26de068c9d084b70de608bc28249e7964652ac63349cb814209b493b8d43206632ea4e4c6c91a99) (q (ReplayFast.packedGroup 6 0x134e6bc84d30ade36326bcd39d16822b046bc8a80a73b1ce4819919b11be329c76e93b0a7331b7481d4f97946249745124f25951651445404d8da336323a63fc16318fd21b67928ca686230c449da8f0b2782466c9694311804221b43e286711b1a4e9418880229b1b3e5c9cc939d233636329e0ca650d022aea9decf2b1af54ed66b7868117514e7655f867b14c94aee27993b4a3771ec41be87eca05700848198c5896572d4c3398b4c90db40ac3e2886d0a7e4eaa436c86d194e1da4595802117d2316436592f890db2cac43692bb0f8a0084338939d277a46eca3d8673041a20bc67452bb8f8a0084338876d2a9220bc10691ba90db1f1459593e32a9221b28ddd1bb1af651cc5aa51bba3762bbc5978b0f0d964aea8ddc73927821dd442194810e7246ec66453c1993e1b2c09283c917f1448e9978b870596448a6b6cd6d07754e660109399171d2cae9d28b2a9e1700846748681171d2cae3e280210ce22cac188853d1e152cae3e2853d16554ef66e68d7919dd4c8e99188b2979b07142e44b2b96561a049d58bcca76b10843ac9495180e14e2815c53d0f893c2e8158f0aa7574eac59785711ac94eae2b7857316854e9629f87c4a4db47f49369084a69f0bcc9a7486d80424e74a8d874b10da4e8662c94ab161d4e763b48cf31af64aec65353998cf633ba188c421195217dc1888b86a72f2af4544836315214e3684a9389836e431a9c3c161006115960b38564a70b059c9b885610e6a31129b8c1670ac510d621a853899a33344661536b896e44829b4c1692bd12c2e5858cc10ae22c1a8f7c04f0061371e3658dc6970f1d649b84a61a3de29845d0486d80422e1c66147c58f8a21b259ac161194606541ae8191012a17941d593c316692f3e1fe8bcea69f15cc092934ea16742cc1e453239aee4c8ca398b52a6cf0d2446a535d8db2468a954c59b25514d669d188b8a5530d4440752498bee335a837c74320dd2e6e5cd8f168f171d1c3c547c58f8a17dc92486712b2e4d6401085f7255249f6106927ca6b319c4954820d00421a14a288b8ea69b1d0436a8e02a493565c3e2934d004232ec6059249042251429a6d5970d0a1f14924c671269a4924a28534d80422e3a924c20d24914aee3a5947b2a3e1da40928b54a55f35343658c0aa4fb514465d522b822e4fd28f7c5730ade2b52585c573161543f6179874b206652aca28935d11d22d34106811710be43f21ebd03311d2217c81d84a9286a1b8c0d083d6a3371d2c179812126b9459e9aa8be1029e50d2859c5012165403e1e48cec8637053c18d4f4783b6008a668c56b19a1307e7a394dd0ad6307a7f0c3ef292518be993862e9f2f2ea433d8d769e5f36440ee83ba9d1f012c027819698db3e5c57b857118d933760188ee7190900860108cdd1b1b56545c04d0f8eae45746c687a699bb3374acb8021804214f46874d8d85960d0a687c0210a7e343c9b39359175252dc5324d0f804233769f1927c93e316a42bb9386804321b4010875724fa1d043fb85f714da27c42758f4319ba0fc46874cdd8bee19c4827862b25764aba66bc3fd292527c60108cdd19ae04844f887bd1b1933765d486851a69335e5328685153532ae2d4922a979f161433886d51d1e4a7c0958cd68fcf1b5c92844d3956a15bc551433795821b2c53941af8ece1da46eb4021804214ec0d742c9a8fe16248f741af859219ec0d78d771ba61d1c33d8ca110da49f43388abf02425114106882e835f0b24342802124fa0cdc36786d709a606bc63344d38d0a008493e8bcf035f1d6c3388421035e1f9c9ed84d322cd2f3e69a8a9b1aaa302c090950e866f0b2493e8685066e4f8c6334337a4fa19c42fb82c90d0a4f8c69a8a9b1aaa04843a394f70c590b26164886d0a7e0082164c2c900422f3c1a68cab0d8e1e0419b81db2aba3292655d27d179e0d34010874123352f3e93e85f70ce2524c164927d0bee1d045e783cf28bd2f3e3fb805315d619c45dc8bcf0482339a5e7ccab11f504260848a0e866f2f5c5d4900f15b50b2693e867124910086010886d0a7a00849b38bcf059219ec6e98ca11aee0bec94694ab16a60cdc6cb8de7086f0ddc1a643379ba610dc5d942c9804221b493e83f505920cdc8d0802124fa19c47a78cdd06c23f825e7c02126b20b24010886d08960084164833723424d9c93e86711e9e2f4466e876906c2056c797862a866f008443682c9089649f433886330d8e00849b3833724fa19c431986c7120e00849b38bd10ed22f3a87cc02f26993c2e9b38bcc8bb71b5c78542c9804221b429e802110da49f433890f900424d649b482c9004249f43a087f70ce20bec9b585db1fc232a411193798c42339a7f0c2fb004221b493e87f70ce2176c36b8ca9044618ac9a68fe10e560d0a2edc0210bb54dae1b08cdca6d349f43388021105e21b2815c67b16a63284a558d768bb74d9c2ed4f2f8d8e0cdc5e74cdd97ae45ac55745db80462f32164d36900420b240fc8bf124fa21b49b58021059207e45f8902b10da19c422b820d00424d9c436927d0e821fdc338875d19ba14ac0038f2f0d8e4d642ed534d805a006c86d86d726990b26164936980424bce99393688c5f091c15e829c866f19ecad28dd2865f1d246e942c98ce249f44838021264e1d043178bf1066e0cbc164802b0bfa32a439b945909e6) (ReplayFast.packedGroup 6 0x1da45258501279e1922280c53b14ee292c3b184d306220d2c0f1893b1fb22a3c2a1868b0a012a562fb89f4951f24ec1a581e31fb21d2c3af88e910be237c795883b16c244dc8b84a7b942e49644a54a778ec60c445bd4a4b8ec6134c188874b0ebe239c3fa88df10762bfc525853b0a424d5458081c302a91926324852126a9292e1a5874b0ebe237c41d8aff03c624ec7ec8a4b0d26150c2fb910500da3b52525c1e31e563f6249dc1c316951d8e3b183110e961d7c46f883b14ca24ec5399429150124ee3a5875f11d2217c46f883b127527c63a594810f8e093c18c493b952a4424540476394ee292c2c089f106221d2c3af88df10761d8c49d83110e961d7c474885f11be20ec3b493cf11d62e0463a8be90ad644dc7c88c829277502c5d4942918311d8e53b8a4b13e2134c3a085810dae46b4188874b0ebe237442288df1132223c41d8a7b18ea1d8c2dd8c828ec715ac2708763027e045c1ee893a94f7502c55f4a7798ca292c4f8874b1a1216ec9974a4b93e2292c53b831100461d2c3af88e7116231d464781cd1c1e30e42c484c11d06320c69883dd0fb929de5258c6494bf4b54030c95900c224d2525c9f109a60c443a5875f11d2217c46f883b149644240114a4b8e820c443a5875f11be20ec6848a8f265e1b5c28587b527d527c629d89f109a60c443a5875f11d2217c46f883b14be292c64781cd226e17845f44a4b86221d2c3af834b11d2217c46f883b29024d5410681170046161436b8eb521620fe46888c7d0382292c1cf4a5fa7322e02525c2d1155a452414e49f198ca134c18887f98e961d7c9f888de89a7134c3fc831115761d2c3af88df10762d349ab8c9889a71fe4188874b0ebe237c41d88b70ed21b2470384d313e2297c525925514ed27c626983110ff21d2c3af88df107622dc7038a5f0d921da4324cc750c922c023fcc4d30ff227c46b747f986221d2c3af88df116e381c3648a7b042a4b143af88df11921fe45f444d38a76134a53dca7b062235e42824a7b9a4a0c443a5875f11be22dc6db83dd1c0e08342f786c9119220ec4168b9489a70c441a584d3217a078c3a5875f11be20ec9fd813315fe29ec5298a7d1f3129ee09986c9258a29eca00c5211f314fee188834b09a6078c5bd940114a64feaa00c34b217a078c36492c514f64fee7ec93f38a7a1a5285ec1e3148e3f6434a8f2b88aa3b525bdc74b0ebe237c41d8afe89a70d2c18884d30d2a150c2c28f1b00de01049c795c889a72dec29e802309a642f463a8f2b25892dee29e8b7a9af31d2c3af88e910be237c464883b22121fe45be4b7ba63e35e45d44b618ed21ce42a193f116c22b2c36f8b7aa7e320ec9cc53eda6aa083408b8100a7d30e7c168824f053a45247e553e5825a04ac773536b8fba2fdc1174a5f843213fc52f935715a12f763b48efa972b2f745ca8c012852318a5eece0716cb2d945ba821517b949b612f893495832a2c45c8cc9282a335243acac126ae2d52436ca712816305a280c3110e961d7c46e903911be20ec3b4886d279e23ac28085672756421493686d5017212c49b5486d86221d2c3af88dd2072237c9f2886d0ace14f43a5875f11be20ec29d8875273231ea9f2c74b0ebe237c41d87690ec21b2c8b8d39917d114868b88521154521b641d886d27334d5408b8dfc95ff319457f9354957f31d46c0916715451406188886d26aa4e64a058501157d4e666c093991aed4f3e3658c9f066e502c5f4486d90da50446574a8f8ed21d2c1888a8f1f0231863658c04951f2a3c630532f952a50546894a8fa8162a3a4f8c3110e961d7c46f883b1932502c55d44ff8d9240cc46e87690e960bcc27f946090eb1d544f88c0710e93e6e2d98f9a9b1f363c78d47f98d921fe27c8c1c1265d1fe63fc85ef25fe2bee10683dd10592afe55f8a8105e6194a53dca7b15f51b7e3659430846b17d436f82349a2f09a49e74b4b963207345a14ab996962ae49ab8ca694a7294ca238f911a2d17862c285e09d771d2c75d49cb8716272a32dc72b0cb526f62c389bc899b036c266481b804e206a052c49b0149074606c81d099733f8465c52a98e5e4aa25c3c68b170d042628981088baf03b42eb4fe18bf63f827b2c0771ec916e627785b88a9715a42a553958ade4e52989c3532625366639f8d9894870aa452142b1812e0ac274ac0b11d2905ee2b8817a8fb301743ec47118ad21c427c0c56f0ec13cce03e8f809ac3031c6b046618ed21982208c74b08212076168881c9037006440d420183420802052c1a10149000e0d2800286e724741b94eedab223bb2780c73f293507460d081d097131b3c5c44dafab223c0258ad5911b5d20b649a882d1355294e58a8a53039a2cfa57dcf3315f5407680e901f085640929f0c6d50c594f6e00d809f00a250fa9ecc423134d4aa639a92a9219d4f4604e805489ff1ce42f792ff09fe1c826d6ccdf0ade332265fcd730ade36b2584ccbf0ae615ac5844cbf997e15b458353cb998615bc66d4d63abb2358a522c391071e29129e0c391188a1fb29d8c3111df545fe8bf9420a74b076c2c08cb7020a064a9cecb2106ad4cbe0b293f52b7600ac0839524a2f30f748bc50fd81524b048d38546a17b34946b790fd19312a1e5438c53296e3302324c7390c9242f286ccb8721b24cba6c6c77905390c463e2853d0621)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3de2a61c8df065f1d7c892832e86734b64a3b932706710fc620183f118e552beabc92d886734f5c19c549f8eae4572105c2fd041552763a08782937305242ba89b8a9371ec490d4b359a8a16140188519166952661398bba9d6b161420693e51d69525e60c813f184d4d46ab28c74a5ef351497b4f15824a4d4478a875e94e31d2c5385495824a172aa48cc19111a2bba827c68b209d522607382a2a90f351454a54838a76323aa3fc53b177948ce3ac9232a8f729945c7935715b54c963d8837d077641fc9928a149d4b0df43aa8d871d4a2462a3cc46b077d19d61368674a8e714ec3da546b8eb2385aa34c21129d551862358701058e1adc258912098d71dac635545f828a241c2248692a8bb2fa45778bf926ae29ca11fd327047e43da4e1c9c306b1514e9939526a89f55e41d08356a89755bc67954498ce2241c18854478c8e19740c584570e11510e619856f183144ae8958bd4a87b353c249511b840a3b9c05e824694331d5c50c911b068550ee05880bd05da5302330c6db0cc150deaa48efaa78b4b249e286c093771cc43aa89bb0f5944ae8958d2a859f0e3c13882cea43b1194066407186b201c43d446f587de21b224fc1ff24390c7e1e2831f093d1bce37a86f301990e163d883851af950d65238fd88f2f11ac2bc90dd0ac21cc43cb870094231cc435e487590ea2842a16d1632a112b46568856d0ae62e7aa13c6711e9e0c4288bc587222d50960d1906ca84337543648dc8a8372d6c2b88db8a03b4edc2484d8f9b1e4072a0cc4010c61503e1689468a2fb1cec8be54078e561e4435e511b89ee14c488d87a8a8074a9c0c38686a7f7008477d53f1897a0b1a9f6c6cd188135e66bc85730ad62cea573cae70ae615b460752598d9a2fe2573cae50ad62b9a7a9d5db1b1215ac6b24179838605e26d2c5ff20692f9e3b3876b1b4914d69648f530a6a2f9a58dd52527d61e7a54bca9724b22c6a832c3f320c94fae063827517254fa69d7846b058d4f3e3af88df1b2a312a1c9c35717260e4a9cccc0703214d7e04f8030a2f345e46244d6d9ada3aaa99fc58323614ce622984928d5b181c35642eb984a0baa858d44909211ab649086ad010242c2997c0cb287941e66c0935f1af51ade05b80b90e051ab617289210d6e1ab405e9078a4ef1d9ca21441787a6105c1635259838a070c68e50798c0a42c483c8702a44711a48fc5209896a1b028d6c65b14a1462e3bd83b3032544468888a72a2f31b346e4517199e242da894c72f0e6a44a2888c6cd1575442621f85388a6714cc19f50d98da207aa74cc46923ad000e07b800294b717fc5284a59a95e19aa528cc5d241200c2527ca5114b2293c6868a5a9d2f17fc4fa44bf9d2e093c74c4425884a12fa85ec4892592062a777c02d080935b67778ec09a7b34f46b650218da24082425d14910963c1a792cf251a9940862c184908afb15f492846378c6e18e431d90208c6f3fec31b900483d707ac35f4d0781d6341a858c6bf0d82020c490509b80a210120f0c0b7018e07827c8c28f21353c4678b8f1b08623c425cdcb9b1e353d8636a91a29e5736f40e28b5e9e4b4e046aa46ff85821bfa707cbf1067d36b683f93be9af335742b68b2e9ac715ec5bf4c739dce4ce245fc8bf0ebd2846080893307fa160c36a8c73287e012c8188a11014602e40718471213d2be60ea87ea95ef358c57c856b15ed358e2b9856d18d52f4e582857318f12b46569856b15a12e561c6911095ab2b542b68bae96f74b9c3208bb896c325649bd87dd045e07ec0408053079a328a57fcccd0ae62c4257dc57316192b8e9808ae295872b640928ba69583020403e933e957f04041fe8a11044640c255ccc750152320a550c0a9027e045c8bc4a93810201f41504a5f822e083452f4a8f8bde4bfc57d8e06950f1a2c86c4a778bea1b7480d4a7185e6462a352c40100610ace6b195d90ad636120f7d25d0d4a494c15981ee94c73074a148bac94af1b2c5f44a558082488c1514a4b9a5e3d8469149f18a4e1ea24ebcb010ada320a44fc59b280d21d61fe89ce8dbf1da436f486d8daa50ca3b1c7690ec105560aa8cf302aa0c443a5875f11be20ec3b18a6310da292c538486d82aa1d8c549886d14aa0c443a5875f11be20ec43a8aa1111a329a43ac74302aa1d8c5498a6310da0c443a5875f11ba211446f883b194e27c4269836315722b0c36b89d706221d2c3af88df10760d2c0aa87631526298c4368ca709a62ae436b9481041a23a442f8ab303c64fa2436cca706221d2c3af88e910be237c41d91088ec71d8c0aa83110e961d7c46f883b10ea329a3b1c76306221d2c3af88df10760554653940b113e21b4a148ba6913f227c3b1c155194e0c443a5875f11be20ec3b188e910be4422525d429194d1fd636a83ef17a51d8e0aa8d2889a70864a40415589a62a2c0aa84d3062232d45c78c5917f21d94324c8e510420b54108825c82ab0c44324876309a631643b288e70fea2c3c0e1811d02a91d8e3b186d70e82134c1888a4b14ae532462c85bb1581295e52b8773150e316493b8cc894af1d9446f87690e7236b443c4a4b8bc21d8e18884d3171e31642808ce88c93134c65a45018bde1b2410c88e289a714043b184d306221d2c3af88df1076295c3248aa3111a2a02324ca8127da3c92280c76306221d2c3af88df1076) (q (ReplayFast.packedGroup 6 0x9dc2f786c90ed21cec3b1874b05e61d7c82592ff11be237410f820f07be232446c884524ba1384272831d0f7207bc412887d08b602b425182610d4d1d8e2f786c90ed22c2ca4a8ac311c513fe0088ad4882b004409886c90ed2257409887690d92004420a8acd0e9631b43b0441582622bd457088b5159500463d9841506fa0504ac8801109fe105620a8763026203fc666948f175910563d9841506fa0504ac88011082a13fe0a0876326022f4220ac763026203fc20a8b110bde1d2c364860b185a412a20ac0ff09fe10523b1c1310d921da407f950f0ec631e40a08af70ec100460088f9d1ac216942d18f2e8ec703fc098950f15c615cc364876295c717c45824ad582621b243b48c6d11d62bd4566cfe318a5105657f841495870864566495d92ba4c04561874b05e6249c4e38c10958752ac5f7495d8d921da4571874b05e625745748f8115c904c607f813115861d0c36c8583210232bc67d94eb04322f5a561c13115e62b54679874b29d63a7c10c8ac295ab2b5407f8d8129562d725bcc6d90afe3a4c92887290e4a31ea579c131194e16bc56ac7b114e30df4a8149b78bfe1bb4988842122924fda2d7c0ff195d04c6098930117f25754a7545ada602312a098c1310b061d0c07f8ca70da24204657413194e204c4980947b15e504c65f480ff14e2329c4db8c6d0d9a41ec3868efb042a0f743b58b7906fa56443d885790b5e04c484e8d9f052a16b407187290e46072c06649b78d9a1b44636860b19263be463c89b7279e2e1438683e10ed6239c1ee8cbd190e22c456a857908d642743809461270a135c8b74a7181fe2f4c5f68a7102820df4573959117fa2bb478a8c1697db4c045e9c0ff194e3a4c5fe8bd317d92ff63d9857f23621c8c39486d106fa423c8cc81cb1f3a1e9c0dc8ebd0d72068c0ee9425091207c41dd4bd38d9a2f4ca82907a97a32b9c579cc191e2a2bba538cbfd183a29c457945c58d9a2fa220acf15199903fe89288df17a2171436c86c9107603fc94a87430b06494486e905b0ae22d0c64794ff0829437686e8cdea52b44945e888df0d921d9c39d9295275621e294ac5c50afe1b64a8f925081ff2f4436480ff252a2c0286ec57110a92f4607f8ca7224a237c41d8cf309a62f422e2c5c5224a437446f45c581fe1d1c4578ca70b8a2e029bec6db145924c64a4893126f942fe23583bf12461cc411d4c7b84da49848ff92e513152b5639886050c0e46dc11d83f71dd903fea02912511be20ec07f90bf28ba31ec2698ad50ae2545a5a1d4f10ad215b45a154f19b1215c459d547b986615c4577545da17e03fca02912511ba40e446f883b28ba53c4269947aa9e3320c647894929e2349aa2ed12511be1d9c9f6cd9521bb20eca2e50bf81fe5014780ccd5161e337c2c585c115150dce5938b01190631d464780a90b16151c0b785c281ff03fc279912511ba40e43a3929d0b1242fca78862281ff501407f85ff146a13b4a9040ff8af211aca0286d1224a237481c88df116e1d1c3c294610e6217ac302860721ba4a742c490bf06c25484a9183730ee6184c1ee902101fe01247764373a24a23742bc88df10761d9c6ca885527da2fa478081691dda0dcc0268dbaaa4731649808bf8aa4354849d5912511be20ec3b38d9529222fa2a90d12511be1d9c5858d9517f15016a0294e38afe1b4492894e32a3f0d2409985211c455456ae98c82a80b1d9c89288df0e76545443c951f0bfe1ecc2bf86d124a2468c3939405146b1c0494e86db1469547e3b3912511be1ceca8a88790f6615fc368878524a2468c3929461280b501457b55158d9a449446f940717d1544e1368a2d0de20e4aa87c5f11df1244e1808912aa1b0bec718534388b207ba718d26121820a62308c125061a1844a3140718ef601c25dcc5ff17711c3e2c4836122611c3639c8e310e1e1c349a1517590aa45d483d5507843a41eaa50c855294241eaa6fca7d1f61501e41d88a528b9172e2e5870d0e323ceaa02d30115cd244e3038912846b1d4411a45e1930a1782105c60304154cfe3bc9406a4471d0c99f51bd8c0a488a5d9c56b176544e62dc9138a2a31cfc8de51238d16448a20ac57708293a5606c91508563161c158494d8b063a52141c7730505159605d8564927f2534a3b463d8e7e24fa11dc63d047539e603f8e789e670384799432d865a0d0a1dbc349076d4c963aa9404a1af092c347932521ae4052992c68f29bd498e950934712c61d5c1c187b1271647a496c82fb28ee272c1328e7b1b224c9493182a30efa0adc4b389c29e5f3cbc066550384da1f9450f55018e86563aa7cd30116d953de1088c3aa9eb1bb4842492f8dda24ba68ac6d305321a1c68a807d0136449c4c591ff0e6624840b092a6a52b1d1c56d929516a953ce3a58ccca9c71d0ca71512784da248c1ad8eaf096e449aa78c3610db63abaa74c4c11a19538e369857c8f1f1e3c6e54905920a30ea5c2c75f26023be25b8cb7117924c045c254df84963bd2a6ecf151939292653e8a491b2a237aa6dc2cd07752f2e65382191795279617d89e511793e261a68f88a9af08447f454d59a8609a459a54cd8292001a11fc23f0c5d24c636d8930a98f50240a2935307e1357e1c68eed1abd3e263ab838d1f12350aa29d453068553161208342a7cb1cc49f2928aa93f1ec4a4f4f798e62) (ReplayFast.packedGroup 6 0x20de2c386d90fbf4d143d8922f13621ca4362c7b106fa08240e58f9d25061e9a11dc6c50f6200442c3860b0fbe075c9b2834904761e0c9178e65202620dc347423b802208ec15747df8d8a0df43ef492d820a283a45ad1b327311f7e36287b12a751b160088587116a4d940e986c50db2028411d860b125a0d242a1894f07660b840048d9121461f7c6a7822f096651d4a56895d8d1e39924a7c58726ca182c9bd895912520e4c0fd92f500620fdc95b9116925b161c9b281d30a8624b41708d911a9e1194117492d8db202842c3937b12b209ac133822b07ee50f248cc3931e7d22d600886c5047622d2475d12723b1238ea178a0f287d1f7e3ef800f22b608ba46cc449089e1f7245ad2d50142161c0c98105141e347c1a485430fba113c78d46c58d8a08ec41ec02300211c1e07490d08d8b08ec00885870c161b4436293650a86156439286050c0e3b1c65183f70e0d15661a481d703a6089c368858709fe341c2ac85a11156431434790151cca409c5b88ec714d605ec7dd46c58c16089c368823b0022161c36287310e4a17fc3b185a523921a3c1b0837921ae3fb45b88b691d9a162c98346c58da220f48ef86c490fb10cc9778273006120f611d86d10022161c30583490a8621f441e868f1156025c852809304c6058409a48aba2de168241ec2271fda20f45b4487da2a60dec1da483d9fb213fc2ac90270b7a40942288f1a8ec71ccc62b86070c0a0664651870700a2098a229c4910912114c02047078c0e181439986d10b0e0d5c0cc86bb0921169623588aa8b431b4497786bd1f4648722acc6d10b6a447c9f744ff8b0e11ac3808d4902ca4e143834461a97a31d211dc23b002211842d084fe88c324943d985870da246c439184610b4a156404b84d921a232dc9d28a0e8ab30df4379891889ff24940ed87b314263d044a784d11a7911864928a131e8213446f1423b802224940ed87b30b0e182c11d80a10db2064c5bc84ff037215642308a3f05c2068a2acc1db0b0e02840c981b90db22494798855926f64694162942489ff1ecc50984d50d2a1a74a56423b8022141427f876511be229444c888f0022076c3d985870c161b4482a87630b1208ec2d747638f66161c8d88a1309aa1a5434ec3491cc916b692c84d316d913fe00885051df21d7c46f8899111e00440ed87b30b0e1b4427f90550b1216bc1b085ac8b5f0d2420f423b86c208ec7668c1d125a30aa2d6cecd047631e44968c8689ff00443d986d120aa182c509929d09aa545465e4393805e4992006c1650af64a643f5800c815b02b4651417b980e0534181835881ff2c042b98c74802305ec305801102aa13fc07f890d247d03fe2d68393002205540bd84ff01fe19c436885af0ccf4c448a486668b5f19cc3058b2b18821a746cb44ff82f6182c00886810ce6055445c84ff072616b417985af09ca0834a408839108a0c743c7827705e60d8c8e78bc3134a572c41e819d0db60ab425480d7145a28a4826469d8ed615b467f45af8c16523448245ad82f6182c96944ff82f6182c008869c882b1cec366821d208d0e4e0bd860b1e1505ee0088155082a05ec1c994eb041a116c3a5875f280e237a251c20d08b505ee1c9874b00221d7c47488df082a055439d8b01118e05ec4eb932d190505ee42f86d10c161b346328be904da128c0bd8c8e8947320c36889e318ea49cc540439398b20e4c20a445b8da209b4343809f013246f403e8d45162a2e4c52286f308ca1b021c9c01126022c3c0aa8cb517f22434677946711be23a441d885f0726047454544158022055420a845b094653ac10684e50b59128e0088155082a116c3a580110ebe237442282f3063a4c04474885f2072237c41d815529d6134c10684e5094630144c38e890dc65044804937489cb09b414c8687237a01f404f8d45162a4cbc79944a3a6022bba22dccaf0e961d7c474885f11ba40e4305845b18ca1b8ca0882d10db60a648ec91dd23e9116e3a5875f11ba40e446f876718ca2fa474494111b2a162436d927513ad105667d801118b24c045878cb502aa449446f88e91076217c5fc8393024a332485f853b1e010e4e184830d05e20834718420f8d0e38c404f8d4482f707240bd839f06024ba20f7c26d072504c63b288df27063bec3b58c0e815b09cc58a4011802219fc3058cbd0a7a004433f8311015a182c3fb8cbd29c604c42ff90bf04da31ec8ff92e513161f941ad93d7225104c63399322815b0044056860b0ce20c4433f8f8d0e1103fe4638310815b004433f860b015a03fc29e8cbc81ff004434080ff23da2b7a07fd3ab251a569446f86cd10762fa4a488bf8815b004418886d10afe02b43a19250815b00441888681015a2b7c9108caf189633ec6d18d810d9a0bcc3b589c6815b004418892211af21d9c9f692bc802303fc09887690d9200443a18583015a07bc36c9081041e1d2c20a420f815a07bc36c80110b061d0c84080ff0262083c2f786c90ed24bfc1ee875f11be20ec2c1873b1b762364179841599c63f8c588420f83de1b6400885830e8642042d741ef80221d0c098869701fe07bc10785ac83df02b4008874302621b243b4869701fe07bc107cea521e507be6498b051df2249a056c53b002304c4008841509fe02b42f786c90ed207bc3a5918714c223aa0f7c6c90ed233047f18b06815b))) (q (ReplayFast.packedGroup 6 0x42fc2fc914704da37148de8b151a8a0b349538b9303de40dc4bf4215842a2e4274fc7b3168f1d045a34e938e7e4432733c28f044d38c646f88dd113240e449847978f2e0b6a264c42b099137de89b8c0a9b7b032c8af4d67885e3c7a4adc19712b6065269ec0171ddd34a615f83569a074f0c9df4c69a7d605aca924b478daa410a592c68d03e63f6254ecd03164a2a7495f8c68835b1dec1018195035a2d1a585c12d1615347625887029a170ff494f4d078d9e31b267fc77b077930e65e282d51875269e0e48c388a7309a4105424787f60fac1238c1a89eb13d44d38539096a16d267aca1505452fc69938bf106ad33ce5758ce699df1d0439885fb1981338e6548031044632e2660c75d15d65334018424782922cc45338246996b1b5c11184032865324e36b85fd044218c2648c731220a27da646cc8d2581256e0d6895a991b430c0544b318eba2cc2643c3fd1d69320617f92aa867b04ec19e4c778d9e2602636c5f903d531ae1ee854a98c32adc8064c53a1a62d6a615c4ed185530b61fe886c98571d0ca739552983f17e4a854ac984fa402a259c4b31591304699993e4885b07e42164c0f98c234a2315c62b0c5a014c6734bfd87de10045754bf797ee123a5f7d0af02fd0ce61bb83390eb64a6a5f6cdb917a715bc6bf4baf977e15bc5d54ba18fba08bc1ee8459190127664ec8ba10ad62eba4ecc56913b12bc616a8be8842f2bc410b8b6c95e3085410e8b8094eb2bc408e8a7496630bfc67a4aa5954a359c0e28b3097a314bc2dc4bc38ef20ef25d6c585025a492c9454b8588ca52a25bdcdbd0ade360a1c0c3812611105e368841708d20f6a5bcc46913552dc693f8bba96cf32442b78c7696cb342c2b78d1c96570bec9304acd8eae2b32588c2fb071a4982585c3ff27a12c1e368929d08d6144a542c85515092c16a50917495eb1b34a834af385f62dea574c60b16c92b968b792ee95c7020403e829e95c309a496143f7813e0fdc9184adf886600c256ac57f19fa3d5c0664acd871a267a565c377133d22569c5889495871b44a9580ad156f1b441f684692951297e202909b2be1275e2028cf6925b161c04e9184916b02842c392d5125a064a406c587013a455a2d6c0d1101904c6008823b02aa22d441e943b014204c4368860b13ae17942f1922307261f7411794cb07ee11942d649d78142161c65287430a823a9c52f48b5826214ec11d813102aa182c4eb8cbd244222d2535c26b126929868b7815c94bf161c24989692469275e29f813093131b4483686bd23f2025c56b494f82c20d7245ac67f0eca237c44788b52a2a0f844528c18916b1d9446f888f292e4c049a84513a7e21af2098c23b0022182c098851325a6253c78545138a2604c2429c469006104c611d81550da2004430583470262562c41e89290726214c34a85431cca486c27587b524fe1d540ff803090a720f449480a10b0e14f465292f5032a057c4ad91d8907b0284368858700c224d44ac92d50326099c1359201020a0bb49b093b3092516b613691d9237a28e458a413184760554008813110a608ec3b288df107616b43058227068e22d434a883c916b14f4098483d9cce3fb477d8b690ad222d235bc7070f2d04c641e823b068e182c35b8131197a262430586cd0b8a4444a5b8c1893131d9446f873b10f2399c22a8df6929f514452f83c8916b2d9c641483d847605540088707107916b636685ad0b8920f611d801102aa1e5e2d2873109fd04c63b288df111e1adc09886cd184e574460c41318eca237c9c181311df64c0463547078da2161c383947d0b491c1e0b287968d6f307c98084608afb13cc8db44d789ae434211dc57d047619fc305853f197915f611d86810cfe182c65e92d314ca14f4340860b1e1640cc46f888f10764ed498f812127fe183ca1545598b0e1b443d8922f11a9144e340860b25a63c2ca468b6c883717fc45543f38da2119425894a8847708ec3a1841b0db215f4008858704761d0c20d86d901421d9446f88b70a26074c0eb855907ba0fcc1f683ff266a1adc8d8921526f62564133820d019a185c9bf84650bd612c435e46b7916e36dc008858704761d0c20d86d901421adc0ca921526f625640fd93868d6f045c09586b70061156600885130476106c4d587dd095614f49df45138022161c11d8743083626c43b288df116e262496a8a3f022e04ac2ac83dd07e60fb42898db70062355c35b892104d647749bd92e5126a47e425b85df075e01ac0fe86471e351ade653866d041a09a449a4559802208ec20d92d5025628fc4c4876511be26ac3ee855908d200c413591dd26f614f47ac45598fba26ac255845925aa045c050858703262624464815f1b224dec4ac825f041a494c3368ca68837004420d81db129e08ec3a185870c1614141578ec72b221564398860524fe02b22acc7430b0e076c1578ec72b22156220dc41b0f6608ec00887431379106e008823b147e26244a785870c1614f4275883d0da232f420d83ed1a8a02b474b88b506f21adc0f5835312ca064235bc72b1242275c646441b8da214f42c38475083604ac490887d0d6e3a5c6a2846927b11ade38386b7156d291636893e88e0f1a3485e441b8e0e01aa20bc41b082d28fe09695f093af1d0c095812d12424364139834f134b27dc3dd494f802208ec3a187b11379) (q (ReplayFast.packedGroup 6 0x4e2c4f080930bfe2c8c96c8271078e46940ed82e901de26242f443c786ee51dc9c589e1012617fc17d8c570da203f445594fb012e003c9b04093a5b209c417d8c57271651dc1bb8093078e278453080cc8d673cd4a4243c7973a0bec2ff875b0eee1cdca3b83c7255a1ecc22c81570d66376c656844716b62b146d08db9038a162c40046b389be17fc17d80211d662d0c290876511be223c44c85090aa235721e3d47705f617fc96c8c57255a1ecc0498f0902be16820eec6a7193654cc5f54093a5b24ab43598b9d0bfe1d6c591827105f6315c9c5947706ee02d40ee87770f661cdc9db9037015a024c0eb8a3f0a85077605c80b525b23c2417d8c5728ee0ddc3c187430e82089c524816b078e16d429f81dd034634f41dd819b03d1292605c80b502c253ec0eb819b2a1203bc0cb8135141e29a21e3c741044e1d0c05a879f1e822c9c5e38021078e391c7218e411c3e1e1c52e43c7978e1d043a183c7187a1d9c8928a491c4d30f68bb94dd1ae52f1e3a082270e862a0c5e34b9d88d62e725e3ce1f1c4e45dc3534b9d89e651dc0b3875b05f617fc59192d904e2315c1bb855d0e6e1df43bb92371de228541dd819b1406123a50ac77d1bba28542474b238efe2c8c3bd829496471dec591877f11e12c8e1bb947727161dec4f0877f05f6315c0b59037002e00b45dc875d0cbd27868a992268d4f2f1c64d8c3c8a1f371c61f44838906509498140b38e82143a006c00d18ce19c46a98021197a0c4493e8906801b1a9c0068d550e1202cc5918d5313c22e749a68c0b197605542fc81450d6e369c1ee8d391a6234d2605d34d071a4bf46a1929702c22a9c116827304d2008a5cec0b3164600346aa87090e82319c6a9820d29d632ec3ab8d4305f62e74a6487af0d9e1b5c0e5925e973b00346aa80b31646319c6a9820d29d632ec6a181fb25fa058417d87570e121d044f08d3f1536088c02580230bf21b3c8318eb309be4e5469a4a9b8e823372353c00d1aaa1c243a080b31646143e3d89518801b02cc5918d530d4e00346808c671aa64494287820d0e8202cc59187470b0e1b549288d3f1536008c2f080a11a6a4e54a2284e1022e4adc69c4a9b9a7e1b5446f883b01662c8c6a985f90d6e34e4a098e308a1f354c36a80b31646161c3a0800d1a02449446e903911ca230446f88c9111e1d1c3c292511a7e143c2f585f70bf2352c7928d4d0046190c4a48935229e276e12f86aa8a1f1d040598b230b0e1b549288d3f18ce369c3188d3507ba143c0908a9a801b354c89288e910be02cc59189e11d32351c006836106c632ec17d8de706ae0d6469c816102be276c4ef8aa71dce08b46d382731a6a4abc2b58854954f10040a295b4845b1b54773822d1945277e4c2826504d256d40d1936a93b702cc591836106c632ec17d835902c20d5c3a0858113c207ec4ed822319b9276e1b080b316460d8c65d82fb06ae07ec1ac81610e82278466e8e8f03823612411c6db0f0e39f422c8552801b351c0598b231d3216dc6a9912511d2217c46f883b0e8e277c4f089db11a23b345538399055a12a42c481c10342035c40588231a9a319c0068d39282a14ec69a48239aa60e64168839501662c8c4f08697270205545ce95a71816319c17d88bd12b208341108223061a27dc4114e999a8e1d041ca87850f6a02cc7588b229a8f354c0598b230d4f1a9c65e40b38166319a63dc77529a21d824e4c5731e2902ce0598d4702da354c63d831113920ff443a81172a7e08344364c7b939202cc6a385f91aa6369c66b820d0ce253ac60f8cba9393354ca558d348f1717e46e28741217e09b475083bf1d322c546a2941d254e31ec5c99513206e2ee2059cd530c161c246aa816d0022008489280b311be184469a878b0a7634fa3c5c0b30c161c240b68d5300223554010912511ba40e49808c0b0e8e249c4e4878b1e670d84595478b9aa61e2c86686db0b12162c93a8d388ceb1b5c2fc867502893c7e797915c9df320ec4478f1e9047048469a46a78e1235543a380210ebe237c41186a71a95208e38480211aaa1d1c3af88df1a8e319c4578c0b13c2208c2ff80a11e6208343368117165647fc8ec8a3925a9208e3848d550e8e351c63389c923d51a9e6a387091aaa319c4578c0b119218d42f6882313923c946a68ef90d4e083493648239a8e17b43848d5518ce22bc6058021116e3cc410688230cda185c178811707ba49841c489969e6302843434611911e20ec92a85730c213cbe4c295029e3f0c2438f94d29e172c444bf48af804222ba780d2dd208d3be6188906a987330e46924e818e6a1cb4a624df7984e0b545da4d859bee2e726acc2231b5d346e136945a999f088c1108030953b2e6c54e432d8e561ccc1968cce98030aa412792b496eb10ac3e98867220e0f0419083e50c6a3a025a5c1970326041468f4ae995d22dd46318211180124ee5a581c51276346a68bcf430482345a59bcc5b20912bce8f48af2955308ec0aa4915966e36146ac8aa9038a2452777c3110e8e1d8275ec7b106fa23aca814ce1999615bc6704eb58d921cec83a945511ae0f7410688cd105935262bc86d128f251823f9d2a70e660efa2d2c57b0da211ac2d28d49270a1c9c39885cd1311122e1fa81450bf24f8c36a82c723ae39f405c84cf07e6122c02587f29d4b1b548ce497f8e82) (ReplayFast.packedGroup 6 0x238c9d591e905f625ec1368989041a25647a981651bce470c9d78a3888c3118496289d893131dcc59b497ba7561dcc49a835d041a059462d846091574eac03088aa927735c42b78daa91c7238c5f64927854a4eac0b292b71bce470c08b836103820e6c42c883b061a08645d748e380424eac471806102620aca471c3110d6e4eaa46cc6b7004522ae6b7856f1b51178604e840109210b262b38773059241ca2ebc2db0bf20b7c1358ed70802110a18fc93b163d058e02e807b063d01863a094ad00c24b548e1810502c624d42f092f482c7175c03092d52386041403f874102c6333c1f7863393560d549db416380c24b548e1810502c601fc31995b51dce2854206463380c205948e145d780c24b548e1810500fe1d04396872f0e5637142eb8cb9081a0fd45ff86928baf018496a91c3020a01fc6678fe101422b1c11085d70e563714397872d09561d04132815f13be1d8c3da916d0d25175e3958dc50e5e018496a91c3020a12ac49a937b04424dac694920082c7058c2fc8dc52812333c535803082c70fbc5bc4061930a01843a085e52a31018625580a10b0e1d04a5193c31156238ca8c88d908e2175c0308ce302c6266c0ca879b020e0d62030c7dd0956189c03045d78956161ca5185d7133618ca46cc0a10b0e1b5c017802d00363f841f7936b2aee236485848e3895611ea455c22f01da249a319cccf00c112ae31988ab0c4e26ac3ee84ab11c6076c46c93be91c722ac4c48223044218cc313861f0e8223644d591c30fba12ac34988e326f60d5452848e385c600fa455c98912f6161c4ac8c871156238a50ac3ef13c309a401848e3a5aa470c08280a10b0e1b5c45ac16511c522ae36b8741242918ce4c485870dae32a47f08ce31156005c6438633293a328c1d588b49313020c05880bf124a249a455cfe119c622ac96a8105238522ae7f082231952161c36b88aa924f08bc4d583f509b922ae3a08ec719451e2e4c2878a9153138409291509013072442f8809073e503c9c9484d9152313c360480184d209cc28247e58ef61de404a937329751f6e930826d1d5e248c3f291bd0e5e0d6c97284b71bc6177c73c47638db2353c406936a8dd7353c11746b1838a3232357c571023a4d5c0e28bee8d4f1d0463b45098ece5382217c7410e6d0f1e53e813115050dbe8ef916e868308648e841158e621ccc08a42e9804208ec1a342859dc63b6c2178ede847b33e411d8ce884273b9ca49411180aa008a047c2b9095245543c386ea8117075c0664055a5b209cc02a8b2301161d042fc86cf0f061d743a082fb17e2315ca3b83770cbe2b2c1a18737076206d454d8c2f05d240da045c08f00424b6413982fb00aa2fc4591938b28ee0ddc3478227011639147f691b107621d7432f8343036a04449eb84f30a4e4a72088ce450ec60442045c05525b209cc17d8bf106ee0d043ae8b23011e4e2c36880550d1e0dbc92891b100424b6413982fb17e20ddc1ca830f15961f0c1d8808b200e3fd47e6923b109a1f444878f7b23223bf2045c021061e022c80b8c0114863e2c8c88f2281172da4010830f056a022c1b681ab033e149c7ee408b83da089c010830f109e213440c87d1256a08f460087db04261d2472e8fd123223e14068808b01120a14493436f811e008496c827305f601545f8827118ae4e2ca3b8377061e1ddc3918e6b1c9a27841a182b506de213c40c8c011c1650b472d436f80420ddc73587250e4e1b4496c827128ee0e54187836d06de06ac0cf8785146a39d471c93d70a26075c243408f80aa4e2c0478741247e1a3c0eec2271c8a05f60ee924081fb3a3c1124093954e08b2047d2d904e60bec02a8bf116b20ddc3ae865f0686052c04786b10221023e96c827305f601545f88b5916461e0c1d883770eba0d0c047814b0cbe0444a3b837725b209cc17d805517e21d741a1876327ad023e1bb92d904e60bec02a8bf10eba0d0c5918c2f09e61aec293855c80ab2c8c96c827105f6315c9c5947706ee024c02a877d0eee48dc4f086ef22de023c50a83ba811f066c077848e80ab4e2c2ff808f01262e749568b2325b209cc1e386d101fa46c437792510eb60bec39b8c5728ee4b641bb89f514a20154565929b20823d540eb850880ab089c08980210eb6055c1d8850927ae05ac0998b27068602d43289121098247948dc844500aa35b40429111149e3b645828a85273e05f2284d5f1013a042424843c7a7161d6c2ff92d904e60bec62b947706ee1b3c73e8b890f06194499b8acb27ae0ec452882e99d1e2a9a047c0930bfe1d6c59182fb28ee0ba43bc87770e6e023c08483c7030e12421e3ceb30265023ea3b82fb0bfe1d6c17487770e6e024c3bc92370f664ab45ce8be727160ddc04793d7168a0d0c3288b89091a45e43e088911d662d1426f8a830a1235fa047d47705f617fc3bb80930ef248dc59192d904e6315c0af916f03ae065c0478ce685d3024c2ff875b16464b649c582e90ce22e2434183c70f061abc96343c7a716024c174867117124b4c1e3822706ee51dc4f08b2305f6315c96c877d0e8648dc8b786a7020a347c6f646a78e86387c54194fb03ae066c0cb43c7aa661a9a174c37728ee4e2c4f08093173a17fc3ad92d904e60bec62b82e927ae05ac3cf90370686005c016873725d61df454192370ca238ba174c37728ee)))) (q (q (ReplayFast.packedGroup 6 0x223c44c866d1162217c18381170e3a03e417a861707ba00f41998c4b077211d46198983130e3064a5583df15de1ee493487fb21fa309a1dcc541183252dc5394333aa92237c4478be90a7a231c60c8c27248629ca109c247062a0cc410b822705ce0ccc6328af104250cce123831526010cc6a7c8b80862b091c113890525a600841a28131054f0b9c61c94d71789091e173912b044e05f4109c34d1fd10806ab08db283a307542cd8745059a203a0d4c7b112d905d606781d1066205d418a8e8682eb08040ba8001170e00846e8863b0c7206a4067882f0e8226547898f1d083a084c12382a6866305d4598882f03522e1c10090f9199e1d740fd82471e9e42444cf431582ea2cc441781a9019e2e1c10090f9199e00845b780011ba218ec31c87411e263bfc78e841d042609ec1238f05054f3d3c37f42138eba07f429981fe8403033c78d41d182ea20bc0d48b310eba1d040258ee70bb6436c5758b77067d06a606781a882eb033c0ba81a98fee3c6a0bac74102ea17dc41781f9150e033c536842118363d3c22b81a913ca448a0d4c33316ed05d6417890b21c24c9c96b417198fa2b1208acf0d1e7a095477940cf819e20ba079c779178648941dc40cf819e011483380b10896084a067c44b1e9e00b4022919120ce02e40748c030dae1fba052cd9b1b66162c6eb408d817606e408a803080df05ac00b802d162901762a284708073005c18192a70145000677b805d0002464477b4035a6762462000c001006a3fe40de8ef6806b000401a842900de3bda01acef71eee02340228fdf014a400c3078035007211047fd403980720f041f281a910c502960009202811b0004833405da3ca3ffa01ac06f0003132c153900107963f2c4558fff0b7a126c07980cf00ea131c4418881110e1f44408803503a20224000803704023f7c77b918d1fe60b4c0464035806a3e841e58fcb00ba02d40b68171014900d64558fff054e40041e58fcb0b7a126c07980cf006a05d46c5808880bb1514265805d062a05b477b80e51f9605d47d0804321110c5626184311eee22ac7ff82a72002126c02e80f3019e02d42de81a108723fdc1988fb709923fe42c888a30fd237647d083151ded13266c58c2088730a9c80088ab1ffe13240e8839708711326153900111563ffc2de849b01e6033c8fd881286630434198814c862b112c9c742a7854e3fe429183151ff50a9e8e98ef6814b1e7c7e0405d91563ffc06780a51ff601741538ff880bb3bdc0738ff308623ddc4558fff014a3fec24c80f3019e01747ef9133121d017677b805d01e602e405a80b11c96112c02385250a4e14745cc83d11b3a1cdc310870923b6259429d9139095705a42da431591563ffc06782a78992221488381ba835321a40dd40a58a4601764558fff200201742de84c280bb40040d48ffb08623ddc261807500ba22ac7ff80f31d2a02944558fff093603cc77b80e71fe60aac1538ff71fe20c544428883220e1f442558f8f1ff912ae06780b70d72243c7ef925f04ee0d4c255808c814b401428f8ff301d63f2c02e80f311563ffc2a488f3110a22042f388a10dce02922f3c0f3220e53ba2a4cfcb00ea22ac7ff80f31d29147e03a805d11563ffc07982ad1d2a130e7e583cb81ca3bda0d4c4cb200222ac7ff849b03521f5c445851e835340040d483cb1ffa0f4c0588ef701ce03947f98fcb055a0a9c8028ff10d72421c48784c30af23f7c7d0929303f647ba255c1711f810f2e4558fff0936147c441887b0fa20f2c21ccff301ce3bda1e5c8ab1ffe392c15582ad054e3fdc8028ff108623ddc4878fdf03f610e47fc80531dee03941e584ab1f9510e630d85490fbd0f2e05c80b1079610e4018842720fa195c4fe451f81e622ac7ff80cf098d06a60d484cb9eee10c606e8ef6862b03cc45594fd1ffd06a64558fff2002126c07980cf00ea14ac7db80590352179a079c42911563ffc05c8e4b124e03cc80184311dee3fe407380dd01ca0f2c2918ff31eee3f2c213852b0a3e40042de81a11f6e016418a82ab055a0a9c7fb90051fe20d3c32e431591563ffc24d8075019e132a079c927085222ac7ff80b9127603cc3278ff90a56148c77b92c91f6e400407380dd01ca3ff418a80591fe63ddc7e588e30f9e218445082010786029415386970f0a46047f8493b924e401449d90010a563edc02c81a91dee22ac7ff849d019e039c06e8ff31eee0ab403a911311c524ee2918927885222ac7ff8ef71ff610ac6888ff891c7243c8458fde915703a477b47df86a63f02255c4c31f411186717878285672c1c39391b0854b0a947a9827711b24eaa152c7df054a22ac9d594430956118415947df8fbe22ac9c893aa8fbf4eac47186b70fbd238e45593ab288612ac152823b05651f7ea2186d911564eac2b387df11564eaca2184ab11c632fc11d8b7a91c722ac471823b17d9121e2438a0b045d238e45593ab288612ac49d93cb06221d1c3af88dd207205948e193ab2886059445581d711c61624467836106b61c6c132848691c7159c93848ab91562f4c47148ab91c622aca2144618ee61182455c8ab0ade1dcc63a92c5263d238ea2188ab124e04c46708b65054a22ac47193ab0d6e059495b8b671b6a470c08b8f4b03824d54106883b12b22164a0b4927a88622ac4bd8b65124e2d9a4bdd4431156) (q (ReplayFast.packedGroup 6 0x131c2c087830bf205fc63a80ff190626bc94688df111e22649a88ab907ba045c0a281c50bca3a3c0c8815702c2057c937887d06de11641f982c6898f0a542fc86cf01fe320c0bf8c75191e0f94946443982fe31d407f8c83098e237c4478521015110660bf8697062231d407f8c830eca237c44780a9083210e4290441981fe320c0bf8c750d2e0c443b288df0ad61dac47e42db8e821f9a07fc0ff118e0b6c07f82950bf226bc3cb840107de13cc52283758eb2354216dd22101ff0c446538579052a1b543a08739135e0a2458080ff24a21e0c64781ab195e449446f88dd0dbe40e45f4837318b20b6c0b3919485b74ebc3a085790daa494416d83b906ea49c40668d910b12026446782a306c235621dcc26506f20d6a16dc5790daa1d043c1925102d20b6c05b80cb04ca0b841bc8d8d06ae333c39983ef0fea119c20c84dc85b705a43a085790daa494416d83751b5e333c79b835305390dd62bc87f508ce2b1c6a7922d2af90dce2bc82fb28ee4b640b4816704d2099454d82db8daa006c200809f1b8a338ca1e8b1681ff05fc14a828901fe329c3b483110af21d044d781551df6295c5c581ab0f6a32bc16d816707164f3216dc2fb05b60d5c134826503461fd47768401013e019216dc2fb0622329c2bc874106c20e24766931b034616242fb88bd0fea51b46e28443199e345a144c6d50e82018446c898102aa0bec1448de6852b326414a8c8f25a20b6c29f800c85b705fc63a83e10eca237c45b888f1d6e45ec9a8429585b6328414a817f18ea1d242b78ca71dba17ca14ac2950862326214acc991942519c47388b111be2264447817f18ea22cc2b785b709920dd465787b50ece36545f4837307ba4d442798b070e4a0a521b9c17f18ea15bc2db84cb0afa0dca1bacc6502fe31d445981310eba3284a3388df1132223c2b781ab118e320c9a8876b07ba36545f484cb07722c0216dcc9906ea319416d867106220084a208da518b21b6c376903b195d0b6e0bf876511be223c26485ff09b20f749a884f3126e0b6a26cc4c902fe31d464c876511ce22c446f888f0ade13647ae83e109be46dc9a844d9899205fc63a876511d2217c47388b111be22644478c650ade26a44d680f909962c040e48d2f134e4e9c828839e89970a9c0508d9f190513260bf8c750ade132a1bac17f18ea15bc64c823b00421d941ba83dd0992132e6538edd17b9132647388b102fe31d42b786d1255a17fc65783e50afa320a1f2c4e11c610dd60bf8c75193208ec010876511be223c2b78ebf26a23b7427989670bfe0b6e51a8cae82ff05fc16d83750da20f940d5949b1aae03e21f2c37502fe32641f2843180aa08ea1f2c53b05b605fc64c87430f6a26f21bac2db02fe3b741ba8431195d0dd60bf8c9905b61d0c0d589bc85b705fc64c85830e86004416d8edd099232bc1ba8c65136224fa16dd48302fe326400880210eca239c4588b010996320c540922311fe06ac657417f87ca0b6c0bf43e58a76323c1fe9427135e1d9446e903907ca13646578533190613b476b453387fa509c3b288dd20724f946d386d50b0634344a484c10db6124c89f86be89b31b540d5921a838b1364868417f8a7621d408b83fd284e1b545808583191e15c45408bd1038a1d942e088df0b12200ca42817f02ae021437e943e85b70ff4a1385f9028a0b6c641853b191e1d9447388b1160237f454091af11fe5404657451f82ae0d849e644cb8996182c2e290bf1db9132e2648caf06ea31942658c9912ce0042265c583099232bc3a181ab23551326a418b010ae25692218c311224a237c46488b70e8e329c1f28c991c0e2a3c10b43e58a760f2e030802286eb520c58081ab0a7a1d5463383b90cfe19e43388c99249232820d5c9a9135a1e143d787b1191e319421883e5061e00843b288e711d222c442f83cb160215c40e48d2f274e17241cf81ab0556126c06d8374879710c41f28757252e0f2c64144318862237c263d02b0ec9130e6a182fb04e62a6a218c4c319061ebc647843118ea138444c8779111e4d441ee87390ed60a94153887908722fa46ca8c991e9e19c49ca809d098e46f478387991629131e89f8144898710c43d884c30e0e0552261d297086110e66538edd00c2295a218c7850ef61ec43d78c8f08622c0463284f3118e0c443b288df11ce200c4588521149510c66328b01039231d44d489ad190610c418780210eca4e9c47388e91162217c4d38d2f073e126c06d858d05560dd61ba87e08863319458081c9135e31640aa81310e96326489d897f15e22e021f2c7b102aa04c464c85f90ef61de44d783e509d61d5448d8bd11aa10f963d88155026232642fc8da700c21c1c64183cb0e5a1e4493f913d1e0d0f2e656853d079651045e78c98879732b43d78c8f0f62319454081cd0ad21d9447388b10b8616242e484c111d2217c470876b0e7226bc3e093a9073e0d8416883cb07ca329c5b08a5687cb4934275927f22622adc630814926550f2e1b089af158605521dcc1c9274e1d941b090eb11cd0cce0248105030e04ba198c23300010c5639886210a350a9e2708aa0853f1d2445f8644848f026c14f42139d923c7207cc22701f230ec64c834d054d03e618a8247044e085c198821301f21a541a68fec81f32fa462d94eb17f251c4602876511be239c47488b71076) (ReplayFast.packedGroup 6 0x14f40ba85f90bee1ccc28e87b1268e149c687451d8bf2083428e86ef17e60a9401181e302661a2cab98a83061a210c3ba876915663872345c0210a6221842e5876914fd14c664f94b7066d14762fb85fd04460d34677430b9a5636e49c98b5a82eb14c429e8175268e259c3a0851d28720bc4377820d060e210c474830b0c5300843b2430b841a2b146bf830b1b4118963bd89d282eb088c173804f0a7a08343a0834d02ea19c4312844f124e18a4406868a8c531d9446f883b0c51249e5bb92b08c530bc431445318e8214c417d8c8492370c1c377468b83c62a0c7cc8fa91f4e0e5c54b4629860e05fa298c74114da1d5c57580310e6e07e461b83430a624d1a301c629089220ba1fdcae100450fae1fd83eb15d61d04210868b0bee180c528472d8c3a20ba314c3fb07d62bac3ae87410c52189c310862b0e6e07e40ba834d0f620e0c3964919a8420184ab9490583a60eea47ece230f0506360c68cfe91e707e48fa48e393160d6220bd14912a60a72202c405009a17721f4c3e9082d234e62a81251619203e3ab880e917f356c2b68b2c916700ac0958107163512fe25f8e9a9157078c0068a470509220e3ba917d10864f22404c161237a23c449086d1162a4e2435f45d780c2175a389c7130fa300843af46b78bda134c10c867726b506ae3c581ab0fa1152e10c82a689871b24777433d9a162f0429e8692854f04e44044151854e045c1e48b8082730a9c08b8b8102720abc0a891a317520a949d68bd482a3130c5ea8b81172e0a9c08b8139177a1ed4532834d039a0f2482c8b8f06c20bec0108757067a0542261c1390f622f545eb854b17520a9494688df1076223c44c88bf0985152e09c8bd5054e2ef4095812d251a237c41d84c327224b640888bb504d253a49b544c3854e045c4558b80854f0a9c2618bd4854f2f5409c8bbd1012152c5da8569054e1d0c75882af0b722e04010876511ce22c435b8bc515ea2db496a81c1258217245eb84c108ea54ac44146b79bfa0a9a2a5d2b711b1130e5c782a7170204c45e2810107fa0834a1394ea854f2e045d48bd511660a9c5c7815528a208345c78b81027252ac56d81310d6e2f145da814507ba34c2153c139054a2e045ea8ba911662e5c5de94ab15b61cfc4b580210eca237c47388e911c2223c44c88b110be49a45da876b09c204fc3e083dd0d8e4e54153854b013a03e4011858b028a2f5c60184c291672e045ea8139175252ac56d82a511662e3c010876511be223c44c88bf82724e4408882a7176922ce5c08bd51752466c53248a98ed622a2455d355171d1ac687f93548513169414445e18b0e178208fc11f0d6116ee39585ba914717dc88d45358e8614d2450c05523ed227e2b5920a826f041c09b46038c064a22443c56b196516962d286b6818b24cc06246ef82fe32b20aec6ef02b9220e1af94d490d30204a4c48638852363a418c42921791ab6682943c889b113452a45bb8e4a3de22cac5ff0d5905de02a8594827329940bb8bd50a762ea4532883117ae218c09c85ba90c704845c0483181862ed45ea93a3170214ec5d4941514c920260bb8a648b8315c413f8281252105de56d8bd51702047443180210b822e5c0e18177177a15c43b285cb2a7e43b447486c7050208344048b6c82ef2f540bb88df224a1d7c9d18bd682ef2e5c56d8b8117aa200c41d830d06120bc4389875f03b223a41b0885f073e0aac418956b02ed17065ea8adb170221a45d488630b822f5c40888df100651dc0ab947f110304742b894848b832f5456d8b8110d22ea44318021268e16242e0947e90d32b6c5c092a517a9218e56d8411171d16ee2dd8bb490c31ce463d47c78e96473c1b1820d0f8d21263648a8e9027315c9c395248f8f51243e34811804244923fac92902d51fbe1528f151ac91f9e9678b2a8fbf223c44c82a68fa3018478546f98dda1d4c0d4459b9cf6418a1a3d41b16260d1c695948b19590d1e3b587691b4242fc6ea41d19a5a2f5a0dbd2cf273905066de914501de480459094ec818b160c55f40c38a7606dc0a0859b0f5e0314061946502a906de0e884f31506050449e80c5113e166c3d787ed10921be486781b7034634ec06680e50aea157495487d1172a0d1c5a38e23261a511a0e8c7d1018a21243a9893d03a24fd23e8c50b018a1f442fb875325524bc409947d18aea166c94980c5113e4a3c28592a9025e04cc021874309da511c062889f0df2166c3d787ed127a433c0db81a2818b2e5406247cf8c5a03e2062c59b0aea14fc062479f869a383a3cbc01114f919e633c800c8f231bcc4fc4215842a2fea3a2c055069a2b32396c2fb14311c168a490e705391bfe4c592cf02a91bf602788d28cbb308c316464585f6270a31dccc5174a31c4a148c148c732b9c5688af728d22c2231bc5fb0c61186e05e80bf0e090dee1bd83ba8be71d7461b45e784de53b22edc02b26d1171631b8fb48b231d04a26458d97b62dcc5b1821d171915f68bb8bc9187e084464e456f82fa38fa2adc17d1fd915263c1872906ad085610a8cea8a830a8c6c6809f13c114ce132876289b3169c74144cba2de28b2264ccd707fa24cc9f244c780822d2a21ccf231ace3c8220cc55b206d0dbe4708764852b4a0478c41ab86fa1ec4797417f852a10e40bf81ab2a9d05fe21c82950832329c3678741195e))) (q (ReplayFast.packedGroup 6 0x21d477383fd020650fc67b9319013241c42d884dd213d079629e8a950e862ac429d90b900a20d2c0f18b130b061b640c58969287e010476a418b888e3e620add1430545045601380250889023618686ee80d74bdc018403f807e001c17d82ff0eba13ac3a18393093d01462c187430eba00fc27581ff000e0136a72822a807f14f4028847500d60454120803f009a0bec028853b09d61d0c2c186d90c9a16e44d88a93006205240ad808d014207948d6415b85f60ddc958411580d6013417d80510eba13ac3a185830db21934549811516621bea08ac6d915261d748e4934b0df502363e182a2809b1b6402884750a2a2a4c03582fb000e1d742758743011a0a8c02682850df50236549874302b61e0c0358291041611f402680e1008200fc17d80510a761d7427587431d664b9c37d81490902028410281150316023429191690cd1062e17d8eb30cb6062a08ac1150849081632b8659064d056e2758051152600fc03582fb0a76001c17f874305423acc973878302b61ed497e838d1e5226ec70081490296253437b415b8576056c0c58663069a474c17680ef0f6a2e6c384418b8eba19a429584b91dc1056e32b865901961ed429b86f725fa32ac3f2816a81971d740a48c8106a60d0a035c0070d22014429d800705f60bfc3ae84eb0e86160c36c84750c9a16e40358eb321564d743048207040a0a8414e89350902062c38480cb064e1f0c1d4815a864f0d3477a88aa81973acc27587430a6a109c29580cb01920cb4a2d418b8db213ac3a1875d00a216e417f800705f63acc3048207053a08142c1818b0a56102c770418b8db2014423a85b909d61934035858305f6001c17f875d0e863acc304820705420a74240840b1735014636c800705f60bfc3ae84eb0e860fc419380190036542c30480510cc63b8421b834280a30c9c02482a305420994021805107e22a4c3ae93191396280c1b8818a864f2a4c00382fb05fe1d7427587430a323acc27b852f21aa00c430481050c96198c34193cd064e167a297c3f10eba0bec1a18eb31dc21d0c28b91cd0f0513de17d8eb307e21d0c01786010a2e1e0c2978ee10eba0bec27b452f85f63acc300802f0c5d0fc628c83f1029214bc097858300920a8c0a5814915260bec17f93db275e25340db43f1825a0fc44d5459f90c600321f8c0a10292001c17f84eb0e860a84a858af304d251ba18ac58327b500fe34a80078a7a00fc36b8a93000e05241f89432800f1b5c17d8eb3007e001c2fe84eb0b221d7418a851516fe13de31784b9a39a0d0a18ac53d007e1b5ca19403f85f63acc0038315007e37f218ac6210dae1d0c2c293e508162b8a01fc0070a7a1a241a682fb1d66188430f84eb0b221b5c3ae874311f2145c8e48343263a02dc065803f10620032003c53d0b061d0c3ae82fb09d6164400381491d661b5c25c851b062a2a4c1f844b98e860bec27585911d6617f42fd86d7196a12e466082db158112e63a1875d05f613ac2c8800702923acc2fe85fb0dae0bfc3498cb51982228c7a28445268a28ac30d85c489571e041158a92890b0ed43da436d8106214a17fc2fb006901ae020948900d500d636984eb1d663a5c3038605006a14ec29e82ff18ae4a9c588826d16562e4c9e2848300620db49764483802e014ca73928b02d50bfe02a8e970da61d74275874315260bfc3cf87ba8873231c3da42ff806a0b0e275864c8317062c00640359d6617e43038e970da61d74275874308720b0c29e853b0a2e0bfc3e18f37006a18bc19d42ff8c0a17e430386d3088a013c0218049025a0a840f1869105fd1116018958b025d0b0e275874329821eec09682c288733a5c3a184eb1d66145c3cf81490bf2181c369875d08720d0c91e862e88734724003432d9e6e0cb21b6c6d304da42fc42642ff869a4c9c0f98ef528690b0e36994c10a5e3cfc970812e850b14ec0a482ff0e861e7c1a6868b25624bb40df89290056180c9ae85b10f6907968f18c81037212ac08ad1e30586052417f801700561d7418780cb0172169c25e84b9095e167c0f2839506ee4a6c96c865f00aa150c13a907f00d62a54a53851512521a0c5c58d6d075e0034153811508720a1475582b9033e0db442787e91d5a3b020f2c59f095e12e405c81e523c6005c161806b069a2a740108f1a858714f48f1875d09ee052421a84450b6214fc224844b0586162417f834d03c64ac478d8361004221845418f98888b00b40a48017004a478c640875d09ee10d40dc8445019a299c161834c888b0b0c29f84450eba05248f18c8109ee10d40168017004a00ac2da86d90132120c1a68d5e890702dc0dc8485090516d616180f9124e005c0158025005a1d043968cf28587112449b882f23c60b0c0b48c80858714f43ae84f7029210d4224844b126e14fc15291e3190206e417f802b06ee4b6402a8343058609d493185b5112a41fc49d8d6d00424b4c6bf94210b262d6a49dcb4127f62b1249bc017005608ac493c02d002e009401587410c4233ca3cfc14905fe00ac3ae879f2651218654c8a2f16251a2e27b82ff0cc62cc2301c6d905464ae404c8a4c881b1d045fe937882eb0d7c20683830f62180c0ba8145209e1d5c8ae8f4925b110363018175209e05143ab834d071a52e420686d7047e056a28ec7490ebe237c472883b118243241834175871a) (q (ReplayFast.packedGroup 6 0x27f43ae83f081bb01cc1b78273006204141b8839500ee01d47b28f630d76542c1a540a385e61c741b78073065a03740518f4d020a24840188da7053e0fc206ec36f00e601dc03d80791f8647e4082892081470dbc039846508fa05141f8829f006204ac08280a321d202dc06e43f1886e28ea196c2f30e3a160c51d807302020cb41f8847d20620a7c21bc13113810fc603d80791fce0c147d2432d80ea01e47b5830500090a7e51d802106de01cc01589130c0e082c43e823114521b6c14f41f1841e0dc41cb883b072a0c2408b810101f1060e039836f04e600c423e81f104e21b443a1835302c2042c911818307e22ee4196872b28a50cb605c836f0e6e1af499f870283e30dc403b807b1f8a4ee41a9816103e20cb21f8c371072a0d2a1b9c73505e20c2408b85b90c9a3512107c371072e23a442f883b06de01cc13691bd041e0dbc85f837106e609b4106830d060e045c17892a724c22e4c1b0839b03824b543fa43738cea08341b9830c872f237481c836f00e60e5c1f890bf086e06ac4f5443794760fc4098802111ba40e41cb88e910be27a44c98899107628ec03b807b088a08341838c5b0e3e1dcc2a843f191ba40e41cb88e910be226441d880306de28ec03b807b00ea01e4937843708e2083421c89ff07e23d6c186826d0262250c08b94ed01424dec96a905d1ef911c603d8077113249bc21c89ff088b0dbc51d83712a1a04c221cd0bf06dd10de1cb836f00e606aa1cbc39708150dfe106882906e201d403c828786fe0a1a205c82906e201d4512840b12ea4ddc4af440b944a20a41b8807500f2102c50e937712a9102e4b7807b00ee2264937897910060dbc03a8f5b0b4a24e21cbc899100628ec03b807b00ea102c414837100ea01e41cb89931762257a1cbc36f113201dc03d926f072e231c5024397948201ec03b889924de28ec1b7902f14090dbe1cb8a3b062228c492e836f11950e5e518839714760dc41ca8155086e232c4708811148110de51d8371072a05541cb8437145201dc03d8a251482204446f889905f622f42798a0524de2a544f9443780f601e48df8a40872f28ec1b8839502aa0e345128445145210dc46f88c9113220a44018a3b06e20e540aa8a31135a0e5c21c85f5130e43ec4f1806114f5111621b88df144a28ec1b8839502aa111497e8a3b06e20e540aa82fb117a137c44c807700f611c42c485570aa62812242c269192111c651d8371072a055417d88bd00e62264401880f08e2008c1fd8c91087111c653d8370888b28ec1b88395071a055221cca3b06e20e540aa807700f601d44f989ad24de3d6c5028de7129510de51d842786221d92212d4490ec9103e8a48b8686470c8caaf43f987f200321b8c40f1476274411d8371054e27143a5875f144a28ec342942707ea0032207ca3b0c520dc64e888df11920dc42074423938252044ce440f947628942188f9686e3237c44c883b1052200c1b88a3b135a2714207898728520542207c07700ea52049aa820d022e0184080894b1eb627ca1b8c74100e6015417d92d906ee26b45188397130e09a41b8820d0446103c4a58c8b1945103e03b80751eb60c344f98373822e03121b8c07300ee01ec0308e9f24c6285c520837306e10e5e03a80790d960e5c14543f180ee01ec1f8440b92de25d47ad926f12720a244bc43f1932649bc4cc439784220a9a1bfc2d5054d0de6179807500f20b54108840e86e33a8c502432da0323f4c1cb901081bb01cc066807700f23d3406e8ec4864f4a9c136830306b60e443c843158b2a0efa0e6c1cd25810b662c386d12952124c04e836c8587182c14282bb84ee03e2142c23b00424c0437741e186f207841dd42078e86150a102c37f248d062e0408083017a02fca5240039f263e647ea8fd71ece3ef40018fd2830316140c0818b014206520c5c5190a7606042c2853d0db2470cabb8187814242c43ee4181830201fc0c5812d02561904014805113ea01fc096812b0c821d64603816502be3514211853b0a3213d20c0c18b0a7a4e3c10281810a7a0a1400641818a7607940c58181030e1614014853d040e4dec9ae835309090a1629e82050d260794788420781de1b6485842058a32062a0f2c0510691062e0c5807f0b0a13ac3a181610db249fc05092d505b248540ad418b80fe16e429d858509d61b640508b7112b6056a08ac34b03c63f64589801114a500a601486d3022a1ec4a4d8a70822b00a4136890d0da614ec3aa853d00a213ac3a18583244610e422d91bd03fe539458a93c5266a2eec3cd931904da4f5c953835b06060e440a6402980a21d54014936702a900a6014850b005214ec29e811503164f0c68186d901424d843ee83ed08e1062e51e802903161d54275874325aa470c9bd895902563cfc1f68632831700a42c2853b0a7a062c07786d901424b5428c90b0831700a496a85190fb9045601485850e8626c2014c0290eaa01449b3402980a20d2c01481150a7a2f4403f853b03c62c4c6a281e5020a062a0f2c74309d650e48378ee71649045629d853d09d6005c00d85830db20ffc04f849329ca25348584029a17200a408a86d90629045616180298a7601441a5802903ca2f446a2402983c600a403e81151f2625420f2c74309d650e485c853b1626078c028834b0a7a07945e88b250b061b6429d87550a7a) (ReplayFast.packedGroup 6 0x5e06d849b002d0c9685d871f12210c1632e913c85d72bb44e48c1685b7088429c42b78afe0b6a14fc62911be008439c887910aa1dac6d1422998f215ac6d1418f87d64db20b9c773073e0e64146819f0b5905aea738c72828f1ec43aa8d8721e60df42e380231ac216cc037c16b296201ba017c02f07ad04f6017880a821f00bc25340ab805e02aa086c02f24cd040e017813c81e300bc11440e7805e4eea057c02f0fc5015e01780ae804b00bc8854017805e1f82005c02f0f71000e293853d021a043c0a481470b22042c081802d004a14fc00184b707b24c5c62e916f0efe388c1e392fb2b09000e00184290a56042c0058fc7203e408c4d990268017043c08684551bea191a001c10d021e05240a38591004a00ac00582c100061bdc8b780cd096e14f4896831128424f1c0a38025019a2b1400b906722c635fc49492d3045e3ba42c98adc8007002c338810d021e14ac0a481470eb216440858103004a00ac05c80e701c203ac07884570a7e3e4c0c7866b0a4e14f41ee85ff07b24aec001831116ae2cf45898aa5169e153c6c8817c801719c4214810d021e14ac0a487590b2218d4081802b00ae03c4000866b0bfe0c440b98faf1f5a3e9c24c841304a6002a0b9c671158a05cc4ca853d175604845c141738ce2042c0818017005641a48c88173031e2b74115901480af04340878147020600948b7831100ae0adc9b18e2280af19c40a3802522de0c4437b86db002e419c14f89950a7e149c02b8bbe853f05240e0810b002e41a44ca853f0a4e2e445ec8bbf262a1d3c3888bb6851701442a142879216105a0bacdf71a2504066d18da1020200340ba823b1b26320c3d880b31ec207c2107d4ab1ab905d664180210f7a01546cd8bb502ea14046c941f19aba52ac59d4101820207c4030800d140e4f8c1fa81ab192605543ab838d05f62fc432241f182021c246418d93140e04c40108b1105f64bf43de8d431b3609a413286c903e22d0c1074101850e364c080827c850f1d0436a8c83001a281c9f183f51b2e509c3a4875f11be20ec14384d71c06008c2fc8b33085a023c175820d059e0c1c06682f104110a1e6418b3b295614f46ae427fa8a2335213ecc83184e4c046c94251a9d6335211ccb392956356a107cd4304ca09a497e82fb071a564436c81f10b961c341ee92c5022e083c2c190310b724b2a107cb9f29562b4a03bc37d00ee24343ed41f1841205843b141ad8f7a044449f418382423be2080c021026103b613d827f1fc9033e067827d04fe393a067ce3b04f638f2056cc51103a09f47f440a3950600841e3400581da033c8c88005231a45fc3bc815b2431001636c91e5232202b41719067008600640de80a301da0a9c2148277000a41944068520800b3ec47cc8f9f1f5600147d7923f04a2183c90f80d10c6a000424b87d71f5a222c74890df1f6503b68c88a270d1202b65e182a281470b8c8c681bd27bd01ee3478ea50d2501e61be87ab001e453203bc37d0f623af41368a1f1d5e02541ad81b90de501ce33b92cc806b1f7c5d088ad24f100be51d802f11be18a401a89571476054401ac035148228ec1b8802f11be27143a5875f0d0a1a041b7908d145217fc48088590d2e50441ea86db14363a8435f8973081e25f201ac36f06e228ec01788df211a28a4486817f130e0de44e2402f814600bc1b78a3b00e6083403b80791622204417d803513f501e6039820d01460dbc1b8839500eb116c272407380ea01ec051883b06de0dc41ca8a3b00e625fc008842280eb01ec1b780a304da0dc41ca807500f202841a58f7c80f7028c017883b06de28ec58888110fa252fc4da407780f601dc44c926f014600bc1b78371072a28ec21c80ad141a204427240ad8146116c1b740a3805e28ec05180ed015a102c1bf842481db28ec10680ed289200bc3b240ed8816028e05180ed130e26b410e8a2481db028c414807500f202b414586cd1449028e414836f0bf2369c10680a2815b00bc41d8a3b12de5204183871312e1028e1b8807500f20a1c4c3402f935a083c1cb802f01460ff411340a3872e20ec1b8802f041a0c3408b83070e3e083c414807500f2273c05180ad12f22e8c4b040ad913220a403b807b00ea01e42a887730ada0a2c49c40a38b06146c27887310b720dbc368874306e20e540399053044e132406e903110fa02b4051938c81bb160c3a1804b125a28fc0768ea7089e42c2051c36f011e1b441b8839500e621f40568799259e07143da408f8da211941f986bc805f0e5c2c1836f0da2083c1b8874310760e540178019002e0ffc0a28dbb014611ac047905305b204b404e8b0b1d4e06b2047c899105201dc03d807500f2023a051c58310760ffc6dd836f0da22264414807700f601d403c8239204201244e7808f814628744bc808f1271028e03b807b13fe2514047c56d0aa100be039883b072e0dcc1b78743011e00bc01684ef08d218141f683db0a522692047c07310760e5c51d83730b06083c44c88b706de1a5c03b807b00ea07c438e871f05e6028c13989f701ba040481883f107ba00841928183000a0c1430b8f731ebe27fc35c83530aa63dd40478f6e8307160c039836f014609cc81889f700ee01ec0c1847d1f2a0c147df40dd80e60dbc051827300620bcc03b807b0256041406e910f1d961d0c1b786bb1b4e))))) (q (q (q (ReplayFast.packedGroup 6 0x3864722805b006e034421c86e51bb510e615c88f683730f9403981dd1cca0e849b787230e521ddc6c881b924c20aca0eec74103b90f963a0923f07870d3473242b385ca2c7473b407380e60f0c99e843907ca1c943a180c10efe1ddc19788df111e35dc29f800d056657446cb43e58e8635dc09886290e8603043bf87250eee1df46e98db107ca0acc6cb443987861d046df43c38e8248fc3928743018201cc3be8c2503d60f0c7848e77264e393431f8e6f25921d0c0608f091cee18fc73784411c150f163a08e6687871d043a180c108721d24392877d00e6309434b82c71ce21af424a8d1d097639cc73783c5088a1d7c43588df10f6223c22f83c3027e35ba222ce6f1ce63e3c0dd84291c163ce473644398e4a1d0c06080730efa30940f584390e86519c46f86730dde22942228c18887319cc3a180c1298619cc3be87250e86030461281eb087211161478e450a961bba21cc6730e4a1d243a180c10efe1ddc37788a50566309c21bd41514e501ce3a180c10e820c441728e7700e63e44722843708722aa431488df116e23242228ca7043245aa222c5ed04be1dfc3be86dd0d921aa46db8caf08b20f7410e84910522312a21ccdc30dba372a21bc7411b7e0c447c88e4504be1dfc3be8aa90c52237c45b88c9179636dc92983dd08b2066c24840738e86030418882e51cee41e46ef936f1ca201cc6e687411b7e1d0c0609079155218a446f8439086e1bba21cc69b06221a84554862911be22dc30a820d1b6e0f74464882d0a0910de3088b5280e70c44728874301821d0421b86dd0d36372c6578aa90c52237c45b8073054d10de1888ddf0e82329c6e18aa90c52237c3088b550872111421b93af1b3615ac3ef8504888b53b455444398e522e4a21bd5091c1510960be8e1e88470d246fa441784ce30948b240358b1600d207dc3c7222d03c643c87751202040a04dc18b0355021e39d8775108621e448088470e9a17b4043941126aa0d8c5f091190a1203ec37386e5029e03c204ac09501362cac17d92cf254e47fc0b08920882313842c58c6b027d103e15292f888171a4c2644405991e1fbc59f43f386c217ca1c3d4eb070e0fc64e48b0e860b1b3c2fc945f0d260c120ebd3a70e1e075a060c0c1002a08b41f5c133069a078c18f940087b7020404191f8876f161c04b957703250276180924e80ff02742c386d102be01fc029892d1d1e1244abb88350de63e8c1c795110b410e4e2c386d102c201fc404827306aa0f1c01842cf80fe058449087410d9e18c440483ef04e60d4c651422d876e03041c98397002a1d5407c82e70e8250241ed884b059e1c1c75883eb02c2057c1f8880904e60d4c89e822c87e3161c36785e108022a9c04e87c91d1e119435693be87d70e5c383801501f20f6c1f58625154d0fae00a80f9072e212ca0485f90e8247144898ea50dea385a1edc6cf281217e43a089070cba304c89e880906b90e4e1cb80150da62614136890d064e0a843478bf5068a4834560839312523c6c022880900d50c9e03e809501360c9c0b0815f0f210ede1db8015162203e41db8d4301823e8c1eac6cf0bf21d046a1827325fa058417d820906be1d542c38c0b1f72023c06680972aee3292161cc19058635ba1dbc0c1004600541db836f1f110ede06082a50c52237c4479297076e008418d8efa876f1dac38b8769207a3f6ca698aaa86371bbc5a094b7277903063de83b706360f543d78581072e030400a890d16fe0d2c4ae43d58f5e16041cb890d16fe0f6a18dc3b70f7a0c6c1f580c3072e0f5413e43eb81861e1408083970cfe0f546c9431ba3fa0d843de839729ea0edc00a93a302fe0fac6848cc91aee0bcc29f86791e762a8c18d81d887d705fc9d1839729ea1dac2b583d5282a0f6c888876087b714fc0f943d58e821b3ca6443b78f7a00541cb8011269a53d429f868d03e604cc1a594de872f00540aa4387a9d633221c2c58101810e0e31e876d0d6d0bbe014814683971dac1774027844e156a00ac0150eaa4d9a00ac027002a1ec43ab838305f6072c1b78f1e85d71bbc1bf821105d506b64e4813f167503d660c89c915dd01e615293b080df03d40784027802a1d5446a8741035a0d2200ac06f00f2009c00a8022852b0a941cb4015802a01bc1a4855883af42642e141b98f5212f43d34079906e01ba013c01500de24940ed8027037201e450985a31b22453203cc06f002a06e40ed89250f62173c03c41b9870e16ba013c06f002a06e4013908483731ec41c391531209009e3d881db07aa24940d18a130f461e741db40158f7a01bc0dc838503ae009c00a84ab26c9075e1c2806f268e0a540e9896303ae2b5c6a0937a852b0e14037896307064a843d8920f07aa0a521c2c11100dd06e603780df83020442037c5c70f620df406f83db0ea60e148dd87a70dda43cc0dc806e87b7037c3d885f1028e10c4911923f07b1037e6c385b106fa56442d98d910f620eec2e387551ac23e6c06f85dd11aa1fd460443d9969a05fc4e48d6e87af532c20243d58582536a1e8c23b02fe08f45a6841115750f1e1e8901c872f0c44a1b437f8d965244ab743798dde5144a25437385e2246a0e7c1cf1d25040ea088e8909520d8c179885f10861f2c1cc839b2902425c06b81a102050dc63b591f086df0b6c2fb82fb23d20cb63a08dc519cd) (q (ReplayFast.packedGroup 6 0x112c00480e50366079c99e8e771c6a396c7398e6f1cda399402c82ad01b612640dd83a3220e00947354009806e529c3a0923f006e000c73b8e351cb639cc7378e6d1c720ab424e805901b606ec0ce800880d300dca5380030efa1ddc007877f0e821d0c00681f31cee38d472d8e731cde0ab424e842b1cda34f4034928f1c7211840a7806e81a303a42e79210819f05f400740a38a4601ce00791e5001e1d04039814d001e1dfc3bb87430146150cade85e8814700dc0078741088207747374073880e1e8201bc03700a7003c3bf877d08a2112c8c88492806f014c01b800f00061dfc3a087430efa1a2402084c705462a0c06a842480a756f40074037801e00dc072877f0efa014c8c881bd08a2124a029c00f2b7a00de3a180c10db6028c2c4805300e6188c01b8a5c80e701cc010834880a7014c007877f0efa3462029c0a30b1201cc36d800f0e86115423c8053006e04ca029c7770efa1d0c060877f0e82014c23040a3814600de3a1800f0efe00da051c00f01a2114406a80d1019e003c001877f0eee1df422084550f4204ec0518e211c3638b47158e2908c216f40ef8021191e3aec66f40a38e821d0c0518f2d1aca429c64740d58e8604ca068c207019f003c3bf877723ca17a2039c00f00e6033c2208e650006394c00787410e4a1c8c91f82a70cd609548d08e3e819f115400740738e821a543a080d480bf234c661405385d2372a007c2a700a60344039800f00be033c7028def1bea37c415480db0e82089c13b863526160d241ca830f10ee206441982dc819f014c001874100e603440078e591c9e392472981891cb61a5406784491ca9033e31a80030842395c190887121ea0d24187887680a7000c6f9800f019e44fc15381fb2472014c0198741044e09dc06880731c0a37bc6f08dfb0312487c70587d716ea1a544458dff08522a343278e0c819f01cc153805f819e017c6f640d18e820342039c74100e60346347923f1c1501ce03980d081b31bbc153821729ed01ce03986551c15034606780730c6a003c3a08e0b0ca21a5470684491c0a10a46ff8dfb0642441c4428a8c819f000c6f94025834e0092039c0031be6003c3bf87410efa0a9c12a8ded230623cc8c2400f81b21d0434180d90fee01cc001877d0876003c0df824309620b2c06782a3053a038c06880cc819f10ec00781bf021e036433887250e461ca439380cf0b7e4f4c971825322921d040bb80f884a710ec0078243059603643fb867100e6000c39287770efa178c26d837b0f9d03463938a012291033e21d800f04860b2c25886db00e61df406891e104a611dc067425381b21dfc3a087770efa31243708aaf06c21522068c0730e821d0c06080d0819f000c0678e151c2209e4709424388760364338874103bb1c9439181dc837f10ec06c86710e821c9439181bf03bb199491f41bf8876003c16581be801f036433887410e4a1c8c00741bf81b206fc25787f70e52282c62280030eee0eec06c87f70ce201cc392877d019a038c15187ce837f1fdc0df82cd1a9d06e63a185e30a85062600182531be5043e99e80d880e737d406c8073021e19c43a087250e4606246f2410f8fee19c400187410e4a1c8c3bb8743247e028ca53866b021e12c48818243069a53ec48280cc831348f4335933c80e703649a08072821f1c9439194a7137e19aa06cc073089e382a039d39b1c161d043414047801a1dfc3a087430efa39cc705842b1cda34f440d804717ed00de8c88b4a801f19ac91f400990e602ba001c00f0e4601cc01b8725000614ac335400380060024394800f0e46036419d83ad00e600dc31a87410a56149c9028e091bde37ac6ff8df9094a016c15a86950852113c2098e0510e6043206cc073001e000c01b87250e460e846fa852b240a19aa039c00f0012000c01b87230e520cfc1d09336801f002400180370e52003c3288655031201cc9028df5074200dc90286350e8237a46f58e0d1bfe37e40ce82b90d2a10a4224844f1bf6381406c810e8313003c3a0869500120cd4001832b006e003c32a8e610ca239a472f830f072a18d421494ef10de21440c485271cc505f63a0814d88aa1a52039c3ad074e4ac2007c0090462000c168800f075a0cac0398e391c6a053456282a70c522394410825a829b1dfc3bb877d029e382c81f846080e700240078021065600dc3a087250d06108481a87a1097a01cc1138e8d01a305f46f640738fee000c3948c451b21003e01b800900061dfc3a087250eee1d0c3be8e650fee008403982e325a61a0c6bf9035158a048447e8133070212b4007822e80e71d04113856e801300dc392800908463ae422a90f080131d0434a86830d39000e06887430006077415980c119f1000e06881b90efa45141a280370e821c943918727057e48048c48009117601cc74290f12212000c0a642b381a206e43be8345006e1ddc72f81dd0fda35f48c4800900020c4c2938e3283bb03440dc8dbd006e1ca4930877f0e821c943bb877d0a9245248ac88ba837345141a287410e86089c71f817d15d21634060858f0afa0d8c72f40d18e461ca406882bf057a30da068c7bf261501ce3a086950d060f0a01bc7410d1e1d0491f83e51cca0eb471c83a11cd6067c0398dd10e4a1ddc3be81dd04ee0b840dc80c925020acc2ef81eb1cee4c9c0cd83c51c9a) (ReplayFast.packedGroup 6 0x1d9c09388df1076038c0b688e910be237481c810d151224ac9cb8a9f14de2a44744948107322abc8a581a105020b5c16984a9111204f2086c0c1024e23a442f88dd108a237c41d815501d234246618be126ea053c9aa40e98182049c46f883b0306502c2d28cd081cb030408740d781ca03a4086823b002a035c087cced157a466c6b940d78476005409388df1076038c3b3874701ae2a2454f83c9022e4444a8d82a50ad6076c9fa801081af1d1c0878011282a035a087c23b002a049c46f883b01c604e40ed810f198648ac1e4410f8242043a071ca7d01c64d5457d93ac8273005411d812711be0a940c182c2821b14ec11e800d0476039409c8011027636a4179874b002a08ec09388dd108a0c7447388b12072237c44c88e10e720dc46e580578ad2162c69389491a1a4b041b5836921de1314086805710fe44048d38ea30a9a1a64273845c8277005411d8127201e0f24008823b2a3a336c6e7858b0e3e0bc453c41398a7603a446c83d0824f4a345ef41159ade22345a6405f961a330c02f90b4821f0f2411e41018b4a0042074c0e907a103c60b2801081d3039c0c0854281cf1ecc03740e584763262071cc6f26aa330a06bc23b1add01663b3873f00b1028e04a86868127084416a873f1e0240b2008c0930022018406b409381ae36840088093030208b2049c01101ae3684051809302aa18a446f88c9116e0c446d187471b3621246c940d79906024c0088023184e004406b82110271035e6d080a30126055431488df1076344c613830d0b6e571c39c957510f223a442f8829002205b429d8d5d0242049c0ba81728127035c04980a31b42344c1538cd501c605d407287c7190503960088da3020208b434287f91905038e4c2801081af024c6d081311b25024e06b8d930022261404980a31a25024e6d080110b0e028c07c940902ea18a4474885f07320d841cf81c105f60d641ab816104e603f404940d781ae0a9c10c8c8281af320c06b80a30c1603e46d0862911be19b408b80a3002250ec3698d970bfe02548ec8417226a098a06bc0110146182c07c8da10c52237c45b80210bda185c1ee80a10fba05048ec40a381ae368421880a31b42035c11d862911be232445b8021002a368c3a380111092366a051cda101ae08ec30580151b46028c64140d7990636846c980e301ae2ccc106805504fd035e6c980d7184e00440718da11906003409c805504221a1412840e39906368400a8da30622449446f883b1b26035c0088c2702720354a148cd481af018400840d586ee008c20f91a51e8e0bec96c9477289e066c0b0853b0f19034617d92cf06ae0d64138815f0199033e2678b84815f074ca06401180223682043c3e100190046641801103e101a630580f880cf0a6422d826d0d0e1394a769188802314ec0084059810e03c2008c06719aa01a40088b3b1b42011c0bf80592956509c34283f91ab901a60338cd502a23682033cda100ce03040288067018218a447388b111be004401087391686344c6c48c27167609f436f81c90b8617246cd85890982075c700891f213d019e010806704fa000c00887b5167601a414f86c70f0605fc2c1820e80d3000c2b38b8a80cf2cec03380110f6a1bbca55935d1ab9019e6418da31676083c6c487670c52237c39c9431183e55d2008c0671b121ecc64180690022368400a8da3168e028a055c1fb180631a2051cc27115e364a039c6d524a101be001904480cf004402a806680d301bc008805100d101be0bf8da080cf36840bf85b71b420054008806716860a7a033c5b70ee6019a034c1f11b41019e008875d1b4218a446f8803002a368c3b382fb06ee51dc94d815727ae0d0c979955f00a20dbc11c84c31229007e3aa88d48023007c6d080111b25007e6d08c8319aa2cec02c801f289101663fc820e8057181c01582730602027416f9456808f0c3c0088d25061e019c31a80590182011c29d853d0d1a045202cc30f002201646e5406780b2019c3c7830f02aa1b440338671061e05543338bf480cf019c187815529d60834034845b01f101a6187874b00221d7c46f883b00b22d449ab8abc80cf1d2c18780110ebe23a442f805902aa019c64e8c9507320e7c1b0892f15f9019e1878059002232740608b7d05aa00a45f2405980d20c3c0aa801100b2019c91f8a2d187101a61b1926a80cf1b8c42d88e12065016602c8363061e05543a5875f11a23b3446e88e9108a217c1cc82ad09520d8c34b93750342035c3748857114e02bc073805b062d0166033830f00220d8c31a874b247e05445108b4d0ebe2344766823311ba1b940ec88450342070c05589a3062e1fa402c40678c6a1d2c91f8c9680b30be4745405391be23a441d885f061a05bc89b40478c6a2fd201bc0030db252b43c1857f0809009600182fb0eae350c2428736801f17e49f285fb0bfa100c409400980060e3436a82fb1a8653246058359227a01fc01140038e82000c02986948007000c004800f0896114400780670efe1df42494009800600dc007877f0e821ddc3a1877d008214aca5381f31cde1a240238f51037211840cb8520800701cc01b800f0e82028c06794a701a201a421480090b6e174c91f8037000639dc71a8e5b1ce639bc71c8059033a0ab426680db0932222c0574009819e028c01b94a7001e01cc00180d100d2))) (q (ReplayFast.packedGroup 6 0x9ae1358d9f013e08aa145c5831a0a40c2033c0690516019a189c06900a204c2145c06901ce056c145813083cf2e9c3088ad882b714f40bf81310c5223a442f88df111e01a436c83130b0e02849b282fb02b6045c336820d280624d44ac8265036e4f348e1838b14720c5c37586ad08c60f744438010836f161c0b088b482b70bec29e858726ca028431488e910be237c44c86d925aa065495b815702be00440ad80eb029e0c5c0db81e724de13444a0415b82be058405086d926f6056c299431783820b440a7839f1a110c4e29e852102fe04c431488df0a9619b2135c26b0d450a162b487de8477160ca944069850a01a411d862911be22dc01082171c0e0154621430f8aba0042142c28500d108b63149170819f1b448f482fb0b02071406884d1019e119411642f989fa03042a2856b053d0ba6096928a85c703046e5410399ca325469081031b8106c60d88a3919e90b4e9ee8b02859f12ec95940638ece018c34f927685970a0c6cc929085071dcc1419393100a201c856885d061a17041cf42c982c209b418a83bf0d82091c2ff911c85870c9c34342bf80fe095215ec6d92346160c8f482fb0142039400182bb87fe2cd215ac179047f01446b74179847e0bec003817908520ad46b293e31aee17d46bf83110c5203043a488df11ca23746c090791192230481c88d10c8625241b0914f13b60d5a15ac36f000e35dc17d8d7f062218a406088df1b0241e446488d106c20d5c793825f08b246fa0bcc23f000e0bec15a8d0906de35dc6bf83110c52030446f88dd1b0241e440188c92072234496f806106c21dcc59793cd02ae2a8c2908178857304cc2908f86856b001c0738542856753b487b42218dae0bec110423f9b86001c6bd4221844209a43c992d9047d0ab65f481251831096610c867704b1030e06180108007000c1e342a98006554a140c003072509fe0018a5884fb000c1c242618006269212dc0030b350956001880884a7000c6794251800618aa127c0031771090e001849e8473000ca35423580061eea116c0030ffd085600191b0841f000c5bb42078006296a0ffc003299107f600191c883f7000c4c041f18006380a0f6c00319cd077e0018f3e83bb000c47841d980063ac20ebc003171506fe0018f36814f000c05341bd80063ee20ddc0031c2d06e600192168367000c98941ad800652b20d3c0031d8d06860018a6c833b000c642419b800630ba0cbc0031861062600189fc8307000c990417d800634ca0bac00320a505ce0018ea682df000c3e14163800649420a8c00325cd053e0019214829b000c8404143800607fa0a0c0030b9904f600185d48277000c3c1413980061cda08dce9321960852080c16706b103ee00187b50f0503d66298db881cb000c17d80230f0602843da8757252e03ea06ec6d323d22cac13687e714124822062c05700e608342a186ef26b25144a228cc902422a2a039c0570d1201cc02b804707fa509c0628875235e14441a485910d263c6a062c00307fa3d3c2fc869301ba32d491980c481bb0ff429d80e481af000c9a482250d2607f45ff4073808e102c023805707fa24cc26480610daa300c86d80dd2395015e02b804701ae0184011800302aa161c039405782360044023814507ba17e46d394490286332407a8047289217e46d3800d028a0f7408d8011028604e447388b111ba40e446f889901ae040409d8d65081e1bbc4f78057131d04ee3a386d50bf250646d381450b0e51243538d0928220d8c36d81d91cfa070423e82cf032503d602394490bf2369c0a283dd023600440a180f48273030489294f30ebd046e2d280d682031dac08040f58182360206bc0472892035c2fc8da70dde046c06088b90ebe237481c88df111e20ec2fc8da7018205141ee9409289204e45978b5d035a175c07a9429054d04e6a2482f3107617e46d380c1281227245d495690f16306208dc3f11991035e0238c2d01ad043e02483331a6d00ee1cb8cf10ebe239446088df11921bbc0d789c916aa2c3c5a98b5d128e0bcca75898f0bea08d436e8a330ca600ec08d90b30c8607b427184e100163bec0b188250d96098435540d7821e4e84023810f0daa50cc1ee9449072e1bd420080d70eca237c447813f002215e409c82a51852141c26f80470bee0dd209cd4490eca237c41d8155056e0a9c377942901e9043e1538cc90006011ca24800d072e1bd436a94330802035c08787690e961d7c47388b111ba40e446f8899107624240aa86ef1b0227bc17994290612306415b844d1aca103c02b80110af236bc79b91c90e0a2ab2087cca71af6512409c40d7872e011ca24869319e24f842f580d7194e1d7c47288c1021e04e64e48b54821f331c5d38d7520f2406a06bc0470d264f842f5873101ae011c0aa82b70a85035ea2483970dde03d43b48cf10ebe237c41d810d0e7221e406b8b2f21662c3a06bc63911ba40e446f88c9107615cc06b863b0592298a086c37f14ad03a62bc801081cb1bf451140d799f61b2c42a85731991011e098802f99d2039406b8047005e060461d40e581ae0aea071c00329ca4702017c0d702fe030409388dd108a237c41d815501c603940868277005e03a466191671a1100be09388e910be2374422903911be20ec544892b272e2a44744948106321b8c154824f005d043606080e50e8e) (q (ReplayFast.packedGroup 6 0x12fc8879338811b148431488df1076083404640ff802601141e540a580da0114009802305f608845f88b5880db0094022815500261ed403686d7014a03fc00382a481ff0a7c2bc813a814b01b40228013004a1bbc3da81550c52019c1b782b505f613f405281d901fe47cc5ae40ff8ee652dc3da81550c52237481c8ab529562d4c9439539002102966eb94ab16aa358c00880a5176501b6022806d0dde03fc64f94ab00462bbc3658b5481ff01b46078045040203fc0aa862911ce22c40b28011039a0cda036c31101fe215402282a50ace0554036801281ff01140aa862911be20ec0128013054e1ce466c811510f2159c152806da94614f41fe886d08ea1d7427590db1806077a022c57f00261b5414a80130daa05e41fa843d010a15fc68280ff09ae1354781806d008a0094153862911be20a4377819705a207448d28a13096a08120cbccd9189608441464179802603fc0bc82892b6905e600980ff0a760094022806d19b215fc36a8311054e03140bc886d0dea0f740f38163032d079e9988c7f0539065e31488df111e004414f813f04520c2460e41798c5223a442f801301fe14ec012804500da336436a82a72692436c60182251dce2bac0fc8197002207ec2f982f906c23074ad38d0881ff14ec012804500da3364153873901fe109c46f883b10f2045638c8769188e55a477240ff862203fc46f86290ebe1d2c57f40ff8ede33645ae92551b0101b60098115004a0114030831116ba1bbc4e48d80808b05e40f380ff008a00440aa853b00da15ac17c85310ddd01b61888c9f1af22152022c0ff008a004c29f886d08021bd419e817903ce0b9c0aa82a700da0d340998285155a3a7430e86930482245c12940458026011430f81e702aa0bec0cd4045856601140f3831104790ace0f3815502f2004c9a490db18060a765758ee70335079e00981e70ace1b540b141e782f203fc009831102fe2154298833d0dfa21d20bcc013056e0554009806702f205fc07f82fb06220dbc1108bf103ce2d545a986dd07e6234207fc53f002605b4030817f01fe004429d86d50b020c4489288df111e0a9c14e816305660aec17183098c923422171c311224a239441082f9181e0b5616a825c85770044030853b0e8e10dc60c42b3854e08341088c19299e21b214ec581052b058c0aa423f8a7a01ca07fc0130622449446f883b054e1b5411f815503f603fc5779429161d08fe29f8575002608fc37a886d08020a1430e9331032d0a1600986d50aea18b448487310e5633f44dc8cb8847f13cc2ba80130daa34641068311224a237c41d823f06e622f211fc57506221a4c0b1823d869a3c6a0b2c013022a14f4039875d18560cf208ac53d000e01ca009c1150026019c5a64115850a08fc0b28115004a14f411e8046850b0454188823f2a92215211fc57102ca019c29d8da8847b18a4470806724b61ce428787c082cb0c440338165047a08fc42a82e2847f004c0338573169908f60338d6e82cb552408ac11502ca019c17141e7862227220b2c06700a214f401741158026019c5a6811529561bba08ac01300ce08fc033802f0622449446f8ce90dde019c41d853d0229004e188806703ce0a7489288df1132004c0b2823d28ee4e440ab80111b52151c15a423d83ce0354009416581ce0352009c29d03ce0c44033802f02ca13541a48a130026107a0b2c067005e009492d81650a7a0a520b2c0671b86019c188829d224a239446081e7004a0a9c14280110af630a411e8a771b7e05944d082b309b2262a159c1650772264438d83fb06b61ccc784824511750a160338da900ce00bc188829d224a237c033828524f50a7601280671b95079e07c81e70022055431488df00ce0ad42b587de83cf055431488e910be019c69282fb132205941b09423238500960608025002a00a407c40258182009419e83970eae21d4027802909d60aa2012c3970182005417d838d06be0d640b08c11004a0d34461418781822c44039415b8af605944f64151a84e0fd43e24141918a004203dc07b27c104c68ec90c116550026004847a80d305441274067862601a4098806702b6003431488df00420304305873906364e0c38588788203160c0a0895880d304c403480510201050636c813b126a09a40a087dd02e603bc0c3414187da0aea080c14102fe04c4010877318b608342b3806702b6003431488e910be237c447883b116e01a436c810107ba184c38e8309022e0a740f392b725aa0044ae8831683cf04c431488df00ce05fc0a094710ede079a14ec2a50ace01a400686d90c1625641eb82a3232e0c6423384f9013209949b88ad4820301a4152814102fe04c4010877318b6083417d91e900ce056c006862911be223c36c829d04d2099415989590546027c04c831908863d5c56a86ff02010c6600895d1117d0ace03486d9052205cc0f4429d8db2159c1528163056505060bf813100421dcc62d820d28e2159c17d806902b6003431488e910be237c46488b70db236dc75b83dd06260a940b18d0902820d5c860829c8283159c15287730bde20b436c91e904be09a4132925308b2464c24881410346027c2b28ad084d70bec6a192d929da2e4c0d187b480cf05fc098862911be0084034860b00ce083433693e7022e0f74494826b00d20bec588843104da53b45c989971a35) (ReplayFast.packedGroup 6 0x223c00080a90a8a20ec0178b33041a002429e8013054e18ec33d953f157100260108007006e2614a048055001100060008013000e00dc11688df111e1b3c01785f908521a5c033800b027e116401e82c7092a4912000c117000200840038037130a00bc599858713d9000601f81c10042001c01b89850d9e00bc59980130bf210b4153818502761ed41d88111000233c485b88df11ce20ec458853d1aca18ec9608233199900fe0108007006e2614a04802f166617e436790db03ba0fd413195f1011e135c3da913f23a9002e0108007006e05b4009813f07ba509c19788df113249bc44f8157034a03dc0ac87fb2202002c3da81dc801700840038037130a004c1ee9427065e2374088801319e21f5401b800707ba3d3c01e84e10ed600fc367802f166617e42168021130a05b439c8c090002016c0fa89ed089e10fc005818d01a60f04761403f800e00bc01b8b3300422614a04915322c617e43678c25019a03bc89789d4806f00bc0098037007e1a3c023805305ce458c2ef82270042001c153891303ba161c29e8433075e0ea41d9819916963bd2029c013006e011c347803f054e089c1a49014808f4524124824b258500fe003826d0042004c153923f065e2394410803f1a2a4dec10682d104b900fe009923f00ce0cbc46e903911d21a3c00386d3006e0a1c153834502063b446744037800e1b4400380130042015c8f482fb00aa09b40518095254e53b48ec8161007d00be0108013000e00bc023805523d200dc369826d01460254a76892923b200fe0f59201125a165201bc007005e015c023402f8042004c00386cf0bf2261401f83050d2631b4783865d059a2c52010c007004200bc0298187006d014e29e802f000e008436980c1013500be0338053005e14f4032817f002648fc4c7805e80cb019c029802f0a7a1e5a029c00700420bfc03640378da6026a010c17f00260a9c0338021006e014c33d8b49295635aa029c0370042019201bc0210a7a011c02b8006804302341538211015618a447288210042029400385f90026031401b8d49002235e402982d51631014e153821111be20ec18382f505ee1c7c18688e910be22640098007024a048c6bb8d091b02569c89b805306ca0d9c0e3855110461f6428e40c5800e1b3c2fc801328be10b43a240ab800e17e400980ab006e0302055c15100260a9c0468211000e17e4a75832f161e237c41d803721060c32052c013000e0154153808d042217e40a88037070d023600385f900260a9ca2f8c4115de00dc106908d055a4c3a01bc53d0d26335a009c08d002603e40038045006e02aa022c5ff07b602dc0638044806f004c0338037005e14f400386d1014a030404685ff09fe11ac38082df0af24aec4138759036502ae00380ab0da202940098067006e00bc003853d01820044368812711be239c44788991162372c6d484111add02ae0098067006e00bc29e80070bfe00ac12290f10ce20f62052c57f02c5023600385ff077e0234a59801300ce00dc0178469014a0fdc0738d452a250296003826d011a52cc05281ad01424dec3da83a911d5029600390bf002217fc0098067006e00bc29e8a2d0db6023401580a521e219c464486230b1636a2052c5ff2292091437889cc811b2434003406d8042019201bc2fb006d019603383d8806f001c032815d0bfe0f6c01b80b50fcd00de0038065011a01b42ff819b13ea1d6c09c84df04da001c04685ff07b6057406686d10022030431488dd2072237c44c80210026019c97287b5035a32244988036811b17fc1ed80b7018e099c572406d800e01942ff80e713ea03040cd81a100da09b45c98d1a80db004c033800701ce05742ff83db0c5223a442f88df1076028441e81d504c6083408b830d0262318a032c0070026015e02a80f88027001c02b86cf0bfe004c2009419009601943678172808b09c45724013800e004c02b806d0afe1b3ca04818f26a617fc022807b028a1bd45fe824f00f200c203dc06d26a650242ff862700f60bf4575836d27b101ee36794090afe01b49a980450eb617fc09c820700f3083c47d8e8103fa0d32036c75b0d9e50242ff89071e9e19742068bfd048209fa02bc0070d9e5024009818f0bfe542c2a140458ca2090456f403fa1b61bd201dd4090355004e07f80c4800f0114009800700da023401d40258a7a102a003c025000e00ec022802303ca0292003c03b004a004c0038025007e004c19e8025123a00ec0098c0321b605aa01fc03b004a00fc01d802500da004c17d92d928ee0ddc19c955f27ae0d0c39580ab1b4d00ee11f80258dde004c03d803b004a1b5c02b820d062253ac66480612741015e8308056804b004c03d803b008a009403c80ff8bee03fa03cc057194e0834152831106f204a2012c07b008a0a9418887690046009489288df1076043477d4025808a1da40128cd900f103fe7528a8703f22e1a01dc013022a018407f807b062200ea08ac07b008a009418882a7065e237c41d8023054a0c4439c811510f20bac1bc411590761d9c08a40ff8622009419788e5118201ec1539079199235ec82f8d7680f70114036801300f6023617d85f706de066c0bb407b80da4b6417d8c5706ee51dc07f8013054e4c9c099852116b2023403d86d50e5617ec32f83431dce32e49eb84010d2615e4943816f0a82)))) (q (q (ReplayFast.packedGroup 6 0x12446a78d6914bd01760ff803525fa03c46a18fa302ae008c2c483d5024a08dc02b4035806a01746a1826904ca097c97e816105f608243ab817f23d20e3403b869700c21b640508587020a039415e8763000606f403e83d680bb01dc34b803500d60df41c786d90142161c0d68795011a03c41a9835126f6000c6de920100b902360358035035a1e543cd837d020a161c0508391071e01dc0308165238606548d48181054a029c9e1808c814f17bc3b487f71d6902360c08587014206548e186d903620334027909525ea55dc3db84351a79017602e936080f303c40e8823c80d701ac41b803480d701e412f826500d60a4c147829100fb00d40ff959100c2059403b869702021d54152807d0cc21eb203ec1ad00fa470c0db820280fb03ac243406b80f209a4132959100ee1a5c01a86d9014225640358755014e01f42d8808d1f35029e2c380a10db209a4ac891c31d1e0d540018ca2811b282c1589361005a017203ecb6112b2041405082652b2201f40af8ddd249901f62c38359032a1cbc18187ad1ad226348dc406b8b0e1b6413482652b2203c41ac91c313a60c0c158848700d501e69bd86d9258644b401a83570e661cbc39a835b00c201dc03c8345231243dc3df91350372080c4f8815880f31a5c16087ad068a22ec098923f0d1e1ff4a6c85c480ef00d40308037121a0b0c5888327247e1a3c99d91d900ee0d148c68f1a806b018401a80e70b020074057815f02c202341a98351018a00dc369827d05923cc409e838900fa476489a92351d1e24840f5875b00d21444067836d014e01e209ec6d3003a163c8638244818b02bc01a80e7011a0d4c0af80c50b1e4dea02cc0590ddd031634b80af011a0d4401a80e706a603c40af801d07121d742c080e70db202849bd8003284a36f402e408d806a14ec046926106ae097c132806102ca00d407380af01e2040c01b815f003a03142b58056818b17bc39d90a108b2068c117408d815e03c404684e100ad023601a80610dde02bc1aa82fb05e203c40ab80e702ca04f444d890302de00dc36982c91d5e116436d926f011a3424a0880c482df1cec36485ef126a08343b583070f8220e42b58721011a1d3c062413d8dde02bc1aa82f1215a0c1c1068934815f00d429d80af006a039c00e858100c2059436c80a1238604f40ca942f03d24d8408b83dd2496283c22c8d4502de4a9c12f803724a6232c448888700ad08fe0e2801080d7004c00881df00d502be11f8035806a03c436c80a103b21ed48c58ae3015d00d601a80a284934df409840358302026c02b85690069091e1208010815f161c05080af01e2470c1dc89a1090e0334112822c848b091c4fc424183ce07c4754422d81e20744116423f835a02842c386d901e206548e185d9027a004408487dc83b72e4c90340b9819202e405f84b281c3071c3d980e1042a00da0b1c1771d2503860e381630d8e038474f8165254617bc01089770ddd03ce08690ca81c314ec290811701ce32dc06a81db0b021ecc1a483bd0276038414d80f2846708cc34185f7026101960bb80648433073418741298e76220a036c16504321bba032c065025201b2119c233054d00263ae8008847b07140b98010801b102400642338cfa0032008c55f002108b62b080108453158c008422588c60042110c46b0021083e236801082cf059c008420788de0042102c467002108062cc801083f3167400841f58aaa00420f8c5a70021079e2d5801083cb165c008416982d200420efc4f90021077627d801083a315ec00841cd8aee00420e3c575002107162798010820314f408040d580aa0352056c085015906ce02a94ae8357176c45941a5921a544a0d0c7bd24c5066e16d822083331b4c20b41478a760bba04ac5f1028d01f603e8094832f013c241418fa966132a0c6c6d50bc1061e2778b28830b18141f4417f98ae1b120bcc8c7002105c68a0851f27a903b60b880ed1efe09e47c140ed81da2b220bbc1790a7605da0bcc0570ae603420bbc0a30ae203420a1c751115101360a1804c82e716a400841719fca3dc413d8fea80db0194865806c820b1b640f840398056020c04f847d00620a2c082803882df0c0c4a7416b83920b2a000c00105a505960008dc88237000408d415b80023caa07ac00101e9009e000802682b300040b8415580022b120a8c001061504fe0008346826300046e84129800229d2093c00121c50496000917882470004895411d8002111a08ac00116390436000957282070004a1040ff800228f207bc001146d034e0008d2a81a300045ad40c58002332a060c001177d02ae0008bd88153000461a40a580023132051c0011b71026e0008dda811b00046c14073800232c2036c00117f5019e0008b5e80cb00045f5405f80022c0a02dc0011755015e0008d7e80a74d5c08e89dc808f225c81c8b6b119d00fe00085052a9e372201ec001123100de0008dd4805f000467c40218002312200ac6d507de18da009c99b0021002e276801080130bec09c40078afe0852000c007000214f40604007800e000406080150026061c03980f9060a350a000c021000e00bc01b8b33000216044c289ed0d4e17e4367940907ea023c0e284d5087a03443e4913f04a90006004800100210026003802f006e2ccc010898502b500060098021000e00dc4c2822d11be) (q (ReplayFast.packedGroup 6 0x14f4a194019804a1d7402884eb0552531a004c0090a76037a006c02509d6100c174853d0a76009420180190012014427580410ef21deca7294328013009402880090a760074021804f009204b429e831f03c6100c0a280330036182c27e85830daa08ec5e09213216204c405b80ef233e0114006805d07ce219c7698e7f1d9e1f4c487405d9f9e3da440b8020808b03b4010401d9bfa0092004c0251bfa00943ae84eb0012041c00e85f7085d00763cf8008801f035c2644009804a01440049409298e436c8064009804a04bc02884eb0012008c3de801d001d010696c80550366078413a402d8d2a3fba012c05102ca13ac010802d01361d9c2c18024805b4bf429d80a300a204940b284eb02ae1bbc10b802d039a18640aa8805110200fc068402d82ca0144016821702ae14ec0518021024a13ac2b4876b0dde020460685890ef65192016c1570a76028c028812502ca026c016858b0ad21bbc10b8080805b026c3b380510042059427581cd004b1bbc606803f02ed004e3b3876b0186026a005c03f0d9e000e377804103f6161c0168157004a002c02b8013000601e404d82a7005e028ca1492850a8d010606986ef00f20104005802f06c60bcc96d82a68083000c04d400b85f6010401a800300ba00fc022803d0bf202742c3800b03d9011601280570e7a004c2b5876b05f601041ac8361006a51dc06981232059010602282fb033a0102022c16102ae009402b803500060174009803f0bd617dc2fc8ee7006e00f408a889d08b20632020c16102be055c01280570e7a004c3b580350006017401f954f01aa1ed4020803d00fe11640c680310bce068ca5483dd19a5010601a80d501a600d4001805d007e0354aa787b5004a015c03c86ef00820d4c1c4826b1a0e1f2411c807b0415003e399800e804b00fc01a800300ba01840fd80230bf20ff40128da7011e436c022806b147e521a040c76b0e7e1dd428181ca80c3486c0019472807f018401f80350222020491f868f004f0d240134081807e00d40888587055e00b40af81d90f6201740118079008a057420d806b012e089c06c834901023db40df8353015902061da9509044e0364775403f807e07ec030407f8ad64fe201fc779006a1b4401f407d870604c203cc0350041010617d80130ad61cf43b5803502da0d641ab815704be01040b286cd043a04a420a88ef11ae08dc1f183df05ae225c415926f143a141425080890d2e495a020c2fb06b205840af835700260e542b5876b0082024c1534041806a000c02e803d04e209cc0ba807d0f6a068c16c401381e2004a016c00328ee00d40118079013a017403f80810106064c0c887eb02ba0934045835903fa0574016872b011e14642a1848b0892112c91f8f1a805b1edc0ae8131011a04e4016812b0bf22b3c05082130b8a114c2258040814310744eb408d924200c411a83cf011d022e01a800300ba1cd43998d45011e06141f783ed103d020e01a813b01020324a3b802307560d640bd87350e5e1ccc05c91730d79020601a8465004501fe0018035004601e402e806b032601fc23b8097013a11f4471830305b101fe0018035004601e402e806b03221fac0c98097006a000c02e802311c61ccc1818d45058e061c09a405d803a07ec0c580228027000c0e88013010602c405d80bd017e007411681fb1d51004e0e8813b002601fc040809d00ba022c39a81dd06b20d7401882c515f1022e0e885d10021020601a80810e621ccc39581828103074404081c504510206009807f03a204ec01a8081002213a42ec87eb01160d741028d44811742a41028a4d1a6d0206009807f03a200d439a835d21265494137880103aa05940c9847d0c6101fe0e88201047d004e0e8813b000600d401180790026083c1168229097a284203ccfa306ba0d6c399941e8027074401a802300ba027403c81910fd63514018835d0026077411486bb0a4a062203cc7b500d7074c0454003800601e202ec1df040e08a2005d24b13a618c2001c755000600d40ff8023001603fc092817500d61e643cd8f071cfa0d4c02e406b816607fc01185f900d608241ac83571f4609cc03e808f0c62033403f8097050101ae180806b00fb0fbc2008ca280d70c0418180b303fe008c2fc863105b201ac1aa82be80d707fc01185f90c62023c2c3835b076e274c03584dc801707fc051876b0016015c377886502a901ae1398081183647140a24061806a03e202ec75500ba00d40ff80231f46020447686bb0f5a1e941c8834f0ef604e423280cd076e025c084819480bb00d40ff80230df203e401a81ff00464c4413986ed21ca1d54001866f07a6008c2ff80b923be161c9f181bb08021f240a293bf01f9002e001803503fe008ca4d805d26221d4c87286ed001619bc1e98c5f10d1002e24686ef006a04940b2802300160184051821d06e242b4a40802e80c300d409280230bfe002c3b5958b0b0a02a42b4811b022e27d427581f706060d5492583cd02f9017601a80210dde526c001805d004a059202ec60b043a0172005d58b0b0a03c40058229013a2eb41038bba80bb161401a875509d614f41a580e303e61a347f64003806a07fc6a191e90006008c13992fd02c21d5c17d8c5f04c1000e0ff803500ba3804011858723d20bec10486f31a861ae40ff8fa30eae0f5404b800326c2) (ReplayFast.packedGroup 6 0x32c1a181b5240d005e1bb92d904ca0154a4f826928ee47a417d800f02d22a6c1154015801a4b6413491e905f6005411585f703d9005610680350dde088c008c1030a4206bc0b1400f801a003c05a80c902ce238c39a8015038e07e40084015801a003c0b380c9016a238c39a80c701d2091a007c00d001e0b841329196801f0034004800f0e6a00340748015040a08a4187835525ca090200ac0e903ae1b6418187351a8a150404f8d91054208941aa8228801f003404d800f002e059436b80e9002a2dfc00e81bf1b220d5c1ac822504d20a440b486a52451007607482a30a8202640b481dd019a089411440178dde00d406880370ece1b24002805706820a9a007c6d304da49848da80e9037d0036007801d23b209b400b94ed0d0e0bec95386d3001a00d46de94a51252076c110401d813e00d40078017003a0bec953826d29da1b4c0c580210226042c03485bb03d5008617d92a704da53b4a2c86d30316248418a81eb083201a200ec00f0da6062c00b801d05f64a9c0898b2b065209b404c92cf01ba119416786c0803b09b401a802b237a4d7a00bc01d006a0034007801704da1b4c0c5816500420a64025802b237a351401892a7034a05a409885ed0dde0344017814300ad008600e8035001e445403a401d803a1f3400791e723b1007601a800d001e005c13689231d5e0d5c1ad86b5003a1a1c8ec8199026e1efc01080eb068a301c0ac4021a3b20664176401d84da0d5c18083031246027c1b6401784da1b4c0c5801d0e660c0c361802106b6009400b80b50122481c1038d44804b1ccc18087350d0e47640cc82ed016a065c115402184da007439989cd23fe1b4c36187cd238e063c00b914523b1005e3698016803b09b436981ef24c22e4c05b858f059a4764360801788d200e2007c00d020606bc01b81650e7600d40bb827701a203dc06988d70f8223348568891001e1bbc08c8005024e015c0b88e9328c6028c10f83dd010e0f7c36c84d50afe4d0c244400f801a040c01a817702ca034c04d8059005d00360028057001e00ec069803501a2066c8f482fb065a17dc172811502aa070c15c857f0019004e1cd81c302a9003e02b809b09fa1bbc01a80d1024e034c01794b5014615fc5bf87b5001b001c01a80050012148409986ef02aa05dc1a68e25064a1b1c09d85e51f3203440e180d28013039c003c6ef000a015c00380030016008c3c0800d0ad600240aa400d838a079407880108013048400580370ed200f4192400780261bbc0bb8005024e0084068802f05e6001c069800901460c7ca5a816b0506026c3b580e9001d0026069800500ae002404d839d02a9002635880c2800f00243d98007002d00260518013005e001402b86ef024e05dc9aa90ad002e007400686b1001100363778013005e001409380570d62003200ec73f21960dc43b380090135005e009802f000a1bbc0938177012a06bc07940138dde05dc002875d05f6004c02a947711420ddc191815702aa14841a181490296481c07080d1021a1acc051401385f61bbc0bb811d01f2008406882a701a6048c108830d107e20ec410882b10b2569c89b89e706c20c7c0cf81c90daa17cc00981cf0462043412b8671281217e45f18250801f001402b89c70ed61da40e28173061e088401b400d8d8e04942fc8141044203a40f381f1231e475c289875904b500260b98d86800b003c29e8683000a009c0c0800d001e236c23a400580120d2428c801d004e003400b802502b2422c0024025801e003428a84eb0a5a013200bc009001e0594013801d0a7a00a40c083dd0a761bbc00686d90a2a055410693e7115a1fc41ca827703824ff46d681a7029e054c78b8f051e1e036c155802f013603d416e836b0436005a00ec02d004d003601280330a76009c0c081770dde0034260800f0012160c36c8155023a034401780a3013600749ab82f30ece021442090bb091e22c408188ff0441009e29e8009001e1a540134025804a00b601486d90a76160c07d40258012003c0b2803f0a760d2c0f1831f042e3f22006c009001a0d2c007803f0b0600b40b2853d0a76340c18f80411c6e3f24014802480830d2c0b28d030f6a0c7c0eb8e371f9200960928040801b00fc01680250db211fc0068474804b00fc5e8802d008a11d47a8800d0b06003c29e81d700860a8c08783a5004a3c6a021c3af0d2a3c6a006c117001e059400481250066003402187670e2a25dc039404382ee010a022c53b005a11cc24083dd02aa00fc0bb8583001e14f400484eb0092458415180450ece1dac0178219045205cc0ab806702b6014c03940498a7a00b401f8dad20ae11cc24083dd001e05542c1800909d612bc258830f264a1dac02282a306921a540df8f0f1fb2409c814878702b501160bb8165024a010483b403f801e00fa016c00f005a01b4153402d801e14f40164043824a046c377404182ee055439d88f500ca22c410e8c8f179a017a019c7b10b0608540a34025a7e6003e6fe85170a7a002436a83fd001e49247f08cf7004a0d242cf4025801e0ff429e82332925003e19e800f235e14f427585910d25003e19e804f0a7a13ac0c0812b001d007601780a30d5e034200cd0cb005d0036052876700c9002601283fd0012003400c805109d600743c0851b035604ba00ec02509d601443ae800d0552))) (q (ReplayFast.packedGroup 4 0x2140ab91d925fa00dc3b48018802300d400340038006004400a81650d92015c09280870dde01dc00080d1269e00ba001c011002a059436480370d8e1bbc02b8125010e004c00180d08027128c40a400180020032008c01502ca004402b802f054e004c04d86ef005e1d3c1538015024a015c0b286c9006e134c41f8839104240e400b84e1028216243c482590491005e153802f002a05942698841112620e4179874f00ae1dcc3b687710e421834286812102a9004e36480370d8e05e44db86ef09c201f2008c01502ca1b2401b805501a60054092805702ca1b2401b876d0dde0044068861110b23ccc0094015800e0054005800c802b001c00080e7002a4f8c2a140158d8e04c401782a7050e0d2419840118d8e000a005c00b0f5e01bc003400b8016001c1f5801f00020d22005c00b006a008a000c2fb04ee01e4a3b92d906ee015400b875b000a000414b8015029a3e740d487b1278201c40fa825b240e1964065400181ce09dc03c8017034247a400792d905f6015400286ef04d200042fb832c800305540b2801100da000405580c1023e016a00bc37725b2099402a949f022a0b9413b807928ee47a417d8017003600143ae852102663ecc979801d001e07141118242802f0ddc96c827700f251dc17d8017264e001400ec1330eba) (q (ReplayFast.packedGroup 2 0x1d9c02b873d00120a9400180a311de225c3c28007000200bc3a7800d0b1613849828547008e11640ab82f10fe6018c01b400d8f0a001c000802f00120a9402b873d00061d9c3ba8843002203fc007820d0dde1484a15400980121bbc003801101a2034c0bb8003024e3cd40068105014604fc0a88d2305a2) (ReplayFast.packedGroup 0 0xa0004005809a8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40677 : (runProg 6 (evenMask 217) (s40677,get4 s40677 0) p40677).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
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
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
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
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  intro h4 h28 h30 h56 h64 h76 h84 h90 h93 h94 h102 h107 h108 h120 h124
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s40677 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3451,(R Z7594 u28 28),(R u1 Z3 1)⟩,⟨(R u65 Z849 65),Z4628,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1757 102),Z5241,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u121 Z2547 121),(R Z6003 u4 4),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3689,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1089,(R (R (R (R Z4796 u56 56) u76 76) u90 90) u120 120),Z1089,Z1089⟩,⟨(R u102 Z1963 102),(R Z5393 u90 90),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2681,(R Z6717 u4 4),Z2681,Z2681⟩⟩,⟨⟨(R u1 Z402 1),Z3882,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R (R Z4949 u56 56) u90 90) u120 120),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2143,(R (R Z5595 u56 56) u120 120),Z2143,Z2143⟩,⟨(R Z2875 u120 120),(R Z6822 u4 4),(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨Z679,Z4239,Z679,Z679⟩,⟨Z1585,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z1585,Z1585⟩,⟨(R u126 Z2390 126),(R (R Z5787 u56 56) u120 120),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u126 Z3207 126),(R Z6982 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3512,(R Z7753 u28 28),(R u65 Z26 65)⟩,⟨Z897,(R (R Z4681 u56 56) u120 120),Z897,Z897⟩,⟨(R u107 Z1799 107),Z5286,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2596,Z6126,Z2596,Z2596⟩⟩,⟨⟨(R u102 Z293 102),Z3750,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1127 u94 94),(R Z4864 u76 76),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1992 7),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2732,(R Z6740 u4 4),Z2732,Z2732⟩⟩,⟨⟨Z456,(R Z4002 u76 76),Z456,Z456⟩,⟨Z1368,Z4998,Z1368,Z1368⟩,⟨(R u108 (R u107 Z2219 107) 108),Z5638,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u57 Z2948 57),(R Z6851 u4 4),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4297 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1637,(R Z5150 u84 84),Z1637,Z1637⟩,⟨(R u107 Z2433 107),(R (R (R Z5835 u56 56) u120 120) u124 124),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3256,(R Z7097 u28 28),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3569,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z958,(R (R Z4727 u56 56) u120 120),Z958,Z958⟩,⟨(R u108 Z1853 108),(R (R Z5304 u56 56) u120 120),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2633,Z6366,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z327 71),Z3789,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z4898 u56 56) u76 76) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2030,Z5466,Z2030,Z2030⟩,⟨(R Z2769 u125 125),(R Z6762 u4 4),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z514,Z4084,Z514,Z514⟩,⟨Z1392,Z5038,Z1392,Z1392⟩,⟨(R u108 Z2279 108),Z5692,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6885,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z758,Z4347,Z758,Z758⟩,⟨(R u1 Z1663 1),(R Z5178 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2475 u44 44) u64 64),Z5856,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3327,(R Z7322 u28 28),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3620,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1044 u29 29),(R (R Z4761 u76 76) u84 84),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u102 Z1898 102),(R Z5345 u90 90),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2658,(R Z6542 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z363 71),Z3860,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1210,(R Z4921 u90 90),Z1210,Z1210⟩,⟨(R u57 Z2089 57),(R Z5492 u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2839,(R Z6790 u4 4),Z2839,Z2839⟩⟩,⟨⟨(R u93 Z631 93),(R Z4159 u84 84),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1553,(R (R Z5057 u84 84) u90 90),Z1553,Z1553⟩,⟨(R Z2345 u125 125),Z5767,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6920,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4504 u56 56) u120 120),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1726,(R Z5200 u90 90),Z1726,Z1726⟩,⟨(R u108 Z2497 108),(R Z5954 u4 4),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3388,(R Z7502 u28 28),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3458,(R Z7633 u28 28),(R u1 Z14 1)⟩,⟨(R u65 Z856 65),(R Z4642 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1768,Z5251,Z1768,Z1768⟩,⟨Z2556,(R Z6018 u4 4),Z2556,Z2556⟩⟩,⟨⟨(R Z269 u38 38),Z3694,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1098 u30 30),(R Z4807 u76 76),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u102 Z1971 102),(R Z5397 u90 90),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R Z2691 u56 56),(R Z6722 u4 4),(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u65 Z422 65),Z3899,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1311 u28 28) u30 30),Z4958,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2159 u44 44),(R (R Z5614 u56 56) u120 120),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u57 Z2935 57),(R Z6834 u4 4),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z685,(R (R Z4244 u56 56) u120 120),Z685,Z685⟩,⟨(R u93 Z1590 93),(R Z5094 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2401,(R (R Z5820 u56 56) u120 120),Z2401,Z2401⟩,⟨(R Z3232 u64 64),(R Z6996 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3528,(R Z7768 u28 28),(R u65 Z30 65)⟩,⟨(R Z913 u84 84),(R (R Z4699 u56 56) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1818,(R Z5290 u124 124),Z1818,Z1818⟩,⟨Z2605,Z6142,Z2605,Z2605⟩⟩,⟨⟨(R u7 Z310 7),Z3757,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1135 7),(R Z4877 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1997 7),(R (R Z5413 u90 90) u124 124),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2744,(R Z6745 u4 4),Z2744,Z2744⟩⟩,⟨⟨Z462,(R Z4022 u76 76),Z462,Z462⟩,⟨Z1373,Z5014,Z1373,Z1373⟩,⟨(R u108 (R u107 Z2223 107) 108),(R (R Z5647 u56 56) u120 120),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R u121 Z2953 121),(R Z6860 u4 4),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4301 u56 56) u90 90) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1641,(R (R (R Z5154 u56 56) u84 84) u120 120),Z1641,Z1641⟩,⟨(R u107 Z2439 107),(R (R Z5840 u56 56) u120 120),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨(R Z3260 u125 125),(R Z7128 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3579,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z967 u84 84),(R Z4734 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u108 Z1858 108),(R (R (R Z5310 u56 56) u120 120) u124 124),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2642,Z6406,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z331 71),Z3803,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1172 71),(R Z4904 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2053 u38 38) u56 56),(R (R Z5470 u56 56) u120 120),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u62 Z2777 62),(R Z6772 u4 4),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4110 u56 56) u120 120),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),Z5042,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨Z2310,(R Z5696 u124 124),Z2310,Z2310⟩,⟨(R u57 Z3020 57),Z6889,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z774,(R Z4362 u124 124),Z774,Z774⟩,⟨(R u1 Z1675 1),(R Z5182 u84 84),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2480 u44 44) u64 64),(R (R (R Z5860 u56 56) u120 120) u124 124),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3337,(R Z7401 u28 28),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3642,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u93 Z1054 93),(R Z4774 u76 76),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u102 Z1903 102),(R (R Z5361 u90 90) u124 124),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2662,(R Z6566 u28 28),Z2662,Z2662⟩⟩,⟨⟨(R u71 Z367 71),Z3864,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z4930,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u57 Z2102 57),(R (R Z5496 u56 56) u120 120),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z2848 u56 56),(R Z6795 u4 4),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u93 Z644 93),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1571,(R Z5066 u84 84),Z1571,Z1571⟩,⟨(R u62 Z2351 62),Z5773,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6938,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z810 u76 76),Z4559,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u102 Z1739 102),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2504,(R Z5962 u4 4),Z2504,Z2504⟩,⟨Z3425,(R Z7512 u28 28),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3472,(R Z7691 u28 28),(R u1 Z18 1)⟩,⟨Z875,Z4654,Z875,Z875⟩,⟨(R Z1789 u43 43),Z5270,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2579,Z6046,Z2579,Z2579⟩⟩,⟨⟨Z285,Z3710,Z285,Z285⟩,⟨Z1105,(R Z4832 u76 76),Z1105,Z1105⟩,⟨(R u102 Z1975 102),(R (R Z5401 u90 90) u124 124),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R (R Z2716 u84 84) u124 124),(R Z6729 u4 4),(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z430 65),Z3955,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1355,Z4965,Z1355,Z1355⟩,⟨(R u108 Z2166 108),Z5628,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u57 Z2940 57),(R (R Z6840 u4 4) u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z701 u94 94),(R Z4274 u90 90),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u93 Z1595 93),(R (R Z5100 u84 84) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2423 u43 43),Z5824,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3242,Z7048,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3546,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z917,(R (R Z4711 u56 56) u120 120),Z917,Z917⟩,⟨Z1830,Z5294,Z1830,Z1830⟩,⟨Z2611,Z6166,Z2611,Z2611⟩⟩,⟨⟨(R u71 Z318 71),Z3762,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1143 7),(R Z4883 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2013 71),(R (R Z5417 u90 90) u124 124),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2752,(R Z6750 u4 4),Z2752,Z2752⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4038 u56 56) u76 76) u120 120),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1379,(R Z5019 u124 124),Z1379,Z1379⟩,⟨(R u107 Z2228 107),Z5667,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u121 Z2961 121),(R Z6866 u4 4),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4306 u90 90) u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1651,(R Z5167 u84 84),Z1651,Z1651⟩,⟨(R u107 Z2444 107),(R (R Z5844 u56 56) u120 120),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨(R u126 Z3294 126),(R Z7135 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3610,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z974,(R Z4744 u76 76),Z974,Z974⟩,⟨(R u108 Z1862 108),(R Z5319 u90 90),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2646,Z6486,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z336 7),Z3824,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1182,(R Z4911 u84 84),Z1182,Z1182⟩,⟨(R u102 Z2058 102),Z5482,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z6780 u4 4),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4116 u124 124),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u93 Z1485 93),Z5046,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2320,Z5704,Z2320,Z2320⟩,⟨(R u57 Z3033 57),Z6893,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z782,(R (R Z4459 u56 56) u120 120),Z782,Z782⟩,⟨(R u65 Z1695 65),(R (R (R Z5187 u56 56) u84 84) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u108 Z2486 108),(R (R (R Z5866 u56 56) u120 120) u124 124),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3373,Z7442,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3649,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u93 Z1064 93),(R Z4780 u76 76),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1923,(R Z5377 u90 90),Z1923,Z1923⟩,⟨Z2666,Z6666,Z2666,Z2666⟩⟩,⟨⟨Z386,Z3874,Z386,Z386⟩,⟨Z1235,(R Z4935 u124 124),Z1235,Z1235⟩,⟨(R u121 Z2119 121),Z5502,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2864,(R Z6804 u4 4),Z2864,Z2864⟩⟩,⟨⟨Z654,Z4195,Z654,Z654⟩,⟨(R Z1577 u29 29),(R Z5072 u84 84),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u62 Z2364 62),(R Z5777 u124 124),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u62 Z3188 62),Z6952,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z4578 u56 56) u120 120),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1746,Z5214,Z1746,Z1746⟩,⟨(R u57 Z2515 57),(R Z5982 u4 4),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3433,(R Z7568 u28 28),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3501,(R Z7735 u28 28),(R u65 Z22 65)⟩,⟨Z879,(R Z4666 u124 124),Z879,Z879⟩,⟨(R u107 Z1793 107),(R (R Z5274 u56 56) u120 120),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2585,Z6094,Z2585,Z2585⟩⟩,⟨⟨(R u102 Z289 102),Z3735,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1114,(R Z4837 u76 76),Z1114,Z1114⟩,⟨(R u7 Z1984 7),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2722,(R Z6735 u4 4),Z2722,Z2722⟩⟩,⟨⟨Z446,(R (R Z3978 u76 76) u84 84),Z446,Z446⟩,⟨(R Z1363 u28 28),(R (R Z4988 u56 56) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2177 108),Z5634,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u57 Z2944 57),(R (R Z6845 u4 4) u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z705,(R Z4283 u90 90),Z705,Z705⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5130 u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2429,(R Z5830 u124 124),Z2429,Z2429⟩,⟨Z3246,(R Z7072 u28 28),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3563,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z940,(R (R (R Z4722 u56 56) u120 120) u124 124),Z940,Z940⟩,⟨Z1848,Z5299,Z1848,Z1848⟩,⟨Z2620,Z6342,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z322 71),Z3778,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),(R Z4890 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2021 71),Z5447,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2761,(R Z6756 u4 4),Z2761,Z2761⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4055,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1388,Z5032,Z1388,Z1388⟩,⟨(R u107 Z2241 107),(R (R Z5684 u56 56) u120 120),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6876 u4 4),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z746 71),Z4322,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1655 u94 94),(R Z5172 u84 84),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2456,(R (R (R Z5850 u56 56) u120 120) u124 124),Z2456,Z2456⟩,⟨Z3321,(R Z7238 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3615,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z994 u4 4) u28 28),(R (R Z4749 u76 76) u124 124),(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨Z1871,(R (R (R Z5324 u56 56) u90 90) u120 120),Z1871,Z1871⟩,⟨Z2652,Z6514,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z343 7),Z3835,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1203,(R Z4917 u84 84),Z1203,Z1203⟩,⟨(R u102 Z2071 102),Z5487,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z6785 u4 4),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R Z620 u29 29),(R Z4142 u84 84),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5053,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2336,Z5762,Z2336,Z2336⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6898,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z799,Z4498,Z799,Z799⟩,⟨(R u65 Z1704 65),(R (R Z5192 u84 84) u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2490,(R Z5871 u124 124),Z2490,Z2490⟩,⟨Z3382,(R Z7451 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3661,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1077,(R (R Z4791 u76 76) u90 90),Z1077,Z1077⟩,⟨(R u102 Z1955 102),(R Z5381 u90 90),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2674,(R Z6713 u4 4),Z2674,Z2674⟩⟩,⟨⟨(R u1 Z395 1),Z3878,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u57 Z1251 57),(R Z4944 u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2126 121),(R (R (R Z5506 u56 56) u120 120) u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2869,(R Z6811 u4 4),Z2869,Z2869⟩⟩,⟨⟨(R Z675 u30 30),Z4223,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u93 Z1581 93),(R (R Z5080 u84 84) u90 90),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z5782,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨(R u126 Z3201 126),Z6965,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z840 65),Z4586,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1752,(R (R Z5219 u56 56) u120 120),Z1752,Z1752⟩,⟨(R u121 Z2538 121),(R Z5994 u4 4),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3441,(R Z7589 u28 28),Z3441,Z3441⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3452,(R Z7595 u28 28),(R u1 Z7 1)⟩,⟨(R u65 Z851 65),(R (R Z4638 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1758,Z5243,Z1758,Z1758⟩,⟨(R u121 Z2548 121),(R Z6009 u4 4),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3690,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1092,(R (R (R Z4797 u76 76) u90 90) u124 124),Z1092,Z1092⟩,⟨(R u102 Z1966 102),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2682,(R Z6718 u4 4),Z2682,Z2682⟩⟩,⟨⟨(R u65 Z415 65),Z3883,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z4950 u90 90) u124 124),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2145,(R Z5596 u124 124),Z2145,Z2145⟩,⟨(R Z2876 u120 120),(R Z6824 u4 4),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z680,(R (R Z4241 u56 56) u120 120),Z680,Z680⟩,⟨Z1586,(R (R (R Z5086 u84 84) u90 90) u124 124),Z1586,Z1586⟩,⟨(R u126 (R u102 Z2391 102) 126),(R Z5788 u124 124),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨(R u126 (R (R Z3210 u94 94) u125 125) 126),Z6985,(R u126 (R (R Z3210 u94 94) u125 125) 126),(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3519,(R Z7757 u28 28),(R u65 Z27 65)⟩,⟨Z909,(R (R Z4682 u56 56) u120 120),Z909,Z909⟩,⟨(R u107 Z1805 107),Z5287,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2598,(R Z6130 u28 28),Z2598,Z2598⟩⟩,⟨⟨Z294,Z3753,Z294,Z294⟩,⟨(R Z1128 u94 94),(R (R (R Z4865 u56 56) u76 76) u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1993 7),(R (R Z5410 u90 90) u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2735,(R Z6741 u4 4),Z2735,Z2735⟩⟩,⟨⟨Z457,(R Z4010 u76 76),Z457,Z457⟩,⟨Z1369,(R (R Z4999 u56 56) u120 120),Z1369,Z1369⟩,⟨(R u108 (R u107 Z2220 107) 108),Z5639,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u121 Z2949 121),(R Z6854 u4 4),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4298 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1638,(R Z5151 u84 84),Z1638,Z1638⟩,⟨Z2435,(R (R Z5836 u56 56) u120 120),Z2435,Z2435⟩,⟨Z3257,Z7104,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3570,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z961,(R (R Z4728 u56 56) u120 120),Z961,Z961⟩,⟨Z1854,(R (R Z5307 u56 56) u120 120),Z1854,Z1854⟩,⟨Z2634,Z6390,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z328 71),Z3794,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1167 71),(R Z4900 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2035,Z5467,Z2035,Z2035⟩,⟨(R Z2770 u125 125),(R Z6764 u4 4),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R Z515 u43 43),Z4091,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1393,(R (R Z5039 u56 56) u120 120),Z1393,Z1393⟩,⟨(R (R u108 (R Z2294 u76 76) 108) u124 124),Z5693,(R (R u108 (R Z2294 u76 76) 108) u124 124),(R (R u108 (R Z2294 u76 76) 108) u124 124)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6886,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z770,(R (R Z4358 u56 56) u120 120),Z770,Z770⟩,⟨(R u1 Z1666 1),(R Z5179 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2477 u44 44) u64 64),(R (R Z5857 u56 56) u120 120),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3328,Z7337,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3632,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1049 u29 29),(R (R Z4764 u76 76) u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u102 Z1899 102),(R Z5346 u90 90),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2659,(R Z6558 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z364 71),Z3861,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1222,Z4922,Z1222,Z1222⟩,⟨(R u57 Z2091 57),Z5493,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2840,(R Z6791 u4 4),Z2840,Z2840⟩⟩,⟨⟨Z632,(R Z4170 u84 84),Z632,Z632⟩,⟨Z1560,(R Z5058 u84 84),Z1560,Z1560⟩,⟨(R Z2346 u125 125),Z5768,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6922 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R Z807 u76 76),(R Z4506 u124 124),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1732,(R Z5201 u90 90),Z1732,Z1732⟩,⟨(R u108 Z2498 108),(R Z5957 u4 4),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3390,Z7504,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3469,Z7636,(R u1 Z15 1)⟩,⟨Z859,Z4646,Z859,Z859⟩,⟨Z1771,(R (R Z5255 u56 56) u120 120),Z1771,Z1771⟩,⟨Z2560,(R Z6022 u4 4),Z2560,Z2560⟩⟩,⟨⟨(R Z270 u38 38),Z3696,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1101 u30 30),(R (R (R Z4810 u56 56) u76 76) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u102 Z1972 102),(R Z5398 u90 90),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2695,(R Z6724 u4 4),Z2695,Z2695⟩⟩,⟨⟨(R u65 Z424 65),Z3915,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1312 u28 28),Z4959,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2160 u44 44),(R Z5615 u124 124),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u57 Z2936 57),(R Z6837 u4 4),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z689,Z4250,Z689,Z689⟩,⟨(R u93 Z1591 93),(R Z5095 u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2404,(R Z5821 u124 124),Z2404,Z2404⟩,⟨(R Z3233 u64 64),Z7007,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3531,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4700 u56 56) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1819,Z5291,Z1819,Z1819⟩,⟨Z2607,Z6150,Z2607,Z2607⟩⟩,⟨⟨(R u7 Z315 7),Z3758,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1137 7),(R Z4879 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2007 71),(R Z5414 u90 90),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2745,(R Z6746 u4 4),Z2745,Z2745⟩⟩,⟨⟨Z473,(R Z4025 u76 76),Z473,Z473⟩,⟨Z1375,Z5015,Z1375,Z1375⟩,⟨(R u108 (R u107 Z2224 107) 108),(R (R (R Z5650 u56 56) u120 120) u124 124),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u121 Z2955 121),(R Z6861 u4 4),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4302 u56 56) u90 90) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1642,(R (R Z5155 u84 84) u124 124),Z1642,Z1642⟩,⟨(R u107 Z2440 107),(R Z5841 u124 124),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨(R Z3261 u125 125),(R Z7129 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3606,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z968 u84 84),(R (R Z4735 u76 76) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u108 Z1859 108),(R (R Z5311 u56 56) u120 120),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2643,(R Z6410 u28 28),Z2643,Z2643⟩⟩,⟨⟨(R u71 Z332 71),Z3805,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),(R (R Z4905 u84 84) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z5471 u124 124),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u62 Z2781 62),(R Z6773 u4 4),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4111 u56 56) u120 120),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),Z5043,(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨Z2316,(R (R Z5699 u56 56) u120 120),Z2316,Z2316⟩,⟨(R u57 Z3022 57),Z6890,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z776,Z4366,Z776,Z776⟩,⟨(R u65 Z1689 65),(R Z5183 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u108 Z2481 108),(R (R Z5861 u56 56) u120 120),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3339,(R Z7413 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3644,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1056,(R Z4776 u76 76),Z1056,Z1056⟩,⟨(R u102 Z1905 102),(R Z5374 u90 90),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2663,Z6594,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z368 71),Z3866,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1232 u120 120),Z4931,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5497 u124 124),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R Z2849 u56 56),(R (R Z6796 u4 4) u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z647,(R (R (R Z4180 u56 56) u84 84) u120 120),Z647,Z647⟩,⟨Z1572,(R Z5069 u84 84),Z1572,Z1572⟩,⟨(R u62 Z2354 62),Z5774,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6947,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z811,Z4567,Z811,Z811⟩,⟨Z1741,(R (R Z5206 u90 90) u124 124),Z1741,Z1741⟩,⟨Z2507,(R Z5970 u4 4),Z2507,Z2507⟩,⟨Z3427,Z7515,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3475,(R Z7692 u28 28),(R u65 Z19 65)⟩,⟨Z876,Z4658,Z876,Z876⟩,⟨(R Z1790 u43 43),Z5271,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2581,Z6054,Z2581,Z2581⟩⟩,⟨⟨(R u102 Z286 102),Z3713,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1106,(R Z4834 u76 76),Z1106,Z1106⟩,⟨(R u102 Z1976 102),(R Z5402 u90 90),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R (R (R Z2717 u84 84) u120 120) u124 124),(R Z6731 u4 4),(R (R (R Z2717 u84 84) u120 120) u124 124),(R (R (R Z2717 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z3963 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1358,Z4979,Z1358,Z1358⟩,⟨Z2171,(R (R Z5629 u56 56) u120 120),Z2171,Z2171⟩,⟨(R u57 Z2941 57),(R (R Z6841 u4 4) u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z702 u94 94),(R Z4275 u90 90),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1604,(R Z5120 u84 84),Z1604,Z1604⟩,⟨(R Z2426 u43 43),(R (R Z5825 u56 56) u120 120),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3243,(R Z7058 u28 28),Z3243,Z3243⟩⟩⟩,⟨⟨⟨Z35,Z3547,Z35,Z35⟩,⟨Z926,(R Z4714 u124 124),Z926,Z926⟩,⟨(R (R Z1844 u4 4) u44 44),(R (R Z5295 u56 56) u120 120),(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨Z2612,(R Z6194 u28 28),Z2612,Z2612⟩⟩,⟨⟨(R u71 Z319 71),Z3763,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1145 7),(R Z4885 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2016 71),Z5437,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2755,(R Z6751 u4 4),Z2755,Z2755⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z4040 u56 56) u76 76) u120 120),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1381,Z5020,Z1381,Z1381⟩,⟨(R u107 Z2230 107),Z5668,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u121 Z2962 121),(R Z6867 u4 4),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4310 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1652,(R Z5168 u84 84),Z1652,Z1652⟩,⟨(R u107 Z2446 107),(R (R Z5847 u56 56) u120 120),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨(R u126 Z3306 126),(R Z7136 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3611,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z977,(R Z4745 u76 76),Z977,Z977⟩,⟨Z1863,(R Z5320 u90 90),Z1863,Z1863⟩,⟨Z2647,(R Z6494 u28 28),Z2647,Z2647⟩⟩,⟨⟨(R u7 Z337 7),Z3825,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1184,(R Z4913 u84 84),Z1184,Z1184⟩,⟨Z2061,Z5484,Z2061,Z2061⟩,⟨(R u126 Z2807 126),(R Z6782 u4 4),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R (R (R Z571 u4 4) u28 28) u44 44),(R (R Z4126 u84 84) u90 90),(R (R (R Z571 u4 4) u28 28) u44 44),(R (R (R Z571 u4 4) u28 28) u44 44)⟩,⟨(R u93 Z1487 93),(R (R Z5048 u56 56) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2321,(R (R (R Z5705 u56 56) u120 120) u124 124),Z2321,Z2321⟩,⟨(R u121 Z3055 121),Z6894,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z787,Z4474,Z787,Z787⟩,⟨(R u65 Z1698 65),(R (R Z5188 u84 84) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u108 Z2487 108),(R (R Z5867 u56 56) u120 120),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3375,(R Z7447 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z194,Z3651,Z194,Z194⟩,⟨(R u93 Z1067 93),(R (R (R Z4781 u56 56) u76 76) u120 120),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u102 Z1951 102),(R Z5378 u90 90),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2668,Z6682,Z2668,Z2668⟩⟩,⟨⟨Z387,Z3875,Z387,Z387⟩,⟨(R u57 Z1239 57),Z4936,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z5503 u56 56) u120 120),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z2865,(R Z6805 u4 4),Z2865,Z2865⟩⟩,⟨⟨Z657,Z4207,Z657,Z657⟩,⟨Z1578,(R (R Z5073 u84 84) u90 90),Z1578,Z1578⟩,⟨(R u62 Z2367 62),Z5778,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u62 Z3191 62),Z6953,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4579 u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1749 102),Z5215,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u57 Z2516 57),(R Z5986 u4 4),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3434,(R Z7578 u28 28),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3503,(R Z7739 u28 28),(R u65 Z23 65)⟩,⟨Z880,Z4670,Z880,Z880⟩,⟨Z1794,(R Z5275 u124 124),Z1794,Z1794⟩,⟨Z2586,Z6110,Z2586,Z2586⟩⟩,⟨⟨Z290,Z3737,Z290,Z290⟩,⟨Z1118,(R (R (R Z4846 u56 56) u76 76) u120 120),Z1118,Z1118⟩,⟨(R u7 Z1986 7),(R (R Z5406 u90 90) u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2723,(R Z6737 u4 4),Z2723,Z2723⟩⟩,⟨⟨Z450,(R (R Z3986 u76 76) u90 90),Z450,Z450⟩,⟨(R Z1364 u28 28),(R Z4989 u124 124),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2187,(R (R Z5635 u56 56) u120 120),Z2187,Z2187⟩,⟨(R u57 Z2945 57),(R (R Z6846 u4 4) u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4290 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5131 u84 84),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2430,(R (R Z5832 u56 56) u120 120),Z2430,Z2430⟩,⟨Z3247,Z7075,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3564,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z942,(R (R (R Z4723 u56 56) u120 120) u124 124),Z942,Z942⟩,⟨(R u108 Z1849 108),(R (R Z5300 u56 56) u120 120),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2623,Z6354,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z324 71),Z3780,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z4891 u56 56) u76 76) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2022 71),(R (R Z5451 u56 56) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2764,(R Z6757 u4 4),Z2764,Z2764⟩⟩,⟨⟨Z493,(R Z4058 u90 90),Z493,Z493⟩,⟨Z1389,(R (R Z5033 u56 56) u120 120),Z1389,Z1389⟩,⟨(R u108 (R u107 Z2269 107) 108),Z5686,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6877 u4 4),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z748 71),Z4330,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1656 u94 94),(R Z5174 u84 84),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2458,(R (R Z5851 u56 56) u120 120),Z2458,Z2458⟩,⟨Z3322,(R Z7255 u28 28),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3616,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z995 u4 4) u28 28),(R Z4750 u76 76),(R (R Z995 u4 4) u28 28),(R (R Z995 u4 4) u28 28)⟩,⟨(R Z1893 u38 38),(R (R Z5325 u90 90) u124 124),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2655,Z6526,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z344 7),Z3854,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1205 u56 56),(R (R (R Z4918 u56 56) u84 84) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2074,Z5488,Z2074,Z2074⟩,⟨Z2825,(R Z6786 u4 4),Z2825,Z2825⟩⟩,⟨⟨Z621,(R Z4143 u84 84),Z621,Z621⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R Z5054 u56 56) u120 120) u124 124),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2339,Z5764,Z2339,Z2339⟩,⟨(R u121 Z3059 121),Z6899,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z800,(R (R Z4501 u56 56) u120 120),Z800,Z800⟩,⟨Z1706,(R Z5193 u90 90),Z1706,Z1706⟩,⟨(R u108 Z2491 108),(R (R (R Z5872 u56 56) u120 120) u124 124),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3384,Z7481,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3663,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1079,(R (R Z4792 u76 76) u90 90),Z1079,Z1079⟩,⟨(R u102 Z1956 102),(R Z5390 u90 90),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2675,(R Z6714 u4 4),Z2675,Z2675⟩⟩,⟨⟨(R u1 Z396 1),Z3879,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z4945 u90 90),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u121 Z2128 121),(R (R Z5507 u56 56) u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2872 u120 120),(R Z6813 u4 4),(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨(R Z676 u30 30),Z4226,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u93 Z1582 93),(R (R Z5081 u84 84) u90 90),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u126 Z2384 126),(R (R Z5783 u56 56) u120 120),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u126 Z3202 126),Z6969,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z843 65),Z4587,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1754,(R Z5220 u124 124),Z1754,Z1754⟩,⟨(R u121 Z2541 121),(R Z5998 u4 4),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3445,(R Z7590 u28 28),Z3445,Z3445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3454,(R Z7596 u28 28),(R u1 Z12 1)⟩,⟨(R u65 Z853 65),(R (R Z4639 u56 56) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1762,(R (R Z5244 u56 56) u120 120),Z1762,Z1762⟩,⟨(R u121 Z2550 121),(R Z6010 u4 4),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z247,Z3691,Z247,Z247⟩,⟨Z1095,(R (R Z4798 u76 76) u90 90),Z1095,Z1095⟩,⟨(R u102 Z1968 102),(R (R Z5395 u90 90) u124 124),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2686,(R Z6720 u4 4),Z2686,Z2686⟩⟩,⟨⟨(R u65 Z418 65),Z3884,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1296,(R Z4951 u90 90),Z1296,Z1296⟩,⟨Z2154,Z5609,Z2154,Z2154⟩,⟨Z2877,(R (R Z6829 u4 4) u28 28),Z2877,Z2877⟩⟩,⟨⟨Z682,(R (R Z4242 u56 56) u120 120),Z682,Z682⟩,⟨Z1588,(R (R Z5087 u84 84) u90 90),Z1588,Z1588⟩,⟨(R u126 Z2393 126),Z5817,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3211,Z6990,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3521,(R Z7761 u28 28),(R u65 Z28 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4683 u56 56) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u107 Z1808 107),Z5288,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2599,(R Z6131 u28 28),Z2599,Z2599⟩⟩,⟨⟨(R u7 Z304 7),Z3754,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1129,(R (R Z4866 u76 76) u124 124),Z1129,Z1129⟩,⟨(R u7 Z1995 7),(R Z5411 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2740,(R Z6742 u4 4),Z2740,Z2740⟩⟩,⟨⟨Z459,(R Z4012 u76 76),Z459,Z459⟩,⟨Z1370,(R Z5000 u124 124),Z1370,Z1370⟩,⟨(R u108 (R u107 Z2221 107) 108),(R (R Z5640 u56 56) u120 120),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u121 Z2951 121),(R Z6856 u4 4),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4299 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1639,(R Z5152 u84 84),Z1639,Z1639⟩,⟨Z2437,(R Z5837 u124 124),Z2437,Z2437⟩,⟨(R Z3258 u125 125),Z7112,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3572,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z964 u84 84),(R Z4730 u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u108 Z1855 108),(R Z5308 u124 124),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2635,Z6394,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z329 71),Z3799,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1169 71),(R (R (R (R Z4901 u56 56) u76 76) u120 120) u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2048,Z5468,Z2048,Z2048⟩,⟨(R Z2771 u125 125),(R Z6767 u4 4),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R Z519 u43 43),Z4099,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R Z5040 u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨Z2295,Z5694,Z2295,Z2295⟩,⟨Z3018,Z6887,Z3018,Z3018⟩⟩,⟨⟨Z771,(R (R Z4359 u56 56) u120 120),Z771,Z771⟩,⟨(R u1 Z1672 1),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2478 u64 64),(R Z5858 u124 124),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3331,(R Z7356 u28 28),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3633,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u93 Z1051 93),(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u102 Z1900 102),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2660,(R Z6562 u28 28),Z2660,Z2660⟩⟩,⟨⟨(R u71 Z365 71),Z3862,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1229 u84 84),Z4927,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2093 57),Z5494,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2842,(R Z6792 u4 4),Z2842,Z2842⟩⟩,⟨⟨(R u93 Z635 93),(R (R (R Z4177 u56 56) u84 84) u120 120),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1562,(R Z5060 u84 84),Z1562,Z1562⟩,⟨(R Z2347 u125 125),(R (R Z5771 u56 56) u120 120),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z6926,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z808,Z4510,Z808,Z808⟩,⟨(R Z1735 u38 38),(R Z5202 u90 90),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u108 Z2499 108),(R Z5958 u4 4),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3413,Z7505,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3470,(R Z7650 u28 28),(R u1 Z16 1)⟩,⟨Z864,Z4647,Z864,Z864⟩,⟨(R Z1787 u43 43),Z5257,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2566,(R Z6026 u4 4),Z2566,Z2566⟩⟩,⟨⟨(R Z271 u38 38),Z3707,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1102 u30 30),(R Z4830 u76 76),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u102 Z1973 102),(R Z5399 u90 90),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z6725 u4 4),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z427 65),Z3935,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1314 u28 28) u30 30),Z4960,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2161,Z5625,Z2161,Z2161⟩,⟨(R u57 Z2938 57),(R Z6838 u4 4),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z693,(R Z4254 u90 90),Z693,Z693⟩,⟨(R u93 Z1592 93),(R Z5096 u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2405,Z5822,Z2405,Z2405⟩,⟨(R Z3234 u64 64),Z7017,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3534,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z915 u90 90),(R Z4702 u124 124),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1821,Z5292,Z1821,Z1821⟩,⟨Z2608,Z6158,Z2608,Z2608⟩⟩,⟨⟨(R u7 Z316 7),Z3759,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z4880 u56 56) u76 76) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2010 71),(R (R (R (R Z5415 u56 56) u90 90) u120 120) u124 124),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2746,(R Z6747 u4 4),Z2746,Z2746⟩⟩,⟨⟨Z484,(R Z4026 u76 76),Z484,Z484⟩,⟨Z1376,Z5017,Z1376,Z1376⟩,⟨(R u108 (R u107 Z2225 107) 108),(R (R Z5651 u56 56) u120 120),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R u121 Z2956 121),(R Z6863 u4 4),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1649,(R Z5156 u84 84),Z1649,Z1649⟩,⟨Z2441,Z5842,Z2441,Z2441⟩,⟨(R Z3263 u125 125),(R Z7130 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3608,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z969,(R Z4739 u76 76),Z969,Z969⟩,⟨Z1860,(R Z5312 u124 124),Z1860,Z1860⟩,⟨Z2644,Z6442,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z333 71),Z3806,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1175 71),(R Z4906 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2055 u56 56),Z5472,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u62 Z2790 62),(R Z6774 u4 4),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4112 u56 56) u120 120),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R Z5044 u56 56) u120 120),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨Z2318,(R (R Z5702 u56 56) u120 120),Z2318,Z2318⟩,⟨(R u57 Z3029 57),(R Z6891 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z777,Z4422,Z777,Z777⟩,⟨(R u65 Z1692 65),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2482,(R (R Z5863 u56 56) u120 120),Z2482,Z2482⟩,⟨Z3341,Z7421,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3645,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u93 Z1058 93),(R Z4777 u76 76),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1911,(R Z5375 u90 90),Z1911,Z1911⟩,⟨Z2664,Z6622,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z369 71),Z3868,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z4933,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 Z2115 121),Z5498,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2862,(R Z6799 u4 4),Z2862,Z2862⟩⟩,⟨⟨Z652,(R (R Z4182 u84 84) u124 124),Z652,Z652⟩,⟨(R Z1574 u29 29),(R (R (R Z5070 u56 56) u84 84) u120 120),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u62 Z2358 62),Z5775,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u62 Z3181 62),(R Z6949 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u1 Z814 1),Z4570,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1743 102),(R Z5207 u90 90),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u57 Z2509 57),(R Z5974 u4 4),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3428,(R Z7529 u28 28),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3498,(R Z7695 u28 28),(R u65 Z20 65)⟩,⟨Z877,(R (R Z4662 u56 56) u120 120),Z877,Z877⟩,⟨(R Z1791 u43 43),Z5272,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2582,Z6058,Z2582,Z2582⟩⟩,⟨⟨Z287,Z3715,Z287,Z287⟩,⟨Z1108,(R (R (R Z4835 u56 56) u76 76) u120 120),Z1108,Z1108⟩,⟨Z1977,(R Z5403 u90 90),Z1977,Z1977⟩,⟨(R (R (R Z2718 u84 84) u120 120) u124 124),(R Z6733 u4 4),(R (R (R Z2718 u84 84) u120 120) u124 124),(R (R (R Z2718 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z436,(R Z3974 u76 76),Z436,Z436⟩,⟨Z1361,Z4985,Z1361,Z1361⟩,⟨(R u108 Z2173 108),(R Z5630 u124 124),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u57 Z2942 57),(R (R Z6842 u4 4) u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z703 u94 94),(R Z4276 u90 90),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1606,(R Z5121 u84 84),Z1606,Z1606⟩,⟨(R Z2427 u43 43),Z5827,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3244,Z7062,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3550,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z935,(R Z4716 u124 124),Z935,Z935⟩,⟨(R u108 Z1846 108),(R Z5296 u124 124),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2613,Z6226,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z320 71),Z3775,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z4886 u56 56) u76 76) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2018 71),(R (R Z5440 u56 56) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2757,(R Z6753 u4 4),Z2757,Z2757⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4042 u76 76) u124 124),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1384,Z5029,Z1384,Z1384⟩,⟨(R u107 Z2232 107),(R (R Z5669 u56 56) u120 120),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u121 Z2963 121),(R Z6869 u4 4),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4311 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1653 u94 94),(R (R (R Z5169 u56 56) u84 84) u120 120),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2451,(R Z5848 u124 124),Z2451,Z2451⟩,⟨(R (R Z3315 u120 120) u124 124),Z7155,(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨Z87,Z3612,Z87,Z87⟩,⟨Z983,(R Z4747 u76 76),Z983,Z983⟩,⟨(R u108 Z1864 108),(R Z5321 u90 90),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2649,Z6502,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z338 7),Z3830,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1193,(R Z4914 u84 84),Z1193,Z1193⟩,⟨(R u102 Z2067 102),(R (R Z5485 u56 56) u120 120),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R (R Z6783 u4 4) u28 28),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),(R (R Z4127 u84 84) u90 90),(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z572 u4 4) u28 28) u44 44)⟩,⟨(R u93 Z1490 93),(R (R Z5051 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2325,(R (R Z5706 u56 56) u120 120),Z2325,Z2325⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6895,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z788,Z4486,Z788,Z788⟩,⟨(R u65 Z1701 65),(R (R (R (R Z5190 u56 56) u84 84) u120 120) u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2488,(R (R (R Z5869 u56 56) u120 120) u124 124),Z2488,Z2488⟩,⟨Z3376,(R Z7448 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3656,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1072,(R (R Z4782 u76 76) u124 124),Z1072,Z1072⟩,⟨(R u102 Z1953 102),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2669,Z6702,Z2669,Z2669⟩⟩,⟨⟨(R u1 Z389 1),Z3876,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1244 57),(R Z4937 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5504 u124 124),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z2866,(R Z6807 u4 4),Z2866,Z2866⟩⟩,⟨⟨Z663,Z4215,Z663,Z663⟩,⟨(R Z1579 u29 29),(R (R Z5075 u84 84) u90 90),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u126 Z2377 126),Z5779,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6958,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4580 u56 56) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u102 Z1750 102),Z5216,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u57 Z2518 57),(R (R Z5990 u4 4) u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3437,Z7586,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3505,(R Z7746 u28 28),(R u65 Z24 65)⟩,⟨Z882,Z4674,Z882,Z882⟩,⟨(R u107 Z1796 107),Z5276,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2589,Z6111,Z2589,Z2589⟩⟩,⟨⟨(R u102 Z291 102),Z3738,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1124 u94 94),(R (R Z4847 u76 76) u124 124),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1987 7),(R Z5407 u90 90),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2725,(R (R Z6738 u4 4) u28 28),Z2725,Z2725⟩⟩,⟨⟨Z452,(R (R Z3988 u76 76) u90 90),Z452,Z452⟩,⟨(R Z1365 u28 28),Z4990,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z5636 u124 124),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u57 Z2946 57),(R (R Z6847 u4 4) u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4291 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R (R Z5135 u56 56) u84 84) u120 120),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2431,(R Z5833 u124 124),Z2431,Z2431⟩,⟨Z3254,Z7081,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3566,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z943,(R (R (R Z4724 u56 56) u120 120) u124 124),Z943,Z943⟩,⟨Z1851,(R Z5301 u124 124),Z1851,Z1851⟩,⟨Z2629,Z6358,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z325 71),Z3782,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1161 71),(R Z4893 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2023 71),Z5453,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2766 u125 125),(R Z6759 u4 4),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z496,(R Z4060 u90 90),Z496,Z496⟩,⟨Z1390,(R Z5034 u124 124),Z1390,Z1390⟩,⟨(R u108 (R u107 Z2270 107) 108),Z5688,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6883 u4 4),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z749 71),Z4338,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1658 u94 94),(R (R (R Z5175 u56 56) u84 84) u120 120),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2463,(R Z5852 u124 124),Z2463,Z2463⟩,⟨Z3323,(R Z7297 u28 28),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3618,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z996 u4 4) u28 28),(R (R Z4755 u76 76) u84 84),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨(R Z1894 u38 38),(R Z5326 u90 90),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2656,Z6527,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z361 71),Z3858,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1206 u56 56),(R (R Z4919 u84 84) u124 124),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2081 u120 120),Z5490,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z2836,(R Z6787 u4 4),Z2836,Z2836⟩⟩,⟨⟨(R Z625 u29 29),(R Z4150 u84 84),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5055 u56 56) u120 120),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R Z2342 u125 125),(R (R Z5765 u56 56) u120 120),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6900,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z804,(R (R Z4502 u56 56) u120 120),Z804,Z804⟩,⟨Z1712,(R Z5195 u90 90),Z1712,Z1712⟩,⟨(R u108 Z2493 108),(R Z5915 u28 28),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3385,Z7486,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3665,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1082,(R (R Z4793 u76 76) u90 90),Z1082,Z1082⟩,⟨(R u102 Z1957 102),(R Z5391 u90 90),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2676,(R Z6715 u4 4),Z2676,Z2676⟩⟩,⟨⟨(R u1 Z398 1),Z3880,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),(R Z4946 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2136,(R Z5508 u124 124),Z2136,Z2136⟩,⟨(R Z2873 u120 120),(R Z6816 u4 4),(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨(R Z677 u30 30),Z4231,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u93 Z1583 93),(R (R Z5082 u84 84) u90 90),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u126 Z2386 126),Z5785,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u126 Z3204 126),(R Z6972 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z845 65),Z4626,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1755 102),Z5221,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u121 Z2542 121),(R Z6001 u4 4),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3446,(R Z7591 u28 28),Z3446,Z3446⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3456,Z7603,(R u1 Z13 1)⟩,⟨(R u65 Z854 65),(R (R Z4640 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1765,Z5250,Z1765,Z1765⟩,⟨(R u121 Z2551 121),(R Z6011 u4 4),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z268,Z3692,Z268,Z268⟩,⟨(R Z1097 u30 30),(R Z4806 u76 76),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u102 Z1969 102),(R Z5396 u90 90),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2689 u56 56),(R (R Z6721 u4 4) u28 28),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u65 Z421 65),(R Z3895 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z4956,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2157 u44 44),Z5611,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u57 Z2934 57),(R Z6832 u4 4),(R u57 Z2934 57),(R u57 Z2934 57)⟩⟩,⟨⟨Z683,(R (R Z4243 u56 56) u120 120),Z683,Z683⟩,⟨Z1589,(R Z5092 u84 84),Z1589,Z1589⟩,⟨(R u126 (R u102 Z2394 102) 126),Z5819,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3231,(R Z6994 u28 28),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3522,(R Z7766 u28 28),(R u65 Z29 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4684 u56 56) u120 120),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1814,(R (R Z5289 u56 56) u120 120),Z1814,Z1814⟩,⟨Z2602,Z6134,Z2602,Z2602⟩⟩,⟨⟨(R u7 Z309 7),Z3756,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1132 7),(R Z4867 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1996 7),(R (R (R Z5412 u56 56) u90 90) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2741,(R Z6743 u4 4),Z2741,Z2741⟩⟩,⟨⟨Z460,(R Z4018 u76 76),Z460,Z460⟩,⟨Z1372,Z5013,Z1372,Z1372⟩,⟨(R u108 (R u107 Z2222 107) 108),Z5642,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u121 Z2952 121),(R Z6858 u4 4),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4300 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1640,(R Z5153 u84 84),Z1640,Z1640⟩,⟨(R u107 Z2438 107),Z5839,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨(R Z3259 u125 125),(R Z7118 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3574,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z966 u84 84),(R (R Z4733 u76 76) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1857,Z5309,Z1857,Z1857⟩,⟨Z2640,Z6398,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z330 71),Z3801,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1171 71),(R (R Z4903 u76 76) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2052 u38 38),Z5469,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2772,(R (R Z6769 u4 4) u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u107 Z532 107),(R (R Z4109 u56 56) u120 120),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),Z5041,(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨Z2297,(R (R Z5695 u56 56) u120 120),Z2297,Z2297⟩,⟨(R u57 Z3019 57),Z6888,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z772,(R (R Z4360 u56 56) u120 120),Z772,Z772⟩,⟨(R u1 Z1674 1),(R (R Z5181 u84 84) u124 124),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2479 u44 44) u64 64),Z5859,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3333,(R Z7360 u28 28),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3635,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1053,(R (R Z4768 u76 76) u90 90),Z1053,Z1053⟩,⟨(R u102 Z1902 102),(R (R (R Z5360 u56 56) u90 90) u120 120),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2661,(R Z6563 u28 28),Z2661,Z2661⟩⟩,⟨⟨(R u71 Z366 71),Z3863,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z4929,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u57 Z2100 57),Z5495,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2843,(R Z6793 u4 4),Z2843,Z2843⟩⟩,⟨⟨(R u93 Z641 93),(R (R (R Z4178 u56 56) u84 84) u120 120),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1563,(R Z5065 u84 84),Z1563,Z1563⟩,⟨Z2348,(R Z5772 u124 124),Z2348,Z2348⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6936 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z809 u76 76),Z4558,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1737 u38 38),(R Z5204 u90 90),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2500,(R Z5959 u4 4),Z2500,Z2500⟩,⟨Z3424,Z7506,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3471,(R Z7688 u28 28),(R u1 Z17 1)⟩,⟨Z873,Z4650,Z873,Z873⟩,⟨Z1788,Z5269,Z1788,Z1788⟩,⟨Z2576,Z6030,Z2576,Z2576⟩⟩,⟨⟨Z284,Z3708,Z284,Z284⟩,⟨Z1103,(R Z4831 u76 76),Z1103,Z1103⟩,⟨(R u102 Z1974 102),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R (R (R Z2714 u84 84) u120 120) u124 124),(R Z6726 u4 4),(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z428 65),Z3947,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1341,(R (R Z4963 u56 56) u120 120),Z1341,Z1341⟩,⟨(R Z2162 u44 44),Z5626,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u57 Z2939 57),(R (R Z6839 u4 4) u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z699 u94 94),(R Z4266 u90 90),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u93 Z1594 93),(R (R (R Z5099 u56 56) u84 84) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2415,Z5823,Z2415,Z2415⟩,⟨(R Z3235 u64 64),Z7038,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3545,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4710 u56 56) u120 120),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1824,Z5293,Z1824,Z1824⟩,⟨Z2610,Z6162,Z2610,Z2610⟩⟩,⟨⟨(R u7 Z317 7),Z3760,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),(R (R Z4881 u76 76) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2012 71),(R (R (R Z5416 u56 56) u90 90) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2749,(R Z6749 u4 4),Z2749,Z2749⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4030 u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1378,(R (R Z5018 u56 56) u120 120),Z1378,Z1378⟩,⟨(R u107 Z2226 107),(R Z5652 u124 124),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u121 Z2957 121),(R Z6864 u4 4),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4304 u56 56) u90 90) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1650,(R Z5165 u84 84),Z1650,Z1650⟩,⟨Z2443,Z5843,Z2443,Z2443⟩,⟨(R u126 Z3293 126),(R Z7132 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3609,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z971,(R Z4743 u76 76),Z971,Z971⟩,⟨(R u108 Z1861 108),(R Z5317 u90 90),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2645,Z6450,Z2645,Z2645⟩⟩,⟨⟨Z334,Z3823,Z334,Z334⟩,⟨Z1177,(R Z4908 u84 84),Z1177,Z1177⟩,⟨(R u102 Z2057 102),Z5481,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u126 Z2803 126),(R Z6779 u4 4),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z547,(R Z4114 u124 124),Z547,Z547⟩,⟨(R u93 Z1484 93),(R Z5045 u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2319,(R Z5703 u124 124),Z2319,Z2319⟩,⟨(R u57 Z3031 57),Z6892,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z780,(R (R Z4458 u56 56) u120 120),Z780,Z780⟩,⟨(R u65 Z1694 65),(R Z5186 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u108 Z2485 108),Z5865,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3372,Z7436,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3647,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u93 Z1060 93),(R Z4778 u76 76),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1914,(R Z5376 u90 90),Z1914,Z1914⟩,⟨Z2665,Z6646,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z370 71),Z3873,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z4934 u56 56) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 Z2117 121),(R (R Z5500 u56 56) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2863,(R Z6801 u4 4),Z2863,Z2863⟩⟩,⟨⟨Z653,(R Z4191 u90 90),Z653,Z653⟩,⟨(R Z1575 u29 29),(R (R Z5071 u84 84) u124 124),(R Z1575 u29 29),(R Z1575 u29 29)⟩,⟨(R u62 Z2360 62),(R (R Z5776 u56 56) u120 120),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u62 Z3182 62),Z6950,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4577 u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 Z1744 102),Z5212,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u57 Z2512 57),(R Z5978 u4 4),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3430,Z7559,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3500,Z7703,(R u65 Z21 65)⟩,⟨Z878,(R (R Z4663 u56 56) u120 120),Z878,Z878⟩,⟨Z1792,Z5273,Z1792,Z1792⟩,⟨Z2584,(R Z6063 u28 28),Z2584,Z2584⟩⟩,⟨⟨(R u102 Z288 102),Z3733,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1109,(R (R Z4836 u76 76) u124 124),Z1109,Z1109⟩,⟨(R u7 Z1981 7),(R Z5404 u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2719,(R Z6734 u4 4),Z2719,Z2719⟩⟩,⟨⟨Z440,(R Z3976 u76 76),Z440,Z440⟩,⟨(R Z1362 u28 28),Z4987,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u108 Z2175 108),Z5632,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u57 Z2943 57),(R (R Z6843 u4 4) u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z704 u94 94),(R Z4282 u90 90),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1614,(R (R (R Z5124 u56 56) u84 84) u120 120),Z1614,Z1614⟩,⟨(R u107 Z2428 107),(R (R Z5829 u56 56) u120 120),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3245,Z7069,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3551,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z938,(R (R (R Z4721 u56 56) u120 120) u124 124),Z938,Z938⟩,⟨Z1847,Z5297,Z1847,Z1847⟩,⟨Z2619,(R Z6311 u28 28),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z321 71),Z3776,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),(R Z4888 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2019 71),Z5446,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2758,(R (R Z6754 u4 4) u28 28),Z2758,Z2758⟩⟩,⟨⟨(R Z491 u90 90),(R Z4046 u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1385,Z5030,Z1385,Z1385⟩,⟨(R u107 Z2233 107),Z5680,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6875 u4 4),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4312 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1654 u94 94),(R (R Z5170 u84 84) u124 124),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2454,Z5849,Z2454,Z2454⟩,⟨Z3319,(R Z7217 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z88,Z3613,Z88,Z88⟩,⟨(R Z992 u28 28),(R (R (R Z4748 u56 56) u76 76) u120 120),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1867,(R Z5323 u90 90),Z1867,Z1867⟩,⟨Z2651,Z6506,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z342 7),Z3833,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1196,(R Z4915 u84 84),Z1196,Z1196⟩,⟨(R u102 Z2069 102),(R Z5486 u124 124),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u126 Z2816 126),(R Z6784 u4 4),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z599,(R Z4131 u84 84),Z599,Z599⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5052 u124 124),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2334,Z5761,Z2334,Z2334⟩,⟨(R u121 Z3057 121),Z6896,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z798,Z4494,Z798,Z798⟩,⟨(R u65 Z1703 65),(R (R (R Z5191 u56 56) u84 84) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2489,(R (R Z5870 u56 56) u120 120),Z2489,Z2489⟩,⟨Z3380,(R Z7450 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3658,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1076,(R (R Z4789 u76 76) u90 90),Z1076,Z1076⟩,⟨(R u102 Z1954 102),(R (R Z5380 u90 90) u124 124),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2670,Z6710,Z2670,Z2670⟩⟩,⟨⟨(R u1 Z392 1),Z3877,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1245 57),(R Z4942 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5505,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z2868,(R (R Z6808 u4 4) u28 28),Z2868,Z2868⟩⟩,⟨⟨(R Z673 u30 30),Z4222,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u93 Z1580 93),(R (R Z5078 u84 84) u90 90),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u126 Z2380 126),(R (R Z5780 u56 56) u120 120),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u126 Z3200 126),(R Z6961 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u1 Z827 1),(R Z4582 u124 124),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u102 Z1751 102),Z5218,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u121 Z2535 121),(R (R Z5991 u4 4) u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3439,(R Z7588 u28 28),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3506,(R Z7752 u28 28),(R u65 Z25 65)⟩,⟨Z884,Z4679,Z884,Z884⟩,⟨Z1797,Z5285,Z1797,Z1797⟩,⟨Z2590,Z6114,Z2590,Z2590⟩⟩,⟨⟨(R u102 Z292 102),Z3739,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1126 u94 94),(R Z4862 u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1990 7),(R Z5408 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2731,(R Z6739 u4 4),Z2731,Z2731⟩⟩,⟨⟨Z453,(R Z3990 u76 76),Z453,Z453⟩,⟨(R Z1366 u28 28),Z4995,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5637,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u57 Z2947 57),(R Z6849 u4 4),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4294 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5149 u84 84),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2432 107),Z5834,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3255,(R Z7085 u28 28),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3568,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z954,(R (R Z4726 u56 56) u120 120),Z954,Z954⟩,⟨(R u108 Z1852 108),Z5302,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2632,(R Z6362 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z326 71),Z3784,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z4895 u56 56) u76 76) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2024,Z5465,Z2024,Z2024⟩,⟨(R Z2767 u125 125),(R Z6761 u4 4),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z499,Z4082,Z499,Z499⟩,⟨Z1391,Z5036,Z1391,Z1391⟩,⟨(R u108 (R u107 Z2273 107) 108),(R (R Z5690 u56 56) u120 120),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6884,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z751 71),Z4342,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1659,(R (R Z5176 u84 84) u124 124),Z1659,Z1659⟩,⟨Z2469,(R (R Z5854 u56 56) u120 120),Z2469,Z2469⟩,⟨Z3326,Z7314,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3619,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1023,(R (R Z4758 u76 76) u84 84),Z1023,Z1023⟩,⟨Z1897,(R Z5344 u90 90),Z1897,Z1897⟩,⟨Z2657,(R Z6534 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z362 71),Z3859,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1207 u56 56),(R Z4920 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2083,(R (R Z5491 u56 56) u120 120),Z2083,Z2083⟩,⟨Z2838,(R Z6788 u4 4),Z2838,Z2838⟩⟩,⟨⟨(R u93 Z628 93),(R Z4151 u84 84),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5056 u124 124),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2344 u125 125),(R Z5766 u124 124),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R (R Z3092 u44 44) u64 64),Z6918,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4503 u56 56) u120 120),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1720,(R Z5198 u90 90),Z1720,Z1720⟩,⟨Z2495,Z5947,Z2495,Z2495⟩,⟨Z3386,(R Z7491 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3670,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1088,(R (R Z4795 u76 76) u90 90),Z1088,Z1088⟩,⟨(R u102 Z1962 102),(R Z5392 u90 90),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2680,(R Z6716 u4 4),Z2680,Z2680⟩⟩,⟨⟨(R u1 Z401 1),Z3881,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1277 121),(R Z4948 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2141,Z5594,Z2141,Z2141⟩,⟨(R Z2874 u120 120),(R (R Z6819 u4 4) u28 28),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R Z678 u30 30),Z4237,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1584,(R (R Z5084 u84 84) u90 90),Z1584,Z1584⟩,⟨(R u126 (R u102 Z2388 102) 126),(R (R (R Z5786 u56 56) u120 120) u124 124),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨(R u126 Z3205 126),Z6975,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z847 65),Z4627,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1756 102),Z5239,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u121 Z2544 121),(R Z6002 u4 4),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3449,(R Z7592 u28 28),Z3449,Z3449⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40677 ok40677)
