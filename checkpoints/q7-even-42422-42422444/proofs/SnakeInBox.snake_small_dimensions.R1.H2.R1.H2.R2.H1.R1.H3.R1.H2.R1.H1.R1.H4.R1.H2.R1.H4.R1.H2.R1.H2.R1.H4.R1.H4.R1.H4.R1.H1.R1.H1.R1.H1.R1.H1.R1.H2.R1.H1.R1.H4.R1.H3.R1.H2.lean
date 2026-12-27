import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s33635 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391789) (lf 7674755346455666966554) (lf 57349)) (node (lf 12953313437) (lf 123151745466379) (lf 12953313437) (lf 12953313437)) (node (lf 97926681115943859833552900) (lf 8265123224305089069100) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1859779) (lf 1103489671851704356) (lf 1859779) (lf 1859779))) (node (node (lf 9740205143287027277830) (lf 3473755) (lf 1071971072872398928) (lf 9740205143287027277830)) (node (lf 102815948431523) (lf 83568655761432) (lf 102815948431523) (lf 102815948431523)) (node (lf 12175202411205714526218) (lf 1008908577555513402) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 130857051963562) (lf 936859781019861066) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1187857) (lf 774702701744422923) (lf 1187857) (lf 1187857)) (node (lf 3557187619) (lf 1035913683047972892) (lf 3557187619) (lf 3557187619)) (node (lf 5436448841) (lf 1117002666804543560) (lf 5436448841) (lf 5436448841)) (node (lf 958549) (lf 5682263784414951669772) (lf 958549) (lf 958549))) (node (node (lf 101715094462613) (lf 94567060389932) (lf 101715094462613) (lf 101715094462613)) (node (lf 96114251527134608856825886) (lf 13422592072) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 104576584825607806998102042) (lf 1144050653250650212) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3187075) (lf 8191264172823892541452) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335429) (lf 3440955) (lf 828759099599880230) (lf 1335429)) (node (lf 1008893188419813520) (lf 139646433263627) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 113812943986883) (lf 981890277923356724) (lf 113812943986883) (lf 113812943986883)) (node (lf 108203214782563847118798918) (lf 1103503965637296166) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1663115) (lf 3457381) (lf 8781695136252470034526) (lf 1663115)) (node (lf 97318390292645) (lf 9371954879332323426328) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928551661581) (lf 900825485301841984) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114718439) (lf 7453115184498247565320) (lf 17114718439) (lf 17114718439))) (node (node (lf 14027202705) (lf 918820090991050763) (lf 14027202705) (lf 14027202705)) (node (lf 16577454265) (lf 109962706092076) (lf 16577454265) (lf 16577454265)) (node (lf 1008921229187940496) (lf 9150593979034708475980) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2039929) (lf 6493929530858903093260) (lf 2039929) (lf 2039929))) (node (node (lf 120407060603027) (lf 136347495333899) (lf 120407060603027) (lf 120407060603027)) (node (lf 17114325167) (lf 16643981396) (lf 17114325167) (lf 17114325167)) (node (lf 14832853197) (lf 1103503963624030216) (lf 14832853197) (lf 14832853197)) (node (lf 3326217) (lf 7305703368091958116372) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630585349) (lf 3195205) (lf 7305793452179133595690) (lf 4630585349)) (node (lf 12013854883) (lf 10201235480) (lf 12013854883) (lf 12013854883)) (node (lf 7047028807) (lf 119852807913524) (lf 7047028807) (lf 7047028807)) (node (lf 9076870068535266394278) (lf 1103492971191943216) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 6346382602072256233604) (lf 3539313) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228259887) (lf 136349911810076) (lf 4228259887) (lf 4228259887)) (node (lf 130306155323533) (lf 1035933474257403968) (lf 130306155323533) (lf 130306155323533)) (node (lf 7047094321) (lf 6272631650169745866760) (lf 7047094321) (lf 7047094321))) (node (node (lf 29139004465171) (lf 12886007872) (lf 29139004465171) (lf 29139004465171)) (node (lf 136902151184537) (lf 14630469684) (lf 136902151184537) (lf 136902151184537)) (node (lf 5839052823) (lf 1117015860944044116) (lf 5839052823) (lf 5839052823)) (node (lf 2105533) (lf 8781343810401557757964) (lf 2105533) (lf 2105533))) (node (node (lf 10537361557) (lf 105558888153099) (lf 10537361557) (lf 10537361557)) (node (lf 12953559225) (lf 139653010145376) (lf 12953559225) (lf 12953559225)) (node (lf 105785658228184424395685918) (lf 1103464382010146836) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3326229) (lf 6272631657866327261206) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13221798021) (lf 3440973) (lf 891820490707484740) (lf 13221798021)) (node (lf 1324083581831888902) (lf 1116976278525083672) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 128107132035271) (lf 139646433263668) (lf 128107132035271) (lf 128107132035271)) (node (lf 16644907238) (lf 1103489673596534846) (lf 16644907238) (lf 16644907238))) (node (node (lf 81605370723245044590002182) (lf 3473789) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452263) (lf 7527109337371195686940) (lf 16040452263) (lf 16040452263)) (node (lf 7449731147) (lf 981894675970048072) (lf 7449731147) (lf 7449731147)) (node (lf 679987) (lf 999900281473581064) (lf 679987) (lf 679987))) (node (node (lf 47830836387863) (lf 1138788) (lf 47830836387863) (lf 47830836387863)) (node (lf 855787295844221082) (lf 139650460008506) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 5704851481) (lf 1117019159478976598) (lf 5704851481) (lf 5704851481)) (node (lf 140204310388959) (lf 8781415867995595816972) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 4228112411) (lf 1144026463994478603) (lf 4228112411) (lf 4228112411)) (node (lf 14161584323) (lf 9150449846254446313516) (lf 14161584323) (lf 14161584323)) (node (lf 193520556818512) (lf 1103489670912180246) (lf 193520556818512) (lf 193520556818512)) (node (lf 3522845) (lf 828753601236353050) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 548869) (lf 3522861) (lf 8560054952304818077732) (lf 548869)) (node (lf 15101075615) (lf 136348770959446) (lf 15101075615) (lf 15101075615)) (node (lf 918844288368394372) (lf 9150593961442522431532) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 107598678076773038304280644) (lf 1103503965503078436) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 7379382255801213173892) (lf 3211615) (lf 7305793463174249873470) (lf 7379382255801213173892)) (node (lf 12550758563) (lf 1035911484024717336) (lf 12550758563) (lf 12550758563)) (node (lf 120410282221763) (lf 1008908577555529786) (lf 120410282221763) (lf 120410282221763)) (node (lf 892973) (lf 1103512764146368586) (lf 892973) (lf 892973))) (node (node (lf 3288473609) (lf 900803497418096664) (lf 3288473609) (lf 3288473609)) (node (lf 1466515) (lf 1035913683047989276) (lf 1466515) (lf 1466515)) (node (lf 114912858317001) (lf 981896874993287244) (lf 114912858317001) (lf 114912858317001)) (node (lf 8523817079) (lf 6493920523659648335884) (lf 8523817079) (lf 8523817079))) (node (node (lf 12416393365) (lf 1116987273641295883) (lf 12416393365) (lf 12416393365)) (node (lf 106115691405487) (lf 13690912844) (lf 106115691405487) (lf 106115691405487)) (node (lf 121510733439131) (lf 1103463281693196296) (lf 121510733439131) (lf 121510733439131)) (node (lf 3260675) (lf 6051207677487115059220) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597575) (lf 3162431) (lf 909828290939273254) (lf 1597575)) (node (lf 1008911880117485712) (lf 7084252369413516525592) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 8486430125394151096454) (lf 981894675969933364) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407277777095) (lf 134702523826218) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 81000833945388945089052676) (lf 3408231) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 9372062965723380514840) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082885) (lf 105559827841088) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114718383) (lf 6493920521460625080328) (lf 17114718383) (lf 17114718383))) (node (node (lf 1812127763) (lf 981870486713761803) (lf 1812127763) (lf 1812127763)) (node (lf 12819259559) (lf 119858310889516) (lf 12819259559) (lf 12819259559)) (node (lf 6107619411) (lf 9372062994310682837068) (lf 6107619411) (lf 6107619411)) (node (lf 9445854497302812360888) (lf 7674521151578461880332) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 120409073868947) (lf 918836583665713163) (lf 120409073868947) (lf 120409073868947)) (node (lf 175926223028272) (lf 819286) (lf 175926223028272) (lf 175926223028272)) (node (lf 14832738461) (lf 1103463281961631756) (lf 14832738461) (lf 14832738461)) (node (lf 3260685) (lf 936849887495585812) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2483200005) (lf 3162439) (lf 891813893100847152) (lf 2483200005)) (node (lf 1351717) (lf 10201366552) (lf 1351717) (lf 1351717)) (node (lf 57729796874309) (lf 136347495596084) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870067985174806694) (lf 1044931878828441648) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7527046286980775231620) (lf 3375481) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449468971) (lf 774704903452196892) (lf 7449468971) (lf 7449468971)) (node (lf 8117504253868195217548) (lf 8043699260418551283784) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1657384043480219696) (lf 828753600028393480) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 46732801187861) (lf 13422911560) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638576050203) (lf 16643981364) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120885333) (lf 139646433263700) (lf 8120885333) (lf 8120885333)) (node (lf 1941725) (lf 828753600296828940) (lf 1941725) (lf 1941725))) (node (node (lf 86322065875085) (lf 105559827677195) (lf 86322065875085) (lf 86322065875085)) (node (lf 17248559289) (lf 136354877866086) (lf 17248559289) (lf 17248559289)) (node (lf 140202833862863) (lf 134702523645972) (lf 140202833862863) (lf 140202833862863)) (node (lf 3277079) (lf 828759098526138390) (lf 3277079) (lf 3277079)))) (node (node (node (lf 188423) (lf 3178833) (lf 1071964475802632260) (lf 188423)) (node (lf 10847144907794593103878) (lf 7527136356769936703512) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912455598217) (lf 900822185827434554) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040960227) (lf 1103490773510832196) (lf 16040960227) (lf 16040960227))) (node (node (lf 1433745) (lf 3383707) (lf 1433745) (lf 1433745)) (node (lf 4362477613) (lf 864776895999770652) (lf 4362477613) (lf 4362477613)) (node (lf 14027448523) (lf 1117002666804428872) (lf 14027448523) (lf 14027448523)) (node (lf 2007251) (lf 7453367386077380771848) (lf 2007251) (lf 2007251))) (node (node (lf 10256777031044749778950) (lf 16643981319) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12953559227) (lf 12885606464) (lf 12953559227) (lf 12953559227)) (node (lf 8120967193) (lf 8486511200076538052698) (lf 8120967193) (lf 8120967193)) (node (lf 1153061708850118846) (lf 891813890684928012) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 6375858207) (lf 119852807913483) (lf 6375858207) (lf 6375858207)) (node (lf 15235342531) (lf 900814490185564204) (lf 15235342531) (lf 15235342531)) (node (lf 15101321425) (lf 1103509462121775126) (lf 15101321425) (lf 15101321425)) (node (lf 3309861) (lf 7674611231267590848538) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548875) (lf 3375413) (lf 8560081973902582349860) (lf 548875)) (node (lf 12953297041) (lf 1117012562409111563) (lf 12953297041) (lf 12953297041)) (node (lf 112163609419908) (lf 9372062976718496792620) (lf 112163609419908) (lf 112163609419908)) (node (lf 107598678076773038304034852) (lf 1103478676869480486) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 1138699) (lf 3342687) (lf 8560181070686570725444) (lf 1138699)) (node (lf 26941055131661) (lf 83569595301912) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698504387) (lf 9150566947541339553850) (lf 14698504387) (lf 14698504387)) (node (lf 1941709) (lf 1103509466953613406) (lf 1941709) (lf 1941709))) (node (node (lf 1187981) (lf 1008889888475185176) (lf 1187981) (lf 1187981)) (node (lf 1387172460461703188) (lf 9150566931048665137180) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 114912724066449) (lf 1117004865827668044) (lf 114912724066449) (lf 114912724066449)) (node (lf 8523800663) (lf 7305577262904345001996) (lf 8523800663) (lf 8523800663))) (node (node (lf 50031738724379) (lf 109955995041803) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114341567) (lf 126457528238156) (lf 17114341567) (lf 17114341567)) (node (lf 122610245001371) (lf 1103473177297993736) (lf 122610245001371) (lf 122610245001371)) (node (lf 3449251) (lf 7674521155976508391444) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335443) (lf 3350935) (lf 1071957877524906022) (lf 1335443)) (node (lf 2886000675) (lf 8486204919017992585240) (lf 2886000675) (lf 2886000675)) (node (lf 1646665) (lf 1117002666804314164) (lf 1646665) (lf 1646665)) (node (lf 131407143526599) (lf 909820591472197674) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112709673787525) (lf 3342697) (lf 112709673787525) (lf 112709673787525)) (node (lf 8707709976289488486564) (lf 105563585773596) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121509793849541) (lf 981890277923536960) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449976937) (lf 7453151213295266594824) (lf 7449976937) (lf 7449976937))) (node (node (lf 14161191059) (lf 1144000075715018763) (lf 14161191059) (lf 14161191059)) (node (lf 1107989974287270054) (lf 136350985551916) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 14698569875) (lf 126450683002964) (lf 14698569875) (lf 14698569875)) (node (lf 1040507) (lf 6272586616372495335436) (lf 1040507) (lf 1040507))) (node (node (lf 8043618171440365453450) (lf 981886979388424203) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115691421873) (lf 123159932829786) (lf 106115691421873) (lf 106115691421873)) (node (lf 69825498701911) (lf 1103478675124649996) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244303) (lf 7305793440084505690132) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10000343173) (lf 3293511) (lf 1044936280431722544) (lf 10000343173)) (node (lf 10773132750418740527108) (lf 774702702281457688) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729259970569) (lf 6711590964) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121032807) (lf 134703731900490) (lf 8121032807) (lf 8121032807))) (node (node (lf 385041) (lf 3473785) (lf 385041) (lf 385041)) (node (lf 11879702699) (lf 900805692213329948) (lf 11879702699) (lf 11879702699)) (node (lf 8707854109071898083468) (lf 9150503904843137646664) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974947) (lf 7305676339897124077576) (lf 974947) (lf 974947))) (node (node (lf 86321931657349) (lf 1138772) (lf 86321931657349) (lf 86321931657349)) (node (lf 11585104751532957843482) (lf 112162668904506) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6510272537) (lf 1035947767908483158) (lf 6510272537) (lf 6510272537)) (node (lf 2089087) (lf 8781397853597086302220) (lf 2089087) (lf 2089087))) (node (node (lf 10537312397) (lf 1008916276754251848) (lf 10537312397) (lf 10537312397)) (node (lf 4765294659) (lf 1116987273641361452) (lf 4765294659) (lf 4765294659)) (node (lf 1144037465621479630) (lf 1103496267847827476) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3195163) (lf 1044936278686892054) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1237127) (lf 3424597) (lf 1044943977549987910) (lf 1237127)) (node (lf 1035923583015338118) (lf 9150449835259330035736) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 936859236700815496) (lf 9150485882748046737466) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040878283) (lf 1103512763743715396) (lf 16040878283) (lf 16040878283))) (node (node (lf 1695883) (lf 3506559) (lf 1695883) (lf 1695883)) (node (lf 864788446912544912) (lf 900805693153017884) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 13893198023) (lf 8486484168583169130568) (lf 13893198023) (lf 13893198023)) (node (lf 2023603) (lf 7453376393276635529224) (lf 2023603) (lf 2023603))) (node (node (lf 711652314142883974) (lf 17046757502) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12953559197) (lf 126456722931776) (lf 12953559197) (lf 12953559197)) (node (lf 12691900407449786056728) (lf 1144034160576069722) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 17249067257) (lf 1071957875780075532) (lf 17249067257) (lf 17249067257))) (node (node (lf 1826975) (lf 6711574539) (lf 1826975) (lf 1826975)) (node (lf 55530505150531) (lf 9371864818334892130348) (lf 55530505150531) (lf 55530505150531)) (node (lf 1153045214564942032) (lf 909811795379175450) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3260711) (lf 909828290133966874) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506485) (lf 1044936279626416164) (lf 77978150488493595035746308)) (node (lf 15100747921) (lf 1117015860944044043) (lf 15100747921) (lf 15100747921)) (node (lf 98531217785703672605851654) (lf 981886979388424244) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273252903) (lf 1103489671985922086) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 614411) (lf 3539297) (lf 8781695121958818873412) (lf 614411)) (node (lf 59926403915789) (lf 8265123213309972791320) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162635) (lf 7527172407557188288576) (lf 59928820162635) (lf 59928820162635)) (node (lf 8523735143) (lf 6272523563778688778248) (lf 8523735143) (lf 8523735143))) (node (node (lf 11879456905) (lf 85770967089180) (lf 11879456905) (lf 11879456905)) (node (lf 12416606375) (lf 9372062967922403770396) (lf 12416606375) (lf 12416606375)) (node (lf 8265082710607389065360) (lf 1117004865827684428) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2040055) (lf 8559955859918876213260) (lf 2040055) (lf 2040055))) (node (node (lf 85232590957989897410068490) (lf 5771788299) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819325087) (lf 14630469716) (lf 12819325087) (lf 12819325087)) (node (lf 999920078253801626) (lf 1103489669972656136) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3211529) (lf 6494001592850987663380) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3506497) (lf 8560289140584953397286) (lf 1089541)) (node (lf 11476967587) (lf 102264782405656) (lf 11476967587) (lf 11476967587)) (node (lf 40136939708425) (lf 1008918473160097844) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805726941351) (lf 134702523875376) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 95118293049477) (lf 3375473) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488437388) (lf 119857237147676) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886871693) (lf 8265123235300205346880) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449944113) (lf 7231799291609604079624) (lf 7449944113) (lf 7449944113))) (node (node (lf 12013756563) (lf 425995) (lf 12013756563) (lf 12013756563)) (node (lf 1107989973884518550) (lf 13422362676) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 5839151175) (lf 1035947767908483156) (lf 5839151175) (lf 5839151175)) (node (lf 208915397509228) (lf 7305604284502109274124) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 156132597514260) (lf 918839882200645643) (lf 156132597514260) (lf 156132597514260)) (node (lf 12953575601) (lf 139652607492186) (lf 12953575601) (lf 12953575601)) (node (lf 69825364451407) (lf 909804098797781004) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178773) (lf 8191246162823429537812) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074117765) (lf 3244363) (lf 8191246178216592326704) (lf 11074117765)) (node (lf 11074289796) (lf 9150359763266782461976) (lf 11074289796) (lf 11074289796)) (node (lf 7047028745) (lf 119853479051316) (lf 7047028745) (lf 7047028745)) (node (lf 8121032777) (lf 122058139672670) (lf 8121032777) (lf 8121032777))) (node (node (lf 385035) (lf 3375485) (lf 385035) (lf 385035)) (node (lf 11745452199) (lf 85768618278940) (lf 11745452199) (lf 11745452199)) (node (lf 6376005711) (lf 109957874352200) (lf 6376005711) (lf 6376005711)) (node (lf 1007699) (lf 8191147077034557440008) (lf 1007699) (lf 1007699))) (node (node (lf 83572884127876) (lf 15033491552) (lf 83572884127876) (lf 83572884127876)) (node (lf 105015911276699) (lf 123157785346106) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510256201) (lf 1117015860944044118) (lf 6510256201) (lf 6510256201)) (node (lf 14093884496544902398014) (lf 7305676342096147333132) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14832345229) (lf 1008918473160097803) (lf 14832345229) (lf 14832345229)) (node (lf 5570617411) (lf 9150422824656682041388) (lf 5570617411) (lf 5570617411)) (node (lf 1144037465621381278) (lf 1103512760522489876) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3391773) (lf 7674737329858134196246) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9739988966106397196292) (lf 3277145) (lf 1044946176573243466) (lf 9739988966106397196292)) (node (lf 10994520702001000833034) (lf 8265042148516679974936) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1044949476249731208) (lf 9150503897146556252218) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 130857723248842) (lf 999907976779907142) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1433759) (lf 702645106632753163) (lf 1433759) (lf 1433759)) (node (lf 105564995960976) (lf 918820091528314908) (lf 105564995960976) (lf 105564995960976)) (node (lf 16040714439) (lf 8486511190180933402696) (lf 16040714439) (lf 16040714439)) (node (lf 1108019663920054450) (lf 7674755336560062316552) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1677910025) (lf 864785690750451723) (lf 1677910025) (lf 1677910025)) (node (lf 69823350956091) (lf 13422461000) (lf 69823350956091) (lf 69823350956091)) (node (lf 12765696389844703002698) (lf 1144037459110953056) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 17249018049) (lf 7453376395475658784780) (lf 17249018049) (lf 17249018049))) (node (node (lf 12819095703) (lf 136348770959444) (lf 12819095703) (lf 12819095703)) (node (lf 55531042086981) (lf 1116987273641623596) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913024035) (lf 1103478676735262756) (lf 6913024035) (lf 6913024035)) (node (lf 3195179) (lf 1071957876719599642) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 90117) (lf 3440941) (lf 8560226083593100328986) (lf 90117)) (node (lf 15100797085) (lf 123154631229526) (lf 15100797085) (lf 15100797085)) (node (lf 97926681115943860034904068) (lf 981879283478380588) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1859747) (lf 1103490771363348516) (lf 1859747) (lf 1859747))) (node (node (lf 110511187370117) (lf 3490139) (lf 1044957171689521246) (lf 110511187370117)) (node (lf 11611234467) (lf 981868287690965016) (lf 11611234467) (lf 11611234467)) (node (lf 12175256455500821782538) (lf 102261292957754) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1941613) (lf 1103496271471706186) (lf 1941613) (lf 1941613))) (node (node (lf 1140957193) (lf 83571943833624) (lf 1140957193) (lf 1140957193)) (node (lf 3557187603) (lf 1116978477548601372) (lf 3557187603) (lf 3557187603)) (node (lf 6510223437) (lf 9150620998433449492552) (lf 6510223437) (lf 6510223437)) (node (lf 958517) (lf 6051198665889813790732) (lf 958517) (lf 958517))) (node (node (lf 10268893321) (lf 981879282806915083) (lf 10268893321) (lf 10268893321)) (node (lf 11732696719620923834398) (lf 126457259802696) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 122610379350227) (lf 9372063008604333998182) (lf 122610379350227) (lf 122610379350227)) (node (lf 3195139) (lf 8560199054298754662412) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597573) (lf 3473723) (lf 855785095410728998) (lf 1597573)) (node (lf 1008911880251736216) (lf 1144050653250650123) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 127007083520195) (lf 918844280247222324) (lf 127007083520195) (lf 127007083520195)) (node (lf 108203214782563847118798886) (lf 1103509463195516966) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1155085) (lf 3506533) (lf 1155085) (lf 1155085)) (node (lf 97318390292621) (lf 1035911484024848408) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124497688531386436) (lf 918839883811356736) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16040911055) (lf 7674476113383164837896) (lf 16040911055) (lf 16040911055))) (node (node (lf 1204243) (lf 85770967351324) (lf 1204243) (lf 1204243)) (node (lf 12416508055) (lf 112161729380396) (lf 12416508055) (lf 12416508055)) (node (lf 1728595) (lf 1117004865827799116) (lf 1728595) (lf 1728595)) (node (lf 1693419988264583272) (lf 7010438364923710062604) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 120409073885339) (lf 139646432870411) (lf 120409073885339) (lf 120409073885339)) (node (lf 17114325151) (lf 17046683732) (lf 17114325151) (lf 17114325151)) (node (lf 14832853149) (lf 1103509461182251016) (lf 14832853149) (lf 14832853149)) (node (lf 3178765) (lf 7674638249566820237332) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409392645) (lf 3227973) (lf 8560172049193664806954) (lf 1409392645)) (node (lf 15235080355) (lf 10201251864) (lf 15235080355) (lf 15235080355)) (node (lf 4899528713) (lf 123151745450036) (lf 4899528713) (lf 4899528713)) (node (lf 8781695141208057757862) (lf 1103496269726875696) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 7526974222789667537028) (lf 3359091) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449485359) (lf 139648446742556) (lf 7449485359) (lf 7449485359)) (node (lf 121509793800333) (lf 1116998268758032448) (lf 121509793800333) (lf 121509793800333)) (node (lf 1657385143260479568) (lf 6493992579054663139336) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 29139004497941) (lf 12885426187) (lf 29139004497941) (lf 29139004497941)) (node (lf 136352328261784) (lf 15033172020) (lf 136352328261784) (lf 136352328261784)) (node (lf 52232641372183) (lf 1144037459110920276) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007277) (lf 6272631652368769122316) (lf 2007277) (lf 2007277))) (node (node (lf 10537361549) (lf 981890277923356683) (lf 10537361549) (lf 10537361549)) (node (lf 12953559217) (lf 15435874404) (lf 12953559217) (lf 12953559217)) (node (lf 105785658223678075989245982) (lf 1103472078591655956) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3162391) (lf 6493992586751244533782) (lf 3162391) (lf 3162391)))) (node (node (node (lf 7231862348606289805445) (lf 3457357) (lf 936856486981271620) (lf 7231862348606289805445)) (node (lf 10847144907794593103878) (lf 837753099212242968) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912455614601) (lf 1117019159478976564) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638249672) (lf 1103490773108179006) (lf 15638249672) (lf 15638249672))) (node (node (lf 1187979) (lf 3506557) (lf 1187979) (lf 1187979)) (node (lf 16040583343) (lf 8043618171436002656284) (lf 16040583343) (lf 16040583343)) (node (lf 6375989319) (lf 1008916274136924232) (lf 6375989319) (lf 6375989319)) (node (lf 111830139851395718072385586) (lf 1044936277747367944) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10256524826167014998022) (lf 15436144742) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 855787295844155546) (lf 109964048269376) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 8120868889) (lf 1144040757645852758) (lf 8120868889) (lf 8120868889)) (node (lf 140204310388927) (lf 828759097855049740) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 6375596059) (lf 9060401236) (lf 6375596059) (lf 6375596059)) (node (lf 15235326147) (lf 7527172396562072010796) (lf 15235326147) (lf 15235326147)) (node (lf 123710025212113) (lf 1103490770423824406) (lf 123710025212113) (lf 123710025212113)) (node (lf 3178789) (lf 7453232287984164061210) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 155655) (lf 3178801) (lf 828759099465662500) (lf 155655)) (node (lf 10537345169) (lf 139646433148939) (lf 10537345169) (lf 10537345169)) (node (lf 918844288368394372) (lf 1116987273641754668) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 107598678076773038304280612) (lf 1103509463061299236) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 900799099506311300) (lf 3244383) (lf 8560172060188781084734) (lf 900799099506311300)) (node (lf 6862972516324592599178) (lf 1116976278525345816) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13758980291) (lf 102261292974138) (lf 13758980291) (lf 13758980291)) (node (lf 7315693645) (lf 999913474338046032) (lf 7315693645) (lf 7315693645))) (node (node (lf 5435957257) (lf 83571944095768) (lf 5435957257) (lf 5435957257)) (node (lf 12550824099) (lf 1116978477548617756) (lf 12550824099) (lf 12550824099)) (node (lf 123709085573325) (lf 1008918473160163404) (lf 123709085573325) (lf 123709085573325)) (node (lf 8121147495) (lf 828743704692031500) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416393353) (lf 1144008871808172043) (lf 12416393353) (lf 12416393353)) (node (lf 106115691405471) (lf 119860458373196) (lf 106115691405471) (lf 106115691405471)) (node (lf 121510733373595) (lf 1103464381204840456) (lf 121510733373595) (lf 121510733373595)) (node (lf 3318163) (lf 828744804740546580) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204363) (lf 3244351) (lf 936849888703545382) (lf 1204363)) (node (lf 1335331) (lf 702645110390882328) (lf 1335331) (lf 1335331)) (node (lf 1035937878814244998) (lf 1008916274136809524) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407277777063) (lf 1103489672254357546) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 81000834017446539126980612) (lf 3424615) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915728511117) (lf 94568469331996) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510062301387) (lf 1035933474257272896) (lf 121510062301387) (lf 121510062301387)) (node (lf 140203773452495) (lf 828743704423596040) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10134659219) (lf 1008892084880637963) (lf 10134659219) (lf 10134659219)) (node (lf 12819161239) (lf 123156845821996) (lf 12819161239) (lf 12819161239)) (node (lf 6107586627) (lf 119852807929940) (lf 6107586627) (lf 6107586627)) (node (lf 1153058410315284664) (lf 8191029985643268849676) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6862900449933387776138) (lf 102260219002891) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 21475369022) (lf 15435874390) (lf 21475369022) (lf 21475369022)) (node (lf 1826911) (lf 666609718919331852) (lf 1826911) (lf 1826911)) (node (lf 3326221) (lf 999900282278887444) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630683653) (lf 3211591) (lf 909828291610361904) (lf 4630683653)) (node (lf 55528894275619) (lf 126454038577176) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535120437257) (lf 139646433132596) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 1103512762401538096) (lf 1908841) (lf 1908841))) (node (node (lf 139275) (lf 3408249) (lf 139275) (lf 139275)) (node (lf 4228243495) (lf 8043555121041219354652) (lf 4228243495) (lf 4228243495)) (node (lf 8707800064226900869260) (lf 8265060189303468556360) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958547) (lf 7305658325498614562824) (lf 958547) (lf 958547))) (node (node (lf 83418980732527781374738436) (lf 13690830859) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 32439015923739) (lf 17046683700) (lf 32439015923739) (lf 32439015923739)) (node (lf 5839167513) (lf 1117019159478976596) (lf 5839167513) (lf 5839167513)) (node (lf 1941693) (lf 7305658327697637818380) (lf 1941693) (lf 1941693))) (node (node (lf 103914386186389) (lf 1116998268757737483) (lf 103914386186389) (lf 103914386186389)) (node (lf 17248559281) (lf 139654620758136) (lf 17248559281) (lf 17248559281)) (node (lf 140202833862815) (lf 1103486372243030036) (lf 140202833862815) (lf 140202833862815)) (node (lf 3293463) (lf 891813891356016662) (lf 3293463) (lf 3293463)))) (node (node (node (lf 319495) (lf 3211601) (lf 909835988728627270) (lf 319495)) (node (lf 11745419427) (lf 864774696976515096) (lf 11745419427) (lf 11745419427)) (node (lf 128106595131529) (lf 8265042167208377647162) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960203) (lf 1103496271069052996) (lf 16040960203) (lf 16040960203))) (node (node (lf 1695889) (lf 3408255) (lf 1695889) (lf 1695889)) (node (lf 11215908654132681342992) (lf 8043645193033766928412) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14027448519) (lf 1144024264971305032) (lf 14027448519) (lf 14027448519)) (node (lf 2007219) (lf 7674728314962298044424) (lf 2007219) (lf 2007219))) (node (node (lf 10256777031044682629126) (lf 16644104312) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12685107373) (lf 119859653066816) (lf 12685107373) (lf 12685107373)) (node (lf 8120770585) (lf 9150593986731289870426) (lf 8120770585) (lf 8120770585)) (node (lf 1153061708849987774) (lf 909828289194442764) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1302683) (lf 123154362794068) (lf 1302683) (lf 1302683)) (node (lf 14161633475) (lf 8486403088396713525292) (lf 14161633475) (lf 14161633475)) (node (lf 17248821471) (lf 765696606900404250) (lf 17248821471) (lf 17248821471)) (node (lf 3162407) (lf 828759098794573850) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 286739) (lf 3391797) (lf 891813892295540772) (lf 286739)) (node (lf 15100780689) (lf 1144034160575987723) (lf 15100780689) (lf 15100780689)) (node (lf 1630279) (lf 918836583665713204) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 101166210785318) (lf 1892455) (lf 1892455))) (node (node (lf 106507) (lf 3408225) (lf 8560199085085080240196) (lf 106507)) (node (lf 24741897609229) (lf 1035911484024733720) (lf 24741897609229) (lf 24741897609229)) (node (lf 8043708269824413548682) (lf 9371927876426256826426) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941677) (lf 1103512766159634536) (lf 1941677) (lf 1941677))) (node (node (lf 11879456909) (lf 1116976279532273688) (lf 11879456909) (lf 11879456909)) (node (lf 11363716796102272647188) (lf 1008892085149630492) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 123709085556881) (lf 1144026463994544204) (lf 123709085556881) (lf 123709085556881)) (node (lf 7986798679) (lf 7453151215494289850380) (lf 7986798679) (lf 7986798679))) (node (node (lf 50031738740763) (lf 112155286732811) (lf 50031738740763) (lf 50031738740763)) (node (lf 140200686117039) (lf 136353133035596) (lf 140200686117039) (lf 140200686117039)) (node (lf 120410684874907) (lf 1103478674856214536) (lf 120410684874907) (lf 120410684874907)) (node (lf 3482023) (lf 7453178241490100633620) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597587) (lf 3408193) (lf 7305793449980110340134) (lf 1597587)) (node (lf 6644097059) (lf 9150287705672744402968) (lf 6644097059) (lf 6644097059)) (node (lf 44535120453701) (lf 112155823800372) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407143526567) (lf 1103503965905731626) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 95118293082253) (lf 3162479) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707655931444491223180) (lf 109961632350236) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886871749) (lf 105559827857472) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449976913) (lf 7674512142180183867400) (lf 7449976913) (lf 7449976913))) (node (node (lf 10403111059) (lf 11543830572) (lf 10403111059) (lf 10403111059)) (node (lf 1107989974287270038) (lf 139649520484396) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 119860928987282) (lf 136347495612500) (lf 119860928987282) (lf 119860928987282)) (node (lf 1007707) (lf 6493947545257412608012) (lf 1007707) (lf 1007707))) (node (node (lf 8043618172539877081226) (lf 102261292744715) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953575613) (lf 14630551642) (lf 12953575613) (lf 12953575613)) (node (lf 53332690001951) (lf 134702523580428) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260687) (lf 7453367392674450538516) (lf 3260687) (lf 3260687)))) (node (node (node (lf 11074084997) (lf 3342663) (lf 1071957878195994672) (lf 11074084997)) (node (lf 10773348923200854310916) (lf 7379472332187444281368) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7047094345) (lf 126450683002932) (lf 7047094345) (lf 7047094345)) (node (lf 7047274569) (lf 114361558278224) (lf 7047274569) (lf 7047274569))) (node (node (lf 647185) (lf 3539321) (lf 647185) (lf 647185)) (node (lf 11879702695) (lf 918820090991247388) (lf 11879702695) (lf 11879702695)) (node (lf 1695823) (lf 109956934828104) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 828759097586614280) (lf 974931) (lf 974931))) (node (node (lf 702645114753925252) (lf 1106006) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11585104749883086422042) (lf 12482936890) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 8120885321) (lf 1117012562409111638) (lf 8120885321) (lf 8120885321)) (node (lf 69826438225983) (lf 6494019602851450667020) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12684861589) (lf 112155823800331) (lf 12684861589) (lf 12684861589)) (node (lf 5033730115) (lf 7527109346167288709164) (lf 5033730115) (lf 5033730115)) (node (lf 1008928926708908190) (lf 1103503964429336596) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244315) (lf 7305793441184017317910) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1368199) (lf 3490133) (lf 1071965575314260038) (lf 1368199)) (node (lf 1400875) (lf 900803493995544600) (lf 1400875) (lf 1400875)) (node (lf 8560226109437932765320) (lf 918836584202731578) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040878251) (lf 1103492972668338246) (lf 16040878251) (lf 16040878251))) (node (node (lf 1302663) (lf 3539327) (lf 1302663) (lf 1302663)) (node (lf 105564995961004) (lf 8043681221830785957916) (lf 105564995961004) (lf 105564995961004)) (node (lf 14966972619) (lf 9150566955237920948296) (lf 14966972619) (lf 14966972619)) (node (lf 1859795) (lf 7674737322161552801800) (lf 1859795) (lf 1859795))) (node (node (lf 1253401) (lf 17046683659) (lf 1253401) (lf 1253401)) (node (lf 12684992669) (lf 136352327729216) (lf 12684992669) (lf 12684992669)) (node (lf 12691900407449651839000) (lf 9371981937213971415130) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 17249067233) (lf 7305766414088694906892) (lf 17249067233) (lf 17249067233))) (node (node (lf 10671579287) (lf 9328951380) (lf 10671579287) (lf 10671579287)) (node (lf 46734412161093) (lf 94563772039212) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859683) (lf 1103509462390210586) (lf 1859683) (lf 1859683)) (node (lf 3309863) (lf 936849887898239002) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1106053) (lf 3522869) (lf 7305793448880598712356) (lf 1106053)) (node (lf 15101075609) (lf 1117015862219309152) (lf 15101075609) (lf 15101075609)) (node (lf 98531217821732469624815622) (lf 900825483422728244) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 56631493189671) (lf 1103490771497566246) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1155211) (lf 3375461) (lf 8191291226307494019142) (lf 1155211)) (node (lf 11068532859376786292772) (lf 9371927857734559154200) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 44535388921869) (lf 900825484362317888) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449927727) (lf 6493884492663606050824) (lf 7449927727) (lf 7449927727))) (node (node (lf 14026940553) (lf 85765396856843) (lf 14026940553) (lf 14026940553)) (node (lf 12416606359) (lf 11543150636) (lf 12416606359) (lf 12416606359)) (node (lf 941365585509941392) (lf 1144026463994560588) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17114783975) (lf 8781316788803793485836) (lf 17114783975) (lf 17114783975))) (node (node (lf 102815008792731) (lf 9328836660) (lf 102815008792731) (lf 102815008792731)) (node (lf 17114325179) (lf 15033172052) (lf 17114325179) (lf 17114325179)) (node (lf 990912328639266970) (lf 1103490769484300296) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3227913) (lf 828753600833699860) (lf 3227913) (lf 3227913)))) (node (node (node (lf 872488965) (lf 3522881) (lf 8560081977201117233194) (lf 872488965)) (node (lf 12013838499) (lf 105563317338136) (lf 12013838499) (lf 12013838499)) (node (lf 5436416071) (lf 112156897542196) (lf 5436416071) (lf 5436416071)) (node (lf 131407143297191) (lf 1103486374122078256) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112710479093893) (lf 3408241) (lf 112710479093893) (lf 112710479093893)) (node (lf 1433647) (lf 123155772080156) (lf 1433647) (lf 1433647)) (node (lf 121510062301381) (lf 981890278594658368) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449747505) (lf 7305586267904576503816) (lf 7449747505) (lf 7449747505))) (node (node (lf 14161240211) (lf 1138740) (lf 14161240211) (lf 14161240211)) (node (lf 12953526425) (lf 13690830900) (lf 12953526425) (lf 12953526425)) (node (lf 6376054855) (lf 1117012562409111636) (lf 6376054855) (lf 6376054855)) (node (lf 2105589) (lf 7453178237092054122508) (lf 2105589) (lf 2105589))) (node (node (lf 156132597514252) (lf 105562176651328) (lf 156132597514252) (lf 156132597514252)) (node (lf 141300197744817) (lf 15033204832) (lf 141300197744817) (lf 141300197744817)) (node (lf 69825364418591) (lf 1103496267310956556) (lf 69825364418591) (lf 69825364418591)) (node (lf 3195157) (lf 7674755343157132083220) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221601413) (lf 3342667) (lf 8560289146082511536176) (lf 13221601413)) (node (lf 94569074278532) (lf 9371720692151699734552) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912455614661) (lf 1035947767908483124) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282196222757368004680) (lf 134705074077790) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 385031) (lf 3391869) (lf 385031) (lf 385031)) (node (lf 12819226795) (lf 1035913683047710748) (lf 12819226795) (lf 12819226795)) (node (lf 7449747535) (lf 1035937872303784008) (lf 7449747535) (lf 7449747535)) (node (lf 1007667) (lf 882806691161735176) (lf 1007667) (lf 1007667))) (node (node (lf 85771907383428) (lf 15033171979) (lf 85771907383428) (lf 85771907383428)) (node (lf 105015911211163) (lf 12483067962) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120967253) (lf 1144037459110920278) (lf 8120967253) (lf 8120967253)) (node (lf 141304358887647) (lf 7453250294686092181516) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 8117414155484147122316) (lf 112156897542155) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 6644359235) (lf 7379562415175108132908) (lf 6644359235) (lf 6644359235)) (node (lf 1144036915530023070) (lf 1071938083429924884) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3440925) (lf 8191246163922941165590) (lf 3440925) (lf 3440925)))) (node (node (node (lf 79791760533807327459983364) (lf 3342681) (lf 1071967774337515594) (lf 79791760533807327459983364)) (node (lf 10994520702000933650442) (lf 9150485864056349065240) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1663051) (lf 9371864826031473524794) (lf 1663051) (lf 1663051)) (node (lf 130857723248810) (lf 1103503967784779846) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1695903) (lf 10201653272) (lf 1695903) (lf 1695903)) (node (lf 105564995944592) (lf 8043699236229295472668) (lf 105564995944592) (lf 105564995944592)) (node (lf 16040845519) (lf 9150593976835685220424) (lf 16040845519) (lf 16040845519)) (node (lf 2007157) (lf 8191291192222633558024) (lf 2007157) (lf 2007157))) (node (node (lf 1677893641) (lf 918828887084204043) (lf 1677893641) (lf 1677893641)) (node (lf 69823350956063) (lf 13422477384) (lf 69823350956063) (lf 69823350956063)) (node (lf 12765696389844703002650) (lf 9371981940512506298464) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 17248821441) (lf 8191246158425383026700) (lf 17248821441) (lf 17248821441))) (node (node (lf 14966579351) (lf 139646433132555) (lf 14966579351) (lf 14966579351)) (node (lf 97926090784102505085681668) (lf 1144008871808499756) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892579) (lf 792723702625468452) (lf 1892579) (lf 1892579)) (node (lf 3244331) (lf 7674701303260138422298) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 155653) (lf 3457325) (lf 8781587012478017601562) (lf 155653)) (node (lf 12953313433) (lf 9328951382) (lf 12953313433) (lf 12953313433)) (node (lf 112713432342661) (lf 9150566939844758159404) (lf 112713432342661) (lf 112713432342661)) (node (lf 57731139018789) (lf 1103492970386636836) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 110511187435657) (lf 3539291) (lf 1071978769453793374) (lf 110511187435657)) (node (lf 12550774955) (lf 1008889885857841176) (lf 12550774955) (lf 12550774955)) (node (lf 12175256455500754599946) (lf 1116994970223018042) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 893029) (lf 999910175803162698) (lf 893029) (lf 893029))) (node (node (lf 3288473613) (lf 837753097467133963) (lf 3288473613) (lf 3288473613)) (node (lf 1532083) (lf 1008892084881113116) (lf 1532083) (lf 1532083)) (node (lf 6510223433) (lf 9372062992111659581512) (lf 6510223433) (lf 6510223433)) (node (lf 2040053) (lf 6124985642184786214924) (lf 2040053) (lf 2040053))) (node (node (lf 12416393367) (lf 1008900880973791243) (lf 12416393367) (lf 12416393367)) (node (lf 11732696719070832476190) (lf 136352864600136) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 122610379350219) (lf 16443179131) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227907) (lf 8781559983183671934988) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1204359) (lf 3506491) (lf 882806693175001126) (lf 1204359)) (node (lf 1008911880251736208) (lf 85772107743256) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 127007486189767) (lf 109956800512052) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108608643271) (lf 1103512761730449446) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 42334217805837) (lf 3539301) (lf 42334217805837) (lf 42334217805837)) (node (lf 95119232770189) (lf 1116976278525476888) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124497688531386380) (lf 8486421113790339317824) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16040911023) (lf 5534689829625983565832) (lf 16040911023) (lf 16040911023))) (node (node (lf 1543675923) (lf 85767544340491) (lf 1543675923) (lf 1543675923)) (node (lf 16577405095) (lf 11543412780) (lf 16577405095) (lf 16577405095)) (node (lf 5839167571) (lf 1144026463994675276) (lf 5839167571) (lf 5839167571)) (node (lf 141303956185273) (lf 7231799293808627335180) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 120407194820755) (lf 864793387331960843) (lf 120407194820755) (lf 120407194820755)) (node (lf 9371810785588751483038) (lf 14630469718) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15101305037) (lf 1103512759717183496) (lf 15101305037) (lf 15101305037)) (node (lf 3195149) (lf 8781442893991406600212) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483134469) (lf 3260741) (lf 7674755355251759988778) (lf 2483134469)) (node (lf 12013887651) (lf 119856968712216) (lf 12013887651) (lf 12013887651)) (node (lf 57729259986953) (lf 6711574580) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076843046387410583718) (lf 1103503966308384816) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7527046280383705464964) (lf 3424627) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3154468903) (lf 774704901304713244) (lf 3154468903) (lf 3154468903)) (node (lf 130305886822541) (lf 918844280784126024) (lf 130305886822541) (lf 130305886822541)) (node (lf 1657385143260479536) (lf 7231862342004387381256) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 46731190542357) (lf 12886040640) (lf 46731190542357) (lf 46731190542357)) (node (lf 1531963) (lf 819252) (lf 1531963) (lf 1531963)) (node (lf 6510272597) (lf 126450683117652) (lf 6510272597) (lf 6510272597)) (node (lf 2007261) (lf 8560027917512914272268) (lf 2007261) (lf 2007261))) (node (node (lf 12684861595) (lf 981890281211904064) (lf 12684861595) (lf 12684861595)) (node (lf 12953526449) (lf 16643981412) (lf 12953526449) (lf 12953526449)) (node (lf 123710025195727) (lf 1103473178103300116) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211543) (lf 828753600967917590) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1105927) (lf 3490125) (lf 999906881764573252) (lf 1105927)) (node (lf 1324114368157466630) (lf 837753099346460696) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 128106595147913) (lf 7527172404258653405242) (lf 128106595147913) (lf 128106595147913)) (node (lf 136355080093896) (lf 1103496270666399806) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1187975) (lf 3539325) (lf 1187975) (lf 1187975)) (node (lf 8781505959783715651750) (lf 837755299309240348) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7449731143) (lf 109957874368584) (lf 7449731143) (lf 7449731143)) (node (lf 2023669) (lf 1071957875511640072) (lf 2023669) (lf 2023669))) (node (node (lf 84023517438318590189256710) (lf 15435874315) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 846779546229620890) (lf 112163071557696) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 8120967241) (lf 1144050653250650198) (lf 8120967241) (lf 8120967241)) (node (lf 140203773386943) (lf 7453277316283856453644) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 4228112407) (lf 5772050443) (lf 4228112407) (lf 4228112407)) (node (lf 13624729795) (lf 900814489246040108) (lf 13624729795) (lf 13624729795)) (node (lf 15101321437) (lf 1103496267982045206) (lf 15101321437) (lf 15101321437)) (node (lf 3195173) (lf 828755800259641370) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 155659) (lf 3244337) (lf 7305703376888051138596) (lf 155659)) (node (lf 12953297049) (lf 1008926169741606923) (lf 12953297049) (lf 12953297049)) (node (lf 109964384813188) (lf 1144008871808630828) (lf 109964384813188) (lf 109964384813188)) (node (lf 107598678058756990325784612) (lf 1103512761596231716) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 900803497552822404) (lf 3277151) (lf 7674737355146901635140) (lf 900803497552822404)) (node (lf 1417261) (lf 981868287690981400) (lf 1417261) (lf 1417261)) (node (lf 14698520779) (lf 1116994970223034426) (lf 14698520779) (lf 14698520779)) (node (lf 7315693613) (lf 1103509466014089296) (lf 7315693613) (lf 7315693613))) (node (node (lf 5436219409) (lf 83568521052171) (lf 5436219409) (lf 5436219409)) (node (lf 12550824083) (lf 981870487385358364) (lf 12550824083) (lf 12550824083)) (node (lf 123709085573321) (lf 112156897607756) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121147479) (lf 7010429357724455305228) (lf 8121147479) (lf 8121147479))) (node (node (lf 828746454143238280) (lf 102258474123275) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 140200686117051) (lf 123158993305676) (lf 140200686117051) (lf 140200686117051)) (node (lf 122610245066955) (lf 1103466580228128776) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326211) (lf 7305586274501646270484) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335435) (lf 3277119) (lf 999900283486847014) (lf 1335435)) (node (lf 2617548835) (lf 702645110525100056) (lf 2617548835) (lf 2617548835)) (node (lf 1035941177416278150) (lf 109957874253876) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 135805324288199) (lf 1103490771766001706) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 81000834017453136196747268) (lf 3457383) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 130304007577741) (lf 10469408796) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323595) (lf 1116998268757901376) (lf 130306155323595) (lf 130306155323595)) (node (lf 140203773452463) (lf 7231790284410349322248) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10403094675) (lf 85768618082315) (lf 10403094675) (lf 10403094675)) (node (lf 16577454247) (lf 11543543852) (lf 16577454247) (lf 16577454247)) (node (lf 6107586579) (lf 123151745466452) (lf 6107586579) (lf 6107586579)) (node (lf 1121531563521933496) (lf 8781325796003048243212) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8043492070650799079562) (lf 102263910203450) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 175926223028272) (lf 16643981398) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690034775) (lf 1103472078054785036) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162383) (lf 1044936278552674324) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630814725) (lf 3227975) (lf 936849889374634032) (lf 4630814725)) (node (lf 55528894341157) (lf 136349643374616) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047028805) (lf 119852807929908) (lf 7047028805) (lf 7047028805)) (node (lf 7047274597) (lf 134703329247300) (lf 7047274597) (lf 7047274597))) (node (node (lf 139271) (lf 3424633) (lf 139271) (lf 139271)) (node (lf 7449468967) (lf 9150359765465805717532) (lf 7449468967) (lf 7449468967)) (node (lf 8707854109071898132620) (lf 918844281857867848) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958515) (lf 6494019600652427411464) (lf 958515) (lf 958515))) (node (node (lf 83418980840614172431630340) (lf 1106004) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11585104751532957909034) (lf 105565599039546) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6510272585) (lf 1144050653250650196) (lf 6510272585) (lf 6510272585)) (node (lf 1810621) (lf 7453232280287582666764) (lf 1810621) (lf 1810621))) (node (node (lf 103914386186381) (lf 1144019866924613643) (lf 103914386186381) (lf 103914386186381)) (node (lf 9445602264933595545776) (lf 918828887084269612) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 140202699612367) (lf 1103489670777962516) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326231) (lf 936849887629803542) (lf 3326231) (lf 3326231)))) (node (node (node (lf 581639) (lf 3244369) (lf 936857586492899398) (lf 581639)) (node (lf 15503515811) (lf 864774697110732824) (lf 15503515811) (lf 15503515811)) (node (lf 128107132035209) (lf 900822186766958650) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040960171) (lf 1103503967650562116) (lf 16040960171) (lf 16040960171))) (node (node (lf 1302667) (lf 3441023) (lf 1302667) (lf 1302667)) (node (lf 106114751783085) (lf 7527172387765978988572) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966989007) (lf 8265123239698251857992) (lf 14966989007) (lf 14966989007)) (node (lf 2023651) (lf 8191237149027105013768) (lf 2023651) (lf 2023651))) (node (node (lf 10268893331) (lf 16643981323) (lf 10268893331) (lf 10268893331)) (node (lf 12685107357) (lf 123158187999296) (lf 12685107357) (lf 12685107357)) (node (lf 12691792315561036808216) (lf 1035947767908565082) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 1153061708313116862) (lf 936849886958714892) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 1302679) (lf 123151745449995) (lf 1302679) (lf 1302679)) (node (lf 15235375299) (lf 918828887621337132) (lf 15235375299) (lf 15235375299)) (node (lf 15101305041) (lf 765696607303057434) (lf 15101305041) (lf 15101305041)) (node (lf 3211559) (lf 7674638252865355120666) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548883) (lf 3424565) (lf 936849888569327652) (lf 548883)) (node (lf 15101075613) (lf 123152013983755) (lf 15101075613) (lf 15101075613)) (node (lf 56630687899719) (lf 102260219002932) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029942616135) (lf 134702523793446) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 221195) (lf 3490145) (lf 8560226106682844512324) (lf 221195)) (node (lf 59926403964965) (lf 1116976278525362200) (lf 59926403964965) (lf 59926403964965)) (node (lf 1679437) (lf 1116994970223149114) (lf 1679437) (lf 1679437)) (node (lf 15906480301) (lf 5460866824533992112136) (lf 15906480301) (lf 15906480301))) (node (node (lf 14026940557) (lf 10469212171) (lf 14026940557) (lf 14026940557)) (node (lf 1387172460461588500) (lf 9150593952646429409308) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 123709085524113) (lf 1008918473160179788) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114800375) (lf 7674512144379207122956) (lf 17114800375) (lf 17114800375))) (node (node (lf 85231410240267290920763402) (lf 9060384820) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 140200686117023) (lf 139651667968076) (lf 140200686117023) (lf 140200686117023)) (node (lf 999920078253867210) (lf 134702523547656) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3383707) (lf 6493992585651732906004) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597603) (lf 3440961) (lf 7674737338654227218470) (lf 1597603)) (node (lf 3422904355) (lf 94568200896536) (lf 3422904355) (lf 3422904355)) (node (lf 4899528773) (lf 112155958018100) (lf 4899528773) (lf 4899528773)) (node (lf 127008828350631) (lf 1103509463463952426) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 112710479126669) (lf 3285391) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707709976289488486540) (lf 10469670940) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 112713566560397) (lf 1116998268757917760) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449976881) (lf 8191020976244990836744) (lf 7449976881) (lf 7449976881))) (node (node (lf 12013723795) (lf 11543085067) (lf 12013723795) (lf 12013723795)) (node (lf 1107986675349635222) (lf 12482723892) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 5704818709) (lf 139646433149012) (lf 5704818709) (lf 5704818709)) (node (lf 1007675) (lf 828747003226963980) (lf 1007675) (lf 1007675))) (node (node (lf 1286173) (lf 1116994970222805003) (lf 1286173) (lf 1286173)) (node (lf 106115691389105) (lf 126458467762266) (lf 106115691389105) (lf 106115691389105)) (node (lf 69825498701855) (lf 1103490769752735756) (lf 69825498701855) (lf 69825498701855)) (node (lf 3293455) (lf 7674728321559367811092) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13221568645) (lf 3162443) (lf 7305793455477668479024) (lf 13221568645)) (node (lf 94569074278532) (lf 774702704428941336) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436416009) (lf 136347495612468) (lf 5436416009) (lf 5436416009)) (node (lf 8121032805) (lf 134704134553680) (lf 8121032805) (lf 8121032805))) (node (node (lf 90119) (lf 3187075) (lf 90119) (lf 90119)) (node (lf 12819243183) (lf 85767678754844) (lf 12819243183) (lf 12819243183)) (node (lf 5436465227) (lf 981894675970031688) (lf 5436465227) (lf 5436465227)) (node (lf 974899) (lf 7231916385199915925512) (lf 974899) (lf 974899))) (node (node (lf 702645114753925252) (lf 704523) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 105016045559979) (lf 12482953274) (lf 105016045559979) (lf 105016045559979)) (node (lf 5839069209) (lf 123152013983830) (lf 5839069209) (lf 5839069209)) (node (lf 14093884496544902529118) (lf 828755799320117260) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14832345237) (lf 112155958018059) (lf 14832345237) (lf 14832345237)) (node (lf 5570601027) (lf 837764094328520748) (lf 5570601027) (lf 5570601027)) (node (lf 1144037465621479582) (lf 1103509461987557396) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3326235) (lf 7453367393773962166294) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1630343) (lf 3178841) (lf 936859785516154954) (lf 1630343)) (node (lf 90067113590792198824411146) (lf 900803494129762328) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1044945627757707400) (lf 8265060181606887161914) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040681643) (lf 936857581996605510) (lf 16040681643) (lf 16040681643))) (node (node (lf 1433735) (lf 1105931) (lf 1433735) (lf 1433735)) (node (lf 97318457409680) (lf 900805694092541980) (lf 97318457409680) (lf 97318457409680)) (node (lf 16040714443) (lf 9371927884122838220872) (lf 16040714443) (lf 16040714443)) (node (lf 1859763) (lf 8191246156226359771144) (lf 1859763) (lf 1859763))) (node (node (lf 13745439023113) (lf 94561490010123) (lf 13745439023113) (lf 13745439023113)) (node (lf 864795044787617948) (lf 139650862661696) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1794139) (lf 9372063002007264231514) (lf 1794139) (lf 1794139)) (node (lf 17249067201) (lf 7453340366678639755276) (lf 17249067201) (lf 17249067201))) (node (node (lf 12819095707) (lf 136348502523988) (lf 12819095707) (lf 12819095707)) (node (lf 55530505183301) (lf 981879282807242796) (lf 55530505183301) (lf 55530505183301)) (node (lf 6913040483) (lf 1103473179177041956) (lf 6913040483) (lf 6913040483)) (node (lf 3326247) (lf 999900282681540634) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 8560289139485441769508) (lf 1138821)) (node (lf 15101075601) (lf 1144037459110920203) (lf 15101075601) (lf 15101075601)) (node (lf 98531217821735768226848774) (lf 918839882200645684) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 65428391780423) (lf 1103492970520854566) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1269899) (lf 3391845) (lf 8560226107782356140102) (lf 1269899)) (node (lf 11068532859376786292748) (lf 8486511163792654336024) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 42336231399437) (lf 8043681241621995257920) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523735119) (lf 7231754255613330292744) (lf 8523735119) (lf 8523735119))) (node (node (lf 1450129) (lf 837755296490422283) (lf 1450129) (lf 1450129)) (node (lf 12819308711) (lf 102266124582956) (lf 12819308711) (lf 12819308711)) (node (lf 1008921229322190992) (lf 981896875664425036) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2089207) (lf 6051207673089068548108) (lf 2089207) (lf 2089207))) (node (node (lf 120407194837147) (lf 119852807651339) (lf 120407194837147) (lf 120407194837147)) (node (lf 140200551866543) (lf 819284) (lf 140200551866543) (lf 140200551866543)) (node (lf 999919527894007962) (lf 1103492968507588616) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260681) (lf 7674593213570546450452) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 891813892698193962) (lf 1409359877)) (node (lf 15235063971) (lf 109961363914776) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874311) (lf 1117004865827602484) (lf 57729796874311) (lf 57729796874311)) (node (lf 135805189808295) (lf 1103489672657010736) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 112711552835717) (lf 3457393) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719403) (lf 10469802012) (lf 3288719403) (lf 3288719403)) (node (lf 130306155323589) (lf 8486484164185122619456) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315726385) (lf 8191029983444245594120) (lf 7315726385) (lf 7315726385))) (node (node (lf 7748434236364146507923) (lf 12483354682) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711688377) (lf 688180) (lf 16711688377) (lf 16711688377)) (node (lf 6376054807) (lf 123152013983828) (lf 6376054807) (lf 6376054807)) (node (lf 2105581) (lf 7674539165976971395084) (lf 2105581) (lf 2105581))) (node (node (lf 1279038238836817932) (lf 105558753935371) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 17248559295) (lf 126458870415456) (lf 17248559295) (lf 17248559295)) (node (lf 105785658228184424664186958) (lf 1103509461450686476) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3227925) (lf 8781587009179482718228) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11074183301) (lf 3375437) (lf 891817192172601406) (lf 11074183301)) (node (lf 11544076420) (lf 83569595023384) (lf 11544076420) (lf 11544076420)) (node (lf 128106595147973) (lf 1117012562409111604) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835915977) (lf 134705745166440) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 647199) (lf 3416479) (lf 647199) (lf 647199)) (node (lf 16040452267) (lf 1116978477548339228) (lf 16040452267) (lf 16040452267)) (node (lf 5302214727) (lf 1117002666804412488) (lf 5302214727) (lf 5302214727)) (node (lf 811091) (lf 891813890416492552) (lf 811091) (lf 811091))) (node (node (lf 85772108734596) (lf 1106020) (lf 85772108734596) (lf 85772108734596)) (node (lf 102816351084699) (lf 126456320278586) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510256153) (lf 136347495727190) (lf 6510256153) (lf 6510256153)) (node (lf 141304358887615) (lf 8191120057635816423436) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1302559) (lf 112159514984524) (lf 1302559) (lf 1302559)) (node (lf 13356277955) (lf 8043645201829859950636) (lf 13356277955) (lf 13356277955)) (node (lf 1843297) (lf 1103478675795738646) (lf 1843297) (lf 1843297)) (node (lf 3473693) (lf 7674755344256643710998) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9740205138888510980100) (lf 3359067) (lf 999913478834339920) (lf 9740205138888510980100)) (node (lf 102816082665643) (lf 9371846792941266337816) (lf 102816082665643) (lf 102816082665643)) (node (lf 50033081294923) (lf 102260353433658) (lf 50033081294923) (lf 50033081294923)) (node (lf 130857723052202) (lf 1103509465343000646) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1695919) (lf 10201686040) (lf 1695919) (lf 1695919)) (node (lf 1466419) (lf 981870486714220572) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125297862) (lf 9371954905720602493000) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 991349) (lf 8560226073697495678984) (lf 991349) (lf 991349))) (node (node (lf 10268893333) (lf 94567060373548) (lf 10268893333) (lf 10268893333)) (node (lf 11732417495893935505438) (lf 119860189937736) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 12765696389844702937114) (lf 9372063005305799114848) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1157564758855778496) (lf 8560181039900245147660) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 14966841503) (lf 119852807929867) (lf 14966841503) (lf 14966841503)) (node (lf 97926681079912863791333380) (lf 94564711579692) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007363) (lf 134702523777060) (lf 15504007363) (lf 15504007363)) (node (lf 3309867) (lf 7305793443383040573466) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 286725) (lf 3506477) (lf 828753601907441700) (lf 286725)) (node (lf 15100797081) (lf 136348502523990) (lf 15100797081) (lf 15100797081)) (node (lf 112163609419970) (lf 1008900881242652716) (lf 112163609419970) (lf 112163609419970)) (node (lf 59930162274341) (lf 1103496268921569316) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 684626317392527492) (lf 3162463) (lf 1071984267011932264) (lf 684626317392527492)) (node (lf 12550791339) (lf 83569595285528) (lf 12550791339) (lf 12550791339)) (node (lf 13893214411) (lf 1144016568389894202) (lf 13893214411) (lf 13893214411)) (node (lf 893005) (lf 1103509465611436106) (lf 893005) (lf 893005))) (node (node (lf 5435957261) (lf 864774695634010123) (lf 5435957261) (lf 5435957261)) (node (lf 1466531) (lf 85768618557468) (lf 1466531) (lf 1466531)) (node (lf 101553310987325458780586000) (lf 112155958083660) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023543) (lf 6272559594774731063308) (lf 2023543) (lf 2023543))) (node (node (lf 10268876937) (lf 94564711235595) (lf 10268876937) (lf 10268876937)) (node (lf 12953575611) (lf 13690896460) (lf 12953575611) (lf 12953575611)) (node (lf 122610379350171) (lf 1103458883646619656) (lf 122610379350171) (lf 122610379350171)) (node (lf 3252619) (lf 8781695091172493295628) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335431) (lf 3522875) (lf 891813892429758502) (lf 1335431)) (node (lf 1008911880251703440) (lf 6346382606463792283672) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 927851487757353094) (lf 109956934729780) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 128108608643239) (lf 1103478677137915946) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 80999653353768227677749252) (lf 3359079) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739125901) (lf 1143997876692353048) (lf 130303739125901) (lf 130303739125901)) (node (lf 12249124496039062568972) (lf 105558888316992) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17114718415) (lf 6051198663690790535176) (lf 17114718415) (lf 17114718415))) (node (node (lf 1812111379) (lf 85767678558219) (lf 1812111379) (lf 1812111379)) (node (lf 16577405079) (lf 11543429164) (lf 16577405079) (lf 16577405079)) (node (lf 6107603027) (lf 9150621000632472748108) (lf 6107603027) (lf 6107603027)) (node (lf 1153058410315284712) (lf 7453160222693544607756) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 120409073901723) (lf 900822184887795723) (lf 120409073901723) (lf 120409073901723)) (node (lf 1581121) (lf 15033172054) (lf 1581121) (lf 1581121)) (node (lf 15101304989) (lf 666609718516678668) (lf 15101304989) (lf 15101304989)) (node (lf 3244301) (lf 891813891221798932) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630618117) (lf 3342661) (lf 882806693846089776) (lf 4630618117)) (node (lf 15235113123) (lf 123155503644696) (lf 15235113123) (lf 15235113123)) (node (lf 5436416069) (lf 126450682986548) (lf 5436416069) (lf 5436416069)) (node (lf 9076870068535266164902) (lf 1103509463866605616) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7527046286980976582794) (lf 3252619) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228243499) (lf 7527046286976412385308) (lf 4228243499) (lf 4228243499)) (node (lf 8707854109071898132676) (lf 918844280918343752) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1657385143260282928) (lf 7305649318299359805448) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 46732801155093) (lf 13422878792) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638576115739) (lf 15435874356) (lf 34638576115739) (lf 34638576115739)) (node (lf 5839167561) (lf 136347495727188) (lf 5839167561) (lf 5839167561)) (node (lf 2007229) (lf 6272640659568023879692) (lf 2007229) (lf 2007229))) (node (node (lf 14832345243) (lf 1008911876090232843) (lf 14832345243) (lf 14832345243)) (node (lf 141300197695665) (lf 17046683748) (lf 141300197695665) (lf 141300197695665)) (node (lf 140202833862875) (lf 1103478675661520916) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227927) (lf 6494019608349008805910) (lf 3227927) (lf 3227927)))) (node (node (node (lf 73735) (lf 3539277) (lf 1044942878038360132) (lf 73735)) (node (lf 1324114368627269638) (lf 7379562404179991855128) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 128107132035269) (lf 900822185693216826) (lf 128107132035269) (lf 128107132035269)) (node (lf 16644907208) (lf 1103509464806129726) (lf 16644907208) (lf 16644907208))) (node (node (lf 1302673) (lf 3359103) (lf 1302673) (lf 1302673)) (node (lf 1450033) (lf 9150422815860589019164) (lf 1450033) (lf 1450033)) (node (lf 7449862223) (lf 1035937872303800392) (lf 7449862223) (lf 7449862223)) (node (lf 2007267) (lf 7305793433487435923464) (lf 2007267) (lf 2007267))) (node (node (lf 10256777027746147745798) (lf 15436177510) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 855786745484361882) (lf 12885590080) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510157849) (lf 1008926170010091610) (lf 6510157849) (lf 6510157849)) (node (lf 1153061708850118878) (lf 8560081960708442816524) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 6375596055) (lf 9328836692) (lf 6375596055) (lf 6375596055)) (node (lf 14161600707) (lf 8043681230626878980140) (lf 14161600707) (lf 14161600707)) (node (lf 141302345490641) (lf 1103503964563554326) (lf 141302345490641) (lf 141302345490641)) (node (lf 3227941) (lf 7453250302382673575962) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 286731) (lf 3309873) (lf 7674638258362913259556) (lf 286731)) (node (lf 15100780697) (lf 119853479051275) (lf 15100780697) (lf 15100780697)) (node (lf 112163408068740) (lf 9150620983040286703660) (lf 112163408068740) (lf 112163408068740)) (node (lf 107598678076771388835266596) (lf 1103475378334548006) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 900803498022609030) (lf 3318163) (lf 8191246189211708604484) (lf 900803498022609030)) (node (lf 26941055131685) (lf 1008889885857857560) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698537163) (lf 981886980059775034) (lf 14698537163) (lf 14698537163)) (node (lf 7315497005) (lf 1103512764549021776) (lf 7315497005) (lf 7315497005))) (node (node (lf 9731940489) (lf 83571944112152) (lf 9731940489) (lf 9731940489)) (node (lf 1387172460461703204) (lf 8486484144393913319452) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 123709085556937) (lf 1035940071327039564) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523800679) (lf 7231790286609372577804) (lf 8523800679) (lf 8523800679))) (node (node (lf 1269787) (lf 105557411659787) (lf 1269787) (lf 1269787)) (node (lf 12953575583) (lf 13691027532) (lf 12953575583) (lf 12953575583)) (node (lf 122610245066907) (lf 1103472077786349576) (lf 122610245066907) (lf 122610245066907)) (node (lf 3350935) (lf 7453160227091591118868) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597579) (lf 3309887) (lf 1044936279760633894) (lf 1597579)) (node (lf 2885984291) (lf 702645111464624152) (lf 2885984291) (lf 2885984291)) (node (lf 1035941177349128326) (lf 1035937872303685684) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 128108608413863) (lf 1103492970789290026) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 95117487743109) (lf 3309929) (lf 95117487743109) (lf 95117487743109)) (node (lf 6936768500368374268044) (lf 102265050841116) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724082829) (lf 1144019866924777536) (lf 114912724082829) (lf 114912724082829)) (node (lf 1144045712428351662) (lf 7305577260705321746440) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 12013707411) (lf 1116978477548142603) (lf 12013707411) (lf 12013707411)) (node (lf 855785096216887446) (lf 126455380754476) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 14698569923) (lf 6711590996) (lf 14698569923) (lf 14698569923)) (node (lf 1153058410180968632) (lf 6125012663782550487052) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 8043618172539944263818) (lf 102260353220619) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 21475369008) (lf 17046683734) (lf 21475369008) (lf 21475369008)) (node (lf 69825498701915) (lf 1103475376589717516) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211535) (lf 1071957876316946452) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9463472261) (lf 3260743) (lf 999900284157935664) (lf 9463472261)) (node (lf 55528894275589) (lf 139648178307096) (lf 55528894275589) (lf 55528894275589)) (node (lf 4899512329) (lf 123151745466420) (lf 4899512329) (lf 4899512329)) (node (lf 66527500755045) (lf 134703463465030) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 253969) (lf 3449251) (lf 253969) (lf 253969)) (node (lf 7449600047) (lf 9371720694350722990108) (lf 7449600047) (lf 7449600047)) (node (lf 8707854107422429315212) (lf 8486421118188385828936) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1007735) (lf 7231889363602151653384) (lf 1007735) (lf 1007735))) (node (node (lf 86321931657363) (lf 688139) (lf 86321931657363) (lf 86321931657363)) (node (lf 11585104751532957909018) (lf 109963645616186) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8120967255) (lf 119853479051350) (lf 8120967255) (lf 8120967255)) (node (lf 1153055660864929980) (lf 8560036924712169029644) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 121506572230797) (lf 109960223178824) (lf 121506572230797) (lf 121506572230797)) (node (lf 1597507) (lf 94563637559340) (lf 1597507) (lf 1597507)) (node (lf 140202699612319) (lf 1103490770289606676) (lf 140202699612319) (lf 140202699612319)) (node (lf 3162395) (lf 999900282413105174) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1122439) (lf 3342673) (lf 999907981276201030) (lf 1122439)) (node (lf 15503581351) (lf 8043645190834743672856) (lf 15503581351) (lf 15503581351)) (node (lf 1044949476249747652) (lf 8486403096093294919738) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906463915) (lf 1103509465208782916) (lf 15906463915) (lf 15906463915))) (node (node (lf 1433739) (lf 3473791) (lf 1433739) (lf 1433739)) (node (lf 106114751766673) (lf 900805693018800156) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040730831) (lf 981894676641169480) (lf 16040730831) (lf 16040730831)) (node (lf 2023635) (lf 8560172030501967134728) (lf 2023635) (lf 2023635))) (node (node (lf 10671562903) (lf 16644137080) (lf 10671562903) (lf 10671562903)) (node (lf 12953559213) (lf 12885721152) (lf 12953559213) (lf 12953559213)) (node (lf 12691900401952093700120) (lf 1117012562409193562) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 1148553160883421374) (lf 1044936278015803404) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1564831) (lf 123154631229524) (lf 1564831) (lf 1564831)) (node (lf 1613893) (lf 918828888695078956) (lf 1613893) (lf 1613893)) (node (lf 17248821457) (lf 909811794976522266) (lf 17248821457) (lf 17248821457)) (node (lf 3227943) (lf 891813891624452122) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548899) (lf 3473717) (lf 999900283352629284) (lf 548899)) (node (lf 12953264273) (lf 1117015861950873696) (lf 12953264273) (lf 12953264273)) (node (lf 98530627489893313900199942) (lf 102260353220660) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029942616103) (lf 101166210834470) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 352267) (lf 3514795) (lf 8560289157077627813956) (lf 352267)) (node (lf 26941055082509) (lf 1143997876692238360) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921925) (lf 9372062984415078187066) (lf 44535388921925) (lf 44535388921925)) (node (lf 1957999) (lf 6051162634893771505672) (lf 1957999) (lf 1957999))) (node (node (lf 1187977) (lf 774704900767711243) (lf 1187977) (lf 1187977)) (node (lf 12819308723) (lf 1144000075715608604) (lf 12819308723) (lf 12819308723)) (node (lf 1008921229322191048) (lf 112156897624140) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16712130791) (lf 8191020978444014092300) (lf 16712130791) (lf 16712130791))) (node (node (lf 85232590831888008332066826) (lf 5637570571) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819325103) (lf 704596) (lf 12819325103) (lf 12819325103)) (node (lf 999920078253867162) (lf 1103486371437723656) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3178761) (lf 7674584206371291693076) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3473729) (lf 8191246172719034187814) (lf 7158066364012550996100)) (node (lf 11208532131) (lf 10200973336) (lf 11208532131) (lf 11208532131)) (node (lf 57729259987013) (lf 981896874993221684) (lf 57729259987013) (lf 57729259987013)) (node (lf 135805726941383) (lf 1103512761998884906) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 112711552868493) (lf 3309935) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709974640019669132) (lf 10469687324) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121509793849485) (lf 1144019866924793920) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449944145) (lf 828744803935240200) (lf 7449944145) (lf 7449944145))) (node (node (lf 14161207443) (lf 11543863340) (lf 14161207443) (lf 14161207443)) (node (lf 1107989974287171734) (lf 12885426228) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 12544308434414017740820) (lf 119853479051348) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1007725) (lf 7010456379322219577356) (lf 1007725) (lf 1007725))) (node (node (lf 15944730714125) (lf 1144016568389681163) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575609) (lf 136354072559706) (lf 12953575609) (lf 12953575609)) (node (lf 69825364451415) (lf 1103492968776024076) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326223) (lf 7674737328758622568468) (lf 3326223) (lf 3326223)))) (node (node (node (lf 10000375941) (lf 3195211) (lf 7674737344151785357360) (lf 10000375941)) (node (lf 11544076450) (lf 774702704563159064) (lf 11544076450) (lf 11544076450)) (node (lf 57729796874249) (lf 139646433148980) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047258185) (lf 114361558327376) (lf 7047258185) (lf 7047258185))) (node (node (lf 253963) (lf 3219847) (lf 253963) (lf 253963)) (node (lf 16040468655) (lf 981870486713958428) (lf 16040468655) (lf 16040468655)) (node (lf 5436465223) (lf 1008916274136907848) (lf 5436465223) (lf 5436465223)) (node (lf 1007715) (lf 7305703361494888349704) (lf 1007715) (lf 1007715))) (node (node (lf 85772108734610) (lf 1138774) (lf 85772108734610) (lf 85772108734610)) (node (lf 105016045559963) (lf 119859250413626) (lf 105016045559963) (lf 105016045559963)) (node (lf 8120885273) (lf 1035951066443415638) (lf 8120885273) (lf 8120885273)) (node (lf 14093884496544902529086) (lf 7010528436916257636364) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12684861581) (lf 981896874993221643) (lf 12684861581) (lf 12684861581)) (node (lf 5033746499) (lf 8043618180232095678508) (lf 5033746499) (lf 5033746499)) (node (lf 9371954918371161129118) (lf 1044916485665652756) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3375389) (lf 7674728322658879438870) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1122313) (lf 3211609) (lf 999910180299456586) (lf 1122313)) (node (lf 10994466657705893576714) (lf 8043681219631762702360) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1044949476249747592) (lf 918836585276473402) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15235375275) (lf 1103496271203270726) (lf 15235375275) (lf 15235375275))) (node (node (lf 1695879) (lf 702645113813434392) (lf 1695879) (lf 1695879)) (node (lf 864788446912544912) (lf 8486403079600620503068) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14966972615) (lf 1008916274405441608) (lf 14966972615) (lf 14966972615)) (node (lf 1728691) (lf 8560181037701221892104) (lf 1728691) (lf 1728691))) (node (node (lf 1677910037) (lf 837764092583575563) (lf 1677910037) (lf 1677910037)) (node (lf 1564735) (lf 112163608428616) (lf 1564735) (lf 1564735)) (node (lf 52232909840411) (lf 1117015860944076896) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249018081) (lf 8191210129628363997196) (lf 17249018081) (lf 17249018081))) (node (node (lf 14966579355) (lf 136347495596043) (lf 14966579355) (lf 14966579355)) (node (lf 55531042054213) (lf 94564711563308) (lf 55531042054213) (lf 55531042054213)) (node (lf 6778806339) (lf 1103475378200330276) (lf 6778806339) (lf 6778806339)) (node (lf 3162411) (lf 1044936278955327514) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 828755801064947750) (lf 1204357)) (node (lf 864778000343957648) (lf 136347495727115) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 98531217821735768159698950) (lf 105558753935412) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029808136231) (lf 1103496269055787046) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1400971) (lf 3424613) (lf 8560289163674697580624) (lf 1400971)) (node (lf 11068532857727317475340) (lf 9150593950447406153752) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535388872717) (lf 8265042170506912530496) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503584176538181550126) (lf 7305541231908302716936) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1712273) (lf 864776894657298443) (lf 1712273) (lf 1712273)) (node (lf 12819308695) (lf 105564659515436) (lf 12819308695) (lf 12819308695)) (node (lf 1008921229322158224) (lf 1008918473428697164) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023655) (lf 6272568601973985820684) (lf 2023655) (lf 2023655))) (node (node (lf 102814874558611) (lf 6711312395) (lf 102814874558611) (lf 102814874558611)) (node (lf 140200551866527) (lf 15435874388) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101305051) (lf 1103496267042521096) (lf 15101305051) (lf 15101305051)) (node (lf 3293449) (lf 828759098391920660) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483101701) (lf 3178821) (lf 936849888971980842) (lf 2483101701)) (node (lf 11476983971) (lf 112160387203096) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453641) (lf 5772050484) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076870068535266394310) (lf 1103490772168654896) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 112711552966797) (lf 3482023) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719399) (lf 126454307012636) (lf 3288719399) (lf 3288719399)) (node (lf 114912724033677) (lf 9150566950839874437184) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315529777) (lf 7453178234893030866952) (lf 7315529777) (lf 7315529777))) (node (node (lf 1220629) (lf 12482723851) (lf 1220629) (lf 1220629)) (node (lf 16711622809) (lf 704564) (lf 16711622809) (lf 16711622809)) (node (lf 7986667591) (lf 1035951066443415636) (lf 7986667591) (lf 7986667591)) (node (lf 2105565) (lf 8191048000041778364428) (lf 2105565) (lf 2105565))) (node (node (lf 156132597465100) (lf 105562176667712) (lf 156132597465100) (lf 156132597465100)) (node (lf 106115557171377) (lf 136354475212896) (lf 106115557171377) (lf 106115557171377)) (node (lf 105784551419033653416149022) (lf 1103512759985618956) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277077) (lf 7453178242589612261398) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221666949) (lf 3391821) (lf 936853188446388286) (lf 13221666949)) (node (lf 1368103) (lf 1035911484024455192) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 1117015860944044084) (lf 110514274869385) (lf 110514274869385)) (node (lf 136355080093896) (lf 134706147819630) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 647215) (lf 3441021) (lf 647215) (lf 647215)) (node (lf 12819226791) (lf 7379535384781250838556) (lf 12819226791) (lf 12819226791)) (node (lf 6375989323) (lf 1144024264971288648) (lf 6375989323) (lf 6375989323)) (node (lf 811059) (lf 936849886690279432) (lf 811059) (lf 811059))) (node (node (lf 1237015) (lf 819211) (lf 1237015) (lf 1237015)) (node (lf 855787295844221098) (lf 136351925076026) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 8120868937) (lf 139646433263702) (lf 8120868937) (lf 8120868937)) (node (lf 141304358756543) (lf 8560054939110678544396) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 2080595991) (lf 1117004865827602443) (lf 2080595991) (lf 2080595991)) (node (lf 13624713411) (lf 864785693166534700) (lf 13624713411) (lf 13624713411)) (node (lf 6510338129) (lf 134702523662358) (lf 6510338129) (lf 6510338129)) (node (lf 3490077) (lf 7453223280784909303834) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9740205143286557491204) (lf 3391835) (lf 1044949475108126800) (lf 9740205143286557491204)) (node (lf 11745468587) (lf 9150503878454858579992) (lf 11745468587) (lf 11745468587)) (node (lf 99739700883462732043010058) (lf 981886979388637242) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 129757540335786) (lf 1103512763877933126) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 7600842271574581133446) (lf 774702707851493400) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3959857203) (lf 85768618541084) (lf 3959857203) (lf 3959857203)) (node (lf 1712209) (lf 1035937872303915080) (lf 1712209) (lf 1712209)) (node (lf 958565) (lf 5534689831825006821388) (lf 958565) (lf 958565))) (node (node (lf 84122774184073) (lf 94563637493771) (lf 84122774184073) (lf 84122774184073)) (node (lf 11732696719620923932718) (lf 123158724870216) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 12765696388194831515674) (lf 1117019159478976612) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3162371) (lf 8781541968785162420236) (lf 3162371) (lf 3162371))) (node (node (lf 10671595673) (lf 123154362794070) (lf 10671595673) (lf 10671595673)) (node (lf 97926681115941660810297348) (lf 1116987273641639980) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15504007331) (lf 1103486373316771876) (lf 15504007331) (lf 15504007331)) (node (lf 3375405) (lf 8560172040397571784730) (lf 3375405) (lf 3375405)))))))
set_option maxRecDepth 524288 in
private def p33635 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46368c680e0a41303ac17c520182121374900520789aa019c1eb843f08311ec607087b10f3601f23dbc7b701c1481607380f905e90d1e1a390b4a4071e6c4365201888a1e1e0338786a3ff150c8d851fd8f5a03821c2c3490709097612e8262a333019c01f8078a2f7019c020845100f50e0e0ee80e701f21d4c1c183a705f11fce0339199111e1fcc1308013000e45ea8ccc0670f3e1f2c8cc518da31a099a8fdc753070520b645a882ca3f303e417c51f78f8e1f4a8fac2d506611ff644787fca3e701c40fd81709087231c42151f184720ad2429c83110a547be1da82f88fd71fac07051ed80b20a948f5c23904a91ebe3d780e0a3d30f141a151e782260bc28f2c1890685478e0338103014e01ec8f0c79b0f4d058e094816284eb0d2413a51df8a5216b42bd51dd8b5a35e28edc1f523b30b541d251d381f2474a8ebc09704e9470e37e91c2a3ab23ac40fc8dd103d474e07382f8a3a3047417c51cf90de20c43d5442780ea13ac1ee8426a39b01740ac51cb85a60be28d3c09b02260aa48d351c9919a20d28e3c723238b1ce446588dd11b5470e3848722a38323ac43fc8dd10fd233646788cc8f6b1ed407051bf8e060bfc18847598e2216c43ac51bd85fe0c3a8acc64f2161239e47488e722b11eee3dd88d70f3146ee08b8183010d46e627780fea36f13ec2eb478f821e1e3a8a5c703229546d60c583b7022e087a8a5c2ff229545fe13b87f981c245fc3fc47f791aa1fda134c2310c3e09a23f7c8c70fdd1e6e463879aa35b01ac8d651b380d2058a8d8c06901c2463c0b5514b861e452c1a7481d91d220728d7c703061e455c391511780a2445a8d6c03d00f11e9646b87a4a16b1b8c39c90b5118546ae3ca8758a35342a444d51738dc645cc44d51a780b203028cec09700d608c48ce82770fda469646b87f8a31b46343f7518980d646723f5c7ad11aa1e8a3c7c09b009e03023c5c85301c21e3c3db47818fd61fcc3c0878b0f2e21448c4484d8f6203823c3c0e10f5a1ec43c087870f2e21348c4d18900f9468e07084190f624686463884ca33f1fcc4478850a33b08c4131519b87ae150c20f519980f200140b1519780a6438a8cac0a1232713a407f5191a31603823e3c8c70f8d463e3e3918d918e1ec28c5c7b32226058a407c78b101d462600484188f8723543e1518782e6021a8b5c07901c245ac3cb5171a2e203828bbd1770fd546160ef8162a30723543f5518180de021a3e8c8d70fa1212646a8848a2ff235c3d7517d87720e928b8d1710f6906be04e81ae8f931f2445a87f0a2f7058c03c91798f8645de46a8796a2eb235c3dd517391d2230a8b8c26122df1e2c3f9425d8fe603843c587b484af095c010825c836702740d9516d846209820d9c1330365202e17580e1101645ae46a87ac811b01bc04648bd8d8a1e4e3c988bca2d301d41ee842aa2cf008c01a8254a193015486451658eae1e56473879511b3236439c5163813a06ca8b0c4f70bb542ae38490aaa2bf13dc2f8515d81f60e928a5d14b1039456e12082430df145663848814a2af232c409c8dd1025455617383a8a2a703f42ec514d8e7217848a688daa2a31c643828779067a1caa8a7c23d006d453646e8892902b1cc43ac4791902a0eac3c88834a29723a440851498622441639c91051029451e2a78bfc918b23143714871919e21c243ec87d11d21f5a8a2c7150ed1450e441889710494506474887ca27f21f447488c8a27b1f6c89dc8cf102944e61b8874ea26f0b6c145452d8a4e14b41fd8019107e23543bf51358d2244ce2d0848d098d148639887550d86239c47488b88a2f145c0758520a2631dc4394512f89ee43ca896c06f0232021a866c3e5219944ae32686551a4d1cbe3bb872ea253446c77e84411de5449e1b58364a24b039c07585d2a2474404396482991aa20a2890c775223f0dbc3a7511d81d603ec110511b88a610ec77b511980ea109a88bc06f022e061c04440018012001400084d70876150420b8165222b213c889c8b50f914446214910f8c4a18b437c510d81e203dc01b510b8d0a442637f8611220f1ce444f9105919e237a11ec23b047a1be2881c07509e2109a880c7150ba143fe0c48152a1fb01d43938717085d43ee08b81ed0306087a87cc4fb01fd43de2d284cca1eb13b4879c1f10ba543c63bc872ea1df1c5c39650ed8066056a875c11703da060c11050e9822e01bc0c58086910f235444350e782fa04ac0aa50e58b4a1342114c0e501e60892111c22901ce088a871c06f08da022a870c7050e5d437e38287150e5543762f490db89da147a86cc0f90449435e037811901154356037846b0115434e08e83c505f14346283884911aa21a2867c2d70d5d433605084f1092517be2f785ed0e9d432e2f385e30e9d430e05083df21851756275807508b60f7421445d18baa03ec2e850bf89d642fa864c06f023611a404550c783e217a427685d6a18b01bc08d84690111430e25484e9092543062758463084d42fe231851ea17b1ce41d488db11ba20ca85dc5a906e61d3a85cc5a90e9d42de2bc873910fa42d647488d8a16708fc14550b18dfa1c8c30588cb113b237444e50af8a1a145407f50ad8dfa1c2439886450c92192c34b90ab8e461d5c46490a991d2239a853c13b0359429639985ad0a5215e2851c68709450a6e17486890535) (ReplayFast.packedGroup 6 0x4aae27b842ca55313dc88c52a78eca4a12952c7cf032d4a8e0188158a5430bfc1a6529f893e02a2871c11b21c54a767bc86191f054a6e01a8258a53313ac88c5297a30645b294ac45d22314a4e314842e8f1305948898788866f044419b52918f8e4612947c3dd22314a2e44b87b70f2e214c945528d88aa0202945c07d0012105a944c841092a0ff2418c2630fda1fd4420885310620ffc20d85490cb54a1e2a1816aa50b0b8c35752838a6a052a8fbc16523ee065a940c3dd085d49fe309842ea4fb08f412d527b80fa45dc8b64f8f82f63e3a93cc79b00f93e3e0bc8f8ea4ef13e493ac3dd085149ce3cb918304c149c60299180a297452c3fd526fa2de0982936c3d1083149ae275842ea4d3130406252678d260ac2159c4f901fd0abe159874b055d499634288b0a4c70b8c3ae83a4a4c30f7422e840ca4bf1d942ec52518d221d3a918c03102b548be3e19184a437045425f80c4a41f0f74206520b8d260ad2900c73923fb20ec1d543e387c60f8437c51e383c6225a86fc77121bd1e563ca8754a357045c8cfc18700a246028cec4652469466e43288dea31b04ac0b8514b8fde45b219bc51f24a2146a197c32f0de20cda894d19f0831448e0bc9184a1db008c87647eb81261faa12ec06b04b9446e035918c8a5b1cc48d5452b8a5614b2888c075222143f604c92008f1713743c5478180da1e0213ac09704e942ae085920ea147026490d45c389ce170a134c06d04d123a626f919a91cb024c8f148e38e6242aa470c70521f92376382912291b7192c89448d780ea48c246ac075245d233e049920a918f0b148ce48c58e6a452a45fc05d04a922de22a911a80fb019c03e407980ce01e203fc06700fd01ee033807a8103019c04045818e6616022bec7330af915e639985788c1b1bfc306460f8dfe183a0cac0950329098603582608157024c05540ad812602b213bc09704ed065e04a8196833302540cc441b80da106a20cc06d0831029e04980a689030264240441780da105a20fc06d083d1076036841c84cb01ac132426380d6098a133c06b04cd05ae034816a82cb01a40b2416780d2059a0b4c06902d111fe04c847e8907026424140a9812602a245ac50321450c4e381831286231c0c18843158e060c5229bc7010a6d0c3e381830e84f7025c13d448581321212391c6fd0e451d563988754869b1cd41a6457f8e6615fa2bdc7330af50d4e39a835286a31cd41a8434f8e6a0d3a3abc7310ead09e604b82788c231bfc30846098dfe1822305c6ff0c15021e03880869167233c46248ab919e22aa44fc8cf113d22c646e88da90bf237442f480191ba20023ecc8dd0fb11e1646387848fcf231c3f347bd918e1ef244bc8d523f91dfe46a877e90ab2354459483d91aa215241dc83d1075209e41e8826903720f440d4809907a20223f0c83d0fc1225644b88949107225c4414873912e21ca432c89710c91f7e44b87de915b22fc4564863917e218a450c8bf11411b8e47486e2914f23a44534831906222c2448c831112121ee418887a90df20c443748479062211a447c88f116d22be44788ae8fd3223c3f4488d916a223243cc8b510f11e0e46b87829083235c42047e591ae1f9239cc8e50e71237e471873891b7236c39c48c391c21ce23c6c8df0e711b8e46186e280331e3400c47898f1200623c2c78500311e0e3c180188eff1dfc00c516d80d645b28c2c12900d2461292ec10f009e460290fc4eb243d46f638191bca3bf1ccc8ef47598e621d628ddc06f237546d60f791b4a26f027c89b51318e0a44c2397c7050e5d43be38290eea1e31c1487850c180ea430285fc11b217d437608f90dc8927028424940c981360322062c09b018909c603982708517027c14550b3813e42ca393c7050e4d10a603a8428811301bc044408f80de023a061c09b0185030604d80c0818f026c063417180e205c2045c06f01151ca638287288e5b1c14396472b8e0a1caa853c09d214d06b604e81ac835702740d541b1813a06c2215c075085510b603a842ca2070f94881525b80a6435a8cbc11b232d49663b9874ea4af0b8c8dc525580e2013c8dd4eb19d6206dc75052538c0200da402c8bf100946b608491aca4a313042f7524f8d2a131a8c3c04f021e01bc8c3416383c201ac0b150f58bd243d2926c1d100ae0572217c075085d492e0f885d8a23b44742ec5249823e146a417c88f105d491e39f874d079949160f287f290b720c442d512d80a644b2043c051010d1f3e46a87cea487024c0828297008a029a920c2b702260be291fc033081d48f604e81f7245948ee0f680fea47300d4207523781ce03ac2ed47f98ff209ea862c055218948d6037805301151ece02790e881c31ecc070523380a643a2918c465011548be09084eb01fd48b6090922b89da03fa3f5c7eb015548a60c1807102e2007c8dd408782fe021a913c2d705f11efe45a87bea317019c07080672315489604b91b0a3ff048c8ff522390921e5a3c5c06701321e2c90348c1918220f441d83aea443061419c521f80e61184317842ca43b125428d521b87ae12128b6c2c522d9486624a851ca42f212c42bc8d710ad485604f82d101fd1eb603380e10f5a23543cb807d000e09722e1c7530b85463e070918f02c9484e089921180e60b4c07f520f8896141a906c0eb01fa0bd2905c03b0155)) (q (ReplayFast.packedGroup 6 0x98aa1ec41901be098a93cc50724f221b2a1dc4d5092e11fc1fd884310b150e68868428a86f13e421454358bf61a02a19c62f279550c635185fb0c7d50be25a942d87be124aa15c127036e065aa14c71d0ed1509e1618105109950962c79162a1730db485c54238aee0662a10c1df025205aaa0fc06903ce1ed29b8c3ed0df12b660be817094bb16448664a2f83ca05aa4cac10f0115248e1b493709207240c4918a2f028e2bfa491c14302922a1a481ca5d15b2051462248f791ee242c0a489029233265448c8147124526560a28143132950760398271005a03faa0dc8cb113a1822a0cc87d0375505e1b4874ea82b1c6c3b3511f8ef6447a935c47524d611e2a09c7190cc61c9a189c6df06254fd638e839127e950460f7938ca81f1234267534fa276227c9a78310916b466c45a540d86e61a5405f82b4a47f007c91f52b58142027c95a51058e064412a05cec9204a10e481354098ef21ca296dd2db00f942d62d585e09faf0ddc3b44f298bea1bfc85a4f259fae3ca424b8f249faf126c24e8fd6a80f42a43ab54018142026c017801d0d225002a02c09b0056007404e815903b5500e2d484cca7f3167c9fc5401899e1334287840ca7ff026c04f93e7055d4ff630588179142205a0dec1bd0e71441688291bca7f7232c40991bca7f3028404e85c70b314fde01d8078a7eb1dd43b553f389fe4fc646187930d854fbe1b793ed8136007404f802d27d7096415b48bd917a230a9f4c8c311421822984c4dd26114f9e00e802d04b14f9646187930d8d2776343868513b94f8e39a88b0a7c31a1c46f53df85fe45229eec03b00f6478446753db81de038c17a53d98f26230a9ebc89d11621b5c30553d585b208fc13853d385a64f2a9e8c05b01894f3e5ce8b8707ea2de29e6c245048e1be29e5c23704e14f262ec93c781ce14729e2c4dd07ae107c9e1d21709094f06090851ca5a30f7496853bf89c20f5c30f841ea77b0b2c0f4884ca01f0424085900ea7771c3c3ab53b9823a4ede0f780fea76b1694259874ea76704749d8c1f101fd4ebe27c842ca75b0b4417a53ab89d6146a9d4c11724e14e9e342936a91cf239c46453a58a4e15ea9d1d38d01fe02741b253a18936125c787539f85d242f29cec6c50f2623429cdc1791dfd47068e0857aa733047c0888f14a72f135c21f930508394e5601d9393893602a29c8c57708fd4e3e8f080a6a507012c941538d813e0b6c07f538b8d2219ea3ddc44f0a6a1eec03d5389824a04a478047bb8f76052a9c3c5e503b208929c2c13922c54e0e3c18798a31f01a48c7538180c209629bfc061006d475e117829323ad4df63b98766a6f717f438f86f8a6f30af4117828f04ed4dde272861508314dd607e80eb04e20084045535989e24d6217dc11301890bce17d80e905e54dce89d8834a6e30e1c182835ea6df2d249b6c65516894dae2fa860aa6d3188c453889aa6cf17d4371415d8ef21d3a0abc15d003e055a9b2c37926c71ce44138350a6c30a14798535f89f61aba9aec1150a394d6e3bc83410e554d661f28428837b1f840de44118e06230a203c407004610429abc8c30f261b229aac11501894d4e1ef8408a6a321cc46f534f8dbe18229a6c3f9094d16062db8580a6970de41a853498126025c99853478d0e4c729a2c77b0be12086410913b237d4d0e1429126a657168499553418b5e15f299fc6e106a54cf616d83a4a677210443553398a064cde34384a4a66b1b44304533386d61d3a101c213040603fa998c2e905394cbe0a481bca65b13fc2f8532b891a1652994c81d0fad4c9e142867aa64b220c2bf532391b20bfc40e8352a6430a141af488190c6220298fc2ff06a54c7604c80930a06129298dc095012606ea98cc5270afd4c5e0358851234245bc426800f04c54c5604d811101fd4c4e00f8254a62316842cd530f80b6030a986c05d04b14aee08f92baa6171e94425530987ae1114983c419260b488c03e522b83e2047c91548e980d2150c474911502d54c0e020810908a201f2980c5fb0cf14bfe02084390832488c03d50558886113c82a52fd9f0a187c7bc52fb809e030a97cc1f3026606aa97bc695099d4bd62c790a6a5e743c43978224a5e3046486ac05521a94bbe0f291b2a5db04b40f581c103554bae0838047093e02aa974c1ab035e04ec2ca514b858a452a973c12105e94b9601f807ca4a7180c92952e38aea174a970c4ed0bb14b7e019812f026210bc96ec6310c6e1be217bc2d505ed47e68fc821e87d30c6c19383e787d20f9c37c47f9812e0b1c1a487f8a5b745dc13143cb83b24b6c1e1c3cb07861d3a8a5c2310692452a96dc1d70bde0be417d80fd017e1472934c4eb08510ab61569268a5b314f40b2514ba29609ea96bc2d5023a0ee417852d583da05c2939c22d24e64662969c12105f14b4622e8428a59f01c40fc80fea46317a411348bf80ba48c445f52cd877e1d3a965c03b0896127c964c07b258f478405452c58d2219fa961c6a70ecd4b0616b82f0a47701c491d52bf87720b548e852bd8592213295dc5e9044906561a482c70f9e1fdc0ca801304f506561a481e103290cde1558336a5730c141b2438b871603fa87cc1fd21f14ade35792b58bf619fa959c3d1082d495e0fc807124ad4ac60b8803322314abe1f1840ca54f13ec95352ad89ee10ba87cc2e321f1) (ReplayFast.packedGroup 6 0x1e5c8c1826691ef3bec03248e78dde1bdc19c45c18952146a0b0c1e70a860592032c5c100ca01c403a81611f9605d4037813f08623bc40c6944f0bd2260483741619db2170403a806502c23af22f3c2e9075d058675d8075086203dc072905528fe058428d86950bce26fc473854712f9239e2a388e68bcf086c10a88f682c33aec03a905502c201d421880f701ca01cc038817b089e3f4c8198125235a1e5c3e1851f00ea01c47e992ef211217bc2f485e7211e3ff40f192d89daf3b5c225845121393b5e846845721213af622a844f21193aee1e2891883af075c3a74eb588a239a2757c6850e713ab62d084cc930314f448745c180ca17044c049cf812e08c43c1498193c601d403785351db23b9a2e0c06f00ea10c42e08ef3088e51dc7734909808606dc0a546218f7a1f4a2f3c0f3004a07141ab81aa8b835194037807500e23aec2f4853d1de912ee21e947a88130a5c05543c78b7e22443e643bf878e4b321a0c6990c4108a61b681ac83ab206c18a41d38f9a22442e04065886200a400d806503a6075425d807500de08a476e844f20c108a622184351db5075603284310052006c0ea85a50b4e1024012801b02b601d403782291d5e113c7d84229888610d475641d583a6019421880f701ca14642d4890903aa0d0411441d58862273c2f389e283a7019477c8eb503a603cc07281d5031208820e9c0250036169c87f406580ca074c77c8eb5077e3af476b85ab086214ec4c0818912113af603a806f11b616ac0388ef31d763bdc2ef853d13fe26062f887250312281c2b5890e877f01d4038844308aa3af47ec41d39302110c4c0843100ea01cc0e9844f28ee40ca0e9c9811f6e51fc218807500e20efc6f18f8d089e074c7ed8fd2877f0efc4c0843100ea4164a3b9054a0b326040bc82bf1302042403281e70fe5415e3919157062140de08482bf112e463c3cb800500f13ede4c0807500ca01c42218ebd1f952606032807500e201bc4c08ebb1d7b14f44a949818a76254a1dfc43101ee03d4072807500de0efc75a8ebd1d5e362421a8ead25a626047db851e9d7b0efc2218ebc9f6f447c17a4ebd9d6a03d403a8fa7078a4b4a75ac0751d6a110c7db4eb580ea01bc75a8eae877f3af481b8ef9077e246281bc7470e9603d41e192d29d7b10c407b80e500ea01bc75e8ef9206e3b746ca84351db63f6c28f50379df210c407b80e500ea147c2218e4f089e41847edc9810bdd3be603a948b1de3110c22a906c9daf01d4037844311b610ec77e4ebd8312516a0b0c44f1cd10196032844302c13a96118825c9d3f1a3412689d1862a205c30848fb845a09820b0cea500ca01d4038816108aa41b47ec8179031223ea4ddc2c523110586a328ea500ca17a40b0498181ee039477c48ff85d22502473c2e91375179e2a9854713e905860b0843101ee039403a906f1cf6113c22a908f2136521c0e9948282c303d403a877b02c2110c47385e720b1239e03a891908aa415a0b0c44300ea01cc0b090370bce27420b0c2bf02c2042422c8179248a1ddc3b9897111ce25aa0b0c07500e23f6c22a85e71fb10196a328ea5086201d40378ebd2912522ca4789d11de6111c77385eb00de01d4013930d1d8e52340388ebb1b363bcc07a80650052006c0c481d30e9e434c2058ed7092a4ed42628695021a0afc7788e9f09aa011414b87eb11fe05844c0548fa91601bc75e8431087610d477585eb291d239e47391c2a91f52340378d9f0052006c0e9874f0d22102a0e9c189004a006c0e98152a91b00a400d85a50811522e03a806f1dba10ec76f54899d4a51942f48ebca90b10d476b4efb8a82254a776c7150e4d3b662189476937f26fc17489809d7b10c407b80f501ca01d403780271dc23bd475e843b086a3bec776930d290e521439e87410ef64b4c4df851b1db212fc17482b91301521e014801b097712ec204548580de01d477a84351dda10ec77d8ebd1b4210c407b80f301ca0624487856b140e0cf410f81d329071d3c77cc4bd0a353a8e77c849d1d4552060d1830506c140d636a831093a301d403989d120693ee622a845921393a96752807500de3abc7dc8fb788aa3eda7dcc0751d4a3ee42f4947f8862513a752c4431d49518e8b782629d6b10ec7594ea580de3ad40388ea528c610ec2a08eb30bd227faa3ec84f2342444c426800d02c951ee21b8eeaa8f317d4304464785961fca321c6470dda190aa3bc02900361032a3ac7090ea951ce2468678a8e31a5405f84d0a8df0f5c23f546d90260c3a3c8c791237d51ae00b8007260d44c638a9130a8d3010403d946787fa50264208798a6174c2c05452ff8e320cf4a044ecb87a24bfa4e8c07500e601bc21d84551d95273e4e789d10a8e27fa4e7c5450ab2273aa32c95928c725342a28952a8c34e9c488c817061d2426484891113fe159c4e749118aa215544e84909922224242a6890ea8bf21041fd5059a5a6416275ec07500e201bc75e85411de9517613187c902d5516e012801b02b1516611383710441515e837861f2109515634c8754a8a720ec479491981ea039417c48f7923223daa28c5a30e9d513e07b80e50a3d4fae3a393eaa89b1e74427843f082e002403d544b80de022c047801d040e03faa24c2bf04b91e063c08262a88f0c14a22c36b06c1510e1e88435082d5106116943f859a))) (q (q (ReplayFast.packedGroup 6 0xde464a54a78c92190432e9118a94b143c2f853678e264d9aa51c06109a15286288949f880a1342a4ec8cd2385372e6e98dcb0ea63762a4bc6fd0e0231229ddc699277552560f580fea92322c446591c2918b0de4462548d85a20be2a45c54519351db633a876ca91311843248660a90f1c543b55483825a056aa3fc5590ab6151467454778ab2151453a54718a9e2a02a35c1eb0449518627387eaa3ab47543ab545b8dc20c42991c735264506f638081490379513e2ad854518a951362ac855b1861512e3269460a4f3042c93c543b80c2103a3fcc1e10ff1509e025944e9f9719347e549eb8c9e27aa9f5c74327d50d063878340a847042ca26540f822e512aa00c3d328754f260499426a77b01ac9de53b989da4f229cbc10b272d23a60f388e8870b0b1c1c252df89f24b7a3c5c10b0f153ee627f8fb89fa71a4c7e94909824e2422204c0450811273e03589ce8977111425d53ab83c6508a9d3c5a1281d4a7e083929ea70f04849d5534983e24e1a98ec2d5277116062948580a597041c9654275858e09d297ac4dd2145170e0f485c284d30b2413448e580762392471c6fd11c5237639788dc90cf168c433508989aa42222ebc1f70bad26060fb8980a57716a4a38519b85ae434a8c4c5a528012b660f68ad8a28b19349d350b383e24aea156c1150559235e08c88d6919f040c46750458eea516a7dbc1f723113bb63138fb69c631dc47764995809e26526f8c1f725e937b63b891449b730b648594a218c3e1e024c2c6dd0afd219e0d185989013025404b931e8fff13ec2bec2dd01fd129649c946b0d06026404980970d2615f439984a51306283c4f4824d07f20a7c40484a6894b24e4252857d1bda1cd4398869328d6125404c80930b221ffc6dc88618222031a404c80910cd1ffea358683034637c4430931d130915f649c87030d06466c49c84a50afa51ac341931d130a0854341893928d612942be80930132129c98e898504361a4c24a8157043a031ca45890307f224940a1890c8afb51ac38186830132024c71886930afa1ce4461880910c64d24253947f291115f6341946b1c6215f434987ff130a026404987310e66520c253904514420fe44fd50458b8e4114a3b548390ce218c40494912692520a3ffd31d10ce1f84404931b2692245a2bec6931c6251ac38186830132024c2be934929121ffc4618863094e51fe1fc897e8fff1a0c39987351bda260c0d1948c8afb16aca3587030d06025404c80930ffe201c40488052282219439c94990afa4c742538731130a37b46f88a0f208b0fe44f44df18b8e068c4db4ded812a026404b8df10cde37b2718c5ab28d61c0c341809501321a4ca4a87ff100e20148a088650afa4c744e189850b8e273439888c2894b24e4a4384a490c3219c4318809292d1296a3587490e7a1a0c04c8093208a218499684a490c31a4c381873d0d06026404b886110ce218c4668809292a230ca48934928fe1d9c335866d1c615256049809712f22726a4789c8a08b1a4ca3584950e7a1a0c0498097130a140c98e886110ce218c466880929224114a4a8766a9371cc43998a12a08b19b404c8093012e19ac353904526ba3d6aa4ad47f053a0a7c174824d1391521e49c946b0d06521c4c2931d10ce218c4049494a9231c0c46187312921525e3499496a9331c0c39a88c2a92f1c0c34188c30e6a5232a4ac7030e961cf434188c30e621cd4349948d29220e343b6876b0cda524e378835ea923024c04b898b291e2882a46c093012e26cca478976a90f24e4a3587490e7a17c408f821504365234a43548f849a0a7aa46c4951272055c34980c72916051c0a488f8a917026404980971e0e19bc78954898d26261aa43c683012a024c04b869312fe27c4126829f100e1f7c10a81bb12492616a3586830132024c04b8693130a2854126829f100e219425383f913d9520e2e38982a8ff1c1c38d871512ca26243288722a8f723343915477a8ee2852a35d46b0d22276aa3bc5c7141d51aea3b869328d551de34180970126093414f880322762024381830f0db61ce2a35c69112f551961828330a8b70e44a14544f8a6a0532a24c031003e0962a1fc6850c1150960848780a8371bdc19a53b587a2106a9c7c115018d1e06a358780a6d31dcc3b5533b80ba056a6c1c7130e1a1c446c152cd8cae4b3232cc6570ca619646bf4fb9887e3b5a46dcfb911b54bee08c82f8916f3ee445b8efc9f73110c7dc52d997024b3632c8bc496ef0fe41fb8b76a48b193432b86551a0546b6680865119fd40ce01d9032a31304eca1250ff845a0b2c130509b821e4bea847c5ff006d42261e9849708fd41663149436a067040c9c780789ffb04ec2c991628baf13cc2c885d69fb71a44300848b0cf13f665558abd049a2ab27e9c28505613f2e2fa93a70d324da27dbc6ed0dce1bcc8ad8fb185a609c27c6c05b01813bee223849f008e041c26b83d11df6510c42591a1108221b41fd855d0a0d3bee223849f008e041c2a5855107f64cec2834ef98a9615442ab8d409deb088488f821e9d731a2c30449eb8e1617d4a0d872293c73ae44f5854f13c53ae62ad854913fd23de30f943e80cb019447b844300e201bc218843528ee3ae23f3c7a70fce094a778c1c301853b6634286c29d7b08b4a244ebb8d0a18424dfc7ed04c526062c881ac92fb) (ReplayFast.packedGroup 6 0xd4254cc7032645200e4018a990b6e2a3aabad4772ae92a6e54d85ad152d57660fd832eabaf169ca6655d581d603ec11355d386120cc20ffc20b03fd57460f783a4ab9f16a497b55c98b461652a4ec33f06614fee9fd91c28ff308c43fc547586f24eea99bc07101e60e941974d2b8a024cda65ac5310b2d329e1bc8b3499375274a3a438b850a248a1c4c38907152a3634985a7223d2a0e1b980b305de0ad252bca57195929b654185491506158c5364a7b94f615242b18a8c94cf299c2a58c9a97cb152c53e4029803600a40378075081e11c218ac24d06292a0e653855714d529ee54185571a5529c6ae48a7b0ac2152c6744a57996a152c538456b8abe15ac5404a5394a62f942b58a5694a7154c2ab8a52ab9b57342af854919c15736695855319a9572e256874eab9334cc545855519b929ee53d8547152953ae23b94eb2301571e84390510d7641faae2c1a30b35570e14b90329ac31c3c6b04c0f981e0934631527382ea49caae0c5f10b92080aadfc24d164955e6abc88d8ab7b514c3ab55bb90ae21aaadcc7170eee56de32e8726a3831c442db852923821d52adac36d073e066c1b055b387f20fdc66455218a4e5482285c5130a1603fa847c3ef08e92446488860a8bfb17f484755b183460d82ad7c557154156b638f9528ab57068ca7c55a9900220caad3c5630a922a3a408d5791021501e10880fea7fb4ff471848b9a80e22e2ad2c0e1111a16faad1c7110a5216dc8e08814ab431dc4a43958f0ba5567e44f9144ab3b0934599559b828e0752accc8b11066179aacbc719067e192c39648038b5e16c4546429f849a200c14f5595867e1caa460c8c10d91564e174939f2a8722c41bb88bb2a8637b2ac8c2dd1bd94dce9b98310ab1f1dc46f684fb290d4a8e01092a2ab1b13cc2e945118a121442159c07505654ff6187864b27f9562e08b808ea97f0f9c2174611a97e1842abad57519a615445395577aaee338c2a58a78906f1e4c41b55898c9638c2ac3c6970b56524aac2c71b0ed1560e08f822701f61472ac0c2e916cd55fe1748b6aaafb45d4425557b85d222f29f2c2e927c955e68a0857aaaef151c2b08a8eaaeb15342b38a80aae716c4a2a4bf585d22fd2ab8c05b03b555be18e835eaad355a42cd556d85d21b12a3fc031006a14caa26cb2b16db0ba45b64c5f9892513c62f4d1581d6176267dc8d1115a188a62ac5491a2930ae6158c3118aa317a615cc2b289a15946124c2b9856157c62148db99f651fc46d956caa0b0c341af4cfbaade541467d556f9a5a35042a98cd699f733ec2a38d58aadb34cc2a68cdc98ab153462a556b89e613d4a49556989e61762ab3c36d2aba55960f78360aac70d841b1809f0619558604e809f06c50c36185830d006d557e04e809b03b545263819148aabb076c0888226aab7045428f55598e7a1da2aabc35f2aab19cc37c55538eea0e343b555518d321482a94c387060a54a29ced39d2385553e34c86510d85553632286411f7b13e488c48039f7a200aaa5c30507360d82aa4c30507360d7aaa3c8b12a8b20cc1d755438d2e1b12a7fc24d2211524e3b894fe8edb0da43b68775292551b685888cb0dbe51b2488c6d512215506441953f8d16237a3edc7030fb61f8489d87392a7b1b6c18854d98b5e5362a9dc24d16550c4e89d83128bff17fc37c5539849a2cc2a9bc5b70b5e3562a9ac24d165154ce229844d08824232a98c6f506bd0c569fe8314aa5f0c141cb835eaa5b1c14182952b8e321be2a94d46506720cec0b855278e0622c2a92c24d1739548e1828366aa4314a4699551f8d1a22c2a8ec24d163d546e38088b0aa33223c428551590365452a8bc5b71aa9545636a830eaa2715246ad551187f24d42a87c1110181543637286e70c7d524e1c69492aa1716c43aa48a7914e23228acc5f50e1645628aac37722a95326a648d3c902f205c18a55098a9e30faa83c54519d554162a4855f19c5540e2c986f8aa0303e410f54ff8e2a1d9aa77c70b29dd4dc61f5937083ab075439c54fd8a92156c6aa54fb8dd21d3aa7cc369060a0e1c1b054f780b2030aa7ac4e90be153ce2a48c4e9a33151468c43ad8fc220ec1b5912706be063c1bb81bb075a028c17382b4a9e30fe40a488df10320c4443986e10a6d53be32787229033206440d88730e721b6429b54ed87361c743b5545ba8b614daa75c46f00aa11da8fed1fd11e54ae60d692b8a927524c3b554e9860a539e1cc835ea9cb1c243878d7ea9c70d7c0fa81aca9c3441c30554df89d2147aa6ec7170c91536e38885b70a5944fe89f857ea69f050c9a754d98b62353aa6bc36f02b953563b89486a9a70b6ca68c1f507494c7e0c7931ea99f00cc01181588a23144407f54cd8e0a1ddc3a754cb85ce0ebaa64c54f1a5d07fe0ff80fea98f1dcca0a54c58eea1d9aa61c73527bf1c0c9ef54c18a6e52fe43988a2a2af46fc8ab91c2a97b1c6c32454bb8ca25154a4ed49d11d952e619994b783e604cc0d654b5823e147a3b6c38d0ed952463989490a06b22c43c688cb227640d439154b390e614daa58c5f50c9a1a149f45351a6a214daa2ac70f28a93ef689d83148d7f1afc35a8fbca8ef1574a3b48db8a9e159466948b791b622daa57c5b71aad28a60a48147145152b60118258a9571b943a7476d8eea1db20aec70502b952a607c8226992b)) (q (ReplayFast.packedGroup 6 0x8b413256f5967e58e41078b9702922ada94dc06125361032a9dd53b17755bce36f830eaa4b549459256f18e0a199ab77c84910e95bb672a8efb1c9d5bae3428910add3488cb1d56e7a38a53bab64c68d2d9145ce8b98608adcb39bc030920eadc7214411682bf28c55b8611696df857e098ab6ed22300fd5b6e2ee851cadb3212441f50d189ae4344b1d56d7896a103a087c47508ee043cb67c4bf261d524622d84611cdd4c2e083963b09364c2a550c68513ff17d49f446fb823a0ae2105d6cf0dce1b9439d87050df61d0c4ff8aa11a5a35646aa820b0a6a1a14a4889eb1ab6355c35087690ece19ecb5b9410adab042cb104b15962a05246a056d380aa483a69fcd3f0ad22a2254ec55b0ac62a7256ecb03028e2b72b68c64d1a955b3e3828bad0caa2ea2548c563152158e63828a43172e158c5d6410f822a043c23b560b8a6a2e5a627c04b2c712c163a286e901e2582c2e94aa1960a313c0a48d2c9537150429e8e7a9007200c54d8aa0ad9b1c7c19c56cb8d2617ec33d5615a7ea584c822558f871a563ca6a8ded06d21dd4b0a555786ba37c4aab41f986620cd40fc95e702e13f5e1d486971fad5b261268910ad8f1be41948648ad8b0a0489356c38d2e4fc2b60c6a10c7d5afe3509044ad7b1ccc3c656bb822e0882b09c4fb2c255ae6350949290cf123443356b789f613cc98055fb83ee57eab5ac71b0d421902013c035005a009c010836d2a095ace11b930cad63167c2d381acac0f013cb035503aa060d922fbc297002e00243f687a50fca102412986850bee0fc49f456af8c9a1a643878520ad5b027c16e9616ad570b2c13351d58dde4752510c4e51441519e02083d3093a519cb54c10300f95a9e275842cad4b1dd41ca876aad47047c2f856a19e1e3c1478884e5045a0f4421a9128ad375a6c5e2969f8c9a2f22b4ecbc52a722d22b4dc6550ca22f0a3f3c045052e1f9c204569984e20c948ad40a78076029ab4bc12902c95a560948196ad2705cc0b85691a79a0a2ab47c1f506b64ba2b46c4f328595a2e11f862b04e15a262ba81acad0f4f3489b56858e42199ab41c45b084d5a061eb84dd083159fe01d807aacfb1a243428be8acf707dc0d55679812e025479849bf858a26fa8a5cf0d1e023c148a58f06acef08b41315675908e1eaab39c05304b159c61b986932bad59be08b81ed044d59b608c91caacd707b4aae55f3826657cab34c117044d599e27883e5085d5996008801704b9598e16b9209219d273e273869e937f273c4df54f5891a4c42a36c5c529ea1652488d46d0da22442a36d46d0e455986030923904b5597e212863eacbb13cc24948898b7e065c3e8888882bb1a440ae565b86ee097c19848ef915a23bab2cc4910b29595e9dd91a92289595631d8474aca71bf4a48480b821a1364405565180c2525a9aec4af26b9593e3bb8726ac9b187c30b9070a84b0afca1250b98d2242e28c9c1eb013a047c8c9564b8442087c2d283c283af07640eb517d83de45f2b24c1c903591ec603387b0926f027c04d82af126d591e31792d0ac8b079c29e8d6aac87138ca21564189ae1504a21563f8f8a45d40a6563d813e0b6407f563b89ba0f5c20b52c9889e127496442478516091c33c47bb826626021dec03d0f750ece1de83b30e9d4a1e0f39286ac730f4421a853507f558de08a84e9095e030c0118492ac6b140c8a65633821201f2b18c84307f958be2fd8a16916b1a1c45a5453a8a657aab16c36d06c158ae272822d225158a60c891de8edb1db42ca434f85fe0d3ab13c439212958968838eb8ac4701cc03886f50dda0cd2b01c07500e601c438f96030dea0ce2990c36b26414c9e50b82852a61285e349932693eb278c4fa8545142d573e31d9036a94b1694a524fcb8e1e3f2aa11c4d728450e160f08384ab8b02fcae755958b4657127e9c36b1fa510260828408a74f1a449d3538788c24e1a9a4c1112691521e3b89486996b168c65a4c938e62324a56cc12b15b151f638c87772b290e0e1678382a32301a48c843cb822a0f2a265c06928f91326265874909910126024844107a2181429a83fea253187c89488f6ac43112c020807aaa3f1bfca8f53d78dfe4f5ab0fc2ef05da03faa43c7150ece0b8ca43561d8e361ab43b4561b8a5206442bd5619829246fab0bc11f237144f689e91beac2b0f34b09c2d727650e561ca839301fd4dce9b995eaac230154046560fabea0bd2b06c09b0142133ab05c09d0142166ab04c6ef0de204f2b03c10f018935863848d608c7318e437c560583fa0e92b01c71f0c8958060f7933ca95303a4a545563806e067cab14d0b8ad2342a649c7330e6a324aaffc273254157f604e809f06c9525e0509496abf707f41b055f986f20d3aafbd2e10b3132d60d08cb4abeb0b4416b867aabe707cc0b8529f808e4a7aaf8c1f522c54c4e0189312a92f0f7c01b4d6b824a05921f5c3eb0925354ea9b8d530b6235aa6c1c703292d35866c18d60abdf0b7c13855ed89ee10a2af5c379075557a638f95df0df132b601e807a990b32b41bc8c84abcf0cd4af2c1370df1578e07480e70749578621e84571db9577e18395dea66f01cc07a9336a437016c90d55df861200da28cc4ed0a3157760328946a06f0b841384a6d80d640da52bca6d14ad576e2d58c9aa64702fca0151d58dee0cc21a8c37923aa) (q (ReplayFast.packedGroup 6 0x5e1e2a1841caeb30044783841f0c264f52ba8c2a105e9462e094809503ba462aa2ec0750e5203fc16a945cae9f185422296dd08395d3608587b0ae7f18ecb8d568b8e525a2cb9dd7471e195a2e16082cf2d155c2615e82c92d173c2478d812109de4842b3bc11d247543a626a83d3090109b61368f11106243a478c974d1e2a432478592332e120c8c77f8541175109b61369749106109b68748f19106201bc08b826d1e2e07c439484f701fe0b84b3b8f1a84db09b4b9d883084db3c6c41897471e1a1d4c2d58eff21d23c6429e826d2d1613acb50c6b71e295a2e41890e91e321ca408b9677a422517635c8f0884db20c4ba380f901f609b4138863d0ede2eba418d0e91e32045c4188f1b28ba3c24ba7912d011e460478180550d6e5a842318f14a8bb43a496d48319e0a43a478c811728ba3c244188f112e9e023c231973e90635d3c8748f192e9a3c548648f0f07a2110430c82bf022e46049d480391e065c241168830a8bb0b5c08b926faebe0be2874d45d1e2259dc78d975121d2138c26b8f171e2a11b486e50e9822e435478790e91e0a5a2cbac944324de214477f916f03064ea447d8f02a8bb1194a2e57858862114421483dd1e1d5d46785919b1e11517608b975080270794034800f109a46c43f78012801f0034007945ca8430aec1698f050462098c3e49420af075e0c77f55e5826a5792bc1c32b1e195e0635b8f18aeff45dc03e577da54e3c6abbdcf132cce3c42bbcc31f1e155dde00a801702ca1f241315775909e2144889916f02ca004e0098262aee7213c8898168858f025c163884caee30614785463181a6037426b84d509b2136c7888f131e2e3c6c05096672c2618c4784576f84c245dc040537f9e160c8c78243e387c64dfabb6d74b1e155dae3608f18aed304cc0b8568b85760af415f82c31e0e3c14b458f1aaecf1aec7845765822e4e6474a843b2ec300fcba9426d806a09b4217526fa1d23c1415f811721aa3c3c785818b2466023c781846d045a3c54b20926f10a143a6b3b8f1b05c218ac138802121d159deb3b8f092e9e5d92b3bd74f25e23c3c2729759288621448b7912d1e0659dc1699760acef3c14166861f2ced5d9608b808f08da5d6abb1c46d011d5d868e8975f878a3c2abaec6bb1e355d6e35d8f14aeb3150477f975783da48a2baac6c11e115d4e085807cae9b192c08b841309fe5d342379751811e5d3e0c58f0aae9b0154874d0e91e155d2e1918efeae930c8c7855747863a3c2aba2d1031e215d0e22f8956ae8301ac3db825d10b6005c2424ea5812e3a9296dc6b91e31458608682cd229710fc51040038006003c96d46318c2607c427b80750c7618a47828f19057e1ca48a5922b01fe3c5408b8e9508ae458478986312205458604c84d50f5918c608b86290c6211e28a5c6291e321ab40f884f70bb217a4b9f4637819e079477f95f302e6060c0408e948c6318ec31886371b5212c4ba08a5d0cea19ac8b0914aae8301d43148f190e52584c78484a92e7f1b0478a516183e20b8c3b283b3074a0c1437c858d22c13c8677f939b0fe53c762218e949a7b187c1e884e5083d0d561aa8373226d330e22e905897e31a343458bf0992b158c2b48d3c95b72e8c1bc8b52959332546614ac599520de46414a5586d62b6a528ca5105260a3c7904a519e3a0a447e14a27944e29445648147158929460a18145179d289e52a8a27029229427dad3a11f693eeeb9f8fbb093a3c52b9fc49f092e3c4ab9ecd992dae3672b9dc4f92b9e18ec01a842eae730744b9757379d2639f430f8e22ae6b150410557318e0a5cc29eec10327b95cce38283431b655cc61a18e4cae5f015c0ad56d780b65b5ab96c86b2e57215c240572982e60d0ab93c05f02b55b5e1ef96d6a473008491c57258e0a0d0c6e45723946e29040a48a24ae43082cb8fc7052e3e2e6c2a48bbeae3f1c142a2854f17415c765ce8bc50a922ea26f3c5410a76379a54dcde31b9e2a6c105571b89f210bab8cd7190c2e186473f57199c4a185470d57178a923392b8ac70506863652b89c05b241d449e8c784cb1603005420b4adba24e07d41af4a3194622c040a38adaaa3b2cdca8e8b6ea5231a2c4584a03a5221e9a4f7c43f08663bba4f3c11912af015404544b189621614b46495192a215242ad8a0292a3279c2a789ee8e531ca44a8854912ad5c460a49148ae1f237c3ef81b8ae1b1a0c95a570b8a6654b2afec3692bf942ee34a90baa86b450c2bf539f8142027ca1a53738de21bd431f51318d124e7a76bc2ff26e525be32584451dad1ca64b787190c965c2c8988728ae170cfc47e89570a962542898c64b226203c407780a1013e1cf495bd2b70cf93b0618295fc9d37027c04e8305224d3a5e760970b1d2e0a3c74d570b85220a4c76157099e0618147874a1b8bb228262cf859a93f3282450d854513f15c1e04f809d1d9b0da41b14ec19d323b0414b8eccad831c6c2fd96c08bff1c6c2ff567b806614bc988967b0b295c161b582a305aa0d940fa80feae070a141b58fd32e030adc08980c2ab7b0de4ade95eaac73368cb1c8e8cadff13d494256f5a3c2233a61ecc3d18915b9621f844b2dca39f2b1cc43f1cf930f61fc8c3c84172e5c3828bad2dea58e42ad820aadfb184c33056fb8b2243cab7cc10b0212390ab7bd2110c81059e092816684cb) (ReplayFast.packedGroup 6 0x79c04c918b0a7a46c22e1c033223204d4218888d22261e741368e9521463c142e18f0927362d34040510fac8e3c623d6c46108b64e6c78c917b1e1d170e01881630b860b4c3d650a384da3a5444691130f3a1f2c8b784310c7223dc8518f0901a6170a851c4310c72286e447807c91ef58cc447c00704c1223609a8eff0066058c6d4888f1e1a223406e81df1e0204e409d842f11ee4b7478a93991e361184a2e8f1891ef170c78480331b5210bc96e975c911b04d477f81231119223e09a8eff02460794446d1b30ff309b49cd8e948b8704d477f80690c72048c01987f905ae0b4c16a82d11e363c147868f0703ca025c2e1884d23163c5488c84611e32185c4dd916f08c61f2c74a939b25dd1f263e489ba8ff3009401581630fa7047407f47adaf2a3c6c31d82708b871fbc93f89ba87071f4c3f7823104c104d62e181351e360b84782838305ba45b478343838b8604d478d82e11e0a04cc78082e31e1a0b747838349046218e444741358b8604d478482d105a63c1c78283830fda1eb430989ba8f5b0e0c3f685c3026a3c241698f0505a23c1c11887ad11ee3c423d6c5c301fa00cc217438382663c042e181351e120b5478682d11e0e0d241698f05046218e44464135a6fe00cc09a84db09ca3c54788929925b504d65a68383026a04cc78080950c72170c07e80330f5a3c4430f911a8f5b10bc88c861308621eb209ac5c301fa03a40998f01026e04d431c8033004a00ac06781e303c23c5c78690f904da0b7c78d8e951e0a1fe4788885b888628823fcc1631b52517478c910f085d1f5678986132ccd170e2e197791e19170eba48f0500d604cc78080950c7207842e1863d0faa134c27c84fb09ea1edc7888f171e26216c2bb90a28fab170c31e81331e020784ba48f05012a04dc09a863902c636a43ea861325ba3c4450d8f070ff219d478b8f1309c615dcba04a1b8c7208c41a489bb111f1fb4446d1a504f51fe633986750d421be450d917c8fab170c31e81331e025d247828137026a00cc3ea87f9111e3c4a3fcc0330b862234b8d8f110c7a04cc78080950c720784ba48f0500d604d409b87d50f6e216c1eb806b02c636a4242857522fa1be433987f8a2fb1d842ed488d8b8618f40998f01012a18e40f097491e0a01ac0198135026e1f543db885b1e2e45f47898577090a0f5c446517d9e02223e03586750ff31fe478347d58faa3c5c271888dae363c423eacda92e363c443ea84dd1e251f5635786710ec21be231ec0250056058c080918b01fe13bc78a45c382663c04ba48f05004a00ac0b18f1b0c7a04048c580ff1e2a13ac27684e91e223c5c78985770a764efc44685c28c7b3c6c31e81331e02025431c81e12e923c1403587d50f6e216c3da888f006645f478b93ab0c3e185c7888f192cce10ac94c8f1308ba3c542bb90891e1d4eae3a98639139d45f63ea8033255a3c44ba48f050c3e04cc78080950c72078488d47d589ca1384bbd463d8e3e04dc09a8da90bf61be231ac6350c7a1be231cd17d1e364eac78887d501be048c01581631b520c24b9f86130c561a8435186391e3204dc2988eff0bb63c5c94388e90f9a3c4c42986752f0e3c1c21e95551e295cfe3ea82bb2e1300c4138517d859e45f478653ab8faa5cec3ea8033059e5cfc78d517dae8e1f5231cc6330c711f5678282bf1e1200ac3ea82cb1e1a009498e47d59e0a0afc78482cb1e1a0aecb84917d059a3c6c27a8f1309f23c441eb84fb1e2e0b1478382cb1e1a037c091834506b63c042bb93ab0faa216c2425709859a1a9c78d5555ae120b1478247638ec65552bcdc1e9063e3c32bccc1e703c63bfc780813302c65e5ebb88170af1b14c4af4572d89b613fc7898fbb2f1a0f4cb9653a1806a10bcb33971b08563c4c9d08f1aaf07079c0f49782a74313dc78b84d32f02119422e8e951e1e4e842ef83d32e5a42aa94cc46125315e5626d84e509c23c547888f1301422352bc9c4db059e2132bc8cf0d03ca3bfc0f08f010266058c0c2817085430b44150578f8c52599abc6d18b09fe3c4c7dd84d50a0d46e616b91b8af131fd48c188530f2e1064004807eab9f0b2413b53898c264e2478282d305f2198419e8f0aa713187c78d92e7a3363c2a8c8d3d51e09132e2658416848345bc4dd416382c63c5412084d92f1920c601180888483058c78a918b04823c140ee883103da07ac0f78e951dfe3c049c48f0d012a0b2cbc49190a317042c1c150ff88664aca0b1c163070505a62a08efe82c7462c0b181ed1dfd058ebc482411e0a077487f816302d23c040fb853d1e2d43fe3e5916f04823c140ee80f90c8e43fc8b681091e063c1c78482a185424b9a8c5c1ef1e1936ae33a8f069b4f17ec33a8640969b04241c1c26d1d290906ba4826d04810a56317827084833bfc74a978903de3c340f88f1703d63c0412095cf1e36461427382cf0f96462c4178109070509060f78f0d03d63c0407d80f901e603b46d38dab048208dc11f8f031e0e0d9c1a48a3903fe08145578b4d037e1f843ef873910720a5458e94cb055d5e2e3e688530839573e07c82710c563c64ae78f110c260774220978b02de3bfc2a081690f9a444c429879d08364ed420e80091e1e135c03f8f1521923a52bc5d78b2f1b07c478b578bab9e3c4429d8a42911b2234427578983da4e6a1c1c3831e11))))) (q (q (q (ReplayFast.packedGroup 6 0x3bfc0f28f208f9313941618b4d08861f2478380970fa6288478247d388860c7478683231dfe4e6c2a081e5224d1f261618b4d0f911f2e01f82c3169a288403e8f050f2e01cc3fb816305864de45108f072c7a3c123e4c443144246421c2cf1925ce0e14784463d8a822dea319c2e10c5650721c2c11f169a13bc31983851e0e1e5c3fb92971e0a0b8431e438584da3a54277800f02c61f241c280808f93113c2218f0f1e2218a4968463384da3a5408f84ef02c6027c16e96ad247601d40328eff1e224e6c2a08081244658ec319463d82c601cc315963d27963c1c9bc8f028c730f7466145c38a36169428f416b9e1a0e9c8fd40d18e522d34784918b1e2a058c03b824111aa3c4477f854127363bfc3948b4d1e12462c78a816300ee090446a8f11088a034c06780d102d63c5c91680731e0a1864bbb9775083105ae9cd8eff0e522d34784918b1e2a058c03b824111aa3c4422280d3019e5dcc0b5978700e6186478242419d2a2d3478480d3001e058c16b82d305a23c6c7828f070c2e26ec1208f11088a5e241c2c17302e24e6a120ce9504820e0ebb8832d801e058c0b842419dfe4e6c5a68f0905a63c1416b8f1b0c2e0b4478389bb23061e5c3f8911323163c5406791b3000a01fc2188451084e3c3a0b5c1630202462c78a8729169a3c248dc8f1b11aa03fc78884e901c20f5c78941698d260ae209ad1631e0103862229376805704848dc4013801e00b400e802f01421ca47898f1909ba3c4431484612871003e6d485c31e22038478081390276003c27284e309ba135c78d8f171e263c542c886710df21d84863400f804a00ac0b1800f1e2e004c0b58f1b09f603fc9cc85c31e220e0c782843b005600940b58f1b001e3c5cb098f0904da3a54a128613026a3bfc31c806902d2004c19687d3251607949538f0c82d7004c0078f1702d63c240b481351dfe0e0c782832d0c72170c788861f0c7905ae2e18f1107063c140078f1700260094015826d24563a548b08f14802705a41c18f050b863c4409a8eff0c720e140b587c91e36187c0098f0d05aa0b6c7848f070d7626ec78a87f510a64efc69e8f1321863c3a0b5c16907063c142e18f11026a3bfc09180cf169a3c2416b82d102d63c6c78387cb0c3e09023e4c169026a3bfc31c812305c60b747868f0703ca48921c2c169001e3c5c0708f01026a3bfc31c81230b223c4c04c83850f923c6c1718f0d03ca46c23e4c0e11e02003c78b85911e2615d40b483831e0a170c788861f27890e160b4800f1e2e04d477f8123019e05ac3e2885701c23c042e18f110aea164497a8f12870704d477f85c31e2215041c182d31e122d3409a8eff05be3c340f282d91e0e025c31c8384870705a41c185c31e2204d477f812304da3a5421f97090c2610744279113145e5cea0b4c5c31e2204d40b4441f89e65bea1c1c00f1e2e0094015922b1e290cb6012802b02c604048c580ff09da3c52007c00f1e0a0e0c16f81351dfe079c2e18f110a860384780813b027218e40918da9083e46c404b80991e0e3c4c33b832d0df1107e018841e8707003c782803107062d3478482d3083f23a4309827087073c341c185c31e22048c09a8eff03ce150c0708f01027218e48d887d31e360ccc38e875314150e0e2e18f11024604d477f92870f9a214c3e3800f1e0a079c2a180690c720e0c8d882c72eb10e0e0708f01027636a45a68f0905a65a6430988e8801f0e0c78485c31e22107c78d861f0f9204d477f81e70a8618e409188e9001e46c23e4c5c31e2204d477f812305a23c1c3e492868c7b004c7868f0b076a474220fc3831e1204d477f81e70b863c442a1863902460b5c31e87d323610e0e5a681351dfe079c2e18f110a8618e41c1861f1e36107c3e9c09701323c1c319c6751e25107e09a8eff0c72079c2e191ff1e210e1609191b087074c5cb32841e81c303843198f1b004a00ac0b182d70c7a1f4c3198f1b026a3bfc0ef80950b863c44034863909a613d427d84ef0f6e3c4c78b8f1510a60f5c2a1843b082d03860708f0883334a9c78b40e181c22d3441785c31e2200940158163070903865a686331e36038478281351dfe077c2e18f110c72048c0b180fd05c60b747868f0706920e0c417819909c615d478b86a90bb518ce7d88f09169a18ca7d8cfb10b863c440708f050c3e04d477f82d11e0e1504a1046338b8618cc7884fb18b863c4427280e11e0a187c09a8eff03be025431c911b11d3170c78881351dfe048c012802b02c604048c580ff1e2a13b42748f1711d23c4a070c03101c249fc5a68fb11e1149fe41785c31e220094015816309ca135c78d8f1505c2585a070d747026a063cb0480e123162d3478a8f0905a64b4c18483c5066503860708f190c56170c7888f1b0c671394319482f8b863c44319c1351dfe02540ef81230c7215048d840e19e1a063c2e18f11026a009401581630c9649fc17080e1070b134c26b939901fd038609a85c3031e192c93f82e10c7a18cc3098eff03be025478880690c72048c019801f004a00ac0b18da90f6a1edc070882f10a6444c9438f1709f603fc9cc843d08320f5c78983850ea25e342ed4385870a36aa93fd60926e618fc379813ca2fb13ac78a517b81d64462851c6bb2ef922361ad8f068b8704d477f86390246170c26984f709e213ac78b8f131e2a) (ReplayFast.packedGroup 6 0x3c4c33a8f071376460c3cb939b0101066620980d104ba3c1415f826d1d2a2d340b19161143610fc26b8f1b0f02184c1348f07013e0b7407f80711dfe066447a8067109a1ec43f7888e833307940cc8f0c84d30974782826d1d2a034415f84d7169a10fc3c0861322c23c6c2098a1b046209a478682e3097a066477f92cf013a02847808f1307ae23a43fd885904f6064c242419983ce066225ec25d1e0a08c404b84d704da3a5406882bf169a019c8b8426984ba3c14118809709ae09b474a80d1057e2d34033917104da3a5421f80d104ba3c1415f8b4d001e058c0f28eff04c2460c3cb969301010976068825d05c23c6c134975a877f17a420f432d807e01f43cb87f726f109a612e82e11e36034496d8269243e3c42163c237270109a61368e9504d209741708f1b01a21f24785426984ba0b8478d84e505b203f40688b4d04da3a54309862704d23c4c1da8f0f00820f4421c930684d311ec340425d80e6058c12e8f15232a3c4c16382691e210b1e12e8f1500e6058c27580ff005e1ca478c862f08c249a2134c25d1e2a01cc068826d1d2a058c1348f1709da03fc39483851e360b1c21887cb1e064e7c9e542c784da3a54221894884d309b474a844309ba026412e8f1500e603445a6826d1d2a09a41c28f1b05865e0c3c387b10c2600fc9e58f0284d303441368e9502c61ca407f84ef1e361854161979921f9097606882e704ba5d5478c425d81a20974132c62b2eb9097612e8f1101a20b9c0b1976704e23c84a0e425d8c5e34f2068cf0901a23c6413482c71e2a097478282d30c5e330a12ec2c71e2a462c784826900ea09940b18f0b077e485419684d309ee13c427c8f031e2e3c4c78d822d01325104166916f0b8609721dfcf0b058e3c548c58f0904d201d413280d11e3209b474a806702c63c1c04b82c513761fbc8b784bd077e03fc26984f70f6a3c5c2e1d79b283e3bfa1dfc0a1077e259a25ecf07012e462c1368e9500ce0b5c16a8f1b1e1a5e44bc943bf8c4a18a4340432da3623c22163cf0902c6034478c826909d60cb478282c700ea48547838231070a3c6c13282f3051a26ec3f691a52b9d0cb6169862f28390b1e0688f1904d213ac23083851e36058c03a92151e0e170c9c3849504ca0efc25684bd1e263c3c27083d30902452c42c4269aebe09a2150c695223d09a616380d11e3209a447b8f1104da3a541968f13076a3c3c21c8f1101a23c6447b8269065a3c4c1da8f0f07a20e141508f1a876b119c2e0432d9e22034413483851e36139413283d7065a106442591a505f20bcc168828d1e0e08c4ae742a189ca44a4b1582311e060a84783432d84da3c72134c8f71e2209940b18f1504d23c4c3198f07013e48549088f05076a01c477f826d1d2a23543c582cb065923560f2832c8c673c44132826d1d2a3c541348f13240e21448b7863313763c12319c27304d223dc0688f1902c63bb43198680858f472c78242699e223c5426b826d1d2a462c47b806702c602849088f05058e0ed478382f9244e3c2c16a8f1b1e1a5e4413443b582c6246490a42c791ee058c05092111e0a3c4413288d51e3636ac26b826d1d2a462c0338f0b076a3c34bc882c722971fbc4dd4269858e1fbc13448f781fa49ba46ac2cd04da3a548c5914a877f36a41df8f0a905b13fc2258fbb07a65d4c3cb87e9907a1202196c3b91e1909960688f192ebe489c78d82651e0a187c78886130cc610c40688f192ebe489c78d846108ba3c3c30996671e2a136c8c5826d1d2a058c7898fbb2e5a0f4c2ee848110b2089c3cd81732c410ace116803f2ea6094c3f4879e84cb184c0688f1902c60b4ca0e82b327123c42068c26d1d2a1ca4068861304ca3c1447b93d3250e3c0c01f82b31e2218542228f1b00fa13d427d87971e263c5c424963b1e16150cba542b385a6330c8be426581a21ca40b186170c323c6c78880f585ae0aca068c0d101ea258a120c26502d700fcbbf40f59e1603440b580f523dd05ae325960281a34b9c78d872904da3a540b180d11e0a47fc90a80ff1e0e09044dd91830f2e0cb413684591d29034646a92e71e361ca432581632422134c9168f1126e6497c78a84e909da5a2c7898f1704da3a541eb80e1109e20b404c844505a65e0c3c380d1065605ac8e8525f84da3a542228729001e36a48c5926d1e0608dc38f83e31e1e3ec402088530f425d4a916c2d30e52058c91648d58e52058c92f8f0511ee0b4c9e98f03250e49b478888d519863c52943c26d1d2a5d24068527fa2b609c2936c26d1d2a111401f84d3261201f4789879709e6212478b97872ed9497e9738f1b0e5209b474a8163059a47fc90a80ff1e0e09044dd91830f2e497c78884e52449497e1368e952f0a09b474a832d810205cc196939aa3ff0b34394826d1d2a058c07e84d323fe4894788922d91aa5a82912c4450f0147fe1368e95070603428fdd25f1e1946e602a9180a3630b44ba85191846e59ca863c4650c5e4dd42164fb189ae10cc9364a1b9e223c1415f918b0d763c6c27a84fb1e263c5c21d826d0a763a54b1d885110a645bc3d08a1a9e433c6c27a8f1309f63c5c04c806d2316134c11b823f1e063c1c15e97830f6a1ff49bc4cc3998613e478d97811a7b4e8414a4cc3823a058ca0e48f782c6047490848e9857e1e6c3f788f6905f3c643148f1a8fa7)) (q (ReplayFast.packedGroup 6 0x45aa36bc78d0dae1822536c12d035928be09681eb0359286e088896780ae030a32ccd531af904d632c813492931a44a3942a18dca0a8248cc03505160b747ed48f786b63eda47ac693050a0dac15b48e98a061b0a46ac6872ca5223e38190bc911b53e4491838702664f5419c485b8e321cb2417c3f91d7120b636b90b08ff30174029818c8fe71a5415782b90e9a19d4266422984520d7a3f8c70d1749054e019802302a51f5677c87ad0ac615a469647d3953a34fa3e5c0a109e64ec20b1c1631ece3d141478f5e8f931cf43a583cc8f5b3be43d68d588f6b143c87247ad9df2157469947879aa216c46b4478183d65aea31bc637153e2a2c2a28a948c8f191c7c5817b1d6d191e0bc81771d5518de31995a7150918ce2ad94708c631bbc37b83328c4f40dc33d45c38e321386af98332897b1a5428d44838f461e5c46785012d51105609491f6870b07f42ec43838d260a1433f4325891a4b12172c11501810a5634a932284db1bd4376833084cf57cca91425d85c64eda0ccc12d2c91058e0b1903b052640420b1c2970522402209ad2452359004e35784f50cfd003e08982a32759001e24380058d224c02001c003023a3c2400282c11e1a0afcba38f04800b0014133800301ca18c2002c0071e0a5d1c0024007826a001400383b71e15001e0098f09000a0e0c77f800301d209b474a8163001e001c0ef81e71e023c5c9cc81990f2e460c12e8f1122c23c6c3b283a522da223212ec00307063bfc9cc81e71e2e001436086bb105e428a0ccc00327320404136928d1d29001e0098f0907063bfc001810101d609b474a8067112e21348b58a6d0f2e1fbc003808104c610c420a8613085a3c42007c3831dfe000c080826d1d2a035c3f940059e1a0664782825d000a3c3c00780971e0e08fc04c8f1300060394b288f03001a0e0c77f81e5020209b474a939b04cb46cc8bc9198800b000c002825d012e3c1c001939904ca2124bb5823f000603a49ea829505c909961368e950f2e4c0c78c826527a909761c18eff03ca000c080826d1d2a019c44b879704ce09740c98f0e85cb3c443098fb084cf4e64001425d87063bfc0f2826d1d2a019c0018101112e1e5c07580e501c6003c6d48f0b06320c9412e8f03007e5d943d88f1108ae443a12ec23707c506661c18eff1e1a0794001810104da3a54323813587061fe2068c33f21bd004e08e8002800b04747844003800a3c44001801309ee5e6478b4013800604d478a80051e2201d406880131dfe07940ef81e71e1a3c0478b809d21f25d72009c1351e2a004c0028f1101a2097478282bf04da3a54007816302e205cc0cc87972306098413380070c26599c9408f13105a3c3a0ccc1351e2a0014788826d1d2a03445a6819301023c3c218928e800704d478a8013000a3c44068825d1e0a0afc1368e95169a0664787804108961ec400180990fa906661728f07013e004c0028f1100ea034412e8f05057e09b474a8b4d00ce058c1ee8199109a026478984f101fe0b7478d83850c26000c1dac43122050e160028f1101323c4c278825d1e0a4b444b286171e3106660028f110332446409a8f15000a3c4406884f92eb90b9609a8f150026001478880d104ba3c1415f826d1d2a2d3403380971d4a2134309879b03263c3c1ee8199286e5d720ccc26d1d2a034412e8f05086223a20c9c04108965d4a09ac013000a3c4403a80d104ba3c1415f826d1d2a2d34033816309d604d41c2872901fe0b74783809703262134752879b0c264c0c2ea8f0e832704d40028f1100ea13ac0b183850e5203fc1718f0d05ba3c1c12e8f05076a07842188f0122da45dc31b413585ca001478884e103323c4c0028f1109d6058c03a82e5097a0ed49c68f0704ba3c14118801301a20afc00789bb0fda469442b827b068a146c24a84830aea064c09a44bd83323c4c04c84bd000a3c4417284e18c265a9a25ec01301a2097478282bf169a446a1dacf0d03d2437478b42e59e36001478880d108c24b6a0ccc0051e22599c12e8163000a3c4403a919501a20b9c78d819905ca0ed4230871f1b4d0ed600297448333001478883e509d6058ca2e92991e31004e0028f1100ea034412e8f05057e09b474a8b4d02c6134c1c187d327363c349c68f0703323c5400983b51e3617542708f0f1e2601049ac807908c21e5c78c91830c2e26ea0ccc1991e2e034412e8f05057e2d341368e9507061f4c78680051e2201d426d84d51e363c4c05090f8876b058c0028f1100ea004c78d84e11e26134c068825d1e0a0afc5a6826d1d2a0e0c3e98f0d271a3c1c30989bb2206460c3cb87ac8027066478b80d104ba3c1415f8b4d04da3a541c187d31e1a00147888075002643e20ccc0d104ba3c1415f8b4d04da3a541c187d31e1a0014788807502c6136427384df1e2a3c6c78982e323290016007816303320374bcb800484d313a41da419984ba3c140cc8f1504d209b474a80d1057e2d34221878084d3187c30c83851e3500160cc8f1501a2097478282bf04da3a545a681631dfe09a430984bd1e360e142778445244a138c78b85e90a8247ecb5587f12306444c3cb8a2f000a58ca25ec26d1d2a034412e8f05057e2d3442d426981a2097478282bf169a09a478d861f09ca259488d426983323c54068825d1e0a0afc1368e95169a0e1430c844521fa) (ReplayFast.packedGroup 6 0x1cc2fd86a1297952862fa864d0c1152561448364a91f017cab85489860a4d0a7dcc6ff29610d7637c835d2d2127be4f78efd2c4e427277bc6790cfe0b74b4849ef9f7227bc77b535190320c4436d86e126a151de24d88cea8e701440455471aa762d0aa37d09b0f1e1694927546d8d0a4bfe0c88a98a5b30274a4a51ffa5b259b486392ff23fd517639d87450be1512e8bd8e5ca5b3062c86390ef2182431c31d818b22f6571a8ffc21b11b545ee8bd865525b145ee9668b84a24f0f7422f917a87fb127c023843307a23ec4b6c83fc8997079c2a1977323fd0046893801109953cee04980991e7550e637c942b8b1a13cc1f55421af160592a0ec85322e1506e6bb8d5d0a8a351aa04c4e50839473e26a849b0a0e473c05551a38a922e8a3eac3d1234518de3ea8636a34701b427291a2a7cb4f942e943ff8a6a012c1ff4fdd8ee65872792c5310a5e00da52fcf2514be3c9c24f8fdca7ef1a543da53e58bb61dcc3b453df8a92156c5d353cf96620ba45b95393808606dc9c9537fa5a603f49bf53c783e217c29e2c77326d23c3c2f84aa18e662a829dfc38309ea285a9dbc05904b1325e3988735192d4ec63458a98a7571a4c30182830cf54e861b5828524150d9e381814903a908a611483668fff027c3ff51e3812a478a9cfc53d20214e6e21f9424a733039c07d851ea723545c6bc53898b5e16b46755387ab3a2d2a843c055081d315e843964d205d312e62b854918954e066a6855d1af94dfe090851e9eb3025c0498f58a42f471c90b963aa3fb47f49dd4f8d899a3e34263537586e62b029b9c4f528594d7634388d8a65b1c742e39368894716ac99684a2a647123400253178d5219ea983c6851e514c16399873518314bd637f868527c54bbe0fb81aea287450c9a052e78a061b2281ac6fd20694b7623d92db8d424c02968c11724693e8e1bc8fa284df09bc19c52af81360aba8e4c2e30749457e3a6874109d6457a7d1c3ab2392470a35fc6bf1f461acc7d24c778d0a1a1c63b5287803600940379286a51b1fc482b41b9832205240dc528b8d4a4c02408c191102246fa930c06124c14a1e0ad818ca4df040c9fb526d886201f2934d6a3043d2b7608d976294c3044410f4a3394662b740a28143189128ce5458a330292298292fc3790e622364296881d0daa57e2922c65512213c0e37a8f02a46305249ef522d8e021c0c59e4c7598e6156c63a4d0b8ac6342a89ec685171d06e689e81b8a44f052476b52258cee1be28e5d1cb1e15369e6d3859aa43f04e40d84d759aa635d2909c6892ad934b62fd8d2c9e1f047c78748ef8c9a23ba446c309111918ce2b48632a3ff138cbc351fb8e22542a4f7c43d13dd1226244967aa3ef1a14b5751ef83e248c28e5c59f28d9471e26e946ea1d3125c87451b388ae5d82181c12106050a862d282a090b70cfc42d50ff89ae43fa8d8c121258146b604d9212a33317ecb5a518b820659fa582c0ed160945fe01d96a8a2fb060cb37517989d24d728bbc1772c8945c629d9642a2db01ccb1e4d618ea235828b5c77729493a563b98e949437074450d4a2f838228ba8b0c0932cf106ce0f981b2a29f0454b67514ba912199a894c36d2ac5447618495e6a2371a249f248198e022062887c717294d43f6346948e853f1a3414f4a7182124c222b5c56b14e142c6a3b9576816302c4a504cf599c233d42d88cec878f0f1c6b54427a206109c266457d8cf219fc27c857ca1470444987508d8dfa1c0c62e4621a85618844844ef182223bc281dc05d229d40460ef9696814f0a4405345c189d217021ddc1f527190ec61d883bb0e9d4026377941a9fab3f54221843b086a3baa7eacfd5089e111c7794fd5a11a11547734fc788da11ac95d4fc185ce13fc3644f8b8d324fc26d4c7751b511b0e34c86c29ecf11e494084769e43436c27680e70bb13c760f8911c91d31a1c4744f1b8c96593a78cd47d02e13c5e2d292589e2b0644abc43a98d6a0ea2789c69526653c46344878c9e1f13bc12e4f0d8cba43ba785d6a30a3617c20dcc14903711f96203840d00b643da2fbc24d28950c0e277851e84a308b40358297008a024c3f685f70f4a1f943c1924308120944181868702824522784c18b011d34b635093010d021a4c6dc4cd78dfe1c0466c48ef8bea5154477834094eb19fc33c88b985ba1aba361c8b90d8515ae53a85530ad529d653a85570ac6334a53aca730a9229d2542d5752aee335c54285551a59311e04b917e94a3311c5288f1e9e0f04741134f058d324eec4778622902f205c8a24f0386660cd416f927e937f08c44df4da99b521daa780c6fd238d3bb67768b249dff1a5c35d90b50edd3bb62a28b269dd3011c1fd967501513ade38188c30e72228440d8eb69d731a34126889d10263adeb79860a9d571c0cacd475986f21d62574c143028e2ba2752c11d2c953a5638d85c90d561d9a6d5c64f0e1646ba6d4c775079a584c3b44da7835606c40fb85949ad33bac24d8ee894bf3c947ea43f394be0fcc5c74c47814629447e082971f8d2dde0749500951300d420643f3a79e297c1f98b8094bf2ddc9e74a3194622a240a2814914bd2a265448143188d356602d92ae9aa31deca0b4d3f90961e6420b80d300f534f6302807f28120ffa661c12707792d3626f9390953f03ec9e34a9da60a58ea54ac067057e))) (q (q (ReplayFast.packedGroup 6 0x33c21a5caf70b4e145c67c850321290d1e1a390cd06961dc4ab5849307da0ca4a09447daaf6561c4ae43298e0a1c5437c86a129ba0ca46f6434b97d60d1c866834b0cce5b021a5c34713ea319c09a868713ea31b4293868708f6335c4fa85ff07f222d45778cf90ee6237c4ae886509450d1e1a3847d12c60d2a1aac6a729250d2e1a3847d13ea0d5409a834b19a22f8c6678689185d0d2e23e840713ea0d2c633447d8bf61a84340434b8d0e335c4fa81350cbe17fc636875113ea149c1fc904315be3ffc849847d12d60d241a5908b0eca1a0484c85f30c020b248b995ed2122187434f968092d725ac638435593ea1a4c96d867d026a0d543aeccd1199a333c292c70b0d0a3c021aac9f518ce1a1c32f8135080e335c4fa835518da0fe48218adf1ffe1d9484583490eb90d5609a89f51a0230bc67f434784e60d5466583470e0a1dc438a8ded29aa4f34354866d0ce616ac145874f0df20dcc17e8525199231946668c2328da2bb2292c9f518ce1a1c66b8c6b0a4a309429383f915de27d478a8c6e95df27d47dc452593ea2bc45778af726ba14949b34c6b98d62bd21a3c34717d733446628549198d0d1e1aa834717d6332e38d86a12ab24b6a5f5c68713ea04d42ff8beb18db337466d8c2f8e163c025f5c3f917d51a7ea8c869e97d727d47dc910917d60934617475d954231ba2ffcad119b10d1e139834718da0d1c34992db13ea319c139875c868f1a4c96d865f026a335c4fa85ff199233446328cc5199a2bb466785270d0a0dcc38585f5199637cc1a38e66999749642ad8cca8bff1a4c96d89f50bfe319e6778cd519e256cc7dc45ff8d264b6c67586870cbe04d42038cd718ce17fa675d37506e633aa633c69325b627d46338ce599ba336c38589f51e01319e34983f91cde2b7c3a7875b0cf217cc883882e8bff1a1c32f813519ae27d466c8d0115ea0dcc2ff873b0dca3a1c7378769092e5b0a2ffd2590ab633da1aac27306ee0d542ff87050e2a5a1c34992db18ce31b66648c65199a51b46114c6799ae1a1c6338cef18da3352633c68719ae31ac6368c2598ce4bfc6124c6d87f227d446c8fb9103a31bc9508c2e98d71a1c63692ff185917fe1aa82db06ee09cc66b89f519ca35a414582450bfe31ac68245ff8bfe1d0c96d4c6b85b60a2c3018245026a197c84b86790e8631aa84bc7650ec637cc74385771d2135a666b837719ca27d434992db0eba34166778cd519e20fe47dc475d8d0e335c3ae8d0525fe319a682c68713ea149c0a4951115a133964fa8cc918ca33340c8868526c50d5616d83550e861a4c635c71d2d212b7e84b90930aee3ffa568cce50a9234023aecd6918610d5616d840706aa0a2c12382450eca1a843b1870518d50d561bb827319ae27d4141875d0e0a1dc43a7835515be2bb456892a1103a4d723aec4070eba1b9c33c87650d4231ae09a865f1d0e37cc7488e6f0aee33bcad98cd48ebb0a0c1bb82731a0a1dcc3ae930113ea31ac6648cd118ca33146678ccd1846149c17f870b260d31ae66b89f518561a1c46c881d2542319c635855b18e134163a7835526ea33ae577854915e1337e142953107052f9633b836493eb1cc44fa92530e6227d46758cdf215a3414a3e8be4a15b1cc44fa90aca3cf57d48f35287a50e0d6ca7a52878d221234192867d0bf64a9a929ccfd2a0e337a85bd32b10ce1bcc85b50ad99d6152466f4f8989f617624fac9f51f1242b438a87710e560cfc54252118ee21c5439396b90cc5472e45d9212a16f168424683252d1e1662856c9f51f12236a847c01b1e4a596401b4f898b3e1dcc2e38a770dde4cac8e54ea79d2e1be274ec22b27053a5e00d925294ef006c2e393f9278a29da6b4cc270a923092670c2e9164131a6350962e94ef171c9be4a518b42494241bc5e7106e484a503cce119aa152c53b49f58e662df23b6d5530dde167c3b649e38d4250524b8cc690a92319a4b5c54918d1258e3318e3092bb1ccc85b4265821209924acc35b035d254e38f842e928f006c34993a1050a0e0c33e86f514aa00aa4a0c11d291924f60909210926757940b849138bf61a4c3408db929b923fe6b48e9c80e73a9c0bc8f88803701cc8a8801a81ef1a4c33d40f38d261d3a072c7331e0101d674b817914a101c61b6948080df460c3cb963280cb135c20b40298aea124a00dc02900ca006c4b1891312d619744a3401b803600a6014807101e6039438c964f044d00a6489896a8037244c4b595dd0c9601c400d80f301ca1c14392895d0bea01bc49980292176087a037c685128201d403788ff127a230441984ff113a11c41f7943e80535774072807101e6087c07b80e52ce200a24a6c7192c9d24f62f389409227006c390834300e3006c03a806f067e5774038896b12ba258c3428661211e27aa039c96b129a15244a9407180360cfc4b580710e3e01d403994a512e217ec856490f8d0a19547804071928201cc03883772d9a0c1449e8379294a25c2485c373121500a628e8028921702fc34a82b88c8f1dccac240258d1617d4b12401b8036243c48580250c8e278a487c01b004a156c4ac86470a92243a323c0712909009699b801b00e2281c4899287041e27d200dc07100de009400d817302b2191aa42c20f250d4cde03980712012588ca9690df266d3b56a428ed499f717d467d54a580ea) (ReplayFast.packedGroup 6 0x1e4c1748fd724250e761cf839d12e1484639e874105610bee15482fa9e2b14a42db8f14a393560459251999686156ca8451958ab653ca779d2232d011f4ea6c87d29a6b34d42ad95129dcf069c77385990dee57ea773c1a70b3533bea7e94c88f0f1e1c2d794ae954f35242b18aa692df0da467744bb92de12ec77384491de5464eaf08edf088a41b23abc7090ead154e2a98b96834b30b40d29310a2e7154c2af8d2e8bfb17f43205139ae364ab43b350d9a7aa4362898c0b7099944a609b8332a2131c3461f4207840e17246155107a7960ce287cc5a70ef644e212ec25d0671436613882d3056142c607480fd0a393c969ef8f24a15f1c8431b4c558ab63152313d3d50c4d42b60b78399065d321e39a8c86871f0cec1c78d4382de0cba640cc7d0a9e320269acd430a9e34d284cd6670991425e0fa91c8a12703ac07d8224a1171c74681c3a30b961daa548cd03152234ba821cd151f1918c6318927e8fa74e446b3464f8fa6193c81dcc951491091e123867c9fff1bcc2ca4da78e9a369a7eed535168134560738d149f8316543a286f8884b109427e4635884614cc31a4f25972e153c5cd4f0f874203fa751c397073203fa6d4c331066a0e5c9674d5b85624edc15a4d59898e35642664a979b52356c2b48a969b53153cad74cff8caa33fa6b4ce951862081a696d3f509f64112682c4fb05ae03fa665c305070e52e4a7c4207840e332a681c5570a922a1a615c7731855340634396bc99ff2ea42a48b9c99f357cc19c46ad8d5a1aac07f4ccd8722333267bc54f175133ce398916499e30dac9934155825a0552677c38916413366b8b8cd899d7124433c4ce399ea16bc2db8ce299d316bc2964ce78d0a594a352c6a30d4a03fa672c6a3286213c49804cdd856a08f49db4cdba96e0ce266bc6ff27d133461c683690e3a4fd482295571245333ea0c857e999b1c7419d8c229997086407f4c2b98561d9a664c50327e1331e07490d8994303ac07d821e993f1a1c3428ccc98e3066c57b4c6f8d763b9247fc8ff1d46125c24f8ea098db0db4182839b2b6a56c4ad04c6b8a1617ca633c5ad229931967e092ba911b09244464c3187423f72613c7151856524a23ec48d08f92236a65890a869b0dcc1a6476da4820ac21a5d5f32cd503463b6834b01a20e34b83833d184d171e2e3871d29f24fd444685cb03591db646d834b043615aa2e3c5c70ed917ce2d385f28fff1c34780401b80361ffa617c01b25b130b600d8f249857006c9e24c29803640ea2bec01b0af9309e00d958e984b006c78743bb80360eea611c01b1b511f2e00d87ca8bfb006c2fe4c1b803646521f1c01b07c500ae00d802a84bb006c12e4beb80365c125f4c01b280d2f9e00d95e897c7006cb0a4bdb80365a925c1c01b2d592c8600d950495ef006cb0f439580360e5257ac01b23252bce00d961295e3006c89441ff803607fa577c01b292d0e2600d83888a17006c2854aed8036577a288c01b0a210c3600d830c95bf006ca084ad18036485253bc01b2765299e00d938c92e3006c9d1496b80364c724b1c01b2629080e00d82029227006c91547e5803643e23c8c01b247903fe00d80fe8ebb006c8574037803600da2ffc68d0bfd0fb6ac4879086972de43ae83ed0eba0d2ca3e8a668f234534ac393f08ebb0d2c66b875d1c62198c3c883770d4237b23c8c9f522622c823aec0d10d3f0dac14295488697335c1a58ad08bff09341b3434b869615245c2434b93ea0d2a2f9c01b0ee657021a5cce90caa0d2c61340d181a22de2251c1430f210fb6a458c9e85374ba42cc40d187da0a6c25185c701a242c2251d21107db236c14d83478b3e1c7453b43298d2a535a0aec3710b52057214dc29b22a20d1a14dcb79068e56241a3832919ae2d3c25183ed19de32746148be7049a1a144fa957b11861a5c348829a87db149c1f6967d0be627d45ed8c1b049a3ada2f9d67d164227d4ac9447d8d224b6a1f6d67d13ea32845f48c2d08fa55ec46c847b0d2e20746f6837707da4a82251c7050ee227d485d84a319de30a457986852461128e38287712176128c66b85f303221a1429389f511b23c5440e85ab29aa0ddc1a79201183517ce38290bb1565128e61681b915e90fb613986910cf90d1e1a38b788537201445086850536182c13985f30cf50d3634a80bf056d0d2e34288c311421a7a1a3c3472b9a33ca1a3cad10d0a45ec2938cd706522b441a3869113ea1c7439c88270696128c68185fb25b61a8433d847b04e625742d5876f06ee0fb41a644a38a4e335c25185ff13ea230c4508c2b0d3f40d47808535266917fe00d8fdb0e3a1a443b985a5231250a43b383a1074616ac285895d08f61f9426344a38d422e0a1a5c34b17090fb617f8c30869727d4b73434792e231c2194c329068e258c38a87052d7217ec7db81f7270a1be2194c3290dd21bbc37986f7068e1dc41a583ed2d721a8496d8d2d12260f9c27b910e87db258c1a3c3470cce5b048cc90cd1a590d1e4fa81350eba04d4343834719c90d2e37783eb28564b0a1a3c5ff07f227d47dc8d030a92339a194c3470e920d2c1f685fb25b6433419443ed92c60d2e1a387450e7e1d241a5871b0bf61a8496d8769219a5b1a1a5c9f5026a1d7409a83470d0e339432f8135080e27d456883f91ffe0fb41fc896b03222bbc1a543ed9f72)) (q (ReplayFast.packedGroup 6 0x19825b0c3691d82333481d4ac39e022a9e3868ba88b8f20642e38bef07224cb43238fb51611171e40c838d871a171c323c6a10c8d274664185491915206667f8819189634d240ccaa718962fc44e88ac3151a1a145ca8ba307f215241058818958753245538c4b17e21a145b0873505fe2b0cb888ba2954f312c5538d790ab63522553cc4b04362a9a62acc55170d535e1c193bf092553261c589d0a6db1a2ca934c4b9812594a5f8cbf118953b36afd85d897e31c849b78ce717e131c61428cdf1d9a33c427a8c7094ab1a4c1428a1714aa1a9497f4bf1a6da2fc29e6c6671cb92fc646a8c3a959f1cdc9e68f0093a35324a6b89d1189633fcb648bfb041a158c52d49d197e2312c4e88d130a92346a4e8d59d19fe5b245fd8acf07f205244e854d799b2532667f94c8a997195459654c997de594a513c903144e52c6a8f88caa24b02740508598a1b3449400d4cf9860a33e41b0426b84d643628e7c107239d34c62ec83852bb12c26780870d0e16314c58494b11a615316a158678a2bb03f48ae4f038de63c0aa60c92329f24f54a5b832ea97b574c8f9832ea5d34114845821d0d4d308e1c8871d1845491e9749246a973119c2f845538aa62de2a58c1492069206681a88192a794b9e34392e6979b1a1c3448bcc95ab31340c88ad4a95f1cd45b0429b891a25242d0838314ea13ec07d829aa94f5bd493754a58e9a0ae2a3dc1f701fd5116367947a9f1b12344a48a751aea13bc7c6426ba7aa09ac3b64ceb8d4a33aa66dccdb288952869ea956e97fb0fe45fe43c783ce0f1a5e9c6890d0e2f4a25dc4bb08e60342a4bc51109a1451e3448c0b180e1a148a34163813e1ca404d8162a91b18acb2a548b8a2211daa42d1ab08ed058e0b18936a903258ca08546d87463c3a671cce301a144f685892d28f5b1eb4526512195822e4c0528b3096572c8c4748b2a9a43599cb8d867c8d4f1aa435380fe85f7016417d4d1f8d0e347a1c9c7750726587253fcd211a22157453f4c098d0e44f22c2c58522412ffe5fc8bff0a8a3022a1fc6890d0a2cb268ccd191a4150e624685a129ea1664379875b129100961fc8024a8633c945df8bad0a8a2e825ebc7330e6a2f5a2c2c585298935066a083f91a41278e38d86930bf6278ca1c92da980f1a1460354198d1255eaa08c50b21ed3f2eacf878c9a970b8c7e54ac995923602307c8df118621cc450860f0dba17d429b8d4a85ef0bdc6f654079a8e15746bb53f9851644dc07c80fd0d524f943b753df8cf619f43008492a66b06bc0fa81f70ed5349699a836097e32fc46924fcba9a258142cb4ceba59e027c74b8ceb006d32deb2b965b1f9532be65b8549195d4f3636890a0a78b17d431153b389f629d2574cae9098d32066408c898a92156c6444c078d12301a9d1c6911e2d4e4e344868517bd3496692868f18194e4637f89fe94bf0fe4a60882e91ff3bbc47f817514bd4e3624384fca70702f401b4c0b8d121a146055381a78e087a9bec46d09a119a63018668a2bf345414d509da2be10b284acaef21ed410e97090429af7537c26746699d2e19a404f92ce9233180448c848a9aeb03a407586ae8cd33a5c339866901de35ea3cac7310f291e1e3c38d74a12354cc84e90950876424284ec447086a42729b3c3e5084229d29acd70105614b6634892c525b219e28eec50f0d2243928b2c6870d0a348a886c7770e55428637f94e09f7710a4a1b935901fa091a7dac7330e6a323a6b8d1dd1ae127e64a889f89f671a648b246c38e1e1b0a6bdc601259e4434357448b89164b126b9c4f30cf9358eab4859695534e045544bef8d121a1c3428bee8f0f1e1c6b985ad1ac535d63c38d7a9aa7428432ccd530cb235d42d68d6499fb33f452c4eeba4ee22da67eccfd0819296652c8459089a114c7754efd824a58fc6b54eef9f763ed47d94a5994b2113c2238efc94b33bbc22a909494a7294c52c53638066103299bc5050a022e3299ad5f3065d4c1e9838ec888170184205532782f23f1298ed31d0c2e1864839531da04e18548185315a0fe419c24f8f6ea623008c2155307a04e10fc81552ff802619ea974c11d2c1d4b6616e828aa59f19ec33e80a11d2d4b2631d93aea587401c7a48293203d33f61ee88b699eb03a407c822099c744647ea49ef99c633d49c48cfc897712ec4f74a5994b215545ff52bb9aba35bc2db8d80a327464c771907f087e41c2950c6951de9494e08f851c914f229c3915241a78e2982659ccb31951345e68b85491a1932ce2a48cb2a47b0e6c99652318d16594a77fc3771dfd45ce39186d79196233444e86d6945b0fbc5164cd99a9215246af4c65a2e63362574d66708e128b61248c64945728ac2a48a2c94d7242c4a0834c945328a45748a6aa4574aec577829498cb319448548898206222290ac1072725029e08180a68e6f1b3c39b4b2188622c824acc1f512b1484e34294a099bf0dac66f44898b4212228f7c11f23dd422e3b9908a9e77025479d510586b6555a2e1c33d0b851b5e37f86d69faf1cc49004d3d807e34f254ac1091529330e272974e97d7026c5f54889808e4b22416c1e311111cde39b882c951300845444c7d82f6330a590c4572dc928863499702859b0b3451043bd82f60ef2532c7352209298eab08b2092e325c42a4856314c925c6531855718f90e7e469883b11a2) (q (ReplayFast.packedGroup 6 0xba45964d81842a18da691cd231b010b1611882c5188d250615b8941057142869ea95ef06bd2e5627c8b94a11f265426443298b420ca282bc1eb1e0d053e0a782249e0b1c3c7824c678e66319a691cd231aed40ee2778a749aff1c1481d4d5da2521be2691d4e51a4635748b28d7f0a0616c4aa8503b8ee242ea81ad0ed24d53ffe2c685d28afb13c42be4fb5846e189a270c30509c20d827d9c27128fe49fa7c5caef0999350e3498491183e1ffa2afcd430a6a157a7a2d4c10e3e332a755c14917412b365fc8149159935ee1268eaa9af315142ac8b7a98470dbc6114d418e6252ba631cd7b0a2d30f634b93228c631c643828631065d304651f83f91481227e6bc8a34869746341a5460f8dfe1a143c6889f0c1e303c32692131a8230f47a2824d13fe3042307c6850dfe318c30796d107f244aa2e1c305070e170ca7c4d619ac220527c4cd2d0ba64fd20fcc6f30dee07e2012c6ff0049228e37f868511453d3e3468f4e990f1cc46434f7d860a4c827a7c24d214127fe3988f8a91471c4c34c8f4e884f440c21384ce8db346a490946098bea1bfc30489ff11461b64a594f4f8b621e527a2c50317253c9669483f91a99318638e8c609aa717446a94f0fa656252419294f51a2a07dc00d4c638dfe230c450936b0626318a77fc5cd01fd3b06348932b091a307a6bcc24d146d0b962469135274e4b6401082e49a8709341894d35890e091a189c6ff062534be8ee8d17814606fa2afc68d29fd154e2a985490abe2dea683c691091a44d42848a750de653d499581f725c1337e14187fe8503027c04d82b4804f0a040134cd1a17e1322664c0bd080a4fda0b7d0ad02de57441974cb58746350a638c7311f6531861cd94649887027c95740bb8b5202eca514c3b8b5202eca4f4c398d4a001a05ac69121ee19e496280b50035307e9d9867897db47848bf4af197da0db45e786f315e12fb634885a906da2fb4a7d8bce97db068ca1c47ff8b4632d43ff43138f1a0c4c8504bd788464d9a355c5cd0d5650525eacc7127412f3e246959495e316a4246894910ce3b9c7c44a83806a52b21c4ca83071112262448af096c3095c0724b3b87de183258bcf4f0c3e3df21cec69106d60a1447a80bd016e122c04d830d14c6539c1ce86a7090e19f2583c2fd028309240a044898512298a002c5fb0d2216842e38b07091a12249458005064a0a0c01b80ed0d4a14448984b0991624f5c982824d17ad2c1e05e8405274d171e246838319be1bcc2e34af98e622b9637f9264958f3054b648bd49443252499586972bb5274639883f58e662ee21cfc2850759036e12780db1a2d093e06d8cef01b6288467f8687049e2b94563870d0e463c04399873507ea1dcc38e89d11f6a14dc1cf8c0293a3036c91e89d0958f33fc5638c5095cb33fcb298b07162e1c3478087330e6a2c3491e8ae4958f2cd40a48d2e9443039406d8cb29223234c41d95ea90ef4fc44498efe8a6f0c140a043f5aca635245b08c6087e31dcc1f842078ee61c7410380e907e3422c38e86a70ece50a42e48f0e871b0fe429b424f8dfa20cc41a94451161036e1c680db19fe1a145f8824f07e230cc2ad8c3887e32cd40a48b86871b036c67f83f1060a0e345f783f516765b2459a814917d90fd65638ad2871b23d4510934326423f4c1c6801f03ea06b4b5893bf0b8a123c7ff43f199fe1a145f8824f07e22cd40a48c730e6a3c043868d0687e330cc2a48c34849f2b4c57c85351669050699091551fa5036e0a08cff0d165b2406d8d3517e20fe434f8b248283036c69a868b19fe03945f883f9183e0e6c67f81411992310c91e864718821ccc584414185ce0ba47e98bce81b734d43458cd1187633fc5f883f907ea0fc467f8b351222092c127828d0dfa2d4c39a8f010e72209c4048ab502860504792870d0bba0d1c2b687f110ee06448d287831532036c13b4d3d8bf62f9a69ac68b19fe2fc41fc96531745334667f868b17e20fe460a873522123c0261dcc3b19fe5b243458bf107f22c9261dccff1875332628188c099031a2c1fc8bf0989715d48664c3b8d162fc41fc8b3c97e31bf48b986d10d9e4fa25f5c7310f192f8e2d58794958f5b245634acf8d0a2b3a5cad09b261e11c25b0c149166b40d436786db20ad2cae12680a51e892b3e3438c3a81db007c076448b8c02122a550c7332af1120e37f8aa083ff557c0ff41a58076120a076c0ed034923a666894f890331cd47dc47ffa24a423a2e3d287216d15a626b939a88a3114469e432d82120cb21c6c11317d5039640c9045071a0b5c6968cff01ca0dc42b4869317c608044b1809f056d15a640c8cff01ca0e3482282d704220bd21c6c819208a1a8440c8cff01ca084482282010e4219840b186a681cb206437e80e5208a1a5c604856907160e344618f010f261c2c3508bbd11d22e422b4c81901ca0dbc34992e9013e00749ac438d8e6a3202072c8190b8e411434b80e517de0e342b496c916562c743c994988ad32fbc37e8acf28e22cd45f88b3a871b20642e380e527ea411438e872106d23b0449194f9199a44141c687ff049a51c42b48a348fff2e54705438d946e158c59e40e590320e442e3932d17de0e3407296c9164e2f5c3ff40e597de2cfc38680e51681171e40c86fd0b8e411434b8b6117de2eec5ad8b8f17e31cd46644b958d42) (ReplayFast.packedGroup 6 0x48ec09e46a594ce006c9f2466f88aa49e232cc5a9052a1e442ca463586ee063ca23463383465222307c7030e6a1a1c90045c586ee1dac2d5914c8b131cf41b980b30df5157e38093508a231a542888c3b245513865dd8ba90a8a2e72266d2b50d49109608b8f0883731ddc2f8859f0b4a169ca3e91510e3232845bb8727281e4cb491684071faa27d464f8b6327ee1ce41bb883b19c23df459c8b7915662df40dc8b4e87933bac52c438b8c560b849e543878cce512a1bfc5912cb90df63858cfb29dd0da604b92bc865f15d42e8432798161e5210ecd2728aa34a20d3cacd17a1032660f859480c7032467f836900c6157c1c5838722a2198412b80e50d22069c705901924a2354419d877519f233fc37786ed0e0e3b0439185d11196407444e8787228a1f4a0d3c0c90716095c072869122a2018c330836912460a2418290a10abe0e1c10e8d51034e0cbc19d863328e1069e1b4855f01920e2c12b80e522a2018c330821d24a21dd4a7c838706fa1bbc37683271d82069caf9437da9f207cc099806306d2248c1448305214254a210ec0c901ca33fc1b4892305120c1403190a1070e1b947338e2306720b2c10e882b0fde23ea10eccff070e399c37386e90d22248c14394f9068a0e9c1be837f03d21d445108e91296e307c10887ca8193018c1c5915101925a6c330821784ae5a7470540c98abe454410b80c91aa218da064c38700c60da44918289060a428410b83c927ae1c7437794f90abe0a1cafe838b22a219b43378691099a03242128f1d0b2903260f580c90b2a171410e80fe81931984b4d81ad003e032412b8ac1178a2cc45a48b2b172513368a895ab042a109612b86612d36348c2e886591aa640e480e8c0f270e187c47743c9870e0da41828d24842f086c8a89430834f08347a240638e3e018c0d3833b041a332a0d3c55f12460a1c18295fd071653e48a881a7042e1d0c98081eb04ae1a8c35282110999085e1c5871f042e157c1c3836904ae039492883c909c1085e212877b042d109603185fb0e3e157c491830529f245440f584250c9645ec2c486f9282e04ec33695ad0c6a18fa2c4d1510716069c212936f0b12095ca7c81eb00c60c14afe874326021a945178dc3042228ca2c4d539178910961c394f903d6069c03185fb0e3e0c148a88425296e29b485383390df21d0c51993010c563752212c215042f45443d641a780c65afc2af8923050e0c14afe838b29f20e1c1b491510cde19d410b84250e9e07ac07f8a2f0f96095c61c80e5034e08543d64425a9f20c142fd871f0e761be409d937100c614ca10bc9232d7e19bc03185fb0e3e157c182838b29f2039c10b873b0df208448534217924619d4a7c838706d245443a78211246e039c536821d034e33fc0d38a970e62470c5138dca834f095c519842480c75afc2fd871f12460a1c18295fd071653e41c391512b5606a40d38063091a19d44c0848f0b2603fc37c825701b6085c5198157084b370c6e593871789018e491828707160e1c031833b084a1f2410b82f4884b018c18295fd29f2069c98082170d49018e38f94f90352069c2c49529060a57f44918289185a56ac6f886e90abe0a1c1c5836922a2018c3bd863680c717ec0ab874f24a219b412b88610c1e45b41108dd700c6023c3ae84249baf101ca5c965e8c1f087431b4589a9f2069c38f83050bf656ac2af8923050e57f41c591510b2a1be43a1825726025adc3528217099b055c3a18b8312c6133406d8a332242000a2afd4f9060a157c2c385890b16183c38f85fb1f81183e3a2838b0abe56ac474859f06d21cfc52883870e92248c144830522a24284307833b04da491a307c6612d36095c0ab80db1466375c3078bc48abf53e40e3855ea88b18ec23b49d18cc23d9a2afc38729f20e2c0f581ad0e8a0c14afe90a7003e00cc69e8f4526260cec47491512d3618dc4e885a517de036c5e28ba11662157c5a45329a6524cbaa1cc697217d3c0639c95151e014fde4fa9200a7d3514c3ac53d786760da467cc305294233e29d9c3771ef94e6e54194d6a3973ae48e5536b8e064f8a74ad0ad16dd338667083ae98633a548458c3101fd4d9eb4690c30be1435608b90d495530dac14292b8952f2a5c5544d199a3234429b1c06d0132137442652fb857e23ea130c7a723425bf47d84251845a094415f82609f970adc15c82d125f53e3623596109ae31d0439e82f323a62b4415b4d5f8136028426647d39ae21f4c6af4ee78d0a3f2a36cc6d928a90a6e2d0869105363e325e7d3430dea0e0a433c8f30eb102d61b685a30d2212345e788671dce1ba437990cb0169075638181d4a6b34ba4add9088a65b18a49d752e989aa125c855435986b24e1296cc83d21112c063e188490a86138c5808160a55f51fc11e4d718fa635c2955c4ab2b954a2e1f39138a50f152c2a88b9aa4ff11c42f884f7297d4996a6a8ded0b961a9a91ec27f056d484e59382e916d1482607e9208a0af415c0ed51d9803e4d8a8d4c699106d45ce9b88492a26b0b546f64831885a10ac0758830a2631c64886512b80ce01b476e512989ce13948375125a5564ebc3b351098e821cfc0ed81eb2cd11abe27786ae87231c741c894bd27e944162d18d6283f31bbc0fc50f7a04e138c81650bf99fe238a85dc13d1d4d0b1603582c4a16f4cf48ec82b4a15b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1240738b631f8a14f464f81e71fc2070451781eb0aea08842df818711163b243cd96d4993f20ac816902b16c63f1429e85df00924e7c889879d2daa3b24547c187151d2d8e073817d03da021c1108b631d9120ae8d58ad91f8a40ac0248ec92daa1e5c3e1883d105646147f04c3981ce125424f89671e912d8e02481b503a24b2c7a4486191b6218481280e721be2d8c5e8902b28e6307e2e8857500923b24b6a8797107a42248148c0f89e6492a5b1cb6320592f9ea398ec896c72184812911715b23b247e2844f0a7a2dea430c0e700be2d8c8138be7205a14ec4304be791b62a145b1902717a240ac21d8b7b0a8205f47e24bd1a1be13b49254b7fa9063f825bec049097e12a47a48781205121865bd844310c12d8e02f920e969f2de46bc8b7e967314f4954902c944f0124b6a87a110de4ba45134b2b81ce111c22a90251d92017c0454af38092508c8899011145e3f82566c04908ca3b24b6a87a110de2a5c97490292cce433431484952062136c8554ab38992493c3c74a978bbe44bc8164a7f8c9a19445524a27a20640a2510d6d5092e0f4ca2f879892b3039c4ac480380921744401902c92b313a428e494994363d22491d6ef0add21860458ec88f03110c0e34761a0223f821aec44304f315040e3d6e9231501261ae82792056071c2f4902d02e64314812876108da118c817902722e2212c42091ab27523e6c0249006838f071c8d58f9a85bb0b7480f41c784f240ac0b990c5204a039c0bb85351f8a07b487588610e7e16a42d181c71fc21e0481490b118351e063c08f4902e612746848d0b0aee29fc81691010e5521860b9813f02ee3f1487580e703da51643c095f303b51e068c387808ffb426c950878e84f309e40b9925d04f21e063c08f9b02e649323f3d1a128111e060bd8ec88de30b5c27a923a84f309e4812817301ce46e41ae427982e6039c13c84310896023c764427984f20d76764817b1f362b6499342799e92127c0238279003a014c02890071f360d7481786050de2408420487e70f4e005cb1846f1893e011c14586f1108614d4201476182e6044a378c49f020e05cc3d3886d253e141c0da81b70bba1e047f0435d82e6039c04784651df6409a13cc17304f10a2e26d84d920622bcc816427981ce460211dc49f1dd1044e04780e781ce044a0d2d1e125d5039e0d286f50de2039c70a81171d921ff413c902501c603ac0748a772042039c4b18f49022e3b240d286f10dee248c08f902b1c2a462c3cb87f706ba125424d902907be0dfc7f0823b11ca06dc7cd812f00be00dc6148245200e4de480f423b834a03a4071828d052e0a44803901f04760184186828a86bb248c3b0427981c603ac0748a772042039c4b18f49022e3b240d286f10dee248c08f902b1c2a127c1ae8fe104f24b2c9ee81b7051a0a5c7cd900700ba49f23fec17312664c9a1aec0e701d203ac4b18f49023e40ac24f80e314ee408408b8ec9034a248c1ae87fd27b90d760d286f50de21bdc0748e15051a0a441ae482b945e15d42c8908920510d761ae901e8ffb05ec7cd830525d906960d28a2686934ab43148478834b045c76480e706921ff481281a501c603ac08980e914ee408408b8ec91246047c815918b27ba1e5c148883d203e1aec818867521d240a23fec1a501c603ac08980e914ee408408b8ec9124609e43b0d3dd051a0a5c1489007203e01848f544b189aa40a21a4c173264e05ec41541a581c603ac08980e914ee408408f902b034a224213cc1171d9205cc993817b0ffa3e6a0d2c4950226047c815849b2052127c81283df06fe3f84b46942b0962038c07580e914ee408408b8ec91c2a19d4338866b203e1be415e82910ec20d2413c87f703491ff6073918c869338541a2834920460ecc6a547af8d824082089c11f205640b42ef902d0226409c0888f49022e1ebc4a490288f5f045c764811d2042256408f902b09b2248c08087af0a0e21ac3d28861119d1ebe08e9021022e3b24049806d023e40ac26c89230202039c24a849f0cea409480f82bd14421fec8d287fd0f361ebca0f918b03c63f140b997691fc128861ef93792876401a4facad91f89256681889f5023e1aec81548918d7640c2089d02d1122044c8148a2113e9044e08f902b09b2044c436886b0f36215c3d2895913eb047481049599246047c81582c1057a408c80f81111e922564812917f224e3b224acd089253e15d42bb81b512b23f82089c923023e40ac08085070936125c7a490250226408416189f491232244513c1111e91288608f902b0d761b04818978f205d224608f902b205a13644918101012628847e2806903ce225c3db88691122141c24a849b205243342ba853d0b7d288608f902b205a136449180eb01d2038c08b96771d92408401d9279093e409435d89f58d8240c431c902e92933b2401d811f20561364491849b24f1248e08f902b01d610c4223843b204a4a3c81348fba3d6407a477d3dd10c30a4433a901e905746347cd47d39baa1d3a3c8c64d2395196638e94d506721e1c8f943e3817e4e9c3c8848d0d2a25249d5867d0de61bd437386ed04fe53d432c83e302d11f260ed8273263d1eb6373894885ef4b0417b4791834214c4a7a47878e325272383c69306e60ae493380b919bd1bee6168be68ddf2ad459e8143148104f66508b77185e) (ReplayFast.packedGroup 6 0x136c96f9030811304c4097803300be409c00490251c2a10c4223844d0381011e004902501ce011c218844f17cd015e3d7902e808f00248128047029e015c81685e9205630e48d58ec903965ce47a4405780ae3f8402480e7273e444c3ce817f008e01248c5972f1e91015e0348009204a011c044902d0a7a079c0ab81871d92015c81584d90331015e02392ed145e055c0c38ec9068a15d402f902701ce13ac617815b0576053c2ee804900ae01747a490070126462c08187972b4a1fdc27391d705ba40c2044c04703ee260453690290aea055c0049025029e17742f4818720564d64764405f808e017c7a48089038e3f12044c15301ce053c0049025086a104c2a08b7b0a1e467c238405f82a600248128435029e0224815850f15b2017a0a9c0e7008e259c7a480892056104c0a78ad91f8a054c2f490f682a7011c0049025086a053c2ee80490a824acc427911310f240442b88fe101b604b499d40898012409421a8047029e177407384d71872041c0cc85071d9221b404391a12c823f1202fc63d1f890026044902b0012409c8648ec90886022481590c91d92011c8a78f490012409c02f804923161e5c3e1815b025604b47e28fe10a824042044c009204e011c02480e70876054c436879b011240a40be8f49231605fe8cf8ec882fb12d44b341538012409c0a9843b09ae017c0a785dd0bfa3b240858507092a103a0a9c43b09ae011c1ef815320520224436817d030e3b220bec14f0bba042c0be8b630a0d022621d91a12c7615044fa400980be039c1ee80091d92117c044817f1f8a2ce4104902b16562dea104c0091d920f74860400980125a0c815400980123d241ee814f0396126c81480a109e2082481886b7252a40ba104c0e70c7240bc360902105ae03fc10491d28397012422a918b0f4221bc081814f0bba141c26d84d5206240a405088ef05164082004c0470092039c4b3914f096a1254815902909aa072c764810b08aa05f4436886b0f36215c004807a8397017c073845f011505f6023914f2056039c4b3814f0bba042c22a817c838340ac81784eb22210666023814f0bba012461c96d5240642aa023c04704f105f624a84b50962141a053d01f014e4082023d1ab008e40940da814f03823f844fa804903be05f42f4902d273e1f143e896950aea15dc861902882fb05f48158ec9020601243d18797272a462c814843122064c1a0bec049245d011e0238103117d011e4fa817d0a7a40b40e08fe1029e011c0da80490332280c0544199893e17a4815417d829e011c0da80490332213c3d4817d0152409c24a849d205243342ba81c11fc2077c20a419980921d820bed64122e240ac0aac5e92059053e02480e71c2a2184218814f02fa40940aa8199036a256424a84af1e92011c5478ec908da118c043902f204e3f141e8854115a202a43d387a323421f1c5809377202240b48188fe10396175c3ad92aa95a321840a78049086206640da8959092a05542578f4902fa40940238a8f1d92118c81380e7010e3f142a080d32886213c3b0c1c122261d82547d18b02064b1a4acc14f12b205524a4d19918bd06660aa814f01ce066425789668333066445fcec90bfb039c8cf419990c23d240a7815509d2066443084310092053c0aa84e901ce147424a93dd051a22fa0ccc4311e9201248c587990f4a039c803851d092a4f74204828d258640849028ad082ab05540cc8f48838f04acb974155838e40bc0738155010e05f44308ec9204a40a41e9843100922224081849d036a51a4302900700ba439a0e3c0e702aa021c764817d204a40a41e9814f10c210c40248461204e13740cc8f49231612740e387970a7620f4816847f09da07ec971419983a2015c8738155a052053c43084310092039c7e2815508c211b48138ec90a8217f40e3963b1e92213c4b39113092a404490b8fe10aea07ac0cc4155a05205f48128861086240bc0aa805700a201747a48ec9200e1814a334155a05e1ca47e2817d029e21840aa853d0a8240b481384ed08c6252448990b324960e4c81a49499d9217f481441559f8a40a40a78861086201244a48463204e58ec427911320223f840e0804910c210c40a78463204e58ec427911320223f840c3815492933f14814817d204a218421880491d9201042fe882b0f2e1f0c8088b7e90573b24024807e8bfb05f48128049036a222413cc1d11e9105f60a7886108620124234845b1d92409c2fe8fc50a8205f481481c72c763d24427914f222607243b0417d9d92409c7e2854116fa25620a7c82b204a017c0be882b204a218421880491f8a053c04d80a10e523d24814902f08d611747648279204d053e7e2902b151e40b4415902510c210c4024814f204e150464f846b1d922bcca118575222640447f085912052485c0e384951291327e0a7948510c1053e430882b204a2a3c81681f100be039c22e84f701fe492c94090df0e361ab41c9814f0c6d17f602f817d825605f20a7c14f0bf92d8e24d8f4882cb21243e18417002a0592004c00909012a3e5478fc5025620ac812805f02fb05f40ac4a8fa05613642ef8861151e3b2464f8b62951f14f481585df00922a3a5b1c43100922d8a665c45d205d327e29e81e700921f0c443939f0b7e3f842ba8a2e96c7042c3cb80809117177c5d3482ba05620ac81684d90bbe)) (q (ReplayFast.packedGroup 6 0x11ec098902d0b2243d423d8043026240b42c88ec9027a409c22184f3020640ac00581b50f7643cc0088fc4827b11ec0218131205a07c407387cb09e63b24050800907ca05fc7f08591077e002c0da90a7035a06bc3dd801f02720a1c0c6896f027905fe1f280091f3606dc1da81ca8087010c1f290c10086037427880a300123e6c815800b036a06dc7f081c71f8a440c0bf902d14ba16448ee90f282ff041c26c853d0381037607397428087409c021902502fa40ac21d817e8087409c02181131f8a00247cd843503a605fc044d0dd2059010e81380091f360124218817f09fe05f42369025205e14d40218fc5011240b429d9171109e21e467f856e8113060c8f790f10111010e81383d100123e6c29a806d0086024c02480e71c26385c092854103a640b40f881e128864ed406e931d1ad63bf43c4801b0f8a1f34180901f108221ec11783ff1b5615ba0f0c5350086212c427884110f20fec2b684a12299074e8bb911522e105fe81380091f360124815800b020e06d40db8fe1038e3f14008841f205a177c0bf40118a82135c0048f9b0092039c70a85dd02fe40b42c887cb0bd626042f292ef057600cc008965d03ca49441ab902282ff150409284d703ce2c04a10817f10d221d428385710ca223520e3c1eb0f7643ec87581332d624d12089c183022504c6764810300c9048e0048f9b095e440c22d846108c640948178ec90a6a042481082fb200e18145ce407987ca4ab405084f701ce1ab402f85d880cb40a405080091f363b2401e80670092039c03c902b08aa177c26c807b0f2e1e7442487c310aa21e48bb8fc500ca048c812853522e215b48138a272cce11e4309862903da40c407f82bb139e16ec02f89ed112d0196443884909b2177c814804909e213d481390310a761adca04861d0d3201942b8869b0e4616f41ec91e3227d048e03c902b0bbe3b2422a84d9009200247cd803d00f61e844378507092a50b42ba840701533b24815845500123e6c024803d00f61e5c3e191771f8a07b444388490bbe1364054902708ee14ec3258065083a16fc2de83db03d23c12054c0f5199501e676480e709d201e428e84e900123e6c01e804901ce385424a84af095612a42568f49204a113c03d8a8f0f2e06d40db88290f863f848bb8c2f28d63f1415d83a707860ecc97c902120460d1447781e907021d4c81840798bba00247cd8ec9007a012403c87970f3a21243e1888710f245dc7e280a9204a113c29a91710ae6409c1f29299026102a62ee8ec9218615d42d580a100123e6c01e804901ce09a42e0902f08b6409c87b853b198616fc81881e924ae408a04ed6e900f5002e02481d3038e018413c8ec900164084819828d0475002e13c81d303c20a340058431260e0f749069118801709e40f0828d1d92074c0e3806100123e6c05481271fc202740928fc50016048c8158107008601240738a8f2316125424d879b20520f7c577837f047240b480f84d90de24b5c818902303d20da213cc1d3038e018400482791f35071e0048f9b03a6071c02a8279815204948dd8fc4838f071c0f0cec92056012422a88e4815300247cd8043009240ac0e981e1041202a476488e5051a2a3c24a9661038d08ee14888fa838f0a3405180e7038e4eb496140a983a6039cba180a9092a074c0f083df210d02a6815902709ae074c0f08209020e00247cd80430092039c05487a70f5646843de886f0296141c2ef8545205a10743e58b7b08d640bc360931d05ae4082104c43b076a409a0f0c1d32056041c0048f9b008601240739029093602a43d387bd0296078476482090862255a104c1d3009200247cd8043205640a424d81e11d92041c05487ab10de135407385070a8a4c2cba1902683c3115454741d3a0564094223902b204a01240048f9b002b4a7c3d387bd020e14d494180150475072e05080091f36010c024918b151e1254866837f0aea029c7f041c79d92401c02495c32041070604980091f360124073812503ce463c15d8c2e814f00247cd81b7024e1e5c3cc87cf0f4a065c0048f9b036e039c0f181e1205a408c2798adf12d6029a0ccc575218505fe092854303a605820bec3df0952421a0aac0091f36049c27180490a7620b42ba90c3204a054e8b8957d2505017e073805f2e86017c0a7c3dd029e446427b902d1f7a40c426980fb220640a48b4902b1d92042c0048f9b007a177402480e71c2a115403d8b7b0d6e1e8429e902f10de3f1431686250a0e24cc24a849b041e4c3c7a4414fa0563b2408580091f3600f4024843108ba01ec81787970f86053c07ac72901ce1b0435b902101ea40c20a7c0091f3607c4816917703da3f12098ccff205d04beb6a920325d1017e0048f9b00be409429a8049025e0634520412f825e083c098805f1f8a4094815844700123e6c29a910319a640a429e8497205a33142f28ab2826340940048f9b0a6a1194817872f19fe2e82097d0252056111c0048f9b0a6a01245398465205e1cbc044ccff1515017e0f69229008f07b4812902b0bba01240738e151d925b5451387a108f221bc9749029014213c4b33923b0c5a18a4312903112661aec10d902105a25b2c179400993ea0024812814f0092011c0968fe1011217f4764804100be40ac41587970f864e7c0aa405f8bfa3b24023805f204e00248128e150332) (ReplayFast.packedGroup 6 0x385c0e193491fc2166c09385d121ea437c81584771292042c325807b0f2e1e643d088490efe45d443796810bf20c040a586e30a8a152444d8507105e35da027c1b5000207b470a820f0bd217ac0b8800b08e200cc7a481d7098a103a021d7570003409c7e2854100020044814902707ae1374021972b0f89010e7e280091f3601240b34017802240a402496d50f2e20f4874400180123e6c7e28125002240a481384dd0092039c24a800120560304812849d1e92013ca058017205a13b4021404f80123e6c092801120521374024804f21363bc40da8fe103be10d42a0928302ca1ee2060cfc5000240ac24a902701ce03047a480c71d9211a4091902d03ce0332091c5e90a3103360638ec90a8211a40048f9b002240a426e806d0092039c6b587cd0f8e214cb1d8441205e4bc4810851b279213bc81840c7802240a4024835c81833f14000902b002240a481384dd00123e6c0248e15229e070c7f081df018240848648ec9007a0424221854100f605943cb40c1a29e016c15683ca800312540048f9b024a0044814902707ae01b404c804901ce126c24b8f49204a016c85193d11de206d47f081df0182043481082a30552407c8038541000208bc3c440c183be00247cd8125204e004481480c10f8a1f1c3e89363032e0aec2bb902d03e2258c27d903105860b2481082a3203d03060ef80091f36409c02485411ad502f626084bd26a9029e275921c80f3049c7f04065932a3d2202fc857211215d406885d0808f1ca407386c10d6e40846829030802f05842a187cd10a64aca008c0111e9201940278079002e409425a845f26a5005e02f81b500ca005c7f08047205a00247cd812700223d240249283014e1ee202fc07900223d24032804f008e40b40048f9b0092039c06184af096a40ac81284470bbe14d405e856d0a7a017c8758fc4817b00247cd8875014f1f0c8bb80bc80f300447a48065009e011c81680091f36039c813853b00f2030c24a84af096a40ac81290ff2db2313a03cc047205a409c29d90f700ca00247cd80171fc2049c0088f49009206d40a99025096a05f481582090bbe2dec416846b0aea40bc9b9931d0c862a4c1078d5680cb011c81680171fc200447a4847b01ce3b2403280a7021240ac81084e9095e048c17d90270886015c0da96db02a9015e29d80091f3601248a780db204a14d44919170808f00247cd80111e9201240738e15018e125425784b5096e12e48159025018202fc02b8ec92daa1e644208c4f204e1f2c0f88ef5031a440c23c8ae900f2011c566862d198e161460f4057818e00447a484b5204a12bc815849500123e6c02b9027189e20fc4249641017b49547e24057818e00447a480c1017a02fc25a84af07ca015c81581f1019a119446b905911224082066c0091f36401c812853501ce40bc979860519fe351a02bc0c700223d2406080bf095e40ac07391a7233a015a060c257001200447a480c7096a40940738f9b002e3f840938495095e40ac06680c1036a012494187bf0f3a5b54764804b088e14d43e0884707f60f54627902708061ee43e785ab08f6384c80386070c0a40bc4ae8465032e044c0ef8fc4819b00247cd85350096111c024804f00b23b2480396d50f3221048ba84032b7e509a063c4f300123e6c00b8fe1024e00447a4804901ce03348128139018e0314b0381b500463b249418c7d09261ee40678575254904e60048f9b019a409402580171fc2049c04a80111e920124073828d0272013c02c8ec9200e019c22787cb057609fc80f822f04ee1fec3cd87852daa01ec1e8902b0246409a09cc0cd204a00247cd80171fc2049c0088f490092039c06181b525061ee40ec869306e606d4a1584f31fc202840738e1501e61f2c0f885eb04fe407c0ca90230fca1d7c6b193de819b00447a4805b07be103a021c5e90a39005e0088f490142039c066902d09e616440fb80ff002e06d44c081af0062007c09c80c301824c8425c827d06d60b546ad4017808640ac0088f49019a40b42798591285e409422380091f3614d402581f701ce028407f8049027a3f1409292830f721f043fb8849108e590481390cd092a0fec00b817f03864bba0bfc2bb068a0a1c13d901e827b00447a480cd205a070c3dd40cd80223d240e180cd00223d2423d80432056029c0048f9b213612d48128535156903360088f4908f6010c81580a7009e177c26c80a100123e6c07381b52136125425a9025009614d422380cd0a0e21b48d087c7108645c48bb83fb204e3f141e784f125f2254c5768da8819b010c81580111e9206d423d80a7213612d4812844700123e6c02584950f1e177c26c818f00920334065810d2042071c15191a71f8a407c803853d045e0f1c2958cce814f3b240858064808700447a4847b01ce38542578043205a029c2c5813d036a426c9c78ec900ca0424810869307860aac2f7946a827b07ac053858b0012385407380111e92010c81684af09d211ec7cd813d2136030c9c7914f29ee3b24032801f204a036c08481ab0a6a2c0c810836b0d2653349e0413d802204c60e18f48814f00447a481c32c6d010e25780a10b2207dc1bf96370066008c30081cd22c603143498a1721961a9c8db4011814200247cd804900863b24081813d204e110c8c580111fc206dc63e80a70016066481240118086))) (q (q (ReplayFast.packedGroup 6 0x11748b4404985d22cda021c68517e1005e0278049002e010c59f96c9164d013e02180170092152459296c91679012600b804304ae0bcc74a80490cc2199c309804f02e6015c02f91e5030a062c7ca8fc31d860194386872311a620ec1d78cb280cb049401e843102ce444c3ce807b019e034c807942108c2403202fcd83002e010c024866705e63a543308613009e54741d78835119a470c39186cf19ee51c4aa3970d0d1235a460640579d2a095c179900b2a3a0ebc41988351026233439186d50e1a015c09f831118a1015e12b900b1f3e015c67b947080af083c7ec8b9d02923142027c257068629240278ed302f205ec7e48ad91f3d013e218846b15ba11948059047209a412402683fd1f620f447b1884b2512581a024ce950086005c1798e49287e2b0a023c5a50b4e036a021ccff002f2cc417993cf04ae5a746fd8c0b1b061ce45b980119076179a005c4f909de11ba004c0e905ae5bda000c001008e40b2000c043204a000400b845b20560044814800909363d2402d84951de23f840058ec9021615dc054404780864094000801708b640ac22e902f03e203d2004c04900163b2400b843100123e6c01e80010086409422d902b021601ec3d0886f002240a426a845d205e141c2ef902d03e2011a021c017086200247cd800b1d9200f402480430f3201fa021c0091f3614d4024800b1d92004481483d30002005c01e8431144240ac230902f08a2401c073884122ea0fec24a849d1e9253dc0da81c300f24a0a00bc04f2056005c0218088802f005c812800b089e3b22021c04f205600040219119004600247cd800b1d9201240738e1500ae32b48c581091e92408405e83cb066e543a02bcb7b002240a426f80570002010c88c8033002e40941e980490f2e20f423f8b4d0aea16dc7f080d103d606b44f7820f14f9015e027902b0002039c053404f802240a400b902500163b24024844b2daa04bc3cb87990bba20f402f80d121124e248164043802e40940058ec900020044814804909d613dc815902d08965b540978b7b0f2e16b496c401780163b24000804907ba5a0c88c8fbd205603f426984f7206240b40a784550bbe030453c86bb041a4744810400b80020374005902b0002004481480091f360124812804b07a6111c24b853507f65004422857510f2005c232902f19fe15cc2ee8a96802f00247cd9025002240a4005902b092e14d4223908f1989002e864800108c613ac0058fc503da060c958400ba04a000423180e7246a401c03280091f360494034801120520f4c0258099002e1e0c3e2800a802f004481483d3093a00247cd85350096010c20081250092092c0a680170f71010e0048f9b107e005e3e1800ba2ee0222000c0091f36012400080170016010c0c190c5204a14d45404043a04e3b2422180091f3600f400b80112052409c02496dd2c75002e00580010862044c983400b808606d40058f492056000402b810b009d015e0089029002e409cb1d88530f42010c0da800b1e9200040048f9b009232b4027d2551d91010e00b8001204e004481480091f360124021902b009e43ac7649307007a042c04e404f808640ac00b800103da409c008902901ce38542ee804f0306015c7a4810709364344218811280af426c3fe84c328dd013e021902b002240a481384dd1d924c1c06040438086000470a804f008617a481680170002409c00890290092039c0c18ec90f02110c7a48b7b0a1e53dc02b4043802e00040089029204e0f5c0048f9b0092039c8758ec9007a1e042218f492c7634fc8a7884f1082409443c8c4f0a6a12542b794f7049d005e00081ed204e004407380430a7640b406382250442005c81584ed21ea4b8486f89f9072a05b46308ccd23aa369a00bd0270002010c06390eb1d92110c0089029009200247cd803d021601ec3cb87990f4a20f426e8017204a039c0f6822107ae05b40668f492146125424040cd800207b48138011205200247cd921509363f84b4491c6818f409c29d902d00860004008902909ba38542ee85e9205610ec0608ec90306013e0fc804e8183004481480091f36012401e810b025e01ec81287a110de141c24a849b21463d22027c00903da00447cd804901ce087caf994f922a23f845048a33145629ec0c889708087010c76481b5000207b481384430a7640b4027801f23e6083c10680c723aa030409140c7803a00040f680c7019a3d24815805b002e4092027d0270a7640b40218ec9009e04c410791310ad504c68138443000207b40918001026e00247cd803d036a07b40089029204e0f5c0368099009247540638f490136070c0668fe12056049c085801700f640943cb83e10efe08ac01b4123836a236c86f8bd10ba2002c0989104809f409c29d902d008600040f68e15009e048c10695f303f20e448828802824700040f680e70086409c29d902d009e089c764844300123e6c01e81b5002240a41eb806d013201240b680c123aa031c7a4809b03863f8409380cd205611c408583e100f63a7401b40cda5c20e8448940c7802240a481383d709ba0124005918b21ea1e5c2ba883d09090306813853b205a010c764844300123e6c01e81b50092039c0608f4900162a3c276921881830024813853b205a14e429f80431d92110c7cd803d036a004481483d709ba01b404c80491c26) (ReplayFast.packedGroup 6 0x9a47cb8eb300de3e72134c6bb12ba376c5da8fb9176509566f683390ce224ca11dc773046a1d1c945874b2d36198411d825507de09a47d683c1068509a65198a311206015c4f542558a1e1ed492e84ba84771d1c3a5837321f2005a11ac2350475093e3b98d028477169428787730be2172411d874313a2092e92e81172372439211dc50f0b4a1dcc2f885c9251619847b3811729d508d638293a283972af45578819157d06c603a88ff1645064616b913482ff474c01540ed828e157a003d1bd16b100162d88731000a1a1c281914d0ea2177407685d10aea001424a93b90a06001c34e8699249613cc27b8e811cea0f5c24288592342153420c40ed800a125428180070d3a1a642ee85b11d16145c21885e124a6224c27584e910fe39e4742962907ae4f0cb4040078b6247ec47888950bc1001611a817f036a06c40e58005000e03b41259151198103b634887510bba16842468d07053610143798195265603b482183290a8a32aa003c005046a1cc43ac854511d62b946a24005a7d206c40e5865d0e2e05fc34892b50bf606d41a28731000e12340029323064a36e4172869704e6191422d91fb0e4e3ab4475877901462004572939317be3a5414e40078362072c32e871702fe001c2fd85b10ea21cc42ee85d104760644b1491c1110a450434b88271fb64e2c887827305b20d4c36688d90e4e1acc35a86b10ef2416c969909e8477197438b855121de1c9c3bc833f14dd072e0d885b10e2208ec12786ff0d0a072c29683790a9a454464e424f8a9a2e02125c6ff0d0a072c2a28d38847706c4382817f0d2206d41a287510bba1684246823b05361bcc37a86ed2656345486d8d58847712342d087050d2217ec00387171e1e1bdc6ac851f2732457a0d8c5dd11b605fc11a854f179217ec0da85b10e221d442ee823b0ba2092c4758551102a06c437f868503962eda0d8c377036a0d146b78aa51592064438f833b1fea396c0d8921f1ab9092e2a7873110fe2b94b148d6e84771a4495a9323000a1a5c6c18326846b05fc2a786132ae6228c475887f2c5215442a28d471a6e06d43a885dd05362a1c37986ed265653d49ad8d1528d505fe11d915102fe08d411d824b0eb2329432e885b0aa229a2125c73111d623cc572883b2bd6328a0bfc17f27d2092a0bfc54d02fd092e2a68c988477153c2a28d10846b228c2a28d0c8453415476a42098bea3d3a0b2c7172b6d03ce1b980f282bb33fc39141458e06223c532873905ce092441395ff056102f63778145028e2ab2021ca41008629342a48a428087010c5248c11148228fc3458a370e0a02f41148a4b0bea009430487310e661cd436d9723149e291451c93fd0b460db43b880f3019d02f638c8f1b0411010e05e8a4d149233fc0ae8a410a6a010a0aeca49017a293451b8cff0d0a2cd205ec15d017a28ec51b8a49149e1cc40b2814b1469059605e816484034ecc1d54165949e1cc451d8a490dfe1a14900837706f23df451c415d8e0a28dc524877102ba42e46bf8a39146a033c11a415d946e2924512815d14721cd417f8685146e5c44520415d946e29240ae81650e661b6c52285c708fa28d42fb8a4a82cb28dc5248e310c963adc124839d019d05763428a48817b23f40ae8a4d0402293c05e8165146902f60ae8a4d0402293c11d8a390e0a02f4474423b946e292412682358d1a2992100c15d149a29241008a35019e1a3451b85c3046908060ae8a4d065229141b78695017a289402f8a412e46291c29385af146e170c4088a3882bb292467f815d19ce293a0aeccff1492018cb5f8a3914961cd429240bd946e29240ae8a4d19fe02f4b648a34817b05745268063147233fc51b88fd0402293c8e193fb22ae232c124813f017908068228d2d04021aa45f4423594ca28e2114c209148656e40b685471481088639993f08413291c52085451485081e39e894080cb0dcc03241f98d2648f20f3c6551db1070637681c0816b02d457840ed806203b20f0c1f506b1001e351800683b35834a4b41cb8e663c520e3c64d090507063738f02835f0c64a5041ab8d124cc20cccc95280d065e3008bd6832b17ec334418d8862294a0b6cb4f02da0634a3e8a3c831b2de42a58b7a82ff45440b6417d8d0e05c637e8f0082db154c5c2406f807e01bc97d416799fe470a0b2c33d184505860c89435269505567518f7c82a71a448998115274d053e3428d1e829b1ccc39c882724be57e49a585b9046a311a0a5c68d0e06566209ec2e916e904e634c8651273904de58b8f868263368c73e84391cdd04bea96839b060a239c09b8658824716947894113805a00749ff8254820f05242af40f5860a336a073d31d18ad03769c38bc681a75a746fe40cf913e2922066c74f0dd60d7a063c7470df103062c990a6814f0e6c182822880af1a1405380c700ad02a61b793ed1999015e053868500ae02a44f98cef0b4a081a054c685014e015c67785490b4a2814103405781821a140548ca91a92015c1bb8f7d158902a667f8685018232cc6328cef19b215246648fa30152322a063c21b19dd03060538721002e086c8a340bd903e0272054c28509160dac531837700ad029e3428a90813b16a41b980bf0f920d32044c70b114e188a02bccff00ad01e6a31885080cb02e415a405f8b4a533202bd0bf2386234c41d83a8809f)) (q (ReplayFast.packedGroup 6 0x1a541b980910132024c04b848d07c6500c5c18f5a82a3123479d40c986e61c1406481378ee20d4a064c0d5012a024c04b83d9026e032479896011e6e0f7479d80950126140c24792531e7904de04a80970765032634981a10b46035404880c901d203ac68a81370de657240a88677044d04de0648d1501d603a40d080d501220654ae4815125da124406a85a30d26089c33a80eb0e0a03cc1b9809320ae1624884958328760a0cb338fb5026e11c433142838e0a1c5c88786f906323db47b886bb1ec5089e1b982b7056a473482b4151ab92124434985a306e61c140ff81510ffe0c9c14193ab219e0a9c15b419586e603540ce8693216e168c04880990126025c2c98f5b1eea3e041418c2d01ee06541a5815103fd065604c80930a7a3c9a07bc9c114160de44d740c986e603540ce8693216e02440ca802101921bcc37b85930cf2133411386270f0d032604880d50b4606540118693033a0dcc1e0815101920f5407b867904fe123c0ff43d58d260dcc04980970bf625941ea82b7056a34847ac8f6127a6187c7a343d58bf6259438285a301e60dcc04c809304fe19dc0ff85951f0a13dc7bc86151f061c947b540c98d2602640498097099a0f547ad867301910f56349848f0cea433c15a41958d2606840ce8373032a0f5401b832705064eacafa84cd25fd0f5634981a1032a067401a8ceb1a850f060ce8226854f1c5c61440d586e61c1406a877106a60a9405f82a7012a025c1e583c113ae26c49d8899c8783025404c873307824c621e5c095012e274c4d593b1132d0f0637f8883078254fc4c943c1910a209c44186ff101254fc4d442a7854a025404c89b3141e267c404882511064c644f842a39012268a0a6c9a51012263a06ac0bf051a032c06a80d701b2025404c809705460a9c15283c1138e27645068b590d0e4d2c0a688250d964c921e0c0950132024c04b83c710ba4ce41e589b8854f28741e089e0854b070ca4442a3838602fc2d183d507b602fc04a80970c660f6415383fd1fd23fec15282a305b6581438343fd812a025c28189e113524d2c41388f30eb22752153c0bf054e140c1eec9e106f226a2153c3730e0a025404c809720023fa415382a30cea51447f690050d723fcc392900287b745e454f95f687b3025404b89b9134a1a1c54c898e87ab070c05c80bf0e0a276434386330b4628741ea8731138e024404a809716b24d2c41388f328ea259424885fb0df6025404b82831bd61ce21eac9c70122025404c8def0b361664298852f0b560c4c92f8b58879726a44eb914326950f1e04a8097103a0f1c4e18a13269626c21e3c81d2282025404c8097268215fc99f89b6878706541c143c1812a02640498a1314164ce444091de86bb4ce437f835c876728740a78a1516b21cc437f936485a312943a741c5ace20ed425283b32b720f0428680910b4e575c3bb8705012a024c04b85e903ae07141018c271e7e3cc479d82db05a219d479b8f331e821d4c4c582e913990f06aeb836d12ca169c3bb8705012a024c04b85f1278e084c0eb81c51e623cec00d8db91e823cbc30f96671e710ece49c83b328fa0db41e0894f028e0dd42b089a68783024c04b8907120224144048823100a06aa1dfc1ab2b52179a1dad15112d90ece25295d6873b4c6443e932e87234cbc4d043898d260a141c44381a63227da1bfc80913410dd6410880886d3025404c9319214a279209bc9650126025c09b83751e8e3d2c33a86151ea104de4b283690126025c7af8675026d0dd604986170c323dfc33a8f5886d30264049929d1e990d7643293e086b358bc4b243578c5640da1a9c4a528a10d363908016868b1c1c13f80b30b9e3bfa19ec0fd1a690cde6e88dc70d76376211ac235168503be04f80a101de03c495b41218242145c34a8c62865333741584327a3e20ae2189c037061a5b12184d14905fe2d7a180c06100a611c2067c0bd019d0bee6e4874e85cb098497542dd846e4eda166c3f91d750b2679585411ef50aee2388ce2853b0a7495442ad83e25aea155c46121310a7627b92ad0cba238214dc82f0dba0e32145c5fb0c52433433c427d84f65844418909084f722dc8b48a588017002c45c4279a4ba49c415c4277a8924732134c6850625095638194f0849f0fe4308838c84973e3c7588ebe84771c741b5954b07365524a7681f721b21da211ad1bf16b102c653f8aa30caa2f22034c71d0a1e10c424a8773068e177412782350dd61bd449980b10ed61d9c8b581e1257e0c5c171969b0cc23fdc8288fd120fe420c7d9810d00d213640008507057e478c43440b1846a1694287823b02220c1c184869123ba02c484a423b846a1bd428785c9049e0d1c352823b04964b14b3387cb08e212cc98b424ba4ba3e348ee423b9ece497408b91b9213253aa11ac5a50a1e08d43a58d5f0e8e093c3b983470476437cb27916b0c96092c1e085ab0b922ba41f7840504ee2ddc1348fb3290228c4481847b0d0a51e412a889b114a0ddc18f839b228220ec99a90bb0a460eac5148579184109de2d2874b1abe31ac10983a124c909a611d90df046a0f042d2850f0e96092c574840507de45ac2e485ab0ee61d1c9458d5f049e48b421883471d4a087c5bb81011f66520423d82550eca0c7c1cd933506ea42ec9d5852304b21afc1348fa51f423aa41668f9884d3) (q (ReplayFast.packedGroup 6 0x202206cc095012e02ec06c931b0fae20749a587dd10c61f84398809901264ce407b89db0b8e26ca07bc6ff1d5d036605d8731001a026404980d90b8e24841ae892c81b3003405d891d0196249c413886681af26bc2a289aa81771a4c0138705001a0ed404a80930176247c4e387770b3e4ccc4d2898f101220943ef80d5a65e26f205dc6930e62009c05d836b0b8e03544ec8a150d161bfc04c80931186218c25383f9173503562cf94cc817724fc00680950126025c9a588250fbe02ec06a892b265e2e6a06ac00d122a025404b934b104a1f7c1bc80270126128c997947d121902ee04a80972696209c479947512ca208c431802712b656e44cc89910e2202ec1a88c3d1325032e00683b5012a025c48e934b123d02ee04c80931a5502462cf84a5299901c6208898e804f0ed44e5800d125e024c04b8027131206ac40387df2635009e04880270d0a287a013c0710132024c01387dd0fae1f84431881d0e720dfc39889b51446171c1a389df26722862013c00d125e0254049802681231c0c4d04071942227dc006892f012a024c1c8809501321f5c8a08380804f0e444fb400d92da0ed40e2807101761c1438c8305001a0244013937101a9009e05d80cb033603dc0138099012603640018f6b067e59a47838ea101ae3d9206cc1c3019703dc00680bb060a032c06c8095013258b40a88f931e763fc419f831d063e47b492e8fe31f7e3f7c9398ebe82a3024438280bb060a1c649b88071001a035633b970a8123129407b80bb001a0a1c182871900e2009c1b687050122025404c8093003e00cc0cf8489073205443798175067e3fc479a867501aa3fe47f991e70d763faa0bac19f0122559c2d495d522e603fc0888f3a82a3007c048836d006612240cf83050e321c1404a80992a5a42ec33b831f1fe1048638c833f19f103de013813f01ed003605d830500e20db41b28a2f004e095c00640d782f60482006c0bb06da0c141af8151063e0cfca748365001a035c04980970386000c78f8f431e0e59a47a98e9902ea09920a8c30506da0d94049809703863d5209bc147173501c605d836d0e0a04dc05d8027016a250c0388377126a24e44a589730e061a3c7eb40f78126025c49a8939053e257a05dc0f70176025404b893f12e64d2c1bc881f10660eaa07bc02712f2269404a809701ed048648082e9120d035625793548193024c04b83be817702ecab580c901aa5354a4994870cea0e8c4b1916081ab032405d8027012a025c06a91611fca0cfc08894a90f9503de4c7868915310356ab587150e0a19d46f681fd1ffe5a1a064c0bb0e2a009c38280c90cea524c6f688f72d0d032605d80d5083e1c543828093012e5354a4981f51ffa3d5418b86710df102ee3b880270e0a02ec06480f7004e025404c80971fce0b6c09084a5048d048604c8095012e3f9c013877101761c1409040f7804e02ec3b88705012a026404b8ded01ee3f9c090c66d03ad03de01380bb01ab1dc438280c9839a073c16840bb8e2a1c1404c8093012e3d6c79d80bb29aa37b47db866d0ce63bda05dc7710e2a024c04c80971eb63cec38291372d0e091447b8f812d723dac945831f1ef23c9c2a18954804f1c1404c8093012e03540648027017605447ad8f3b01ee5354a4995f103c204ec3b140f7832a03540a88f3b0126026404b8f5b004e03dc7ba95e3077503de04c81510126035407b8f850192009c05d81211f0103de06a8093013205440138f3b212e3dd406481b31e4e02ec7c0853d01ed0656064802701aa054405d83550126026407e8f3b03663c9c7c094d11eea065427c81f71ef1065604c80931f0204847c24151804e0324382815101fa03ecab584f5074a06740ca93851ffa19dca9541518176009c06480d50e0a05448b0819d03421c546bf94d503c245ca0d0c37322c206840498097212e3d5c10391d12819081e04b809322c206cc78f8f5d219a3d640fbc54301ed068616b920a833b03548b080bb004e0dcca49819d23b6482a0cec09301aa025c7b080bb29263d7401380c902423d5a0a8c7190176009c064867529261c140a8933d032a4e147fe9224832b02eca4980270192035404a80931e7e3d040908f3682a302ec0138675292603541b98095012606542d4960103d63cfc7a081db1e6e1d4c09f8150832b02eca498027019203543828093219a124c8b98033032a06ccaf8819d01ee0b2407b809302423dfc2a18f2c833b024c7bb8f731e46150c5008a0b0b5e27f20cac0bb2926009c06480d5012a024c79f8f4102423cdc18b8f3482431d4c07b8a1d0b5a284a05dc0c901aa02540498097017607dc0fe8f3b1e6219d46f685d08177032401380d52b1a44043828f3b22c64e147db80310df2174c049809901fa13ec27b85fb032a2592013c0d5004e0254049809703364d82013c0d5012a024c04b9361033a0354013835b281a06847834027804e067405d8287281a0b5c67840bb833e03540ce83730e0a42e43488121245602ec10341218122067c28882270b5212a409093a0844f1a44048894728050676142819d01aa06860498097067e3d520cec19d0192035438281a1050a45840f095d50e3245ca0d0c0d50192067447a8cf10ce24e6a0cec0d50126026404b82851eb5065697e82711e99032631980c882a326dc1ba89a28193032406a8151033a) (ReplayFast.packedGroup 6 0x353a0becb8b07f22e620bac7f301b505465dc8151176d05865dc8b4102a22edc5d986851fba49120a8cb4102c205420b3cd6d2b72359a0b0c1670e2a2e640a3855d176256e4b278bb50c962ecc40b86851fba1a7c5ab873505fe05820b3d0df067e010a0b0c0252e222e2c6bf8ab882a33354503947d16f61514676414daafe2ca2089c6892b3103661058dce81ab035414982971c4d03566fb82911bf1032e1058dc8819307b45c14015822e0052056c43b02d90056047808b12ae01448338fad015a420c00a907103a6060c7e84015815a420c0458051003e255c0478995002a419c7d6853502e63dbc0c18fd122ee1f1442b917512123fdc0f581ad220615d483c849d07a6137c23f40158116008c00a9118815b022c01180ad255241c2056c95720ce024e21a816c802b022c0288fad12ae419c0478173132a3dbc0da80151fee049c0c1820f1fa214d494181df0c421ee42ba87c3273e420c46e88da802b06d407e808b12ae419c91a90190072007404789951ede0324838801520fe024c274908320f2127406587a7015a10241469051041a0bc2065d1a122e100564ab9067011601447d6808f02e626547b784330029032626990671ede13c4275907920fe4c541e9929f01771fa43d140b18162193cb4f8198816b33fc519409d864e59ca04cc11302c5025e7558b48812b1dd41c986ab01fd024e276947a812336240bc8dc080e35c44583836680bf04fc04e402799ea244a006c00d004e232c0ae870d12a9009e0388027001a024434f816700be0572048c027103e00340ae870d133220244d74071929e217c40080b501aa053202fc70d1415009e40f8071016a017c4e980d91356171c02f8071016a234c41d89e9132e21fc40980950132009c124830f0dc215fa02fc071016a234c41d887f0fb2025404c8093012e4c640a881610122017c064932f050a0dac494952f017e50348698f54812309242e380bb0b8e123440f8813113a0034187809101961b7cae28cff1675058604c809510fe4c6440f87d90126275c4c98809265e26a4319892082a3026404a887f2632207c006815101b6275c31989a91012264a0a8c151004f009c29b80c882a3009c1d3848d0b8e02ec04880bf12160dcc14a81f925a502ee05d899e816b253c0a888010126025c05a90fd127102d64bd89750132025443f93191306207c3ec809310124cbc4bb80b5122d0546400814d804e024c04b815080e320040138093012e01c40a681518356261a0a6c099012a21fc4f89319092a207c0a882490299054600680db141e18cc065414d933e003467f8813061e1b6c0be407190be035424a800d19fe01c44cb89fb2d920f2c34f897e80e3003467f9230804f0034038815d001a1c2c4b287090e1a009cb5f8a0a81b320244cb40d58132024c345934c8123207c3ec80950126202404840cb933e20244d940c990fe207c04a809900be032c40480c8819721fc40f89ab1012017a064d3191361017e04a809900bd0246997891c80e3009c4658071103e018c04880bba5ea2632048c809127d01c6465881f133e202403189b2804f263c03889790d12024c04b8027119620044e4407180e2003434f8f7d139a0ddc85f86970d320d62038c0271196207c0a64027801a33fc391870d1381003600683b5137a0ed40068027120e152c4e04027876a0034013947d138e26f42a289c0801b0034064893480bf267498c8996801b01c400680950132024c02f899d1236265c2938cce80bf032c048802700be01c405d80d9029203541ba89b081b327a45cd836910fa4c6a06ac0950132024c1ce40cb80be02440138071001a025404c8929124a4c6444288271012247405dc7710475024604a809901761f5c8a0881d0122017c038899d10121a7c4d840bb801a025404980bb0376249447c854b124d02eea3e802681234c642bf852913c9017e038800d012a0264049805f142602ec498405f8122017c06580711736283404a809901264c6444287e1265e2d0a02fc0cb00e20ed404a80990126017c4e180d5263222143f0932f131d03561da89bc80bf032c038949b02a203644f2815101b2025404c80970e024c642938885228205843f080d526ba017a0a8c0270d261ddc0388095012627a40a885a513ae1a1c0de899c82a301c40138705266626c44ce814906e9036604a80990a52024c66740d7a8fa010a02fc693004e0254049805f01ae4cbc4c940d78d26009c02f89d281ab0dac4d740cb80e2003449480d51106032a06ac0950132160449340cb801a0ed448f88251072032a048c071001a0ed404a80990122247c49889292682221441d882701970804065409180e2025404c80930122284c05dcccf0a52282a048c071076a024498d87d70fbe20e410083c6812301c41da80950132024c4c789c3268222143f080d480e301c406b8091143a27ec2a28a0a812302ec03889b706d6024401340d781760d1c06b869f16b1035e05d80d7094a009c3b8870506d64cccaa5858729d902ee038800d017624c41a3892b124a00342a28926817702ec04a809301b20d1c5a18151173503660388095012627ec06c88250fbe4cbc4d140d980e20a8a05dd31b0fae207440489970a8a2662038c00d076a02ec06c891f00e2171c4d28005138101c606c83b501761cc44dc93470d0e218c0384151a652))))) (q (q (q (ReplayFast.packedGroup 6 0x1d0c1e283b91cba4dbc5d0814705f62b6419940098e0a0814021811d0e8a1d1c39d87430012084417c83c51cba37f49b78ba12892085a108c70505a60bb41a1821080130474004428799fe382a141c6452d35086e10d827d8e0a50c2102c6e70e8657d410291d32412047407f420584fa1d0c372870504b65a6c672833b01a6081457b427d99fe096e19d8e5c844f1c1456040098dce1b943829205241a0bd410680092d35077e42981de83b3076407240d38e0a095c0694217a39a051c17d42118dca1bac8fa420d8e0a085a103c7052d3507d6b4e8dc2835b3a346d1816d2c7249dc2258e6e83370de490041758d1a35ea0b4c6990e1e2fac6798ae527e21e5445588bb03d24f1436282cb03e904e6aa190bc8167514ca3a40a7816602e47be83051d464d0c9df819f1d2d015e082829705d5001e0b48b9d00ae029c644815d1196204c02b81690272001cb0c855b162505a609c800700ae05744658813014e05a45cd8b592c322aea0b4c15d11964bd42ad8b53014f009c39080a68273015c8cc40c786165252003c0270e42001c053c69f002d001e053802702ba234c41d88d10f26232c67f800716ce031c0b48c150272320a0b4c8130e6a2b94622888d2379031e0ae88cb19fe1bf4103873511622b943448bf6800f001c02b9194800f029c0ae88cb103e204c02b80070492031c2ad8c0716b2017c11a40c782ba232c9b58c88800f05744658813000d029e053805719121cd40ae88cb0dfa22c42ad814e814f015c0ae88d10f26232c4098cff1736029c39987350db631fc4d68c1518e60c3c973824905ce081c1b99267068a05a2053c15d11961bf445886870d0a3432003c55b000d0236342808c80af015c0538373018e169c1079404818f066c1f840a7804e0d3202bc0a700ae33fc0ae88cb068e1bf406388b10e661b6c0b08c58818f05d467f815d11961dcc1a386fd018e1a5ca14839b1611031e01388cb11a21e4c37e875111621b5c399815107ee1b145fa8b66814f031c06d8175014e0d1c06d824919fe05744658bcd0419029e8458773068e1c7405340c781b605d43b983470e3a084484580a787361da4182871d2626459c05381ad0a6619cc063954a842305d411380db04921bf4409830f05061b6c45841758ee60d1c38e8cff02ba232c34f817504220fc413e876b0b560a1c10c825a850f036c124887f041a1a1c5698c13186a586c61b427d804e0d1c67f815d11961a7c0ba821107e2036c12488d310760ddc10c825b041a0eac3438c1c84b7036c1248813237a25c2108c0db0492277410641758ee6009c8c483f10a2602dc38e815d11a620ec34990e5211603a4a0883df04220ddc3b4876b0cea19c432380eb14ee086415a81750e8e01844998aed220d084639082190756295a106c6fd116205c498241bd8b4e03ca0b1cc551a31054e99b816c81a31a1cb1a408d8dfa0342013c027042a009c10690ae804f02340a98163004e3e24102808d02a642bc0b1d6bf043606520a9c15d1196018c0138751011a10c40a8873301b6092440986fd11622b3c8de8c7681a347140ae408da08a5afcb42808d01b603449688a83286e102c25d40d189de4922046d6bf0e4204d4046836f2d0a1a5406883c51cba3c5c46d40d1811a1a541b7828101a24374277811f296a0a845ed40d1811a0dbc34a82812d7e5a140688ccd2b160f22046c153011a34b4a5a408d9a5a33fcb5f968516c206f4011808d07ca49d4a8784c8811b008c06881630676023467e41bd81a25a14b5f8d2d19fe10a40b1833b037a584484841bd81a25a1469696bf085222da0b1c0152325054eb428153005a007412d93db02c5054eb5f908b208a5a14068821b16c209f4354850a81532bdc17785cb17b5009e1a3872102a6009c34a80a90c6d009e822815306de06f49fa85cd068e036c54193e7199a0ab4013943b19c60d2415d415396c24fd42e79045068e2544353815307de015c0ae8cff0dae33ba0dec5a306e24fd42e785cd042206f43ba869327de52ac35383950ed106f69fa8b610b460dc42e785cd068e1dd40de92510d522c145f44283979a46f45e94007800e2d0a132c36b198e424c61795650449089e465815c82731a14b758a2d17e1022634c87510c9a17d43428227011252ec09c9159217e234497d88ad0f261fbc1a0954f09ae04340f54245849a06ea11dc15d119633fc37e88b12ca60fd20aec15d154e089c0ae870b0e1a1c84342823b18a609140ae870d044e1c2c62986a113361b4c37e8c1723320fc41a394c70fe2066c56a85ab15410916b5f8c69002d08ee3428cff02ba1c3436a86cf0da208ec188960b19ad08ee40d80f6844f33fc8e1815d0e1a2eba103cac7190505c60b886cf0db646ba006c00d0fa908060068a9483f30034ba641f7801a1ec20fac00d101507b60068ebc83d700349de4019801a00620f0c00d0f05077e00687b683af003444b41d3801a21320e7c00d0f09073627d8765070904f609e8b32838b172435241bd8f5a29420ddc68d1d6d06ce3a881a0835715545d241a1973205442ac81a107ee1a14076804328fa2ec20d0c1a1146e152c62641a182a21564a3e8b42833345445b5419582ae01a20b0cd37161a05249464151977205840a8819503321fc4487419d8caa5baa0cdc0e901d6080a0ccc7350d3e2d5a0cacd370a92) (ReplayFast.packedGroup 6 0x2e03b802b0e761b943b58067024a3a4473381e91b46382c01f80091c8e0b040848745019a39f427585d51e160a840bb800b02570cb471a40cd8886138c0fb4091801204240968e3f143614ec1058dc680cf1cec37280770ed600ac0338517216210c4357812502ed019e39d86e500ee1dac01580090e8e1d0c03382b922f20242033c4950e761b9403b876b00561d143a387050e8604ac09880cd1172019c218866102ef00246d18e471c16399c7488e93021200fc160810183d2139c0fb406780ee00ac00487050a3e197c08081151b46391c7058e671d2236f47498067007e0b040f4829728c104c6095873b0dca01dc3b586e70e0a1d0c53a8919095205dc0b6865f1f7604c20bbc6e70e761b9403b876b02561d0c53a9179092a00ac0048431024a368c7238e0b1b7a04d65f68408825b002408481031b6104ae24a80770056002438284d309d614240b6865f0522368c7238e0b1cce3a4401d8105052e019c16081e90fd501de373874300ee027c050867e80ef13b4015800900ee02a40928e6f1b46391c7058109023e437448985e90a3a10c424a807d0f321e9442084091b7a45e474383d307f600243a287470e761d0c29a87d303a24934663818907990496382866081530a7c6cc804d1b1d01de382807708ce197a03bc02b0012368c7238e0b021200fc86e89130bd210c4858807d092a12fc3cc8dbd0f4a1022015c07700550256b8c973681231b9c3a1903b0cf100ae0158125027e0254048864b015200243a287470e0a1d0c11b825726de356c16c8cff1742052411381ff09d611d2015c0950056061437286eb06720244394864b0dce1b940958c250c81049604887052d36025404880a9086200ac092812d0312184c0048d891b8e37346e2804100a904b6004863b2d66376435c8dc68257081c04841258c9611d205ac6132d3502560488729015200ac37587470e0a010c04a8d9904ee362429a820b2d3602d40bb8ef90aae362caf9831f0a1e145410a8d471b2e0d846188c851e49025613b804302f605e421887450dca1cec38286e91b9a3704020831f19fe18dcaf985e90b2e06043b58dd30c9a4aea048c0a9086200ac00487450e8e1cec3a1809108c252446d18e47008202543e996330f2e1f0c0c491cd025604b46f491231be5025612b813501520244230802b012a2a0c93540958e8e00243a1828108c2082ca488da31c8e04242758125077a06d40c28de90a7a047c74885e9216607c487a80952495049609281851bd104d6054809108c2368c0bd8042812302a409a809108e9057e6ad8256812302a4218802b0e0a4f9ca2486610c2605fc0af81c90686473404886e50dd60edc13789128123057c54d97350122132c6e941c982be184c12b93e7005600243a3874302e6062410882371ab60b644898a9b09960722108c15f023e1b9c37286eb0c9213bc12e41c9ae6a374a0bfc02b02fe062413b417f8e0a00ac3308613015210c40bf8dcd1b8201040c0c0091b8e0c8c02a8dc482ff51240bf92d51bc214d40bd8a4082ff1c1401581851bc6082c6f385e9286104d6054843100561c146cd8d991b460f44a2486610c2604d46c5817f1b12082c29d8da1030a47ca0bfc18104ed04d6a24825700121d1c3a185410416106c6c4884f04ee4c3499d911302e60c9c80881c91b1902a60b696f1052613ac541911881370f7c254840e805700ac726807780c200243a3874304ae2a0c12c840f097e0c9a015c24900121b9c372870504ae38e46ca804100563974333866108c210c43098e4f00ee00043249633284a1e5c26e91831ca226ec33a8e2880ef002471c81090e8a1d1c39d874307165acc72f82fb09ca05ec7654055857e25f4b19402b9b0a002471c828d0e0a4c0c9b787990d7a1e9467f8bc517420fe41b38b93119e2b0405f8db28013084400487050cce002409a802b259201dc04d8da31cfa0464047899504b605fc02a402b80ee002437386e50056085caa68da30046435a015c13500ee026c00486e50e0a4ebc3328e7d1b46265402a802b09de0c0c8e992050152433a09ac077001205b438282a30cca04d46d1811913ce022c7378023085610d473e42a3842e01dc00486e70dca1c14320950d054645ec6d142a38232022c047802323fd01de151800900ee5bc410dc16d2d060a8203bc0090546440c3a2874300ee086c2134077842e002403b816d080e2962153c6671d190a8e00496f1001205b415184431cf90a8e004845902d90a8622c844f1cdd0a7e020803f1c010a46148921b052704c41498eb51b350a4e21b84451b310a466de8db5088a361a10dd713098d085e00496f084230024102c70522f501560b687450e863a346d184331cde101c8ec8a8900aa3e2a004c0090137007404f802d01364fac9ed418799de506a004c009040a474416a82d30dca1bac91083308197060c23281871bbe393c2a080ca840b086c004c0090422085c1e282910409085e08e91f88423002410b82110e0a0d0cb8a829180861d143a3873b0e8605e40bd8ddf15b20bea10bc7051b01084638292f108ca11b492e80431b021c141a197312dda5cca102c1570e8a1d1c39d87050e860bec6ca8a33023244b492e91b915ba134406d4009840a1c148f4800919fe3972004c705040a0474004969d04220be438280430e8a1b9437587470e76)) (q (ReplayFast.packedGroup 6 0x39c43028cff0cb5019e29a94c28077002c06a845b00ce049439480090176026c070803b020a244c0488e44807700243a38743005600ec90d82b10016192c06a845b021e0454070809b0176019c09287290dce1b94382812d007e02d40e880d902562a6c91d80c90262143431f80b08263083cb8f412b89da04aa096c45b1c0602d401e81d11b8500ee070809b017600ac00580d508b604b408281311c0636b401d80b482631d0c0048747057248fc2188705007e58cc3cc87a5016a36d414b9243036a5c9c06d81a71b9d02d638280b514e10416015800b00121c1471f8df9007e02d498440e1813602ec015800b01aa116c033812508621ca432580090e0a125428784bf291604b40ee80e11c7e37e401f93090c9a061a070c12d01c2380c6d684dd007607dc5388a9d05860b04309853b1c1a37fc9538e0881c300fcb1987970f3220f43d284091b6a13741eb8480813702ec06a84310056002404d8495095212fc7028e41026a36da04dc0bb0056002c06a845b00ce049421887290c96002404d8115021e5b5c02d8e731c0a3904207803f2c660f3c3cb884901c23a24277812a813702ec015800b01aa116c03381250862026c01580db0e8600243a382b90e0a0414b4e8dac820b00ac06d87052241026e0968009036a026c7028e411b6e4b948f0924281371d143a38131013502ee015800b01aa116c03381250e8a1d1c05d8d9d2dae12a404d810502632bd4a4741258c961b9c37282e10c7e081a05dc0bb0016035422d81310e52192c0928115021e04ae101851c824b02ec06a845b1b3600ac6c780091b2610c400587051b0e04140da92430f4e468405a9680820b363c0048d931b0e0a5c3a18747057248fc382972701b6069c6c440bb81aa116c6cd83d709ba00ac6c780091b26125425f8d870176102206ac205001503366c786051b31025600480d51b6236b41478dae80ef081c00540678016192c37386e50e0a0a0a005c6e70e86033403b80670862002c0158095030204ac23380a902ee04940828797086258cc0bf4105801221248c18185020a5b841968e0e830b37d44dd8df6820b38fc7088e3d07a204120bbc02b00ce002c03b8095030204ac23380a9024a0b7c233843100121d1c3a182b1030a1e5c0bb87450e0a1d0c0f789632d3a076400b418580121d1c3a182b105be119c2188849031206147158e2d22e20f44b408e33083238bc0fe84e501421d740e68e36831310c47018e012d0245c47028e090142244a0c2c849086200240c28e3f1c7a4ed42a0832b1bb90616218870502120af4147807d0f3e203c17583a7002d04ae21880090255060603b80670862002c015800908c204ae7238e0b0256049608f8ade812b01dc0338431001600ac00487450e8e1cec3a18613012a118422d94911c8e02a4084807d0f322104b33842f1d0e008c1e781250fa614d41fd8495093a36f408a935503de299c158412580663a1ca6790ed02e606d444497391b79026670580091c8e1d1c3828743057236f400b969d16c21254204409580ce049423a8613001600243a286e504fa143c91c95ef0132025494292a718550496309812480ef1c146d196fd00ed04c63738743019b13a4277867880ef019c6d184611b36119c6cc802b1b1e00246c9800b0dce1b9438280771b22452c17196e308624ed4b4091712e3e36746d0851503fa306a03bc00b063a3652033c02b0e0a199c6d18e0b043604c2005c00b0c2600ac004806700ee10c40668df91b1e382c7018467015238041e881770f2e212420c84e51c1a18ac02a8df482ef0024b198df8820307a427181df22e1033606680771b46119c6cc800b00ce366c0048d930862184c0808d912dc21fd44299171276a06046d041019b36365c372873b0c561da46d281011b421d4c29d8bae820317a413e40cd80ee10c4033800b0c26002401f80cd1c7e39f47318109058201f43cb91832dc2386c3158e7f065a04047168e7b013e0b6448940cd807e002c03380770862184c00486e70dca05dc2338e471cce1914a86810905820b8403e80cd023e1e5c74888490f965a047434177807e002c03380770862184c004847502ee398471e82c1021201f43cb88492306033473696e11c3218ac7389409030317a4b8f40cd83d203320bbc3d102ee00fc2188613001205fc3cb88492306106408284e51c2218ac725417f8862002403e807f025a05cc0bd924d1b8d05de1e8803f0862184c27f86e50e761c14084807d0f2e21248c191710832106c272853f2e3e143c6048521020a05dc315876923462f2a0bbc5e91c410416116943c80ef019c015816d00ee05b401580090262364c6cb8d9b058201b421a8d99080e12a425f84951b3a361c26e8045020a0a5c3f581e921ba3682098c16d00121d1c3828743089e110c7348e3f080e12fc24a82b91b6a0a5ca538173031901de6c784431c05019e01580670e0a118433340679b46086ca48827d1c1600fc0048e47021210c403e879d10f21e643d287450e8e1cec3a185dd0a1e019c03b87d30a6a05ec2b980db036a490c63e8dbd038637ca03bc5e915b23a4429e8de880cf1d143a3873b0e86082c3e98a1b1c16002472387470e860ae46de829708122ff45f9400b8056002403b8067024a368c7238e0b1cce3a4408482c1007e07a4005850f02da033415085d51cf9) (q (ReplayFast.packedGroup 6 0x2c37386e50e0a00e423684631cba0a0c005803908da39742348e4d2322026c6fe40398e0a0e1a015c44702d9003627c92928017003400580090e0a00ac309803b00aa364c7138e112df226ec8c18797007210c496686671c8d00e600492e500fa02046fc8039007a05cca2481591b8d0156382803b0056184c006800b00121d1c3a1805704ae51241468d5b004208ac03796f900aa387c15f96df0fde460c406879705d60e9c03b8431259a0a9a02ac0092df21d0c3a382571ab608ac010828d2892184c3a2873b0d82024402a83a7013201f4040803d02e605646e287d3066e15a43148dce81331e5c3cf9183101e5b7c17582bd1c1d0156048816d0e0a1b043a180090e8e095c6ad822b00420ad454194490c2601dc3cb91832dbe0004b94805481231c142188667164101de03e8081007a05cc0ac972480df00ec3a180090e8e015c12b8d5b04560ad4382802b0c2600340058d9f1b221b0435d96df1b4636943fa86670c52214c218809080ab10c4711861300aa3864b6a879710923ec470d86290d76389202ad2612dae50ec70d8e1d017e481c0ad88531b8a1e84656403b807647b4005823904b2018401c8257051a00ac006870500de01546cf8d871b321b0435d92eb1b46369413086291b3501563a1874509a2184c03b8e1f1cd60fcc218805480ef184c36086bb00ee39bc70c8e710ad218a473440778c26064c3cb879910921e947d892eb1b7a36fc3148db480df00247218d931b6238f40d28192807700ac309800d0016002437386e50e8e1c143a180571c86364c6fc8e11007e08b403786450076391c14682b922f64b348d982b308461e5c32a860523062e845d68e3d04c6016c06f840f092a1514337406f8012015c6fc800d1c22364c00596f90e0a00ac30986670862090202bc705001a00ac309800b00121d1c3a1806f00ee367c6c886c10d765b846d18da50fea199c02b862910a610c415c80919b365a047d8973c80ef00ac382800d00de184c00580090e8e1d0cb7c80771c3e1b0435d8e231c4a199c02b862908620ae470d92e50f2e21249038fb11c3a5b5c70c407780561c14037803f0c26002cb7087ed23061e943cb963308624b3405486671d1a02640c997131cdd01be309800d0016363c6fa8e070ad21b0435d8e031c1618a470640578056184c38286670862015c006800b001201bc6c98df91c225be4120406f8c96184c35d806f1b1e37d470685690c52380a037c10d0e0a5a7400380dd11c6326c16084d903d207b46c8803f03f1015e006800b0012367c70f806f1c8500ee0158613001a002c004870500764b3402b86c11b3e387c037ce072df205acb7040578e0a00246fc969d0caa024201dc6e70dca003401586410d2e0024309800b1b46391c7468e231c160834b7c96e1000e1fbc06e88e3193613640f5402b801a002c00487050cc25a6c6d18e471d1a388c35d8e93035a10c401d86751d0e00ac12b91ed051a36f48bf91e128ed00ee382969b0cc2002472382bf2df21d143a3873b0e8638d4118803b24f65dbc01e817304ee1f4a01dc0091c8e00ae0378e0a801b002c00487470e0a1d0c12f800d0cc25a6c9ea8e471d1a00ac01d8e0b05625a745978b2d0d760df201dc0090e8e1d0c11b815e80570a3412b80091c8e382c1478e34801b00ec015800b015600ac05880a900ee00ec0058057001902a600587050862199cb1c40578e0a005c12b861300ae18ac7468e7d041a382c26b80e5007e12549cb854f24f1015e3828017074e095c30980570d76383401f969d015239fc2a493968153549459e40579d1e39dc70382c3007e58cc3cb879f1092203cb4080571d065b5c6dd400d8e0a02c403b8257007600ac309800b016a18ac33380a90862003473b40b5ac7211cc0b640a98152184c37386e50e0a18fc33384310d7639fc05a8e70816300ec015800b0c5e18ec74686bb1d2501de01d802b001601dc055cda31b3e18ac35d8da480ef00ec015800b00ee39dc73e862b0d7639fa03bc03b0056184c00580090e8e1d0c055862b1d1a58e40b68473058e0ae470596d7007e58cc03b8e86815700ec309800b0dce1b94382863f0cce10c4055800d016239c402080b59f62214c3d0963281631aec01d400d80125be47478e6b0586003472a831d064639940f28de4815700243a38743058e0ae4b6b80ab1c0e3a0c01f8ef32c6502ae35d8e0d1d1200fcb198077a446481a01dc02b0c26002c0048e471c86364c317862b021638fc725843f00ee36c471c831d064638ec6ee82cf03ca00343c5803b1c7901de0048e471c86042c03b8df9007e10fc3a387050e86028c15c80172d3a001c07280dd092a02ac14c9652815702ac9ee87a70aae1f9a03bc0090e0a0b1c16e82571c7a36c414682e4805700240158d930016390c22b816d0c961adca228e4a80775b5c720402b8c96184c005802b0d721b04747863b1cee11140b68473058e0024b7c87470e0a1d0c703803f26123a0cb6b8dbb05720a5ca65969c8057002c3608d9e801700ac005803b00ee03340484077801600ec015800900ee37e471e809b8c0a0246382971c80ef002c06a803b005602a42188705021201f43cb918300ee5a6c30994310a1e33fc5e28ba117260fe470096e11c3101de06a8431005600ec0548109001601f43cf88af00ee184ca4686b91c1a) (ReplayFast.packedGroup 6 0x1d24a52400382ae010c05e81cb0006092c02291cf1f2205e47594131886204b42e4928f21be04c42fd86a11bda0c74a6e41319c6210c4331412d8372524a02fd1bd237e092402f412b868e0012004c00903790496004832881e70024079412380124aba089c00924fd043e0048d3c8217002475341058012278a07bc00924a103d60048ef681c3002485c40df80120fa206cc00907610356004925881a70024a8140cf80125b1a066c0092d0d032e004911c8193002488f40c78012456a05dc00907cd02d6004937a8167002411e40b180121be2055d5b9032902663498e9b1efa0a140aa87e51ae5007600e80e32301025621384eb2ab5023e2d08004803700245464005800a066400d40059682023c00d95970036023ca3e8bb303662ee400287310d0a025417382e91d6e09245cc8bb116521564485816d1716216c32e8098812b006c5d981b317721cc45729544811f2ecc0218095011e1cc40ba8b988153194c0b640a7814e23d204ac09517622e642a28ba48137159c0b64095812a2ca204cc02517690256004801b0eee06f4002409187de1b62047c01b177206cc5d9407786f2051201cc3772871006e5d9801b002e00e41248bb700360014535800717722edc398815d11962d049b68b8a80732d040ce8bb6803700e45d940118a0205b2002c01b176e0044a3e800480230044021405587ee05b200dc01b02ba001c5dc8911119a232c39886fd04761a1402a80572766323a00dc01b16ce152465840578e621bf446588c911a622c4854883b07521d5a008c0110ac62e62008c01b011e32ec03b801b011e30840a1805717ba06ac0b68005002256e465e824d102d023e047868500ae0014008801b0e32593c7ee814d0c960ebc419889d1026182cb798b40811f06ac0a88057002205b400285dd129a192c0b391a9180501de02b8011159606ac0a8816d000a56e4587801b15d62b5c34c87911619015e0d5816d000a0044adc81510036015c5868aeb161e1a1437f870f0d3201dc571837919e501de0088057000a06ac0b681512b722c3c586864d0eee1cc401d8afb004a2bf202bc01b000a06ac0b695b902a2015c6108c5b0e1e1a648fe95bd06ee30641b58719226206bc07a4057803600140d5816d0eee05442ee807702ce015c65d80b30d0e323c01d8d1c80af06ac03b81430e06054439880571dae00f464740778d0a002400281430eee2e642af94c302fa048c5ab401183560544398801b211a2c4465f8c5d02863b5c6488d6f00221a1401ed2010c6a5c3a008cd6f18ba2c440d581510e6230142ff8d3a800b2ec400d800516ce151465840059762004401e8ad718323134002854d02a100f60088bb1007a01dc0a8854d174901de64793e91a9d00f63818685007a06cc0d08c9303362d5a01ec6850e0600f43988751033608ec648403d9772054428286570aca324438e868511821cd497a88772401004655c800900222ee4398801b060a00f403b89c517ba3df41bb839926862aa48538cbb003e00cc5728d3d11d64eec65e407d8e1e31c203bc011007a2ca40048e9b06d62ee439883051efa4d0c142869306ee0e641d692b923fa429c07b801f006634f46b6403d97721cc400d803d1842044c3808c40807b006c3988703007a32ec037c7310225015e00d8cba807b006c0a58b6a80232ec4008803d0ea2054402b854d1759015e3a881510a0a0e6c00d94d50b56178444c883b075e1a7c0a6403d80362daa008c03d0d3e00f43a88151003600442b28c0080231d440a880110aca32e2008c15d0022234a01ec15d119a232c37e8bb90e6200f402acae51e22300a01ec15d11962ee4398803d11a60c1411d868300362b941cf8cba807b2b94586403b8012048a00dc0630076006c62c403ba2a200e65db815d1196009c57c8bb8803745445db8cff191e0bfc0b0400b8c0600c4144830b018e0c94a7140098e86002c02a925d0e8a00f43a391ab0072134400d80090e0a18dc08b833704f2005c5b08215146500e601c803b0036002c3a287470e761c143a1846d08c65434b4d8e7d1bd25cd43e940398016060c00586e7003600ec01c84650dca1c14004874308da19843249191007a1d143a3925d09a20ae400b8b610646034a01cc03b0036002c00487450e8e1cec382874300ae46ac01c811b08c649c413c950d002e5a6c3e98e0b019e0854b9040398036002438280390e8a1d1c00580572356497400d80090e861b9c37286412be646440ed8337064637f415c80ce80af060c005403d8076006c00580090e0a11ac22f84692a1a00e6b4d8e931c8e1aec746401b801600e4919803d003600e43828055146618dc38282150685015601c818b001500f600d80390016062c00580090e8e1c143a1925d23560ae40fa403b80721094005401b8072002c08b818b011e002c01c8117031648cc00d8007001600243a287470e0a1d0c13c925d23720d0c06e8b6126fa0a1a00dc01b0072002c0c5869719fe470c468879304fa517427f81e71521006e34b85ab007600243a387430072002c919811703e2006c158818b007a1ecc04a403d800e296c2b18bfa807733fc64d4039801600e472a803b02da00f4224843d1c9a5b4c727403d80761c149e6403b80723954005803b1cba11942358e4f1c9a032c0218efb24ba36ca01dc0091c7200e43608e548073)))) (q (q (ReplayFast.packedGroup 6 0x1b60368100830b013c15541838d220cf20c0c00318d905be1c7816e82ff1bfc773417dae0e2f52091d44f02450356342971c80ef01dc06a417797562c9c5d48209167d05d637994c482e32d0c5ac947114c905ae13d816c800f001c58a4167800e2ffa04bc007012d0586003830882bf001c5e4415d800e08720acc0072a71055e003916482ab001c64b4151800e4dd20a6c0072a41051600395368283001c6994135800e3232098c0071a2104b60038ac08247001c624411d800e2efa089c007179504460038968820b001c5fc40ff800e2f8207bc0071ac903a60038d7c81cb001c6a640df800e31e206dc00717b103560038ae681a7001c5af40cd800e2c62064c007172503160038bac8177001c59840b5800e2d22053c00716e5027e0038b0a813b001c5d0405f8f1a236489d881d00bd02360a394c281130d6ca694057860a02c2023c99524b6027201cc0b1277e0e0c1f5836b07060a1406940078072001c67b40398072001c5a28abd008e015c0318b5a80af05744658813000e015a023c039000e2af45a2815d1196204c0238b5b00af58645ce4047800e2eec5b780470b4a1c8400b869506d603545e3815d2766015a023c039000e2d1467f80db049230240b8403982ba233467f80070e421bf401c8b45008e2dbc00b8089171e34040028347178e3e8c3198b5a81130574469883b1196207c409800700be02fc5ad93a122aa3df2023c0390ef6006c0348b608073001c5dd4027816a043a003ccff0072320401c80070d0a1cc40ae951b1195001e0038047011200e40ae88d31076232c67f809f0d0a31ec04683052a36009c0a08736808f009c044803902ba232c67f8007013e018c342804718f61cc405382490176006c5708367182502ee01c809f0112018c67f815d1196011c63a40a7813e0392023c063004e1a4c44e855b059a2d641248047019102360038cae81131cd40464039814e027c01c8c730d0a0574465936b186500e60038d130112343c0138f7d007258ba053c0bb018a0c140138e9b0d0a001c0ae88cb10fe227467f869300c64d0c0538633031e008c124800508f6261430540c58d0a001c0ae88cb0dfa321c45840bb813e036c1248cff0e6e057446586fd2521027e003815d1196027c12480bb1a822b9205dc0270d2a02ce14280630039027e0ae88cb19fe1cdc57240758d76413a034c3710b5203da013c34d0d0a009c0ae88cb0dfa018c9f18b1c80cb1654002402780ca0d340ae8cff11963ae40138b4a80cb1cc4a58815c80a702cc12c402f8a8e05b2011c19f050a0f0c1c1867d00ca17ecb31401d86d654bc3b6400d8d2a16940644003804637b4a6a85e921be38c48cd833f00861a5c00e800d0c964544001809f0d2e0fbc1a3802f0d5217ca017d43f245a0014399802f106e1e3458d8b2d269e2aaa017cb6f166e2ac458f81431d3d008e86f8e31003a0cfc7c6908b001a454400183470e2a0ddc18f83a10736008ca4985c905e6010c4b1802f00ea4fe4a3f80cc805f50fc9168347000a1ccc9008b1e8047008c3b2812d1c62000c8a891b1001a13bc34b864b013e047ca3640238eca000c8a8801d21be38c419f83770c960d1c00287330eee52e48b58bef0b4e48b407492010a52044a00ed47d003a38c486f8777018a169401780730be2041405d803300460c5c0ac8ded265a18a4034402f818a38c438a87770a1e144c0299299224a00bc6184053803a000c8a880c50a260bdc287816d04520034718866300a630c2062d0df018a1a5c6f69493003a0d1c18b80bb21ea01ca05dc71501760412062d47d003a0034718864b21be454400183470222169c02182f32116027c61385c9023a01cc86681050426008ca6780df01fe03140d8411d868e00140018e310c962fbc91684ff044104460018bef1c62192c1a380050e6648b49f9811082272d9c05e951d16de093c5b24111a8fa0074718864b22a2000c1a380050e6601cc866908b0262055c05e8eef164650645b2409f926e24ec4a291cb12c1014e04f893700a60444089828f0886406a089c4432081044622780538222014c14784351da10446762828f1d9d014e21a8ec6803b437c0c58117003a0fc2006c2570007003400185e90bda4f9c613400d80a6000c7188a83020a0034a4940bd817a5c8a082c7770539014e02980730006018412c83470e2a048a039cfd508e205b2029c003068e1c54029812304b1000e001811d000606448a882f880071c546218073055e01140018c2b068e172c0e24003822e000a074cba9156e2e245cb8255167d000e00185151c62437c08886630eee041418b864680071a4c62180e90be601cc10c800321be044402282af0e2a1ddc06a8135028a19d40a68471022644e418d94cf008623fc5c4854b170d05360b6909d1fa9051603980450eee437c38a8ded062e044ca09411180e6242c34a851321ca0864001407380e61d243a682b10b4e169462181452116044407f85c929262e5409640ff81fe299cac841458e2a04542f19369292613bca364135ab7205b4718834705163f52098d15114c101ce3bb800900e502ae5d58ba9171200945cb4073a8fa310c3bb9151248204541f84003a11645443bb804524d21c541a38e31026205b40b2869f266a17740559367000648fc8f94003851a3e341f781570086000c05e8072808b) (ReplayFast.packedGroup 6 0x49ba045c09f0116027476f408b813e026c05080010146022c80a40a3813e10b407592348143001c863885a8117001c4ca8f6d21be394c72b808b023235d482690810d720942045c09f2622022a04fd06d035a198c83f409d836245a4831409b812a010a04bc1ab01362e6a04ac097012a3b7c56c817b1f51025e04a8edf02f23f3204ac00702e644c402f80072b1646ac92e8223295259a48be910903de438432e8630812344c4003408f97462ebc04785451781023e00380d7175e152c5d1407783e2001c02f8ca116ee000c10f81a101c60664a40403d972e00f4003947d1736068c003947d17360cfc7868b9d173e437c4518ba2807b2e5c01e9287008500f60218b97034a001c02f8b3d00061ddc38c964f2b7200f45c385a522d6143c2d592412702061408b8b9d17462e7c0488072807b017c0a18b670e061a1ca6187db037e02945d18b53164a1cc401e407180be0ddc5b38f7d15b501a634289fe80c71c3c3888baa80bf4544003403b826e2d0a01cc04124d900ce2a08baa8053068c9094027861a042a00bc7cb001b03e48a9400b91861e3445088710535001e05a80070016018c069400b801604b406a873505fe5c4404e400b800e002c006877500d1002e05f800b000e0714a18400b82aa03540b04007814e005c01380b500660354005869302aa001c066815100ed001e05a80d5004e002c0aa809d000e052438188df10e61ce440d97112c321b8407480de800f02d438180d5004e002c0aa8739103602740a488df10e61f84a2d800707de5c746978054800f206c0058033000e15140144027804e00cc0964027816a027406a8149020e1f6ca6183ef0072546c419971d0296009c03880d2804f036c01381668073052400686910e6606640478d17099d009e0068027002d00ce019800d022602fc06980b50072029c1bc860e80730324019c0171b0600e406a8033016900e605f80d280671cd402f4029826a027c0a080f7244e2da2013c00b0ee600ea003c0070469003600685dd02ae009c39a81630a06360c4588893216a4fd400685dd02c600e4006850302ae360c0148c67028100a604a80270e6a360c0ab800d006600e4281871d2e3a00a439e85c50c1d02565b380270e6a360c0ab800d0f1a44ec01991bd00725c74014824d0d2603fa01cc00d00722d9c2a28b688073009c01982ff02ae1cd401c8097229100e600680270e6a360c01c85ab01a100e60ab80e1001a140c013803305fe1cd46c187391076230c431871d0072452409f8095031e001423d93390146076c3a085c50755025601387351b06055c006878d227600cc8de824911b2207446187930e3a0d3c54c83770b8a09cc3b7869722361b1c08282e7242100e60ab80e1001a140c01380330bba1cd46c188d9103a1e3489d88c30f261c748de82490072063c1a78a9906ee1714139876f0d2e446c36382e72422059a01cc735000a11ec03388b48067048c006c11d001a1a4c3b9812b00661c6c35086470bf6505496d81751896033a019c0b5004e057c095815705fe1cd406287130a523ca4b8e400d802e0474b5f800c804f009c05080d280531ccc1fc80d9116a4b740af40278d3e034a00fc5771fdd00766ad82372421006e04a85168017002c9d0828506d654bc8e8400b860a4d0c142836b2a5e53a47be869301de006c005801f015e5a24751809914aa065437980652d620992005c01b00160c149a1828506d654bc34980ef003a04ec099802703824bfa00ec30526860a141b5952f29d21a4c0778e9707864bfc060802680170c149a1828506d654bc34980ef0036002c00f80330312007406180eb0051007634980ef001600cc18293430276007c08781891efa063c1bb828506d654bca74801b016e3a8c243867d09de13e400e85a5029a05142bd888311e23584072401d8d2603bc087924f081a46d4330948a80170a1400d836b003a002c2459382803b0c141428f7d06421a4c01c8e9700b200720aecf6d1fe606dc7d44131826241b40acc1a71db904c6056816d1dbd03a61c6971c81c3169ca1840d987f2071a05fc01b0143018c00b402980524ada011c6f30dea2f940ce401b8d3e008c00d8f7d072e0a948e893a08047008c0b7818706da0a145e780f306c602840ca83890ef9008ea44811d2e3a02fc01180e50e621bfcaa04023831e03949a0847b0d26018c01140bf831e039405f83050b5e04c49d2888311e2057438f85fb007102fe1428693017e16a4070940d0efa03640be40e581d203942a280f6822306f483a40bb81f603ac078857c801b02ec006815f2e3a071405a8159102d02eeb8e81572d3602ec0af85f5038a0324088812b013a149c52f411182220a3437f815f074e044c398816881770714b8e815f0bea055cb4d971d01760c5405a41c5842a454404bc097025906f683e85771fe506e6325894d2d3505160a280e90b5a03da03fc43100fd01ee218807a810310c404041b5886210620d9c431082d05b6221816c8363113c0b641af88a605b20d6c44102d906ae2b0816c835311340b641a788aa05b20d2c55502d9068e2a6816c834315d42ed419f8aea14ca002c599000906762cd8004833716740024199891a00120cac48f0009064e2c680048323173c002418d8b0600120c5c58f000906260d48004830f068c002416f8b460012080ccb502dd)) (q (ReplayFast.packedGroup 6 0x64023802b0d760102036c38501a61762020d04b181e413a015c0150a76006c825888b003213a4929401b800e011400a853b175603dc00d888b0031006e022804709fe42c4357801b0002039c98e82bf0c3e11b42338ee520d204240478c0900da1b0a00dd3d5279600fc908805c802b001c8248015003242c454f801b20d6007e08f8c1a8037011402390b10d5e41cc0158047277241bc022804121621abc83982c3225211b4233801f22563b748308109003616d42d98d1a808b01fc04f4041971a42c402386af20e60b0c00f802b8d7241c200fc4df153e11b4233912b1dba4184084849d1ed2045400d81e31fde070c042401b8082075c3cb80dd02e601ea00ad049000e011c08686c10d7641c4839807f025e35d4095800120de13642ef8b8d015e006c00a906a803719d4b7f903d20ba07a4162401588f6126c24b8f6920c24c3c0e1801f02de41ac24d84971ed241849e880b9038606741f0840e800f001c00d8517003206bc00a90d5000e006c28b8019035e0054056802b20c2411c99686bb0259006e0038995008e006c0498097015a011479080188127440c6684045932a02b404981ad0032419c83290470236465c29d851f01ee13a402292f6812f001c00d9061005606a400c801521c601447d3811d2c15006e08b8956800f001c00d8019025205aa00dd6a70a2e048c25484bf023a025c5d580a90cc641e47b790710f023b8a003c09500ba1cfc39e809f000e18a400d80190242069c6374007812a0174091929b000d046629d80f6800f011c087801927324b8409187410e7a023c08c84bf057204dc0b68ee1000e3b4a09bd049000e41ba08cc1530a2e0062070c11924b6265407041358cfa1a0439e86ed00b9034e0fd80d2800f03dc2d88006825f011c9ea835705c200fc12180130e7a0172096c02b20d104ae006935e8253049c056804f02b1049e01581a71db5048e0918edd03624182091c09302da3b6a090c019034e3b4a08ec02f03462e6a089c03f00c100b6018802d00423a5c144867a822306ac029410f834e02b476e410b980e05c2083cb8f049a2c8a082c55d0a962e9a02fc00316a615745ac400780be5132001c003000d040e09c800681ff048400340f980be457207bc05f2425022602f808881df017c8e440e987da001a072c05f0279012602f804881c704bc00340e180be35c206fc05f1d29037602f958281b7017c90440d99afe001a06bc05f23a5035602f937e81a718c400340d180be29aa067c05f227903360c080068193017ca8e40c580be59b2061c05f2cc50306b388006817f017c8be40b780be557205ac05f2b0102be02f8b6c814f45ac00340a5a9aa001a051c05f24c502866f68006813f43bc003409d8e4a001a04dc777000d025638b80068117017c5b7408780be2d9a042c05f0449020e02f82228103017c59b407f8cba001a034c05f05e50186396800680bb1cac003405b80be2c7a02cc33f000d00f67188006806f25340034029805200dc01e868515fd00de014803717361a1400385a70eee1a240798bf68053001c01b8b9b00521c64003877700a6169c78d87030e624f6402f80530d9203cc8e44053807a2ad201bc019000e0cfc0218551172d00a60148037009b15742a88c3e8097017c5b44037800e006419f8a368053001c00c8b43067e28dc01481ab167900a6003877702ca06e49168b4500d22d1a00cc09109c2001c34280290e321cac3a0873d0122437c04780370cba192c00c8e531cae27fc5a38bbd048a3bb49f8804b009a231c0004037800e025401b4019800e00a4786800721be001c0148a832892006402d81f31e321c6402c907d255a0cbc180818b00a5016602f802900b241fc541809500ba14ec836845d08ca10bc8318edf01fa134c90480412796413400082010b76023a02ec0070032016c0f994491e3209240c78bab000e017c5b48719011e138459f88c5196e0c145aa405b800e1c6404d87f900a6096411b900880b3001c04a864b006f216c0214019800e026c42d800700be00a486f8f0d1ca6192c01b901500320bcc06e951d209a42b434282e913fe2cba00cc00700be00a486f8f0d003240fc9ea827f009a420445c867526be0a148ae811123aa066a026c00700be40fc13f802921be023c7868699050a2dc45ae83792ba2417a00cc007051a00dc0148f0d0032000401f872b0e7a1d04025c05f04d500fe38c80068033001c014809b21be023c01b9015045e3fcc04a806b252e1e5c3f1803f1dbe0214235846500b6418c836804d07a2094c4df8019283a47da01fc03f00fd00de014809527ce2a0ca24825700b200dc11c8237207e00040258edf252e1e5c040926f02123db4154904c8097017c003802927ce51245418059006e08dc000806b047240fc115825706260a3404d90df1fe60214235846520c641b41e8805b0096073c0f087fb109609d48b8905f20fa5814a3e800c8097012c8d58fa880b704a40938fcd010e3ea202cc02901363fcc041806100b2017476f90631eda05747d4810318f9011e86f80068053001c02f808b0e2e1cac39e874100b626540238fcb000e017c045805b0e2e1cac39e8741008e405488682f328e200a48264047808e095a02dc007011643bc76f816d20da18bc00081b120c618e48408613012a4984907901500b651047b691830f2e) (q (ReplayFast.packedGroup 6 0x7600e8731003d0076003864b003a2cf45a2817f22162d1c03f8054803f0014047401d800e192c00e801700862a1403f801f028e09a4270401d800e0054004801c803f2e740bf8b9e803b005c02180bd03aa1a0c604811100ee029a003c017000e010a00dc08f194e0202003c037020a001c01b8b9a800f1774003400d801a006c5ac400da986003200dd1bf22761c0c0a796bc80331a4c059400181fe000200bc0590001005604e8000802706ac021400f82de03ca003d2870aba2e5a002c00100b2010c0028003009a2d0a002c005000e003c06c805f00263024a614013800e017c39a8703000600ec0a38b870d0e140c074400f801e051c003805f287e530a007c087000e1c0c01e864b00be03bc59287350d12040a003c001000e016401f83050736038c05083390ce6099a006c55d16a5001e000803d00b20c7405083572546000401f803d063a02841ab80c7014a00140668fb7048608fc01a8031000601640cf81930322063433f874b016d001600080590006020a000c00102260014325803909fe0084a1f922d13fe01ea002c001000a025404f807f00ba01a40154005800e000401f805d00c21cf439f800508ca11745748bef001a108427b803f00ba1cf4b33873f001e019437980ba801f48b4000803f00c2192c02e873d00421cc469080bb27aa1bd4198837729b605da006c03f00e50016000809100d20064002800f001a413c00080f70026151405a8eec801b0244023800d00d9004e0008257007e01743a080470122042ca3883051d9a405a007c00104ae01a42ef947120260464805400581fa000401f806100ba1cfc39e804700d20084031800f060a005400b8697025e13ec19883770036032c0588013011248b4002819f07c2131c5f78cf280370c1401f8061025e0cc41bb833509f603ec078864b00ba1d0439f873d00421cc437986730c0201941b2818f02665a240138c3b2b4602aa00bc30501fa00fc02e87410e7e1cf40488047005a09c419884fd0cf204d41978089004500560488040801f03f401f805d0e7a02440008069001e091c0c1847b002d003e02380f9007e017439e8061000204bc27a91d504da03d2000c0210e62003c01f809100020174030864b000e0114031801d01f6134c06d801b0d2e13bc27c84fb0032007c00b801507ae00cc3aa8e59209e23ac47682bf113a012c29c804f01460cc417e88b30c3608cc03c81b4809f4efc7e986030125012e08682bf07ae018c035804b175606cc30d884b10a2468442b916f03a643a4240848525f60dec306849919d23552019c53b1115007e00d801d09ea13bc07d80eb01220a54042401b807e017400e8061000e011439f873d00a216ac00d8509003200cc574804f2719006e02885ab003a036c048800f0002015c00b801b08f6414c00f84fc80af00740038421008a00fc02e873d001e011c69080bb050a03e41364051803a036c02884eb09ee006403a908480a30074075804700a203e402b80992109015e0038051008e007407c80eb00ae142404c938c80af007406d80eb0122003c000801f0032026403a4051807e017400e80db0e7a0244007826d0cf2010623d8487002d007601f8061000e015c020846100a2025c00e405780a2025c003803f00c211b4019801880a3001c02280470186026a019c007007e018423280450122003c00080af03824024065805700a2515c83780331f9d014623584650bbe2d0c5cd8b59015214d403380ad029e01447e3815a815341840549068815f024405f40ad9f563ebc7d380a98a76187c5d540978122003c0238d308083024401f800f008e010404d8097001a17641c281012979026e01f8007008a01743a0873d001e011c94288b923aa049204bc0970039024e1808258803b024401f8061000e1384342922d008a192c010801d01262eaa04bc03f000e0114039c05d0e7a011c0394041807e001c022805d0e7a011c0208073832e10ba020c091008e035c2ec8007008a030c03983ef000e011404880210e62138400e8fb917550076048803f00c2001c270922d008a192c0078001004200742d8854528ae2e7a00ec68501262ef2003c03f00ba024400e80068073025404f807f00ba026c01c801d81b603540208019024e4a3c087400f812e003c06b80db2359003e04b800f007e01743a0873d0039003e01f806101224f54007807f000d025e01f809100ba018439e874127da025c9ea807f0c5e001c06b80db018a24f40984097a7da0adc15a919101ae036c169893d27a650cc00c807f021d024e2fa8731116227fc9c888a909fe0fbc1a0841300e501ee3988b4717860914597404181b6038201cc095013e01fc02e802b8136001a010c047011d007e28b8045019e011c9dc8015002e44a41eb861f08f6007c29d8baa803f001c0228047277242c482786af210a008400086b9003e420c084846d1dc100869ea8134803f1ae430f9083036a11b423388531dc241943d08038802f011c0158017277242c454f801f20ed005e0238007008a0054015807b0042010468a812b002e41ea020d08520ee19ac3388675002500860238007008a0104010800d210a396483b866b0cea5bfc023803f0662017418387411ab62fbc07b80e50a7e1e52010c047004200341709084804301149ea8271004200c401f805d00c21cf409792ce80f7) (ReplayFast.packedGroup 4 0xf8005167a2d1400380031636000403f800880031d445a3800b06ee006c1b5800080171a643878685245a33ca004c02f167d000e0028003011e1cc40248689010248b4aa34003967a000c5a18545167d0016003801d002e0014004800b001a010ca1f800f03562e72007d5bf00aa03b2006c08f008648b4325807f287e003c12695bf165e15743878699001a51c2007c0c9165a46a45e1400b801200140478017008648b400e8007001e01fca92801d020e2fbc39880070c96051c0058699004a037c45e400f8012005c021922d03562fbc002808f0e62001c32580ef170e00449ab4009800a023c0048027001e014c5c380110052030428b400f802e004a006cbe3014d002e5e1800b17210026003802300fe00140478017008648b40048147173e01c403e4009804e00741248019000e008c002808f002e010c91680150c9600840078009001900863988053004202340058b50804f007412480190046005c02180d100a6152c0468b54804300840454023800a023c00b8043003a0924342808b173a00640a380219dae2d6a00ec005011e1cc400e80070c9600845928b3d03762e72010c08f0e62007400b80430042020402d81470d120752010c01d011e005c02180210a962c9a010c70100dd)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33635 : (runProg 6 (evenMask 217) (s33635,get4 s33635 0) p33635).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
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
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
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
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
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
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 54] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h44 h46 h56 h64 h80 h84 h90 h91 h106 h107 h114 h117 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u27 := (R u91 Z1341 91)
  have u108 := (R u44 Z2242 44)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s33635 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3528,Z7383,(R u1 Z3 1)⟩,⟨(R u80 Z787 80),(R Z4595 u107 107),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1737,Z5285,Z1737,Z1737⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6370,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z166 u20 20),Z3738,(R Z7762 u28 28),(R Z166 u20 20)⟩,⟨Z1054,(R (R Z4859 u106 106) u107 107),Z1054,Z1054⟩,⟨(R Z1894 u53 53),(R Z5544 u106 106),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6653,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z334,Z3983,Z334,Z334⟩,⟨(R u57 Z1244 57),(R Z5016 u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u56 Z2042 56),(R Z5696 u114 114),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6885,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z575,(R Z4218 u107 107),Z575,Z575⟩,⟨Z1577,(R (R (R Z5132 u20 20) u84 84) u114 114),Z1577,Z1577⟩,⟨Z2321,(R Z5862 u114 114),Z2321,Z2321⟩,⟨Z3318,Z7024,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3593,(R Z7578 u28 28),(R u65 Z22 65)⟩,⟨(R u80 Z806 80),(R Z4691 u114 114),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1792,(R Z5344 u90 90),Z1792,Z1792⟩,⟨Z2634,Z6438,Z2634,Z2634⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3780,Z7852,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1103,Z4888,Z1103,Z1103⟩,⟨Z1943,(R Z5592 u114 114),Z1943,Z1943⟩,⟨(R u117 Z2862 117),Z6725,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z370 71),Z4079,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 Z1374 91),(R (R Z5061 u20 20) u84 84),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2082 u120 120),Z5736,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3071,Z6906,Z3071,Z3071⟩⟩,⟨⟨Z632,(R Z4307 u90 90),Z632,Z632⟩,⟨(R u91 Z1597 91),(R (R (R Z5155 u20 20) u84 84) u106 106),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u126 Z2382 126),Z6018,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3359,Z7121,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3633,Z7660,(R u1 Z39 1)⟩,⟨(R u65 Z851 65),(R (R (R Z4758 u20 20) u84 84) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u44 Z1826 44),(R (R Z5374 u90 90) u106 106),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2661,Z6510,Z2661,Z2661⟩⟩,⟨⟨Z294,Z3832,Z294,Z294⟩,⟨(R u7 Z1137 7),(R (R Z4919 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1966,(R Z5638 u114 114),Z1966,Z1966⟩,⟨(R u56 Z2897 56),Z6794,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z446,(R (R Z4138 u20 20) u84 84),Z446,Z446⟩,⟨Z1439,(R (R (R Z5080 u20 20) u84 84) u90 90),Z1439,Z1439⟩,⟨(R u44 Z2198 44),(R Z5772 u106 106),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u126 Z3203 126),Z6931,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u80 Z679 80),(R Z4435 u107 107),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u80 Z1644 80),(R (R Z5177 u20 20) u84 84),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2426,Z6102,Z2426,Z2426⟩,⟨Z3420,Z7203,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3674,(R Z7741 u28 28),(R u65 Z71 65)⟩,⟨(R (R Z938 u20 20) u27 27),(R Z4797 u90 90),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1850,(R (R Z5407 u90 90) u114 114),Z1850,Z1850⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z6570,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z317 7),Z3877,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1174 71),Z4968,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1993 7),(R Z5672 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2947 57),(R Z6845 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z500,(R (R (R Z4168 u20 20) u84 84) u114 114),Z500,Z500⟩,⟨(R Z1496 u125 125),(R (R Z5114 u20 20) u84 84),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u44 Z2257 44),(R Z5809 u107 107),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3254,Z6981,Z3254,Z3254⟩⟩,⟨⟨(R u7 Z719 7),Z4551,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1694 65),Z5245,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6202,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3458,(R Z7322 u28 28),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3534,Z7510,(R u1 Z7 1)⟩,⟨(R u80 Z794 80),(R Z4616 u107 107),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R Z1760 u106 106),Z5296,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2581,Z6390,Z2581,Z2581⟩⟩,⟨⟨Z189,Z3752,Z7769,Z189⟩,⟨(R u117 Z1067 117),(R Z4863 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1902,(R Z5552 u107 107),Z1902,Z1902⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6670,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u7 Z340 7),Z4002,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5024 u107 107),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2057,(R Z5709 u106 106),Z2057,Z2057⟩,⟨(R u57 Z3019 57),Z6890,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u80 Z584 80),Z4247,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1581,(R (R (R Z5139 u20 20) u84 84) u107 107),Z1581,Z1581⟩,⟨Z2328,Z5958,Z2328,Z2328⟩,⟨Z3323,Z7039,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3606,(R Z7591 u28 28),(R u65 Z27 65)⟩,⟨(R u80 Z810 80),Z4738,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1814,(R Z5355 u90 90),Z1814,Z1814⟩,⟨Z2645,(R Z6454 u28 28),Z2645,Z2645⟩⟩,⟨⟨Z269,Z3786,Z269,Z269⟩,⟨Z1114,Z4903,Z1114,Z1114⟩,⟨Z1951,(R (R Z5611 u106 106) u114 114),Z1951,Z1951⟩,⟨(R u117 Z2866 117),Z6737,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4091,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1378 91),(R (R Z5065 u20 20) u84 84),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u57 Z2095 57),Z5752,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3119,Z6912,Z3119,Z3119⟩⟩,⟨⟨Z644,Z4379,Z644,Z644⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R (R Z5159 u20 20) u84 84) u107 107) u114 114),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2394 126),Z6030,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3376,(R Z7132 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3642,(R Z7690 u28 28),(R u1 Z43 1)⟩,⟨Z864,(R (R (R Z4762 u20 20) u84 84) u114 114),Z864,Z864⟩,⟨Z1830,(R (R Z5380 u90 90) u106 106),Z1830,Z1830⟩,⟨Z2665,Z6527,Z2665,Z2665⟩⟩,⟨⟨Z298,Z3858,Z298,Z298⟩,⟨(R u7 Z1145 7),(R Z4927 u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1972,Z5655,Z1972,Z1972⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z6808 u28 28),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨Z459,(R (R Z4144 u20 20) u84 84),Z459,Z459⟩,⟨Z1461,(R (R (R Z5086 u20 20) u84 84) u90 90),Z1461,Z1461⟩,⟨(R u44 Z2245 44),(R (R Z5778 u106 106) u114 114),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u126 Z3207 126),(R Z6961 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z683,(R Z4447 u114 114),Z683,Z683⟩,⟨(R u80 Z1651 80),(R (R Z5185 u20 20) u84 84),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2435,(R Z6130 u28 28),Z2435,Z2435⟩,⟨Z3427,(R Z7238 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3689,(R Z7747 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z943 u27 27),Z4827,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1857,(R Z5523 u107 107),Z1857,Z1857⟩,⟨(R u117 Z2746 117),Z6602,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u71 Z321 71),Z3881,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u56 Z1197 56),(R Z4981 u106 106),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u71 Z2007 71),(R Z5678 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2952 121),Z6857,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z518 u27 27),(R (R Z4181 u20 20) u84 84),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u126 Z1530 126),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u44 Z2261 44),Z5818,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R Z3259 u125 125),(R Z6994 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4559 u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1701 65),(R Z5252 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u80 Z2489 80),Z6226,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3495,Z7338,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3563,Z7520,(R u1 Z14 1)⟩,⟨(R u80 Z798 80),Z4643,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R (R Z1764 u106 106) u114 114),Z5312,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2586,Z6406,Z2586,Z2586⟩⟩,⟨⟨Z194,Z3757,Z7801,Z194⟩,⟨Z1079,(R (R Z4870 u107 107) u114 114),Z1079,Z1079⟩,⟨(R u117 Z1914 117),Z5564,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6702,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4022,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5034,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2069,(R Z5715 u106 106),Z2069,Z2069⟩,⟨(R u57 Z3030 57),Z6894,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z609,(R Z4267 u90 90),Z609,Z609⟩,⟨(R u91 Z1586 91),(R (R Z5143 u20 20) u84 84),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2336,Z5978,Z2336,Z2336⟩,⟨Z3333,Z7048,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3613,(R Z7596 u28 28),(R u65 Z31 65)⟩,⟨(R u1 Z823 1),Z4746,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1818,(R Z5361 u90 90),Z1818,Z1818⟩,⟨Z2651,Z6471,Z2651,Z2651⟩⟩,⟨⟨Z286,Z3800,Z286,Z286⟩,⟨Z1124,(R (R Z4908 u20 20) u84 84),Z1124,Z1124⟩,⟨Z1955,(R Z5617 u107 107),Z1955,Z1955⟩,⟨(R u56 Z2879 56),Z6742,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u65 Z422 65),Z4119,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1389 91),(R (R Z5071 u20 20) u84 84),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u121 Z2128 121),(R (R Z5756 u106 106) u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6920,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z650,Z4391,Z650,Z650⟩,⟨Z1634,(R (R Z5165 u20 20) u84 84),Z1634,Z1634⟩,⟨Z2407,Z6058,Z2407,Z2407⟩,⟨Z3385,Z7145,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3649,(R Z7695 u28 28),(R u65 Z63 65)⟩,⟨(R Z885 u20 20),(R Z4768 u90 90),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1834,(R (R (R Z5384 u90 90) u107 107) u114 114),Z1834,Z1834⟩,⟨(R u56 Z2671 56),(R Z6546 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u7 Z305 7),Z3862,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1158 71),(R Z4940 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1976,Z5661,Z1976,Z1976⟩,⟨(R u57 Z2939 57),Z6822,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z477,(R (R (R Z4152 u20 20) u84 84) u106 106),Z477,Z477⟩,⟨(R Z1471 u30 30),(R (R Z5104 u20 20) u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u44 Z2249 44),(R Z5791 u107 107),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3211,Z6970,Z3211,Z3211⟩⟩,⟨⟨(R u80 Z689 80),Z4486,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u1 Z1663 1),(R Z5206 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2448 u107 107),Z6150,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3443,(R Z7255 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3710,(R Z7752 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z966 u84 84),Z4836,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1866 u108 108),Z5530,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u117 Z2757 117),Z6626,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z326 71),Z3885,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1229 u84 84),(R Z4993 u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u71 Z2016 71),Z5682,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2957 121),Z6863,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z541 u107 107),(R (R Z4186 u20 20) u84 84),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u126 Z1542 126),(R (R Z5122 u20 20) u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u44 Z2267 44),(R Z5827 u114 114),(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨(R u126 Z3291 126),(R Z7000 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z4567 u106 106) u114 114),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1718,Z5267,Z1718,Z1718⟩,⟨(R Z2501 u108 108),Z6271,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3503,(R Z7356 u28 28),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3569,(R Z7529 u28 28),(R u1 Z18 1)⟩,⟨(R u80 Z802 80),Z4667,(R u80 Z802 80),(R u80 Z802 80)⟩,⟨Z1788,(R Z5332 u90 90),Z1788,Z1788⟩,⟨Z2623,Z6418,Z2623,Z2623⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3764,Z7817,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1095,Z4876,Z1095,Z1095⟩,⟨Z1927,Z5587,Z1927,Z1927⟩,⟨(R u56 Z2830 56),Z6719,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4058 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u91 Z1369 91),Z5056,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2078,(R Z5723 u107 107),Z2078,Z2078⟩,⟨(R u121 (R u91 Z3048 91) 121),Z6899,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z625,(R (R Z4279 u90 90) u107 107),Z625,Z625⟩,⟨(R u91 Z1591 91),(R (R (R Z5149 u20 20) u84 84) u106 106),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2345 u125 125),Z5998,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3352,Z7096,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3618,Z7630,Z35⟩,⟨(R u65 Z843 65),(R (R Z4754 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1822,(R Z5366 u90 90),Z1822,Z1822⟩,⟨Z2657,(R Z6494 u28 28),Z2657,Z2657⟩⟩,⟨⟨Z290,Z3826,Z290,Z290⟩,⟨Z1128,(R (R Z4913 u20 20) u84 84),Z1128,Z1128⟩,⟨Z1960,Z5625,Z1960,Z1960⟩,⟨(R u56 Z2885 56),Z6756,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4127 u20 20) u84 84) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1393 91),(R (R (R Z5076 u20 20) u84 84) u90 90),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 Z2191 44),(R Z5763 u106 106),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6925,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4427,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u80 Z1640 80),(R (R Z5171 u20 20) u84 84),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2415,Z6079,Z2415,Z2415⟩,⟨Z3412,Z7155,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3665,Z7715,(R u65 Z67 65)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z4782,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u44 Z1838 44),(R (R Z5391 u90 90) u114 114),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u56 Z2683 56),(R Z6557 u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u7 Z309 7),Z3873,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1167 71),(R (R Z4946 u90 90) u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1986 7),(R (R Z5666 u106 106) u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2943 57),Z6836,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z4162 u20 20) u84 84),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1485,(R (R Z5108 u20 20) u84 84),Z1485,Z1485⟩,⟨(R u44 Z2253 44),(R Z5800 u107 107),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R Z3234 u64 64),Z6975,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u80 Z693 80),Z4527,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u1 Z1674 1),Z5233,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2452 u107 107),Z6166,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3452,Z7273,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3729,(R Z7757 u28 28),(R Z162 u20 20)⟩,⟨(R Z1047 u53 53),Z4842,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R Z1870 u108 108),Z5540,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R u117 Z2766 117) u125 125),Z6641,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),Z3975,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5002 u106 106),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u71 Z2022 71),Z5688,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6869,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u44 Z555 44),Z4203,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1557,(R (R (R Z5128 u20 20) u84 84) u106 106),Z1557,Z1557⟩,⟨(R Z2316 u46 46),(R Z5842 u114 114),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u126 Z3303 126),Z7016,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4584 u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1729,(R Z5275 u106 106),Z1729,Z1729⟩,⟨(R u57 Z2522 57),Z6358,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3519,(R Z7361 u28 28),Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3530,Z7390,(R u1 Z4 1)⟩,⟨(R u80 Z788 80),(R Z4596 u107 107),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1738,(R Z5286 u114 114),Z1738,Z1738⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6374,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z182,Z3739,(R Z7766 u28 28),Z182⟩,⟨(R u117 Z1056 117),(R Z4860 u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1895 u53 53),(R (R Z5545 u106 106) u114 114),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2772,Z6654,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z335 7),(R Z3986 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1245 57),(R Z5019 u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u56 Z2044 56),Z5700,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6887,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u80 Z577 80),Z4223,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R Z1578 u27 27),(R (R Z5133 u20 20) u84 84),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2322,Z5868,Z2322,Z2322⟩,⟨Z3319,Z7025,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3594,(R Z7588 u28 28),(R u65 Z23 65)⟩,⟨(R u80 Z807 80),Z4731,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1794,(R Z5352 u90 90),Z1794,Z1794⟩,⟨Z2635,Z6442,Z2635,Z2635⟩⟩,⟨⟨Z247,Z3782,Z247,Z247⟩,⟨Z1105,(R Z4889 u114 114),Z1105,Z1105⟩,⟨(R Z1945 u46 46),(R Z5602 u114 114),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2863 117),Z6726,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z387,(R Z4082 u106 106),Z387,Z387⟩,⟨(R u91 Z1375 91),(R (R Z5062 u20 20) u84 84),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2083,(R Z5741 u114 114),Z2083,Z2083⟩,⟨(R (R Z3093 u28 28) u64 64),Z6908,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z635,(R Z4311 u90 90),Z635,Z635⟩,⟨(R u91 Z1598 91),(R (R (R Z5156 u20 20) u84 84) u106 106),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u126 Z2384 126),Z6022,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3372,Z7123,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3635,Z7665,(R u1 Z40 1)⟩,⟨(R u65 Z853 65),(R (R (R Z4759 u20 20) u84 84) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u44 Z1827 44),(R (R Z5375 u90 90) u106 106),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2662,Z6514,Z2662,Z2662⟩⟩,⟨⟨Z295,Z3833,Z295,Z295⟩,⟨(R u7 Z1139 7),(R (R Z4920 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1968,(R Z5641 u114 114),Z1968,Z1968⟩,⟨(R (R u56 Z2899 56) u64 64),Z6795,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨Z452,(R (R Z4139 u20 20) u84 84),Z452,Z452⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R (R Z5081 u20 20) u84 84) u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2207,(R Z5773 u106 106),Z2207,Z2207⟩,⟨(R u126 Z3204 126),Z6947,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u80 Z680 80),Z4439,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u80 Z1646 80),(R (R (R Z5178 u20 20) u84 84) u114 114),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2427,Z6114,Z2427,Z2427⟩,⟨Z3422,Z7204,Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z87,Z3675,(R Z7743 u28 28),Z87⟩,⟨(R Z940 u20 20),(R Z4816 u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1851,(R Z5410 u90 90),Z1851,Z1851⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6574,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z318 71),Z3878,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1175 71),Z4971,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1995 7),(R Z5673 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2948 57),(R Z6846 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4170 u20 20) u84 84),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R Z1497 u125 125),(R (R Z5115 u20 20) u84 84),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u44 Z2258 44),(R Z5810 u107 107),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3255,(R Z6982 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4554 u106 106) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1695 65),Z5247,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2482,Z6206,Z2482,Z2482⟩,⟨Z3488,Z7326,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3545,(R Z7512 u28 28),(R u1 Z9 1)⟩,⟨(R u80 Z795 80),(R Z4619 u107 107),(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R Z1761 u114 114),(R Z5301 u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2582,Z6394,Z2582,Z2582⟩⟩,⟨⟨(R Z190 u84 84),Z3753,Z7774,(R Z190 u84 84)⟩,⟨Z1070,(R Z4866 u106 106),Z1070,Z1070⟩,⟨(R u117 Z1903 117),(R (R Z5553 u107 107) u114 114),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u62 Z2789 62),Z6677,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4010 u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1279 121),(R Z5027 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2058,(R Z5710 u106 106),Z2058,Z2058⟩,⟨(R u57 Z3020 57),(R Z6891 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u80 Z589 80),Z4251,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1582,(R (R Z5140 u20 20) u84 84),Z1582,Z1582⟩,⟨Z2330,Z5962,Z2330,Z2330⟩,⟨Z3326,(R Z7043 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3609,(R Z7592 u28 28),(R u65 Z28 65)⟩,⟨Z811,(R Z4741 u106 106),Z811,Z811⟩,⟨(R Z1815 u107 107),(R Z5356 u90 90),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2646,Z6462,Z2646,Z2646⟩⟩,⟨⟨Z270,Z3787,Z270,Z270⟩,⟨Z1116,(R (R Z4904 u20 20) u84 84),Z1116,Z1116⟩,⟨Z1952,(R Z5612 u106 106),Z1952,Z1952⟩,⟨Z2868,(R Z6738 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z415 65),Z4095,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1384 91),(R (R Z5066 u20 20) u84 84),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u57 Z2100 57),(R (R Z5753 u106 106) u107 107),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3120 u108 108),Z6914,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z646,(R Z4383 u106 106),Z646,Z646⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R Z5160 u20 20) u84 84) u107 107),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2401,Z6031,Z2401,Z2401⟩,⟨Z3380,(R Z7134 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3644,(R Z7691 u28 28),(R u1 Z44 1)⟩,⟨Z873,(R (R Z4763 u20 20) u84 84),Z873,Z873⟩,⟨Z1831,(R (R Z5381 u90 90) u106 106),Z1831,Z1831⟩,⟨Z2666,Z6530,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z302 7),Z3859,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1146 7),Z4929,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1973,Z5656,Z1973,Z1973⟩,⟨(R u57 Z2936 57),Z6811,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z462,(R (R Z4147 u20 20) u84 84),Z462,Z462⟩,⟨Z1464,(R (R (R Z5087 u20 20) u84 84) u90 90),Z1464,Z1464⟩,⟨(R u44 Z2246 44),(R Z5781 u106 106),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u126 Z3208 126),Z6964,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z684,Z4463,Z684,Z684⟩,⟨(R u80 Z1652 80),(R (R Z5192 u20 20) u84 84),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2437,Z6134,Z2437,Z2437⟩,⟨Z3428,(R Z7250 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3690,(R Z7748 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u91 Z954 91),(R Z4828 u106 106),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1860,Z5525,Z1860,Z1860⟩,⟨(R u117 Z2748 117),Z6610,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u71 Z322 71),Z3882,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1203 u20 20),Z4983,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2010 71),(R Z5679 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2953 121),Z6858,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z4182 u20 20) u84 84),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u126 Z1535 126),(R (R Z5119 u20 20) u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u44 Z2262 44),Z5821,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R Z3260 u125 125),(R Z6995 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4562 u106 106),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u65 Z1703 65),Z5253,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u80 Z2490 80),Z6245,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3498,(R Z7343 u28 28),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3564,(R Z7524 u28 28),(R u1 Z15 1)⟩,⟨(R u80 Z799 80),Z4647,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1765,(R Z5329 u90 90),Z1765,Z1765⟩,⟨Z2613,(R Z6409 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3759,Z7806,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,(R Z4871 u107 107),Z1082,Z1082⟩,⟨Z1919,Z5565,Z1919,Z1919⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6710,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4042,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1312 u28 28),(R Z5036 u114 114),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2071,(R Z5716 u106 106),Z2071,Z2071⟩,⟨(R u57 Z3032 57),Z6895,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z615,(R Z4271 u90 90),Z615,Z615⟩,⟨Z1588,(R (R Z5146 u20 20) u84 84),Z1588,Z1588⟩,⟨Z2339,Z5986,Z2339,Z2339⟩,⟨Z3335,Z7062,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3615,Z7605,(R u65 Z32 65)⟩,⟨(R u1 Z827 1),Z4749,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1819,(R (R Z5363 u90 90) u106 106),Z1819,Z1819⟩,⟨Z2652,Z6482,Z2652,Z2652⟩⟩,⟨⟨Z287,Z3818,Z287,Z287⟩,⟨Z1125,(R (R Z4909 u20 20) u84 84),Z1125,Z1125⟩,⟨Z1956,(R (R Z5619 u107 107) u114 114),Z1956,Z1956⟩,⟨(R u56 Z2881 56),Z6743,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4122 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1390 91),(R (R Z5072 u20 20) u84 84),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R Z5759 u106 106) u107 107),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6921,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z651,(R Z4399 u114 114),Z651,Z651⟩,⟨(R u80 Z1635 80),(R (R (R Z5166 u20 20) u84 84) u114 114),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2408,(R Z6062 u28 28),Z2408,Z2408⟩,⟨Z3386,Z7146,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3651,(R Z7696 u28 28),(R u65 Z64 65)⟩,⟨(R Z887 u20 20),Z4772,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u44 Z1835 44),(R (R Z5385 u90 90) u107 107),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u56 Z2672 56),(R Z6549 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u7 Z306 7),Z3864,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1161 71),(R Z4941 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1977,(R (R Z5663 u106 106) u107 107),Z1977,Z1977⟩,⟨(R u57 Z2940 57),(R Z6829 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z487 u90 90),(R (R (R Z4154 u20 20) u84 84) u107 107),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R Z1472 u30 30),(R (R (R Z5105 u20 20) u84 84) u106 106),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u44 Z2250 44),(R Z5794 u107 107),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3231,Z6971,Z3231,Z3231⟩⟩,⟨⟨(R u80 Z690 80),(R Z4515 u106 106),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R u1 Z1666 1),Z5224,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2449 u107 107),Z6158,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3445,Z7265,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3713,(R Z7753 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1023,(R Z4839 u106 106),Z1023,Z1023⟩,⟨Z1867,(R Z5532 u106 106),Z1867,Z1867⟩,⟨(R u117 Z2758 117),Z6630,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z327 71),Z3886,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z4994,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u71 Z2018 71),Z5685,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2961 121),Z6864,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z546,(R (R Z4187 u20 20) u84 84),Z546,Z546⟩,⟨(R u126 Z1546 126),(R (R Z5125 u20 20) u84 84),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u44 Z2268 44),Z5831,(R u44 Z2268 44),(R u44 Z2268 44)⟩,⟨(R u126 Z3293 126),Z7002,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4568 u106 106) u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1723,(R (R Z5268 u106 106) u107 107),Z1723,Z1723⟩,⟨Z2507,Z6286,Z2507,Z2507⟩,⟨Z3505,(R Z7357 u28 28),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3570,Z7539,(R u65 Z19 65)⟩,⟨(R u80 Z803 80),Z4668,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1789,(R Z5340 u90 90),Z1789,Z1789⟩,⟨Z2629,Z6422,Z2629,Z2629⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3775,Z7824,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1098 u30 30),Z4882,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1928,(R Z5589 u107 107),Z1928,Z1928⟩,⟨(R u56 Z2832 56),Z6720,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4059 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u91 Z1370 91),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2079 u120 120),(R Z5724 u107 107),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z3055 121),Z6900,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z628,(R (R Z4280 u90 90) u107 107),Z628,Z628⟩,⟨(R u91 Z1592 91),(R (R (R Z5150 u20 20) u84 84) u106 106),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2346 u125 125),Z6002,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3353,(R Z7097 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3619,Z7641,(R u1 Z36 1)⟩,⟨(R u65 Z845 65),(R (R Z4755 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u44 Z1823 44),(R (R Z5367 u90 90) u114 114),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2658,Z6498,Z2658,Z2658⟩⟩,⟨⟨Z291,Z3827,Z291,Z291⟩,⟨Z1129,(R (R Z4914 u20 20) u84 84),Z1129,Z1129⟩,⟨Z1961,(R Z5626 u114 114),Z1961,Z1961⟩,⟨(R u56 Z2888 56),Z6757,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4128 u20 20) u84 84) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1426 91),(R (R (R Z5077 u20 20) u84 84) u90 90),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2194 44),(R Z5766 u106 106),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u126 Z3200 126),Z6926,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4430 u106 106),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1641,(R (R (R Z5172 u20 20) u84 84) u114 114),Z1641,Z1641⟩,⟨Z2420,Z6082,Z2420,Z2420⟩,⟨Z3413,Z7158,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3670,Z7730,(R u65 Z68 65)⟩,⟨(R (R Z915 u90 90) u114 114),Z4783,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1845,(R Z5392 u90 90),Z1845,Z1845⟩,⟨(R Z2690 u20 20),(R Z6558 u28 28),(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R u7 Z312 7),Z3874,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1169 71),(R Z4947 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1987 7),(R Z5667 u106 106),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2944 57),(R Z6840 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z4163 u20 20) u84 84),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1487,(R (R (R Z5109 u20 20) u84 84) u114 114),Z1487,Z1487⟩,⟨(R u44 Z2254 44),(R Z5801 u107 107),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3245,Z6976,Z3245,Z3245⟩⟩,⟨⟨Z703,(R Z4531 u114 114),Z703,Z703⟩,⟨(R u1 Z1675 1),Z5235,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2453 u107 107),Z6167,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3454,Z7275,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z163,Z3732,(R Z7758 u28 28),Z163⟩,⟨(R Z1049 u53 53),Z4847,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1871,Z5541,Z1871,Z1871⟩,⟨(R (R u117 Z2767 117) u125 125),Z6642,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z3978 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5004,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u71 Z2023 71),Z5691,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2965,Z6875,Z2965,Z2965⟩⟩,⟨⟨(R u44 Z561 44),Z4211,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1563,(R (R (R Z5129 u20 20) u84 84) u107 107),Z1563,Z1563⟩,⟨(R Z2318 u46 46),Z5846,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u126 Z3306 126),Z7019,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4587 u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1734,(R Z5276 u106 106),Z1734,Z1734⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6359,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3521,Z7365,Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3531,Z7391,(R u1 Z5 1)⟩,⟨(R u80 Z790 80),(R (R Z4600 u107 107) u114 114),(R u80 Z790 80),(R u80 Z790 80)⟩,⟨Z1751,Z5290,Z1751,Z1751⟩,⟨Z2576,Z6378,Z2576,Z2576⟩⟩,⟨⟨Z185,Z3741,(R Z7767 u28 28),Z185⟩,⟨(R u117 Z1058 117),(R Z4861 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1897 u53 53),(R Z5549 u106 106),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6661,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u7 Z337 7),Z3995,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5022 u107 107),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u56 Z2047 56),Z5707,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6888,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u80 Z578 80),Z4227,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R Z1579 u27 27),(R (R Z5136 u20 20) u84 84),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2323,(R Z5915 u28 28),Z2323,Z2323⟩,⟨Z3321,Z7026,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3595,(R Z7589 u28 28),(R u65 Z25 65)⟩,⟨(R u80 Z808 80),(R (R Z4733 u20 20) u84 84),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1797,(R (R Z5353 u90 90) u106 106),Z1797,Z1797⟩,⟨Z2642,Z6446,Z2642,Z2642⟩⟩,⟨⟨Z267,Z3783,Z267,Z267⟩,⟨Z1108,(R Z4892 u114 114),Z1108,Z1108⟩,⟨(R Z1948 u46 46),Z5603,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2864 117),Z6731,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4083 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1376 91),(R (R (R Z5063 u20 20) u84 84) u106 106),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u57 Z2086 57),(R Z5742 u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3115,Z6909,Z3115,Z3115⟩⟩,⟨⟨Z638,Z4371,Z638,Z638⟩,⟨Z1603,(R (R (R Z5157 u20 20) u84 84) u107 107),Z1603,Z1603⟩,⟨(R u126 Z2388 126),Z6026,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3373,Z7127,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3637,Z7673,(R u1 Z41 1)⟩,⟨(R u65 Z854 65),(R (R Z4760 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1828,(R (R (R Z5376 u90 90) u106 106) u114 114),Z1828,Z1828⟩,⟨Z2663,Z6522,Z2663,Z2663⟩⟩,⟨⟨Z296,Z3837,Z296,Z296⟩,⟨(R u7 Z1141 7),(R Z4921 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1969,(R Z5653 u106 106),Z1969,Z1969⟩,⟨(R (R u56 Z2900 56) u64 64),Z6798,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨Z453,(R (R Z4140 u20 20) u84 84),Z453,Z453⟩,⟨Z1447,(R (R (R (R Z5082 u20 20) u84 84) u90 90) u114 114),Z1447,Z1447⟩,⟨(R u44 Z2243 44),(R (R Z5774 u106 106) u114 114),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u126 Z3205 126),Z6957,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u80 Z681 80),Z4440,(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R u80 Z1649 80),(R (R (R Z5181 u20 20) u84 84) u114 114),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2429,Z6118,Z2429,Z2429⟩,⟨Z3424,(R Z7217 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z88,Z3677,(R Z7745 u28 28),Z88⟩,⟨(R (R Z941 u20 20) u27 27),(R Z4817 u107 107),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1854,Z5521,Z1854,Z1854⟩,⟨(R (R Z2716 u84 84) u114 114),Z6582,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨(R u71 Z319 71),Z3879,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1177,(R Z4973 u114 114),Z1177,Z1177⟩,⟨(R u7 Z1996 7),(R (R Z5674 u107 107) u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2949 121),(R Z6847 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z515,(R (R Z4171 u20 20) u84 84),Z515,Z515⟩,⟨(R Z1498 u125 125),(R (R Z5116 u20 20) u84 84),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u44 Z2259 44),(R Z5816 u107 107),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3257,Z6986,Z3257,Z3257⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4555 u106 106) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1698 65),(R Z5249 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u80 Z2484 80),Z6214,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3489,(R Z7333 u28 28),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3547,Z7515,(R u1 Z12 1)⟩,⟨(R u80 Z796 80),Z4623,(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z5302 u114 114),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2584,Z6398,Z2584,Z2584⟩⟩,⟨⟨(R Z191 u84 84),Z3754,Z7798,(R Z191 u84 84)⟩,⟨Z1076,(R Z4868 u107 107),Z1076,Z1076⟩,⟨(R u117 Z1905 117),(R Z5557 u107 107),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u62 Z2790 62),Z6682,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4011 u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1280 121),(R Z5030 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2061,(R (R Z5711 u106 106) u114 114),Z2061,Z2061⟩,⟨(R u57 Z3021 57),Z6892,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z596 u108 108),(R Z4259 u90 90),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1583,(R (R Z5141 u20 20) u84 84),Z1583,Z1583⟩,⟨Z2332,Z5966,Z2332,Z2332⟩,⟨Z3327,Z7046,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3610,(R Z7594 u28 28),(R u65 Z29 65)⟩,⟨(R u1 Z814 1),(R Z4742 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1816 u107 107),(R (R Z5357 u90 90) u114 114),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2647,Z6466,Z2647,Z2647⟩⟩,⟨⟨Z272,Z3789,Z272,Z272⟩,⟨Z1118,(R (R (R Z4905 u20 20) u84 84) u90 90),Z1118,Z1118⟩,⟨Z1953,(R Z5615 u106 106),Z1953,Z1953⟩,⟨Z2869,Z6740,Z2869,Z2869⟩⟩,⟨⟨(R u65 Z418 65),(R Z4099 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1385 91),(R (R (R Z5067 u20 20) u84 84) u114 114),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u57 Z2102 57),(R (R Z5754 u106 106) u107 107),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3121 u108 108),Z6916,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z647,(R Z4384 u106 106),Z647,Z647⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z5163 u20 20) u84 84) u107 107),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2402,Z6046,Z2402,Z2402⟩,⟨Z3382,(R Z7135 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3645,(R Z7692 u28 28),(R u1 Z45 1)⟩,⟨Z882,(R (R Z4766 u20 20) u84 84),Z882,Z882⟩,⟨(R u44 Z1832 44),(R (R Z5382 u90 90) u107 107),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u56 Z2667 56),(R Z6538 u28 28),(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u7 Z303 7),Z3860,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1148 7),Z4935,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1974,(R Z5657 u114 114),Z1974,Z1974⟩,⟨(R u57 Z2937 57),Z6818,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z464,(R (R (R Z4150 u20 20) u84 84) u106 106),Z464,Z464⟩,⟨(R Z1469 u30 30),(R (R Z5102 u20 20) u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u44 Z2247 44),(R Z5788 u106 106),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u126 Z3209 126),Z6965,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z686,Z4467,Z686,Z686⟩,⟨Z1654,(R Z5197 u90 90),Z1654,Z1654⟩,⟨Z2441,Z6138,Z2441,Z2441⟩,⟨Z3430,(R Z7252 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3691,(R Z7749 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u91 Z958 91),(R Z4829 u107 107),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1863,(R Z5526 u114 114),Z1863,Z1863⟩,⟨(R u117 Z2749 117),Z6618,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u71 Z324 71),Z3883,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1210,Z4991,Z1210,Z1210⟩,⟨(R u71 Z2012 71),Z5680,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2955 121),Z6860,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u91 Z522 91),(R (R Z4183 u20 20) u84 84),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u126 Z1536 126),(R (R Z5120 u20 20) u84 84),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u44 Z2264 44),(R Z5823 u114 114),(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨(R Z3261 u125 125),(R Z6996 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4563 u106 106),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u65 Z1704 65),(R Z5258 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u80 Z2495 80),Z6247,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3500,Z7348,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3566,(R Z7526 u28 28),(R u1 Z16 1)⟩,⟨(R u80 Z800 80),(R Z4651 u114 114),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1773,(R (R Z5330 u90 90) u106 106),Z1773,Z1773⟩,⟨Z2619,(R Z6410 u28 28),Z2619,Z2619⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3762,Z7810,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1083,(R Z4874 u107 107),Z1083,Z1083⟩,⟨Z1924,(R Z5575 u114 114),Z1924,Z1924⟩,⟨(R u126 Z2818 126),Z6713,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4051 u20 20) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5040,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2074,(R Z5718 u107 107),Z2074,Z2074⟩,⟨(R u121 Z3045 121),Z6896,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z620,(R (R Z4274 u90 90) u106 106),Z620,Z620⟩,⟨Z1589,(R (R Z5147 u20 20) u84 84),Z1589,Z1589⟩,⟨(R Z2342 u125 125),(R Z5990 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3341,Z7084,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3616,Z7613,(R u65 Z33 65)⟩,⟨(R u1 Z828 1),(R (R Z4751 u20 20) u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u44 Z1820 44),(R (R Z5364 u90 90) u107 107),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2655,Z6486,Z2655,Z2655⟩⟩,⟨⟨Z288,Z3823,Z288,Z288⟩,⟨Z1126,(R (R (R Z4911 u20 20) u84 84) u106 106),Z1126,Z1126⟩,⟨Z1957,(R Z5623 u107 107),Z1957,Z1957⟩,⟨(R u56 Z2882 56),Z6745,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4123 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1391 91),(R (R (R Z5074 u20 20) u84 84) u90 90),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 Z2151 44),(R (R Z5760 u106 106) u107 107),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6922 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z652,Z4415,Z652,Z652⟩,⟨Z1637,(R (R Z5167 u20 20) u84 84),Z1637,Z1637⟩,⟨Z2411,Z6074,Z2411,Z2411⟩,⟨Z3388,Z7147,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3661,Z7705,(R u65 Z65 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4774 u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u44 Z1836 44),(R (R Z5388 u90 90) u107 107),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u56 Z2677 56),(R Z6550 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u7 Z307 7),Z3866,(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u71 Z1163 71),(R (R Z4943 u90 90) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1981 7),(R Z5664 u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2941 57),Z6831,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z488 u106 106),(R (R (R Z4155 u20 20) u84 84) u107 107),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨Z1475,(R (R (R Z5106 u20 20) u84 84) u107 107),Z1475,Z1475⟩,⟨(R u44 Z2251 44),(R (R Z5796 u107 107) u114 114),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R Z3232 u64 64),(R Z6972 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u80 Z691 80),(R Z4519 u107 107),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u1 Z1668 1),(R Z5225 u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2450 u107 107),Z6162,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3449,Z7266,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3725,(R Z7754 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1044,(R Z4840 u107 107),Z1044,Z1044⟩,⟨(R Z1868 u108 108),Z5535,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u117 Z2761 117),Z6633,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z3903 u20 20) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z4996 u114 114),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u71 Z2019 71),Z5686,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2962 121),Z6866,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z548,(R Z4191 u90 90),Z548,Z548⟩,⟨(R Z1547 u90 90),(R (R Z5126 u20 20) u84 84),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2295,Z5837,Z2295,Z2295⟩,⟨(R u126 Z3294 126),Z7003,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4582 u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1724,(R Z5269 u106 106),Z1724,Z1724⟩,⟨(R u57 Z2509 57),Z6350,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3506,(R Z7359 u28 28),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,Z7564,(R u65 Z20 65)⟩,⟨(R u80 Z804 80),Z4671,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1790,(R Z5341 u90 90),Z1790,Z1790⟩,⟨Z2630,Z6426,Z2630,Z2630⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3776,Z7825,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1100 u30 30),Z4884,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1931,Z5590,Z1931,Z1931⟩,⟨(R u56 Z2833 56),Z6723,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4067,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u91 Z1372 91),(R (R Z5059 u20 20) u84 84),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2080 u120 120),(R Z5726 u114 114),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 (R u91 Z3057 91) 121),Z6903,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨Z629,(R Z4283 u90 90),Z629,Z629⟩,⟨Z1594,(R (R (R (R Z5151 u20 20) u84 84) u106 106) u114 114),Z1594,Z1594⟩,⟨(R Z2347 u125 125),Z6006,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3355,Z7102,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3620,(R Z7645 u28 28),(R u1 Z37 1)⟩,⟨(R u65 Z847 65),(R (R Z4756 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1824,(R Z5371 u90 90),Z1824,Z1824⟩,⟨Z2659,Z6502,Z2659,Z2659⟩⟩,⟨⟨Z292,Z3829,Z292,Z292⟩,⟨(R u7 Z1132 7),(R (R (R Z4915 u20 20) u84 84) u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1962,Z5627,Z1962,Z1962⟩,⟨(R u56 Z2891 56),Z6761,(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨Z436,(R (R Z4134 u20 20) u84 84),Z436,Z436⟩,⟨(R u91 Z1427 91),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2196 44),(R (R Z5768 u106 106) u114 114),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u126 Z3201 126),Z6927,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4431 u106 106),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u80 Z1642 80),(R (R Z5173 u20 20) u84 84),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2422,Z6094,Z2422,Z2422⟩,⟨Z3415,Z7166,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3671,(R Z7734 u28 28),(R u65 Z69 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z4793 u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1847,(R Z5395 u90 90),Z1847,Z1847⟩,⟨Z2700,(R Z6562 u28 28),Z2700,Z2700⟩⟩,⟨⟨(R u7 Z315 7),Z3875,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1171 71),(R Z4950 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1990 7),(R Z5670 u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2945 57),(R Z6841 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R (R (R Z4166 u20 20) u84 84) u114 114),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨Z1490,(R (R Z5110 u20 20) u84 84),Z1490,Z1490⟩,⟨(R u44 Z2255 44),(R (R Z5805 u107 107) u114 114),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3246,Z6979,Z3246,Z3246⟩⟩,⟨⟨Z705,(R Z4532 u114 114),Z705,Z705⟩,⟨(R u65 Z1689 65),Z5239,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2454,Z6190,Z2454,Z2454⟩,⟨Z3455,Z7278,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3733,(R Z7760 u28 28),(R Z164 u20 20)⟩,⟨Z1051,Z4848,Z1051,Z1051⟩,⟨Z1873,(R (R Z5542 u106 106) u107 107),Z1873,Z1873⟩,⟨(R (R u117 Z2769 117) u125 125),Z6646,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z3980 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1235,(R Z5013 u106 106),Z1235,Z1235⟩,⟨Z2024,Z5692,Z2024,Z2024⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6876,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u80 Z573 80),(R Z4214 u106 106),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R Z1574 u27 27),(R (R Z5130 u20 20) u84 84),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R Z2319 u46 46),Z5852,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3315 u120 120),Z7020,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4591 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1735,(R (R Z5279 u107 107) u114 114),Z1735,Z1735⟩,⟨(R u121 Z2547 121),(R Z6362 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3524,Z7370,Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3533,(R Z7491 u28 28),(R u1 Z6 1)⟩,⟨(R u80 Z791 80),(R Z4614 u107 107),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨(R (R Z1759 u106 106) u114 114),(R Z5292 u114 114),(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨Z2579,Z6382,Z2579,Z2579⟩⟩,⟨⟨(R Z188 u84 84),Z3750,(R Z7768 u28 28),(R Z188 u84 84)⟩,⟨(R u117 Z1064 117),(R (R Z4862 u106 106) u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1900 117),(R Z5550 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6666,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u7 Z338 7),Z3999,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5023 u107 107) u114 114),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2052,(R (R Z5708 u106 106) u107 107),Z2052,Z2052⟩,⟨Z3018,Z6889,Z3018,Z3018⟩⟩,⟨⟨(R u80 Z583 80),(R Z4231 u114 114),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u91 Z1580 91),(R (R (R Z5138 u20 20) u84 84) u106 106),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2325,Z5954,Z2325,Z2325⟩,⟨Z3322,Z7036,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3596,(R Z7590 u28 28),(R u65 Z26 65)⟩,⟨(R u80 Z809 80),Z4734,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R Z1813 u107 107),(R (R Z5354 u90 90) u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2643,Z6450,Z2643,Z2643⟩⟩,⟨⟨Z268,Z3784,Z268,Z268⟩,⟨Z1112,(R Z4893 u114 114),Z1112,Z1112⟩,⟨(R Z1949 u46 46),(R (R Z5608 u106 106) u107 107),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2865 117),Z6734,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4087 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1377 91),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u57 Z2089 57),Z5745,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3118 u108 108),Z6911,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z641,Z4375,Z641,Z641⟩,⟨Z1606,(R (R (R Z5158 u20 20) u84 84) u107 107),Z1606,Z1606⟩,⟨(R u126 Z2390 126),Z6029,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3375,(R Z7130 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,(R Z7689 u28 28),(R u1 Z42 1)⟩,⟨(R u65 Z856 65),(R (R Z4761 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u44 Z1829 44),(R (R Z5377 u90 90) u106 106),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2664,Z6526,Z2664,Z2664⟩⟩,⟨⟨Z297,Z3854,Z297,Z297⟩,⟨(R u7 Z1143 7),Z4926,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1971,(R Z5654 u107 107),Z1971,Z1971⟩,⟨(R (R u56 Z2902 56) u64 64),Z6799,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨Z456,(R (R Z4142 u20 20) u84 84),Z456,Z456⟩,⟨Z1459,(R (R (R Z5083 u20 20) u84 84) u90 90),Z1459,Z1459⟩,⟨(R u44 Z2244 44),(R (R Z5777 u106 106) u114 114),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u126 Z3206 126),Z6959,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u80 Z682 80),Z4443,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1650,(R (R (R Z5182 u20 20) u84 84) u114 114),Z1650,Z1650⟩,⟨Z2430,Z6126,Z2430,Z2430⟩,⟨Z3425,Z7227,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3679,(R Z7746 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z942 u20 20) u27 27),Z4826,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1856,(R Z5522 u106 106),Z1856,Z1856⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z6594,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z320 71),Z3880,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1182,Z4977,Z1182,Z1182⟩,⟨(R u7 Z1997 7),(R Z5675 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2951 121),Z6856,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z4172 u20 20) u84 84),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R Z1499 u125 125),(R (R (R Z5117 u20 20) u84 84) u106 106),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u44 Z2260 44),(R Z5817 u114 114),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R Z3258 u125 125),Z6990,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4556 u106 106) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1700 65),Z5250,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2488,Z6222,Z2488,Z2488⟩,⟨Z3491,Z7337,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3550,Z7517,(R u1 Z13 1)⟩,⟨(R u80 Z797 80),(R Z4627 u114 114),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R (R Z1763 u106 106) u114 114),Z5305,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2585,Z6402,Z2585,Z2585⟩⟩,⟨⟨(R Z192 u84 84),Z3756,Z7800,(R Z192 u84 84)⟩,⟨Z1077,(R Z4869 u107 107),Z1077,Z1077⟩,⟨(R u117 Z1911 117),(R Z5560 u114 114),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u62 Z2792 62),Z6686,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4014 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5031,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2067,(R Z5712 u106 106),Z2067,Z2067⟩,⟨(R u57 Z3029 57),Z6893,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z599,(R Z4263 u90 90),Z599,Z599⟩,⟨(R u91 Z1585 91),(R (R (R Z5142 u20 20) u84 84) u114 114),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2334,Z5974,Z2334,Z2334⟩,⟨Z3328,Z7047,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3611,(R Z7595 u28 28),(R u65 Z30 65)⟩,⟨(R u1 Z817 1),(R Z4745 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1817 u107 107),(R Z5358 u90 90),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2649,Z6470,Z2649,Z2649⟩⟩,⟨⟨Z285,Z3799,Z285,Z285⟩,⟨Z1123,(R (R Z4907 u20 20) u84 84),Z1123,Z1123⟩,⟨Z1954,(R Z5616 u106 106),Z1954,Z1954⟩,⟨(R Z2876 u120 120),Z6741,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u65 Z421 65),Z4115,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1388 91),(R (R Z5068 u20 20) u84 84),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u121 Z2126 121),(R (R (R Z5755 u106 106) u107 107) u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3123 u108 108),Z6919,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z649,(R Z4387 u107 107),Z649,Z649⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R Z5164 u20 20) u84 84) u107 107),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2404,Z6054,Z2404,Z2404⟩,⟨Z3384,(R Z7136 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3647,(R Z7694 u28 28),(R u65 Z62 65)⟩,⟨Z884,(R (R Z4767 u20 20) u84 84),Z884,Z884⟩,⟨(R u44 Z1833 44),(R (R Z5383 u90 90) u107 107),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2668,(R Z6542 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z304 7),Z3861,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1149 7),Z4936,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1975,Z5658,Z1975,Z1975⟩,⟨(R u57 Z2938 57),Z6821,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z467,(R (R (R Z4151 u20 20) u84 84) u106 106),Z467,Z467⟩,⟨(R Z1470 u30 30),(R (R Z5103 u20 20) u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u44 Z2248 44),(R (R Z5790 u107 107) u114 114),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z6969,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z687,(R Z4478 u107 107),Z687,Z687⟩,⟨Z1659,(R (R Z5198 u90 90) u106 106),Z1659,Z1659⟩,⟨Z2443,Z6142,Z2443,Z2443⟩,⟨Z3441,(R Z7254 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3696,(R Z7751 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u91 Z961 91),Z4830,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1865 u108 108),Z5527,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u117 Z2755 117),Z6622,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 Z325 71),Z3884,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1222,(R Z4992 u106 106),Z1222,Z1222⟩,⟨(R u71 Z2013 71),(R Z5681 u114 114),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2956 121),Z6861,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u91 Z525 91),(R (R Z4184 u20 20) u84 84),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u126 Z1541 126),(R (R (R Z5121 u20 20) u84 84) u114 114),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u44 Z2266 44),(R Z5826 u114 114),(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨(R Z3263 u125 125),(R Z6999 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4564 u106 106),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1712,(R Z5262 u114 114),Z1712,Z1712⟩,⟨(R u80 Z2500 80),Z6269,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3501,(R Z7355 u28 28),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3568,(R Z7528 u28 28),(R u1 Z17 1)⟩,⟨(R u80 Z801 80),Z4666,(R u80 Z801 80),(R u80 Z801 80)⟩,⟨Z1787,(R (R Z5331 u90 90) u107 107),Z1787,Z1787⟩,⟨Z2620,(R Z6411 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3763,Z7815,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,(R Z4875 u107 107),Z1088,Z1088⟩,⟨Z1925,Z5586,Z1925,Z1925⟩,⟨Z2825,Z6717,Z2825,Z2825⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4055,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u91 Z1368 91),(R Z5046 u114 114),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2077 u120 120),(R (R Z5719 u107 107) u114 114),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z3046 121),Z6898,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z621,(R (R Z4275 u90 90) u106 106),Z621,Z621⟩,⟨(R u91 Z1590 91),(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2344 u125 125),Z5994,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3351,Z7090,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3617,Z7615,(R u65 Z34 65)⟩,⟨(R u65 Z840 65),(R (R (R Z4752 u20 20) u84 84) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1821,(R Z5365 u90 90),Z1821,Z1821⟩,⟨Z2656,Z6490,Z2656,Z2656⟩⟩,⟨⟨Z289,Z3824,Z289,Z289⟩,⟨Z1127,(R (R (R Z4912 u20 20) u84 84) u107 107),Z1127,Z1127⟩,⟨Z1959,(R Z5624 u107 107),Z1959,Z1959⟩,⟨(R u56 Z2884 56),(R Z6754 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4124 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1392 91),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2161 u46 46),(R (R Z5762 u106 106) u114 114),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u62 Z3181 62),Z6923,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z657,Z4419,Z657,Z657⟩,⟨(R u80 Z1638 80),(R (R Z5170 u20 20) u84 84),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2413,Z6078,Z2413,Z2413⟩,⟨Z3390,Z7153,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3663,Z7713,(R u65 Z66 65)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z4775 u107 107),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1837,(R (R Z5389 u90 90) u107 107),Z1837,Z1837⟩,⟨(R u56 Z2678 56),(R Z6551 u28 28),(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u7 Z308 7),Z3868,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1165 71),(R Z4944 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1984 7),(R Z5665 u106 106),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2942 57),Z6832,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R (R (R Z4156 u20 20) u84 84) u107 107),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨Z1476,(R (R Z5107 u20 20) u84 84),Z1476,Z1476⟩,⟨(R u44 Z2252 44),(R Z5797 u107 107),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R Z3233 u64 64),Z6973,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u80 Z692 80),Z4523,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u1 Z1672 1),Z5227,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2451,Z6163,Z2451,Z2451⟩,⟨Z3451,Z7267,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z141,Z3726,(R Z7756 u28 28),Z141⟩,⟨(R Z1046 u53 53),Z4841,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1869 u108 108),(R Z5536 u114 114),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u117 Z2764 117),Z6634,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z329 71),Z3974,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1232 u120 120),Z4997,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u71 Z2021 71),(R Z5687 u114 114),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2963 121),Z6867,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u44 Z550 44),Z4199,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1553,(R (R Z5127 u20 20) u84 84),Z1553,Z1553⟩,⟨Z2310,(R Z5841 u114 114),Z2310,Z2310⟩,⟨(R u126 Z3302 126),Z7006,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4583 u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1726,(R (R Z5271 u106 106) u114 114),Z1726,Z1726⟩,⟨(R u57 Z2515 57),Z6354,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3517,(R Z7360 u28 28),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,(R Z7568 u28 28),(R u65 Z21 65)⟩,⟨(R u80 Z805 80),(R Z4687 u114 114),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1791,(R (R Z5342 u90 90) u106 106),Z1791,Z1791⟩,⟨Z2632,Z6430,Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3778,Z7846,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1101 u30 30),Z4887,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1937,Z5591,Z1937,Z1937⟩,⟨(R Z2851 u53 53),Z6724,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4071,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u91 Z1373 91),(R (R Z5060 u20 20) u84 84),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2081 u120 120),(R Z5732 u114 114),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6905,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z631,(R (R Z4291 u90 90) u114 114),Z631,Z631⟩,⟨Z1595,(R (R (R Z5152 u20 20) u84 84) u106 106),Z1595,Z1595⟩,⟨(R u126 Z2377 126),Z6010,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3357,(R Z7118 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3632,(R Z7647 u28 28),(R u1 Z38 1)⟩,⟨(R u65 Z849 65),(R (R Z4757 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1825,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1825,Z1825⟩,⟨Z2660,Z6506,Z2660,Z2660⟩⟩,⟨⟨Z293,Z3830,Z293,Z293⟩,⟨(R u7 Z1135 7),(R (R Z4916 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1963,Z5630,Z1963,Z1963⟩,⟨(R u56 Z2894 56),Z6773,(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨Z440,(R (R Z4135 u20 20) u84 84),Z440,Z440⟩,⟨(R u91 Z1430 91),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 Z2197 44),(R Z5769 u106 106),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u126 Z3202 126),Z6929,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4434 u107 107),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1643,(R (R Z5176 u20 20) u84 84),Z1643,Z1643⟩,⟨Z2423,Z6098,Z2423,Z2423⟩,⟨Z3417,Z7182,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3672,(R Z7736 u28 28),(R u65 Z70 65)⟩,⟨Z917,(R Z4794 u90 90),Z917,Z917⟩,⟨Z1848,(R Z5401 u90 90),Z1848,Z1848⟩,⟨(R (R Z2713 u114 114) u120 120),(R Z6566 u28 28),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z316 7),Z3876,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1172 71),Z4967,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1992 7),(R Z5671 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2946 57),(R Z6843 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z493,(R (R (R Z4167 u20 20) u84 84) u114 114),Z493,Z493⟩,⟨(R Z1495 u125 125),(R (R Z5113 u20 20) u84 84),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u44 Z2256 44),(R (R Z5806 u107 107) u114 114),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3247,Z6980,Z3247,Z3247⟩⟩,⟨⟨(R u7 Z716 7),Z4547,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),(R Z5241 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u44 Z2459 44),(R Z6194 u28 28),(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3456,Z7314,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3735,(R Z7761 u28 28),(R Z165 u20 20)⟩,⟨(R u117 Z1053 117),Z4857,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1893,(R Z5543 u106 106),Z1893,Z1893⟩,⟨(R (R u117 Z2770 117) u125 125),Z6650,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z333 71),Z3982,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1242 57),(R (R Z5015 u106 106) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2030,(R Z5693 u114 114),Z2030,Z2030⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6884,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z574,(R Z4215 u106 106),Z574,Z574⟩,⟨(R Z1575 u27 27),(R (R Z5131 u20 20) u84 84),(R Z1575 u27 27),(R Z1575 u27 27)⟩,⟨(R Z2320 u46 46),(R Z5855 u114 114),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3317,Z7021,Z3317,Z3317⟩⟩,⟨⟨(R u80 Z785 80),(R Z4594 u107 107),(R u80 Z785 80),(R u80 Z785 80)⟩,⟨Z1736,(R Z5283 u107 107),Z1736,Z1736⟩,⟨(R u121 Z2548 121),Z6366,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3527,Z7375,Z3527,Z3527⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33635 ok33635)
