import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s22524 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94568469331996) (lf 90117) (lf 90117)) (node (lf 10671579287) (lf 7453205256490795139080) (lf 10671579287) (lf 10671579287)) (lf 8634058124478159274122) (lf 3260681)) (node (node (lf 221195) (lf 14227767336) (lf 221195) (lf 221195)) (node (lf 2751782949) (lf 828750302298767380) (lf 2751782949) (lf 2751782949)) (lf 1531274456545771540) (lf 3547567)) (node (node (lf 7674638256168252833928) (lf 126456051843126) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3422855189) (lf 891813892429758502) (lf 3422855189) (lf 3422855189)) (lf 15504023779) (lf 3391869)) (node (node (lf 101715094446217) (lf 1053958868151484500) (lf 101715094446217) (lf 101715094446217)) (node (lf 14161633475) (lf 8781650087062056714310) (lf 14161633475) (lf 14161633475)) (lf 7315742765) (lf 119856096297046))) (node (node (node (lf 1335431) (lf 918820093944234012) (lf 1335431) (lf 1335431)) (node (lf 88521223381137) (lf 936823494652805128) (lf 88521223381137) (lf 88521223381137)) (lf 114362968260748) (lf 3162391)) (node (node (lf 112710479126669) (lf 8412535047308448284716) (lf 112710479126669) (lf 112710479126669)) (node (lf 24741897609229) (lf 972865490508840982) (lf 24741897609229) (lf 24741897609229)) (lf 14564360344) (lf 3457357)) (node (node (lf 1220629) (lf 109959216431168) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 130856380121130) (lf 100617327796375) (lf 100617327796375)) (lf 1876194) (lf 1035911486507892760)) (node (node (lf 85232590831888008332066826) (lf 125352379449430) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 98531217821735768226848774) (lf 1958097) (lf 15435874315))) (node (node (node (lf 2483200005) (lf 1026906485001322524) (lf 2483200005) (lf 2483200005)) (node (lf 15235080355) (lf 909801896486141960) (lf 15235080355) (lf 15235080355)) (lf 14966989007) (lf 3522845)) (node (node (lf 1695889) (lf 94566053756972) (lf 1695889) (lf 1695889)) (node (lf 7449485359) (lf 972886381230080022) (lf 7449485359) (lf 7449485359)) (lf 120410617757850) (lf 3490139)) (node (node (lf 954846693886673028) (lf 918844283200045128) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015911276699) (lf 108863999754308) (lf 105015911276699) (lf 105015911276699)) (lf 135805189808295) (lf 109960491499560)) (node (node (lf 18143888236565) (lf 1053967665184194660) (lf 18143888236565) (lf 18143888236565)) (lf 5436416069) (lf 2023603) (lf 10200875032))) (node (node (node (lf 1237127) (lf 12482723880) (lf 1237127) (lf 1237127)) (node (lf 56628540153895) (lf 6051252709085342334988) (lf 56628540153895) (lf 56628540153895)) (lf 114912724066449) (lf 3244337)) (node (node (lf 2214731785) (lf 100063611715638) (lf 2214731785) (lf 2214731785)) (node (lf 26941055115281) (lf 999900283084193824) (lf 26941055115281) (lf 26941055115281)) (lf 122610177917086) (lf 3342703)) (node (node (lf 819742003734659206) (lf 8634031101774372962380) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015844126878) (lf 909831583300091966) (lf 105015844126878) (lf 105015844126878)) (lf 8120770601) (lf 12483354682)) (node (node (lf 87971467526284) (lf 828743704423596040) (lf 87971467526284) (lf 87971467526284)) (lf 58829979623499) (lf 1007675) (lf 83570937479192)))) (node (node (node (node (lf 286731) (lf 100066027552796) (lf 286731) (lf 286731)) (node (lf 14966579351) (lf 6493992579054663139336) (lf 14966579351) (lf 14966579351)) (lf 59928551710789) (lf 3195149)) (node (node (lf 1269899) (lf 14630469672) (lf 1269899) (lf 1269899)) (node (lf 26940786647049) (lf 828753600833699860) (lf 26940786647049) (lf 26940786647049)) (lf 14497259730) (lf 3342661)) (node (node (lf 1812127763) (lf 8043699252721969889338) (lf 1812127763) (lf 1812127763)) (node (lf 20669825044) (lf 999900283486847014) (lf 20669825044) (lf 20669825044)) (lf 15772475619) (lf 3506557)) (node (node (lf 119307817394313) (lf 981901275053113428) (lf 119307817394313) (lf 119307817394313)) (lf 55530505183301) (lf 13429720636300764741676) (lf 704523))) (node (node (node (lf 1597579) (lf 8486457122796149047324) (lf 1597579) (lf 1597579)) (node (lf 88521290514576) (lf 7305703361494888349704) (lf 88521290514576) (lf 88521290514576)) (lf 5436465227) (lf 3293463)) (node (node (lf 112711552835717) (lf 94566053576748) (lf 112711552835717) (lf 112711552835717)) (node (lf 59926672416781) (lf 792716001010860054) (lf 59926672416781) (lf 59926672416781)) (lf 51133398212635) (lf 3244369)) (node (node (lf 5704491029) (lf 13690830912) (lf 5704491029) (lf 5704491029)) (node (lf 9076653869361651925142) (lf 999900284157935664) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1892455) (lf 819740903148535836)) (node (node (lf 120407194837147) (lf 128650914381910) (lf 120407194837147) (lf 120407194837147)) (lf 927851487757353094) (lf 15973613744) (lf 1106040))) (node (node (node (lf 10000343173) (lf 10469965852) (lf 10000343173) (lf 10000343173)) (node (lf 3020234789) (lf 7674737322161552801800) (lf 3020234789) (lf 3020234789)) (lf 16040714443) (lf 3227941)) (node (node (lf 1302663) (lf 981879284820557868) (lf 1302663) (lf 1302663)) (node (lf 4228243495) (lf 7453205266386399789082) (lf 4228243495) (lf 4228243495)) (lf 6241869901) (lf 3490145)) (node (node (lf 47832447000599) (lf 116561655005256) (lf 47832447000599) (lf 47832447000599)) (node (lf 12550815898) (lf 122058139484228) (lf 12550815898) (lf 12550815898)) (lf 1108012517094375590) (lf 125353386082344)) (node (node (lf 10478164982626875818004) (lf 15436021862) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 119311039013063) (lf 135255098540210) (lf 837753101628162072))) (node (node (node (lf 79790579942186610048679940) (lf 524328) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88859811120685952352403462) (lf 855785093665898508) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1728595) (lf 3522869)) (node (node (lf 5436088337) (lf 8043699250522946633782) (lf 5436088337) (lf 5436088337)) (node (lf 97318457409680) (lf 8191246169420499304480) (lf 97318457409680) (lf 97318457409680)) (lf 6376005665) (lf 3424627)) (node (node (lf 18143619768329) (lf 8412697194487219961932) (lf 18143619768329) (lf 18143619768329)) (node (lf 175926223028256) (lf 909835981346619460) (lf 175926223028256) (lf 175926223028256)) (lf 61030211084363) (lf 9060679744)) (node (node (lf 4228128799) (lf 972858892499451912) (lf 4228128799) (lf 4228128799)) (lf 113813212455107) (lf 3162371) (lf 125354526933016)))) (node (node (node (node (lf 548899) (lf 1026906483658850332) (lf 548899) (lf 548899)) (node (lf 4362346527) (lf 7010510420318724866056) (lf 4362346527) (lf 4362346527)) (lf 59928820162629) (lf 3326221)) (node (node (lf 80999653353768227677749252) (lf 15301640232) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 58826892337187) (lf 891794094777991188) (lf 58826892337187) (lf 58826892337187)) (lf 14497259668) (lf 3260743)) (node (node (lf 12013707411) (lf 102262635151418) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578662) (lf 7453376409769309945894) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 15772442787) (lf 102263641554955)) (node (node (lf 7969714099905612644488) (lf 125358553464916) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 97926681079912863791333380) (lf 1648378493358686254) (lf 1035953267949748324))) (node (node (node (lf 7158066364012550996100) (lf 1026906483659030556) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2617548835) (lf 101164197117960) (lf 2617548835) (lf 2617548835)) (lf 5302214727) (lf 3195163)) (node (node (lf 7527046280383705464964) (lf 8043699245025388494892) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11812577444) (lf 8781442895090918227990) (lf 11812577444) (lf 11812577444)) (lf 104576584825608357357961242) (lf 3424597)) (node (node (lf 117108525670547) (lf 8053768256) (lf 117108525670547) (lf 117108525670547)) (node (lf 1515702) (lf 1071975470382039088) (lf 1515702) (lf 1515702)) (lf 65428391780423) (lf 954848891969896476)) (node (node (lf 120409073901723) (lf 125358956118106) (lf 120409073901723) (lf 120409073901723)) (lf 1035941177349128326) (lf 974899) (lf 8412417942723020161048))) (node (node (node (lf 11074183301) (lf 1053936877918584872) (lf 11074183301) (lf 11074183301)) (node (lf 125905692565667) (lf 8191291192222633558024) (lf 125905692565667) (lf 125905692565667)) (lf 8781650092566125297862) (lf 3326247)) (node (node (lf 1695903) (lf 125355869110316) (lf 1695903) (lf 1695903)) (node (lf 12819243183) (lf 999900282681540634) (lf 12819243183) (lf 12819243183)) (lf 761885) (lf 3506533)) (node (node (lf 87421443301523) (lf 1026930674257133640) (lf 87421443301523) (lf 87421443301523)) (node (lf 35738356244527) (lf 1071965575314260038) (lf 35738356244527) (lf 35738356244527)) (lf 6913040457) (lf 128652189450280)) (node (node (lf 88521223397525) (lf 101164466003980) (lf 88521223397525) (lf 88521223397525)) (lf 118761216090310) (lf 8121147447) (lf 10201071640))) (node (node (node (lf 110510650499205) (lf 13422362664) (lf 110510650499205) (lf 110510650499205)) (node (lf 127005875364007) (lf 891789696731480076) (lf 127005875364007) (lf 127005875364007)) (lf 14698586323) (lf 3522875)) (node (node (lf 11879456909) (lf 981884780365398070) (lf 11879456909) (lf 11879456909)) (node (lf 417827) (lf 828753601907441700) (lf 417827) (lf 417827)) (lf 193520355377184) (lf 3408249)) (node (node (lf 119307280507029) (lf 8634103159368411021388) (lf 119307280507029) (lf 119307280507029)) (node (lf 4765294659) (lf 1071965570347876420) (lf 4765294659) (lf 4765294659)) (lf 109412288167125515646877738) (lf 13422878792)) (node (node (lf 6375596059) (lf 972859992011096072) (lf 6375596059) (lf 6375596059)) (lf 129206375243971) (lf 3318163) (lf 85766202261532)))) (node (node (node (node (lf 1204357) (lf 109961632350236) (lf 1204357) (lf 1204357)) (node (lf 4362346521) (lf 7674593206973476683784) (lf 4362346521) (lf 4362346521)) (lf 100344827939107644646129676) (lf 3260687)) (node (node (lf 81000834017453136196747268) (lf 15704342568) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 90068884478223274941366282) (lf 720658406570197014) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 12618104422856248672278) (lf 3195211)) (node (node (lf 14161207443) (lf 126456320278586) (lf 14161207443) (lf 14161207443)) (node (lf 135802505339063) (lf 104465953177642) (lf 135802505339063) (lf 135802505339063)) (lf 7315693637) (lf 954846692946640920)) (node (node (lf 1269787) (lf 14228062292) (lf 1269787) (lf 1269787)) (lf 47834058006599) (lf 16040911055) (lf 15301640203))) (node (node (node (lf 4630585349) (lf 8634058096983858167836) (lf 4630585349) (lf 4630585349)) (node (lf 11208532131) (lf 999900281473581064) (lf 11208532131) (lf 11208532131)) (lf 7449731143) (lf 3326235)) (node (node (lf 1187979) (lf 112161729380396) (lf 1187979) (lf 1187979)) (node (lf 1433647) (lf 999900282413105174) (lf 1433647) (lf 1433647)) (lf 122610245001371) (lf 3490135)) (node (node (lf 117108525670533) (lf 15301640256) (lf 117108525670533) (lf 117108525670533)) (node (lf 1531963) (lf 936853188446388286) (lf 1531963) (lf 1531963)) (lf 127008828350631) (lf 1035913685531148316)) (node (node (lf 8043618172539944263818) (lf 14630715482) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 40136939708425) (lf 679987) (lf 83567179005976))) (node (node (node (lf 188423) (lf 1035927976698888232) (lf 188423) (lf 188423)) (node (lf 1026915284114751620) (lf 7453151215494289850380) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 12396576851988690042896) (lf 3326251)) (node (node (lf 1140957193) (lf 11543707692) (lf 1140957193) (lf 1140957193)) (node (lf 16040583343) (lf 101165807517728) (lf 16040583343) (lf 16040583343)) (lf 1826911) (lf 3342701)) (node (node (lf 6715326495144419672198) (lf 128656283091016) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015911309487) (lf 118761215950928) (lf 105015911309487) (lf 105015911309487)) (lf 6912811049) (lf 1138728)) (node (node (lf 720662262378037388) (lf 101166210834470) (lf 720662262378037388) (lf 720662262378037388)) (lf 972891882211819656) (lf 16577773750) (lf 918817894920978456))) (node (node (node (lf 7379382255801213173892) (lf 13690830888) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1035927981531652230) (lf 7453178241490100633620) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 14698569875) (lf 3408193)) (node (node (lf 14026940553) (lf 981884782378696758) (lf 14026940553) (lf 14026940553)) (node (lf 12282388627) (lf 101166210170918) (lf 12282388627) (lf 12282388627)) (lf 7181475939) (lf 3539321)) (node (node (lf 119307280507017) (lf 1053954471044661324) (lf 119307280507017) (lf 119307280507017)) (node (lf 5033746499) (lf 972891882009526342) (lf 5033746499) (lf 5033746499)) (lf 15973834954) (lf 981901276328181844)) (node (node (lf 10805829787) (lf 828750301493461000) (lf 10805829787) (lf 10805829787)) (lf 8043708269824413548682) (lf 3514795) (lf 85769960357916))))) (node (node (node (node (node (lf 155653) (lf 8043600157037493141532) (lf 155653) (lf 155653)) (node (lf 12819095707) (lf 7674566185375712411656) (lf 12819095707) (lf 12819095707)) (lf 1679437) (lf 3293449)) (node (node (lf 352267) (lf 125351037157416) (lf 352267) (lf 352267)) (node (lf 26940786663433) (lf 7453205263087864905748) (lf 26940786663433) (lf 26940786663433)) (lf 12544200348022960848916) (lf 3178821)) (node (node (lf 1204243) (lf 1053942376416755766) (lf 1204243) (lf 1204243)) (node (lf 20669939748) (lf 909828290939273254) (lf 20669939748) (lf 20669939748)) (lf 15772459235) (lf 3416479)) (node (node (lf 119307280490633) (lf 116556286312532) (lf 119307280490633) (lf 119307280490633)) (node (lf 15235375299) (lf 999917878491463760) (lf 15235375299) (lf 15235375299)) (lf 7315693645) (lf 125353654517846))) (node (node (node (lf 1597575) (lf 112160655638556) (lf 1597575) (lf 1597575)) (node (lf 725166411895472272) (lf 828759097586614280) (lf 725166411895472272) (lf 725166411895472272)) (lf 13758972044) (lf 3211543)) (node (node (lf 112711552868493) (lf 8633895976193365557292) (lf 112711552868493) (lf 112711552868493)) (node (lf 59926403964941) (lf 8781370837496880168982) (lf 59926403964941) (lf 59926403964941)) (lf 14564262040) (lf 3490125)) (node (node (lf 5704425491) (lf 13422362688) (lf 5704425491) (lf 5704425491)) (node (lf 105015642742935) (lf 855785096081817648) (lf 105015642742935) (lf 105015642742935)) (lf 15369781412) (lf 1053925885017407512)) (node (node (lf 85232590957989897477251082) (lf 15301640278) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 98531217821735768159698950) (lf 1958065) (lf 15436177510))) (node (node (node (lf 4630683653) (lf 125354795368476) (lf 4630683653) (lf 4630683653)) (node (lf 1017911383462019235) (lf 936823494653018120) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 16040730831) (lf 3211553)) (node (node (lf 1302667) (lf 11543429164) (lf 1302667) (lf 1302667)) (node (lf 3154468903) (lf 999917874599149590) (lf 3154468903) (lf 3154468903)) (lf 999919527894007962) (lf 3318163)) (node (node (lf 954848892909928580) (lf 112163608428616) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12752216242) (lf 111063023042628) (lf 12752216242) (lf 12752216242)) (lf 1108016365720846534) (lf 112159514787880)) (node (node (lf 18143888236557) (lf 128658162139236) (lf 18143888236557) (lf 18143888236557)) (lf 44535120437257) (lf 1859795) (lf 8412490000317058220056))) (node (node (node (lf 1368199) (lf 5771886632) (lf 1368199) (lf 1368199)) (node (lf 88858040197222780681601030) (lf 720652909012058124) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 14027432081) (lf 3391797)) (node (node (lf 3288473609) (lf 12214337590) (lf 3288473609) (lf 3288473609)) (node (lf 11215841098488869093392) (lf 891800691847757856) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 14967062686) (lf 3482023)) (node (node (lf 1253401) (lf 954875279242330188) (lf 1253401) (lf 1253401)) (node (lf 105015575691422) (lf 999903577189679166) (lf 105015575691422) (lf 105015575691422)) (lf 1621351947657871400) (lf 109960223064128)) (node (node (lf 1302559) (lf 666607516205088776) (lf 1302559) (lf 1302559)) (lf 99739700883462732043010058) (lf 1007725) (lf 10201251864)))) (node (node (node (node (lf 548875) (lf 102265050841116) (lf 548875) (lf 548875)) (node (lf 14966841503) (lf 828752500516749320) (lf 14966841503) (lf 14966841503)) (lf 42336231399437) (lf 3244301)) (node (node (lf 1663115) (lf 1035953265466703912) (lf 1663115) (lf 1663115)) (node (lf 3288670245) (lf 855785094202769428) (lf 3288670245) (lf 3288670245)) (lf 118761551708308) (lf 3162439)) (node (node (lf 5570224147) (lf 112162668904506) (lf 5570224147) (lf 5570224147)) (node (lf 1499191) (lf 1071957877524906022) (lf 1499191) (lf 1499191)) (lf 15504007363) (lf 3539325)) (node (node (lf 119309428072601) (lf 119860995244116) (lf 119309428072601) (lf 119309428072601)) (lf 55531042054213) (lf 1957999) (lf 1026940571136852058))) (node (node (node (lf 1335443) (lf 8634031075386093895708) (lf 1335443) (lf 1335443)) (node (lf 88521290481808) (lf 7453277314084833198088) (lf 88521290481808) (lf 88521290481808)) (lf 5436465223) (lf 3326231)) (node (node (lf 112711552966797) (lf 11543248940) (lf 112711552966797) (lf 112711552966797)) (node (lf 59926403915789) (lf 891795194289405974) (lf 59926403915789) (lf 59926403915789)) (lf 52232909840411) (lf 3342673)) (node (node (lf 83418980732527781374738436) (lf 1053958868151468096) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076626847213796245654) (lf 118759067516976) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 7449927751) (lf 900805696441352220)) (node (node (lf 102814874558611) (lf 15704342614) (lf 102814874558611) (lf 102814874558611)) (lf 8486430125394151096454) (lf 1007735) (lf 983051))) (node (node (node (lf 11074084997) (lf 819749693805658152) (lf 11074084997) (lf 11074084997)) (node (lf 6778331173) (lf 972886380290555912) (lf 6778331173) (lf 6778331173)) (lf 14966972615) (lf 3162407)) (node (node (lf 1433735) (lf 119858310889516) (lf 1433735) (lf 1433735)) (node (lf 7449468967) (lf 828753601236353050) (lf 7449468967) (lf 7449468967)) (lf 6241869853) (lf 3514795)) (node (node (lf 84022336846697872777953286) (lf 13422477384) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 104466155454618) (lf 130854232637508) (lf 104466155454618) (lf 104466155454618)) (lf 1108016365720617126) (lf 125353654517800)) (node (node (lf 10478164982626875817996) (lf 15704457322) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 114912455614601) (lf 2023543) (lf 102264782405656))) (node (node (node (lf 79791760533807327459983364) (lf 1026930672914726952) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100617059360931) (lf 101164465553420) (lf 100617059360931) (lf 100617059360931)) (lf 5839167571) (lf 3359031)) (node (node (lf 5436219409) (lf 8633995060882726027318) (lf 5436219409) (lf 5436219409)) (node (lf 1466419) (lf 999917875270238240) (lf 1466419) (lf 1466419)) (lf 6241787937) (lf 3506547)) (node (node (lf 18143619751945) (lf 8634058123372137234508) (lf 18143619751945) (lf 18143619751945)) (node (lf 1441187619047604256) (lf 936857579513495620) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 59930564976683) (lf 1105984)) (node (node (lf 6375612447) (lf 8191020976244990836744) (lf 6375612447) (lf 6375612447)) (lf 120410416455883) (lf 3187075) (lf 10201530392)))) (node (node (node (node (lf 77978150488493595035746308) (lf 85769960554524) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2214830105) (lf 747672309497905160) (lf 2214830105) (lf 2214830105)) (lf 44535388872717) (lf 3162383)) (node (node (lf 81000833945388945089052676) (lf 126451891093544) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 58827831877675) (lf 8191246162823429537812) (lf 58827831877675) (lf 58827831877675)) (lf 47834326425623) (lf 3293511)) (node (node (lf 14161191059) (lf 8634058113476532584506) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091763) (lf 8191246172719034187814) (lf 105015777091763) (lf 105015777091763)) (lf 1876069) (lf 702645113813434392)) (node (node (lf 7969822190145161576596) (lf 126458065109076) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 97926681115941660810297348) (lf 16040943847) (lf 1053967666459263076))) (node (node (node (lf 872488965) (lf 85769960734748) (lf 872488965) (lf 872488965)) (node (lf 2885984291) (lf 891813890416492552) (lf 2885984291) (lf 2885984291)) (lf 6375989323) (lf 3244315)) (node (node (lf 7527046286980775231620) (lf 8412634126500250615852) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11812577420) (lf 855785094336987158) (lf 11812577420) (lf 11812577420)) (lf 104576584816600607743361050) (lf 3490133)) (node (node (lf 86321931657349) (lf 704576) (lf 86321931657349) (lf 86321931657349)) (node (lf 12416630936) (lf 104465953226814) (lf 12416630936) (lf 12416630936)) (lf 61029808136231) (lf 954848892238331932)) (node (node (lf 120409073868947) (lf 126458467762266) (lf 120409073868947) (lf 120409073868947)) (lf 1646665) (lf 1007699) (lf 8486204919017992585240))) (node (node (node (lf 738671712145571973) (lf 94566053412904) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 125905692565637) (lf 999917873659625480) (lf 125905692565637) (lf 125905692565637)) (lf 1712209) (lf 3195179)) (node (node (lf 1695919) (lf 126455380754476) (lf 1695919) (lf 1695919)) (node (lf 16040468655) (lf 828752502127362080) (lf 16040468655) (lf 16040468655)) (lf 6241820749) (lf 3342697)) (node (node (lf 100615582834835) (lf 125357748158536) (lf 100615582834835) (lf 100615582834835)) (node (lf 35738356244511) (lf 936859785516154954) (lf 35738356244511) (lf 35738356244511)) (lf 6913040425) (lf 9060679720)) (node (node (lf 88521223397517) (lf 720657312494387220) (lf 88521223397517) (lf 88521223397517)) (lf 972891882211819656) (lf 7986798679) (lf 7822338305145354944536))) (node (node (node (lf 110511187370117) (lf 954875276826345512) (lf 110511187370117) (lf 110511187370117)) (node (lf 819750800901554310) (lf 828744804740546580) (lf 819750800901554310) (lf 819750800901554310)) (lf 14295916739) (lf 3211583)) (node (node (lf 14026940557) (lf 1026920777310191670) (lf 14026940557) (lf 14026940557)) (node (lf 3959873587) (lf 828759099465662500) (lf 3959873587) (lf 3959873587)) (lf 193520221159456) (lf 3424633)) (node (node (lf 101715631349911) (lf 1026932873280389196) (lf 101715631349911) (lf 101715631349911)) (node (lf 5033730115) (lf 118761215098948) (lf 5033730115) (lf 5033730115)) (lf 131407411962059) (lf 13422911560)) (node (node (lf 4228112407) (lf 8191029983444245594120) (lf 4228112407) (lf 4228112407)) (lf 129207314784459) (lf 3350935) (lf 918820090991149084)))) (node (node (node (node (lf 1335429) (lf 7822338307344378200092) (lf 1335429) (lf 1335429)) (node (lf 4362346513) (lf 8191102041038283653128) (lf 4362346513) (lf 4362346513)) (lf 114912724082829) (lf 3293455)) (node (node (lf 95117487743109) (lf 983080) (lf 95117487743109) (lf 95117487743109)) (node (lf 1417261) (lf 828750302432985110) (lf 1417261) (lf 1417261)) (lf 12618104419007622332438) (lf 3244363)) (node (node (lf 12013756563) (lf 128655343566906) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669479) (lf 14497021994) (lf 135802102669479) (lf 135802102669479)) (lf 7315693605) (lf 954846693215076376)) (node (node (lf 50031738724379) (lf 119854821228630) (lf 50031738724379) (lf 50031738724379)) (lf 56630687899719) (lf 16040911023) (lf 15301959780))) (node (node (node (lf 1409392645) (lf 981870488727535644) (lf 1409392645) (lf 1409392645)) (node (lf 12013838499) (lf 855758700554993672) (lf 12013838499) (lf 12013838499)) (lf 7449862223) (lf 3391773)) (node (node (lf 1187975) (lf 8412670155297269645356) (lf 1187975) (lf 1187975)) (node (lf 3288719403) (lf 8191210135125922136086) (lf 3288719403) (lf 3288719403)) (lf 122060489244874) (lf 3359067)) (node (node (lf 702645114753925252) (lf 15435874368) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 34638576050203) (lf 118760007991358) (lf 34638576050203) (lf 34638576050203)) (lf 135805726941383) (lf 1053928084040663068)) (node (node (lf 8043618171440365453450) (lf 8634112179761805312100) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 5436416071) (lf 13651140118577370775602) (lf 900803493189976088))) (node (node (node (lf 319495) (lf 1053942375476805672) (lf 319495) (lf 319495)) (node (lf 125355399856260) (lf 972858892767887372) (lf 125355399856260) (lf 125355399856260)) (lf 14027448525) (lf 3457325)) (node (node (lf 2214731789) (lf 8412553067204515938358) (lf 2214731789) (lf 2214731789)) (node (lf 1450033) (lf 828759099197227040) (lf 1450033) (lf 1450033)) (lf 6376087639) (lf 3211631)) (node (node (lf 711652314142883974) (lf 13422755912) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 105015911309471) (lf 122060287705182) (lf 105015911309471) (lf 105015911309471)) (lf 8121000009) (lf 100064618348598)) (node (node (lf 87971467575444) (lf 14497022075) (lf 87971467575444) (lf 87971467575444)) (lf 118761216090248) (lf 25233924214) (lf 8486457120597125791768))) (node (node (node (lf 900799099506311300) (lf 981901273039798312) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8486322024707295297670) (lf 972862191839690772) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 981901281160872082) (lf 3440961)) (node (node (lf 11879587985) (lf 119858981978166) (lf 11879587985) (lf 11879587985)) (node (lf 12550824099) (lf 828759099599880230) (lf 12550824099) (lf 12550824099)) (lf 6778806307) (lf 3187075)) (node (node (lf 119309428007063) (lf 128656551526476) (lf 119309428007063) (lf 119309428007063)) (node (lf 13624729795) (lf 8191291226307494019142) (lf 13624729795) (lf 13624729795)) (lf 15772434634) (lf 1026937272601968724)) (node (node (lf 10805829783) (lf 7010483398720960593928) (lf 10805829783) (lf 10805829783)) (lf 8634004080183119200394) (lf 3178761) (lf 10469310492))))) (node (node (node (node (node (lf 286725) (lf 8412535038512355262492) (lf 286725) (lf 286725)) (node (lf 14966579355) (lf 972865489569316872) (lf 14966579355) (lf 14966579355)) (lf 44535388921925) (lf 3326217)) (node (node (lf 614411) (lf 126450683002920) (lf 614411) (lf 614411)) (node (lf 3288670247) (lf 972865490374623252) (lf 3288670247) (lf 3288670247)) (lf 1531274456545656852) (lf 3195205)) (node (node (lf 1543675923) (lf 128655075131446) (lf 1543675923) (lf 1543675923)) (node (lf 20669939732) (lf 936849888703545382) (lf 20669939732) (lf 20669939732)) (lf 15369789635) (lf 3441021)) (node (node (lf 119309428007061) (lf 14227783764) (lf 119309428007061) (lf 119309428007061)) (node (lf 1017928978064261315) (lf 1071978771601277022) (lf 1017928978064261315) (lf 1017928978064261315)) (lf 7315693613) (lf 126452897726550))) (node (node (node (lf 1204363) (lf 8043735265026314502172) (lf 1204363) (lf 1204363)) (node (lf 725166411895472272) (lf 7010555456314998652936) (lf 725166411895472272) (lf 725166411895472272)) (lf 13960323212) (lf 3227927)) (node (node (lf 95118293049477) (lf 819749698234925100) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055082509) (lf 828752501456273430) (lf 26941055082509) (lf 26941055082509)) (lf 119311240331416) (lf 3178833)) (node (node (lf 1946361877) (lf 1026932871938015296) (lf 1946361877) (lf 1946361877)) (node (lf 7010591510958326464662) (lf 101166881472560) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15369781412) (lf 10201653272)) (node (node (lf 87421711769747) (lf 126451891093590) (lf 87421711769747) (lf 87421711769747)) (lf 127007083520195) (lf 16040730801) (lf 15704612970))) (node (node (node (lf 4630814725) (lf 126454307012636) (lf 4630814725) (lf 4630814725)) (node (lf 1351717) (lf 118756383162376) (lf 1351717) (lf 1351717)) (lf 13893198023) (lf 3244321)) (node (node (lf 1433739) (lf 8412697176895033917484) (lf 1433739) (lf 1433739)) (node (lf 4228243499) (lf 1071975468637208598) (lf 4228243499) (lf 4228243499)) (lf 761947) (lf 3408225)) (node (node (lf 954848893111279748) (lf 8486457146985404858440) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 104466155454618) (lf 114361557975108) (lf 104466155454618) (lf 104466155454618)) (lf 1108016365720846502) (lf 116557561364520)) (node (node (lf 15944730714125) (lf 15301804132) (lf 15944730714125) (lf 15944730714125)) (lf 4899512329) (lf 1859763) (lf 819738703118647320))) (node (node (node (lf 1630343) (lf 125351036977192) (lf 1630343) (lf 1630343)) (node (lf 88859811084653856798556166) (lf 7453205258689818394636) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 14027399313) (lf 3424565)) (node (node (lf 5435957257) (lf 8043681236124437119030) (lf 5435957257) (lf 5435957257)) (node (lf 11879702701) (lf 118757993775136) (lf 11879702701) (lf 11879702701)) (lf 122610177917086) (lf 3359091)) (node (node (lf 18143619768341) (lf 116561923440716) (lf 18143619768341) (lf 18143619768341)) (node (lf 35738356162593) (lf 999917877283504190) (lf 35738356162593) (lf 35738356162593)) (lf 1621361843262521384) (lf 116557292929088)) (node (node (lf 2214846491) (lf 7305577260705321746440) (lf 2214846491) (lf 2214846491)) (lf 99740291179273090748661770) (lf 893021) (lf 981868289704280088)))) (node (node (node (node (lf 286739) (lf 918820090991345692) (lf 286739) (lf 286739)) (node (lf 8191210140627843104918) (lf 6494001586253917896712) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 59928551710733) (lf 3260685)) (node (node (lf 1155085) (lf 1053967664244621352) (lf 1155085) (lf 1155085)) (node (lf 2751766537) (lf 101165002424340) (lf 2751766537) (lf 2751766537)) (lf 118761551708308) (lf 3211591)) (node (node (lf 10134659219) (lf 116560715481146) (lf 10134659219) (lf 10134659219)) (node (lf 34638307680279) (lf 8191210143922015158310) (lf 34638307680279) (lf 34638307680279)) (lf 15504007331) (lf 3383707)) (node (node (lf 119309428007049) (lf 8634103163766457532500) (lf 119309428007049) (lf 119309428007049)) (lf 55531042086981) (lf 61030076833839) (lf 1053962168901124186))) (node (node (node (lf 1597587) (lf 954848890963263516) (lf 1597587) (lf 1597587)) (node (lf 88521156264080) (lf 7674638242969750470664) (lf 88521156264080) (lf 88521156264080)) (lf 6376005711) (lf 3490073)) (node (node (lf 6346382602072256233604) (lf 109962706092076) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11068532859376786243596) (lf 909809593067323414) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 50033349713947) (lf 3375445)) (node (node (lf 86321931657363) (lf 14227767360) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653869361651826838) (lf 972886382974910512) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7449927719) (lf 900805696709787676)) (node (node (lf 120407060603027) (lf 983126) (lf 120407060603027) (lf 120407060603027)) (lf 1035937878814244998) (lf 974947) (lf 1138808))) (node (node (node (lf 10000375941) (lf 94562295316520) (lf 10000375941) (lf 10000375941)) (node (lf 6778363941) (lf 8191246156226359771144) (lf 6778363941) (lf 6778363941)) (lf 16040714439) (lf 3227943)) (node (node (lf 1695879) (lf 8634103141776224976940) (lf 1695879) (lf 1695879)) (node (lf 7449600047) (lf 855785094605422618) (lf 7449600047) (lf 7449600047)) (lf 761941) (lf 3424613)) (node (node (lf 84023517438318590189256710) (lf 119860189937736) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564735) (lf 118760544862278) (lf 1564735) (lf 1564735)) (lf 9076870067985174806694) (lf 126452897726504)) (node (node (lf 10478164980977407000588) (lf 720650715424620552) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 119310502125705) (lf 8121147495) (lf 1026904284635594776))) (node (node (node (lf 79791760605864921497911300) (lf 1035937872303685672) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005338427555) (lf 909828289194442764) (lf 127005338427555) (lf 127005338427555)) (lf 6107603027) (lf 3359035)) (node (node (lf 9731940489) (lf 112162400469046) (lf 9731940489) (lf 9731940489)) (node (lf 450611) (lf 1071975469308297248) (lf 450611) (lf 450611)) (lf 193520355475536) (lf 3252619)) (node (node (lf 1261025489527685128) (lf 119860458373196) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 175926222913568) (lf 118760543928388) (lf 175926222913568) (lf 175926222913568)) (lf 61030076604459) (lf 981894679258415176)) (node (node (lf 2080595991) (lf 828744803935240200) (lf 2080595991) (lf 2080595991)) (lf 129206509478091) (lf 3195139) (lf 774704900767809564)))) (node (node (node (node (lf 1106053) (lf 10469507100) (lf 1106053) (lf 1106053)) (node (lf 4362346525) (lf 7305658325498614562824) (lf 4362346525) (lf 4362346525)) (lf 59928820162573) (lf 3211535)) (node (node (lf 81000834017446539126980612) (lf 15435874344) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 58827831894059) (lf 972891878654083092) (lf 58827831894059) (lf 58827831894059)) (lf 52232641372183) (lf 3342663)) (node (node (lf 10403111059) (lf 119859250413626) (lf 10403111059) (lf 10403111059)) (node (lf 101717107957927) (lf 8781559997477323096102) (lf 101717107957927) (lf 101717107957927)) (lf 7315693667) (lf 702645114081869848)) (node (node (lf 7969822190145161576584) (lf 1053958869091172436) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 97926681115943860034904068) (lf 16040943823) (lf 125353386246244))) (node (node (node (lf 1409359877) (lf 10469687324) (lf 1409359877) (lf 1409359877)) (node (lf 3422855203) (lf 936849886690279432) (lf 3422855203) (lf 3422855203)) (lf 7449731147) (lf 3277083)) (node (node (lf 253969) (lf 8633995055385167888428) (lf 253969) (lf 253969)) (node (lf 11611177100) (lf 101165136642070) (lf 11611177100) (lf 11611177100)) (lf 122610245066955) (lf 3539285)) (node (node (lf 117108525703317) (lf 14630469696) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416630936) (lf 891817192172601406) (lf 12416630936) (lf 12416630936)) (lf 131407143526599) (lf 981870490002604060)) (node (node (lf 6862900449933387776138) (lf 1053962167626055770) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 44535120453701) (lf 1007667) (lf 702645112806801432))) (node (node (node (lf 1105927) (lf 11543085096) (lf 1105927) (lf 1105927)) (node (lf 94569074278532) (lf 5903624713299868942348) (lf 94569074278532) (lf 94569074278532)) (lf 5436465229) (lf 3244331)) (node (node (lf 7600842271574581133446) (lf 1053936878858616876) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819226791) (lf 828753601639006240) (lf 12819226791) (lf 12819226791)) (lf 6241820701) (lf 3359083)) (node (node (lf 100615985504407) (lf 1035937873511891016) (lf 100615985504407) (lf 100615985504407)) (node (lf 35738356211759) (lf 118760813297738) (lf 35738356211759) (lf 35738356211759)) (lf 8121016393) (lf 1105960)) (node (node (lf 86322065875085) (lf 936830094608564244) (lf 86322065875085) (lf 86322065875085)) (lf 114362699792520) (lf 7986667575) (lf 918817892639277080))) (node (node (node (lf 110511187435657) (lf 1026932871938015272) (lf 110511187435657) (lf 110511187435657)) (node (lf 1035923583015338118) (lf 972859992816402452) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 14295916691) (lf 3277119)) (node (node (lf 10805715081) (lf 12214517814) (lf 10805715081) (lf 10805715081)) (node (lf 12550856883) (lf 855785095276511268) (lf 12550856883) (lf 12550856883)) (lf 1859683) (lf 3449251)) (node (node (lf 119307817394327) (lf 125358016593996) (lf 119307817394327) (lf 119307817394327)) (node (lf 5570601027) (lf 122060286967876) (lf 5570601027) (lf 5570601027)) (lf 130857656139978) (lf 981896878281670732)) (node (node (lf 6375596055) (lf 6125039683181291503624) (lf 6375596055) (lf 6375596055)) (lf 129207314800843) (lf 3416479) (lf 954848888546983964)))) (node (node (node (node (lf 1597573) (lf 8043699236229295472668) (lf 1597573) (lf 1597573)) (node (lf 87045020344130017658339344) (lf 792708304429465608) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 13960323274) (lf 3326223)) (node (node (lf 112709673787525) (lf 7527091331768779194412) (lf 112709673787525) (lf 112709673787525)) (node (lf 26941055131685) (lf 7305631311597431685142) (lf 26941055131685) (lf 26941055131685)) (lf 119311307448473) (lf 3293515)) (node (node (lf 14161240211) (lf 12483231802) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841255) (lf 122058139484202) (lf 105015642841255) (lf 105015642841255)) (lf 6778560549) (lf 981868290979348504)) (node (node (lf 50031738740763) (lf 14630469718) (lf 50031738740763) (lf 50031738740763)) (lf 98530627489893313900199942) (lf 131407411994831) (lf 126452897874022))) (node (node (node (lf 2483134469) (lf 119857237147676) (lf 2483134469) (lf 2483134469)) (node (lf 15235063971) (lf 8191210127429340741640) (lf 15235063971) (lf 15235063971)) (lf 14027448523) (lf 3440925)) (node (node (lf 1302673) (lf 8634031084182186917932) (lf 1302673) (lf 1302673)) (node (lf 3288719399) (lf 891795194289618966) (lf 3288719399) (lf 3288719399)) (lf 122060489244826) (lf 3391835)) (node (node (lf 7822122132367603810436) (lf 15704342592) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11585104751532957909034) (lf 999903583229689918) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 135805726941351) (lf 85770967646236)) (node (node (lf 8043618172539877081226) (lf 1035953266674679908) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 44535120453641) (lf 2023651) (lf 981868287690604568))) (node (node (node (lf 581639) (lf 12214255656) (lf 581639) (lf 581639)) (node (lf 1026915284114751620) (lf 693631311247785996) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 14027448521) (lf 3178801)) (node (node (lf 3288473613) (lf 837769594302578742) (lf 3288473613) (lf 3288473613)) (node (lf 35737416622121) (lf 855785095008075808) (lf 35737416622121) (lf 35737416622121)) (lf 52232909938767) (lf 3285391)) (node (node (lf 819738705199775878) (lf 8412670172889455689804) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015844192430) (lf 130856380727406) (lf 105015844192430) (lf 105015844192430)) (lf 8120999977) (lf 12214919222)) (node (node (lf 87971467575436) (lf 630578719186059272) (lf 87971467575436) (lf 87971467575436)) (lf 1663051) (lf 1007723) (lf 1026904284635775000))) (node (node (node (lf 900803498022609030) (lf 1035944469373550632) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 26940786663461) (lf 6051252713483388846100) (lf 26940786663461) (lf 26940786663461)) (lf 1744981) (lf 3506497)) (node (node (lf 14027071633) (lf 8634103147273783115830) (lf 14027071633) (lf 14027071633)) (node (lf 12550824083) (lf 855785095410728998) (lf 12550824083) (lf 12550824083)) (lf 7181492323) (lf 3219847)) (node (node (lf 101715631349909) (lf 13691191372) (lf 101715631349909) (lf 101715631349909)) (node (lf 14161600707) (lf 999917877820375110) (lf 14161600707) (lf 14161600707)) (lf 7315742821) (lf 1035944471856726100)) (node (node (lf 12819112095) (lf 720650711733633032) (lf 12819112095) (lf 12819112095)) (lf 8634058124478226456714) (lf 3211529) (lf 8412490002516081475612))))) (node (node (node (node (node (lf 548869) (lf 819740902141902876) (lf 548869) (lf 548869)) (node (lf 12819095703) (lf 6125057697579801018376) (lf 12819095703) (lf 12819095703)) (lf 44535388921869) (lf 3178765)) (node (node (lf 1155211) (lf 704552) (lf 1155211) (lf 1155211)) (node (lf 2751782921) (lf 828752501322055700) (lf 2751782921) (lf 2751782921)) (lf 119311307530389) (lf 3227973)) (node (node (lf 1812111379) (lf 12214796342) (lf 1812111379) (lf 1812111379)) (node (lf 169328146415636) (lf 118759605190694) (lf 169328146415636) (lf 169328146415636)) (lf 15369789603) (lf 3473789)) (node (node (lf 101715631349897) (lf 8412697198885266473044) (lf 101715631349897) (lf 101715631349897)) (lf 46734412161093) (lf 7315497005) (lf 1106006))) (node (node (node (lf 1335435) (lf 8412670146501176623132) (lf 1335435) (lf 1335435)) (node (lf 88521290514584) (lf 792708305771692040) (lf 88521290514584) (lf 88521290514584)) (lf 1695823) (lf 3277079)) (node (node (lf 112710479093893) (lf 1026915279751872556) (lf 112710479093893) (lf 112710479093893)) (node (lf 59926672416805) (lf 828753600967917590) (lf 59926672416805) (lf 59926672416805)) (lf 1794139) (lf 3211601)) (node (node (lf 5704458261) (lf 112158239719488) (lf 5704458261) (lf 5704458261)) (node (lf 9076653869361651925158) (lf 118759605272624) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1876132) (lf 85771235426332)) (node (node (lf 102815008792731) (lf 15435874390) (lf 102815008792731) (lf 102815008792731)) (lf 127007486189767) (lf 1712305) (lf 983047))) (node (node (node (lf 9463472261) (lf 128653330300956) (lf 9463472261) (lf 9463472261)) (node (lf 3020202019) (lf 999873890375729160) (lf 3020202019) (lf 3020202019)) (lf 14966972619) (lf 3277089)) (node (node (lf 1695883) (lf 8634058105779951190060) (lf 1695883) (lf 1695883)) (node (lf 7449468971) (lf 720660605593452570) (lf 7449468971) (lf 7449468971)) (lf 6241869909) (lf 3440993)) (node (node (lf 1237015) (lf 954873080219074632) (lf 1237015) (lf 1237015)) (node (lf 12752216218) (lf 14497022020) (lf 12752216218) (lf 12752216218)) (lf 1071983720075411622) (lf 119856096297000)) (node (node (lf 18143888187405) (lf 128658296356966) (lf 18143888187405) (lf 18143888187405)) (lf 5436416009) (lf 1728691) (lf 100065759117336))) (node (node (node (lf 1122313) (lf 8053588008) (lf 1122313) (lf 1122313)) (node (lf 88859811120685952419553286) (lf 828753600296828940) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 941365585509941392) (lf 3506485)) (node (node (lf 3288604689) (lf 900819989085880374) (lf 3288604689) (lf 3288604689)) (node (lf 11879686289) (lf 972886381901168672) (lf 11879686289) (lf 11879686289)) (lf 14966964382) (lf 3391859)) (node (node (lf 13745439023113) (lf 13690912844) (lf 13745439023113) (lf 13745439023113)) (node (lf 175926223028272) (lf 1071975471321563198) (lf 175926223028272) (lf 175926223028272)) (lf 1925227) (lf 125353386082368)) (node (node (lf 2214846487) (lf 7674512142180183867400) (lf 2214846487) (lf 2214846487)) (lf 99740291233317385788735498) (lf 208915397443676) (lf 119856968712216)))) (node (node (node (node (lf 548883) (lf 981870486714056732) (lf 548883) (lf 548883)) (node (lf 1318945) (lf 828753600028393480) (lf 1318945) (lf 1318945)) (lf 51132727140421) (lf 3293453)) (node (node (lf 42334217805837) (lf 125352379449384) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288670217) (lf 118759605043220) (lf 3288670217) (lf 3288670217)) (lf 14295908500) (lf 3227975)) (node (node (lf 10403094675) (lf 981886979388653626) (lf 10403094675) (lf 10403094675)) (node (lf 34638307581975) (lf 891803990382641190) (lf 34638307581975) (lf 34638307581975)) (lf 15772442819) (lf 85770966892555)) (node (node (lf 6789122479188201341064) (lf 1026937271326900308) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 97926090784102505085681668) (lf 13503516619794991923246) (lf 14630838362))) (node (node (node (lf 1597603) (lf 116558702215196) (lf 1597603) (lf 1597603)) (node (lf 1335331) (lf 855785093397463048) (lf 1335331) (lf 1335331)) (lf 7449747535) (lf 3162395)) (node (node (lf 7526974222789667537028) (lf 7822338316140471222316) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318390243469) (lf 7453277321781414592534) (lf 97318390243469) (lf 97318390243469)) (lf 104576584825608357357961290) (lf 3391829)) (node (node (lf 117108257235091) (lf 125351037157440) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653868811560468630) (lf 999917876343980080) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6912794663) (lf 918820095219302428)) (node (node (lf 120409073885339) (lf 1026940569861783642) (lf 120409073885339) (lf 120409073885339)) (lf 1035941177416278150) (lf 974931) (lf 702645107438092312))) (node (node (node (lf 11074117765) (lf 1026915279751708712) (lf 11074117765) (lf 11074117765)) (node (lf 88255274378863047984037892) (lf 972891877848776712) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 16040845519) (lf 3309863)) (node (node (lf 1433759) (lf 1026915281094344748) (lf 1433759) (lf 1433759)) (node (lf 11879702695) (lf 118759605092378) (lf 11879702695) (lf 11879702695)) (lf 761933) (lf 3457381)) (node (node (lf 84023517546408279781031942) (lf 8486529204579442917448) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35738356244535) (lf 999907981276201030) (lf 35738356244535) (lf 35738356244535)) (lf 8121016421) (lf 126453166161960)) (node (node (lf 10478164982626875768844) (lf 720652914447876108) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 119311039013001) (lf 8121147479) (lf 83570937298968))) (node (node (node (lf 79791760605869319544422404) (lf 109959216431144) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 127005875298467) (lf 936849886958714892) (lf 127005875298467) (lf 127005875298467)) (lf 6107619411) (lf 3391803)) (node (node (lf 10805715085) (lf 8634031089679745056822) (lf 10805715085) (lf 10805715085)) (node (lf 483379) (lf 6494001601647080685604) (lf 483379) (lf 483379)) (lf 193520355475488) (lf 3375481)) (node (node (lf 84122774184073) (lf 8486529206778466173004) (lf 84122774184073) (lf 84122774184073)) (node (lf 1597507) (lf 999907975236206660) (lf 1597507) (lf 1597507)) (lf 109412288176133265261609034) (lf 109960223457352)) (node (node (lf 4228112411) (lf 675614715459846152) (lf 4228112411) (lf 4228112411)) (lf 120410282221763) (lf 3227907) (lf 819740897712603164)))) (node (node (node (node (lf 1138821) (lf 900805695434719260) (lf 1138821) (lf 1138821)) (node (lf 2214797329) (lf 7453232278088559411208) (lf 2214797329) (lf 2214797329)) (lf 100344827939109294114947084) (lf 3244303)) (node (node (lf 81000834017453136398098442) (lf 128650914381864) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 90067113590792198824411146) (lf 999917874464931860) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 12618104422856248672326) (lf 3162443)) (node (node (lf 12013723795) (lf 125356808634426) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091751) (lf 8781650069469870669862) (lf 105015777091751) (lf 105015777091751)) (lf 6778806341) (lf 918817896196046872)) (node (node (lf 7969822190145161560200) (lf 128657088397396) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1630279) (lf 16040943791) (lf 15301927012))) (node (node (node (lf 2483101701) (lf 8412697168098940895260) (lf 2483101701) (lf 2483101701)) (node (lf 2886000675) (lf 118759604944904) (lf 2886000675) (lf 2886000675)) (lf 6375989319) (lf 3293467)) (node (node (lf 81605370723245044590002182) (lf 918828890037256236) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 96768634421388) (lf 118759605059606) (lf 96768634421388) (lf 96768634421388)) (lf 122610245066907) (lf 3359063)) (node (node (lf 117108257235077) (lf 125352379449408) (lf 117108257235077) (lf 117108257235077)) (node (lf 1515672) (lf 909831590682116158) (lf 1515672) (lf 1515672)) (lf 131407143526567) (lf 1026906486276390940)) (node (node (lf 8043492070650799079562) (lf 128657491050586) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 4899528773) (lf 811059) (lf 85772107743256))) (node (node (node (lf 73735) (lf 837769590141796392) (lf 73735) (lf 73735)) (node (lf 125355869642914) (lf 666609713483513868) (lf 125355869642914) (lf 125355869642914)) (lf 5436448841) (lf 3309867)) (node (node (lf 1187857) (lf 128654404042796) (lf 1187857) (lf 1187857)) (node (lf 16040452263) (lf 8191102054232423186464) (lf 16040452263) (lf 16040452263)) (lf 6241755165) (lf 3457387)) (node (node (lf 100615985488019) (lf 126457259802696) (lf 100615985488019) (lf 100615985488019)) (node (lf 11732412989545260630046) (lf 999910180299456586) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 8121016361) (lf 327691)) (node (node (lf 88521223348365) (lf 999880489391865876) (lf 88521223348365) (lf 88521223348365)) (lf 118760746303624) (lf 16577781943) (lf 8486421091800106762264))) (node (node (node (lf 684626317392527492) (lf 1035940071326973992) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1035927981061849222) (lf 693635709294297108) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 14698569923) (lf 3350935)) (node (node (lf 11879456905) (lf 8634058111277509328950) (lf 11879456905) (lf 11879456905)) (node (lf 12282388643) (lf 118759605174308) (lf 12282388643) (lf 12282388643)) (lf 6913040483) (lf 3506553)) (node (node (lf 101715094462601) (lf 126457528238156) (lf 101715094462601) (lf 101715094462601)) (node (lf 6644342851) (lf 8781560015069509140550) (lf 6644342851) (lf 6644342851)) (lf 15973834978) (lf 13691347020)) (node (node (lf 6375858207) (lf 720650709988802568) (lf 6375858207) (lf 6375858207)) (lf 129207314768067) (lf 3449251) (lf 1026906483658653724)))) (node (node (node (node (lf 1204359) (lf 8412634117704157593628) (lf 1204359) (lf 1204359)) (node (lf 88521357631641) (lf 909801896485928968) (lf 88521357631641) (lf 88521357631641)) (lf 114362968260748) (lf 3227925)) (node (node (lf 95118293082253) (lf 819749695953223724) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055131661) (lf 7453205264187376533526) (lf 26941055131661) (lf 26941055131661)) (lf 14564360392) (lf 3342667)) (node (node (lf 7748434236364146507923) (lf 1026930672914726976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642841239) (lf 118760812396586) (lf 105015642841239) (lf 105015642841239)) (lf 13134568224772871192612) (lf 1026904287253135384)) (node (node (lf 85231410240267290920763402) (lf 1035953265466703958) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 98531217785703672605851654) (lf 1076488969238724782) (lf 15436144742))) (node (node (node (lf 4630618117) (lf 8634103132980131954716) (lf 4630618117) (lf 4630618117)) (node (lf 12013854883) (lf 891787497708224520) (lf 12013854883) (lf 12013854883)) (lf 14027448519) (lf 3490077)) (node (node (lf 1433745) (lf 116559775957036) (lf 1433745) (lf 1433745)) (node (lf 4228259887) (lf 909809593067536406) (lf 4228259887) (lf 4228259887)) (lf 122060489179290) (lf 3440987)) (node (node (lf 954848893111279762) (lf 983104) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 11585104749883086422042) (lf 1071961177267748926) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 131407143297191) (lf 10470088732)) (node (node (lf 1286173) (lf 126459138850916) (lf 1286173) (lf 1286173)) (lf 4899528713) (lf 2023635) (lf 83570937102360))) (node (node (node (lf 1122439) (lf 102262634922024) (lf 1122439) (lf 1122439)) (node (lf 125355869642884) (lf 7453178237092054122508) (lf 125355869642884) (lf 125355869642884)) (lf 14027432137) (lf 3211569)) (node (node (lf 5435957261) (lf 1026920777310011446) (lf 5435957261) (lf 5435957261)) (node (lf 35737416605737) (lf 118759605141536) (lf 35737416605737) (lf 35737416605737)) (lf 14967062734) (lf 3309935)) (node (node (lf 819742003801809030) (lf 8486457149184428113996) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 105015844192414) (lf 1071978769453793374) (lf 105015844192414) (lf 105015844192414)) (lf 6778593321) (lf 1035930178205564986)) (node (node (lf 86321998758028) (lf 5903624711100845686792) (lf 86321998758028) (lf 86321998758028)) (lf 50033081294923) (lf 1007707) (lf 1035911484024733720))) (node (node (node (lf 106507) (lf 1053958868151468072) (lf 106507) (lf 106507)) (node (lf 22542605918217) (lf 720657307058569236) (lf 22542605918217) (lf 22542605918217)) (lf 1531274456545771588) (lf 3522881)) (node (node (lf 14027202705) (lf 125356540198966) (lf 14027202705) (lf 14027202705)) (node (lf 837769598262853778) (lf 101166210383910) (lf 837769598262853778) (lf 837769598262853778)) (lf 6913024035) (lf 3375485)) (node (node (lf 119307817394325) (lf 1026937269984608340) (lf 119307817394325) (lf 119307817394325)) (node (lf 15235342531) (lf 1071975471858434118) (lf 15235342531) (lf 15235342531)) (lf 7315742797) (lf 14228185172)) (node (node (lf 14966595743) (lf 7305631303900850290696) (lf 14966595743) (lf 14966595743)) (lf 8634058123378647646346) (lf 3227913) (lf 774704905868115996))))))
set_option maxRecDepth 524288 in
private def p22524 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ace36586b28d471b2c351463f8d9618fa36ac6e30dad1a8637186a08d9f1b8c36746778e1a1b522c4c6770b111b7633b86e08da719dc36946ab8cee1aaa344c6770d111b0e36186de8c8f1b7432345ed8dfa17b2342c6fd0d09179e38585e68e031c242f346eb8e02179a36cc7070bcd17be38285e68b771bac2dd45898db21622009c5ef002517b62f680128bd317a40094c05821201646024a8383ca2a0a62cc0ed008e300a617c063185d30e62ef8c38974f01945d343f981160fe2059c087016502c604380b084e7018c13943fb81160fea1ffc08b07fd09ee031827a84ef018c13b427580c609d213cc06304f10eae03283aa82b301840ac416180c2058203cc05f00f101f602f807c815f021c05740ad810e02b20adc06102b501ee02f807a972302245c841b7811206da0dac089036906ee04481ba875b01941d643af80ca0eba5ddc37b17752eb60258bac98470b646114bf782c630aa541c081020e07040cf4a658a1e00c232dc6e30cb5057e030815e94b329940e181c114b1299653281c51505193602380ed00be2fda26ec4dd0c9a0d5a1d8c0650761315e0ff84e697872f0c273469f8cee1a7a5e7c04b179d01de024807698ab117c20e462f8df618ba629c10502ca052a30cc1fb01a912b602f804b00f512a625684a90dc902de30c80b69763012c5d84c5188de2e8a03bc16f00ed313e06a802502b531361b2821c8c271a2c2fd45eb816e17ac3094c4b979a1532133c267016d1a6637e869887fb022c1fe4c4981e20352002c057016e184c37d85fb00da001412f4c4785ce0352606c0b7181a05325fdc0f117f51006045840097f7018c16780d48dcf00cc04a461b816e186c36186df0b2119562ff86548cc317fc354464f8c2602da12fc25f04c9193662380b68c071c0c37385ba84c717fc330400382d2038414182bd0005003602b8039078a01aa001c05700061b0c3278263001a00145fd400380ae180c314800284cf19341334c478c3219d636e8674988b18943194c43821a31020aec06102b93106030820902b51a1e37686868d2b19dc34a46158c2a02da600c33b016e30040cf4c3f98620db261ec05701b202440358c3b8bfe182a14bc33b052d30e6262846f09b612c237fc0630dfd30de1688360986b020c14b466f8e0619ba32bc6ab0cee1842307c6570d86183a619c0f1055e0ba260ec08701e20abc60e4c318de619ea617c2cf04e530b62f386f10e061c02609c0bd0192304a615c061021a057237fc2cf0dfd1b1e36384ee8d7b1c0c35e46f38dea1bca614c61b016d1abe38186ae984f0bbc1824c2585de0c0a2fac5f50bcd301e0778c069847110c06a4c1b889e13925ffc0ed18352fce05e80c317e5194e14c80b717fe194a610c6450bff1bb42ff4c1f838208720a7c059016e30340a7466d8e1a19b25cfc0fd0455197e329865f05c5182637e86088cbb197417146e58b76179c5cf86e4983b013c0564c0b8dfa194a326cc0b0c99305e02d8c169837021c02380ac8c3b011c02481de8be71a5405b85f30c39185e30b80b68d1f1bb43474c198c9e1b0c3494c17846e099260ac1091811000e03480030295197e37e865e9827012403b4c118116303e21e80d49813302405b46258dda1892606c62518171bb430b4c098c32189c0a54c07810e075c5f946218df618825fbc16300ed2fd605b8bf50bf518d636e86348c972fdc3254c0583da052a601c05f00ed18c637e86308d171bec3454c018c622ffe37e8614837302240dc4bfd817a0ba25fdc14b00d22fe63108bf78df617ea5dcc08b177117c62f8864e84bf193c05b85f10c35095e12b801b04bd197605b865d17eb1bec3094bf3809a02b237fc23904e50d7e37f85e6837b02240de435d86be033c1ae4bf181a20d82120c23f048217222fcc4810d66176c2fc86f6814302842124bef833607225f6c12103212f865f0866c97d71bc4331c7030cc51a9616d83668bd717ac352845897d3082c1b080d309cd2f9e33e836897cb08f4018466b8e1a19aa332c21506d117de33283690bee19ea5f1c305177b179c5de86648dd31ba42dd46b18dea1ac2316c5f90c591ab635686bb8e1a1aea5f0c70d0ddd2f7e07d82e897bb16ec35f86f50dd11ade38686b697b718f45ecc6f50cc92f5e1f9841c97ab13b4363c6f30dea1b1a5e9c46b08fd2f4611d8348979f017c07b807697570dec5d54bcd811611141bd84009797043409d4bc9949e0eec5254bc7827600ac12d4bc585c6192c37d865c978703040688224875301941d446278dba189a5e0c0c7019a00c25dfc5e70d9a2ef637a8704847b08ec11e85c89777019422283a89773111c2004bb780be03f40c483cf00f12ed622780d4976707fc2704bb181ea017c0c38076894b05fc252422d817603241144227845a02f41134baf819e08a25d6c05f01ee01ea5d5c08b088a0fe2271c1ff0445137e27180d109bd2ea622084e4974f10fc1e583a8974b179c1b387010e0619e22fac7050bee199438085f50de22e2a5d1c4c90bbe0f842bf8ba1895e179c35d8b9f8e1a1bfa5cec5e70cb61b8c3834b9b8b8e16fc100820306512e662ef84c907c212ca5cbc4c509612e56089811d03b52e4e2e785da972304740db4b8f8ba2176a5c6c47308ea00c25c5c5db0b620c0a5c4c5e105e60d3c19e4b87898a177c26d846f095d) (q (ReplayFast.packedGroup 6 0x2a060308a7300be27e2539ca8102d205ac5394a819502059c54d49f380c2017c4f9830f14792c4e5c08b130a562c5a5c0c52f0a5a2e02398c1af03b51c4e331830485071cc4389427f850609fc5794d65857a097a6b1c2f506893586100817902b5357e1188265859609926aec04701da01e21d5c44d0755356e2ce85090a85356606080bf0b3d355e07d82289aab0b0406e86169aa70904139469d87ca163c361869c9aa3020c5104d4f870617223c8c4b9175509a616182688dbb07540a2465981da01ea170c0850ada08dc17082650dba1942170c2e105330a6432c86dd8dba163a170c2e10f22163a2b9c4490ae60e0c1fd47198db21b542b747138e2604a438c4731824a049c3984c4f80c2313a60cc3d718320f6a698c5af0b6234c26a6c5010a411b4635186d09a97140c2bb4d4987da10826a3c0ab056535165078aff07722c026a1caf9160615b45854d418bde2f64181464b8c9601b269fc4d1185934f60458089097d34ee68784ee8b7716ec359847e9a730c1469bc6690df2176a69ac087002e009c699c25b056933c604382b298530bb41824bbd886a186a3c8c6c318511d3e3c8874b0a9e1d3a3c8c5570aba1e4253fccf10bcd298e1248a5d977a309252bca5d14ae070c0e28a7e94af29740438a570382298a668c4cd0e0217bc3598cd094ef0f84257471b8116022453b47158e2a0494094871a8e2b1c5409387329a631204697c3051a5b19a435a4ac7810e02240ee4a7788e2130252ec0870112297456381c714ed0cf62f0833c9a570bbc5f14d2999d611fa693c5f307392fe60068bf9029519b61678d228557198c34b82ab06110cf62c0829306be19b419e4d25970e136c35e86c509dd348e11c82749a430214219864e9a3f03ec68ec1fd01a9346e07d8d1983fe035268bc3690cf219ec33186f3171532b627c851e874310ac1de8cad0741345625583e29a2718d430680929a2307b4084819e8cc3198422c4d0f8d921c02686c5771799342e08d81bc981b01646064c4583da067c622814c9a1303d40c480789a0f142c2eb85c89a0b028c1594d03857608cc14e82989a0310e4295839e99ff080408a816099e711146794cfd81e202c267dc0ab03c133e62358480828b043c0da413f828a006409f4cf799c2122267ac471091133ce1bd83aa99e319040e64cef81e602c2676c2ed0cd20c0a675c6b30e0133a626284ee99cf11c42454ce588e2123a671c6d90daa15c2670c5c30a41337e0d78cdd87e6130266dc3f30975336631f870099af1b142764cd5835e12f2669c6f70bb5334637984810b5e176a667c21909e5333609c848e9997141c2828030997b134465e4cc9890204840f08425041e114c2794cc788e212ea623c2e5188d32e62638cb8986330c41b44cc5826a122a661c34d06d133062f385ab0bb50cfe177833e985b30b42ed4cbf997618f265ec08100fe072e10a81ca8d7f30e435f8cbb8de6176a65cc46d096532de02d86930d1e17c430b800904c932d604284350c9d32ce04380ef01a932c600c8254995f0cec1ab4cad8c2601b2655c03901c60a3c1e2806c995314242ba4ca780720ee41cf861300d5329602380ae9723080408a81b4896f12dc5c84ca383e60c3c0a541d1821e07e40e881b49943037c01f84130129327e0da81b9023a12ea64ec1d7044d326e1e7807c9933081c0ad4a658a22299264bc4a709c1325622084e6992700b408881130762324629a853b0b910dfe1bf837d0b91300604182c51801192e3258264991f10fc1d546cd8d9a1afc2574bdf85a22f7a646cbd104b5322e1e68078991310b43274c8780c2081c06a4c8580660f0c209806b187730ec0494c8384120562640c019180531fe281852098fb31d41b04c7b85a60ba230cc0610c3131e6163861698ef0cec0f7819e98eb0d8c639c2f506912ed61058bb498e30dc41ce4c6f8b2a0352636c10d02c1308e1038061184531ae22583b0976b0b645da4c698a0615ea633c61f0c153196177833c98c7104c0494c61805e096a62fc43f0751317621f846698b72f141324c538096300a61ec371073d306621f83b0978f0b641b04b97977e147a386c4970d7216ea32ac65500d91c2e2f387098cfe0da2383c1f10c9d1c1621784588e070b641b1465f85760a74119865f05311bf60248c028df71c0436484ec8deb03f423346ed821a056a375c16918090cb61d984a2864b0c942e0832c8dd330641cf425f80b6097a133c05b04cd0a5e04182968dcf01fc61e46e380a22f1a370c1e718a5000e0f380028dbf01fc373406d80ae01b2034c05700d101be02b806e80d7015c03545718bba15c22b7c5dd0add12be2ef84ae833f02040cf409580fe025204cc07f01310a660418298834302040d0439f80ba0e7a048c07f01210f9604283e4873b01741ce43a380ba0e8a1d0c05d0741068e04081a284d3016c134426580b609920a6c0590299052e02c814a87c702141f1409380fe024a04bc07f012d0f9e04283e6867b178419e44b38bbe12ca258c5df09611b5e2ef8b96867f178419f407780c201da366c6f50dd11b2e37a86cc8d2f1c0c375463b8e0618ea009c6ed0025192637686488c3f1bb430f464f8df6193a2f4c6fb0bd11a0637d86968cff1a0433f46718d0219c2334c6810cd1190634086408d931b2c36446c18d961b0235cc6cb0d71) (ReplayFast.packedGroup 6 0x17742be8b6c93af2a1454a84e9152d275624085b90609274e0948a7f13ae275427489d296db13e46714a7f825229fa5b5c215061d1a7621a869c96d307bc6004b5f80fe35521d0c0e507412c761628cae961f113464949f78afa27da4fac5cf13e9025601e809495c70efc5b64abd81be318a548c2d11a3d29c60848c449493037c6424297858a0a5a373c0330dcd284e11f8a1293c710a44f149dd840a27723c2c03b0f09291e2be8cac948704546b04a41899a33e2370c0590dc11b7e06c86de8cb3011c32c44b7840a12da512ca25015d28ee67283fc946b06bc25f4a33835e28b625e8a2b8b8e0d22058ca25016202cc0608a1f07f9289e0408083067d289600e804d19ca0ffa50fc1af13dd287635d84b2943708e41394a178056006412d4a13862a09da508c23904ed28062eb832b13ff17142a449fd8a06148a0cbc15f18da065a134c23704d127ee028814293ef0e3465649f588d6126a4f9c5d70a02150a4f5cbc9077e27aa076c0ed194927be23884bc93cf132c5f749e58a1a00c24f1c373080a0f8a022c045078214741c849dd888e35e23cec0fb04551926167827484cb0bb437240698a660992005c069077e002c034805f00c20edc4f7424f8c1619241274399898e11b423f400b9466002c19b430f9a1e13ca133c5930a8d002e51a8c171466062c0b1800b020a01a41d980cd0176018c02f805513c6279c4ff8267061e079c233840308360edc5098a2713ba0af407381c70f3a18241cc430f80be0edc4fe426780d2305c51a89e713fe278c519818b02c6002c082806300be01541338a0108620de44f28a1313fa289c51d82bd03ce039c18749e5820a018c02f8055008627cc4fa89fb1946188c4f289f693e7010c082806300be01544f98a25141a328c31189e5143927ce082812107660334064806300be27cc50882bf1486125450d849f19ca13824f9c0e703ce041406680c900aa0af46048a43092a139c4f94a0180be28b2133c069182e28d44f389ff13c628cc0c5816300160414031805f00aa099c5008a17148228ac0f383710086039c15e839913ca287a521c1e701ce303251fc2550a49099e0348a33182e28d44f389ff13c6062c1334a298846119a133c43101960324031805f076e284c4fe8a270a5e079c0738285057a2de413349ff93fe021402f8a29083628b61db8a4093ff01fc02f83b713b9279e0348a3500be278c5168c171466062c4f38163001627fc51f82bd01ce017c6a8805f1486010c1b881e7147e041402a839913ca28821ccc623073218524ffca35182e28cc0c589ff13cd0e661cc814c93c728d42d389e2947f018c02f8d81142528d61df8068946701a402f8d7d1b0928a61d980cd0176119a50acb5f16ae15b458e432d83ea12540a6406980ca0cb45b78069065a01946ba8b6c80d30cb40348065078a2b8a034c9ff00d20cb403283c516d5280e23586b98b9e125c35c8cd280d301a40f3832d00c201941e28abc80d30cb400583b3019a02ec2338a151406100c0b580e1006a01941e2828700d217f4304878514e1280e06680bb0766119c20d816b01c200d403280550b42280c16583c5050e2da465a8068942b0cb40328063078a2c3a501c3c516e127fe2748a468f0b071c3c249e5810608dc2f6479d80761e1606d80928e93187c319454b8076036c633432d865a152c3a447538a421d362e1848e8e931d4c2ad85550e9235343a6454b80ca017c0318a150ac21564142879d145216942a3432d80be01945248a33065a292c0c589ff09d235ea196c05f00ca0ecc2518a4a80170ecc032805f0a96305c548832d1406002c6b989e480170194031806100be10dc1db8a1313de35d40fa84950a5e27f40058a270b4a151c3c2400b8a5e0a1415e80e7196e0e8c00580111ac9280e548806500be3614519432d9522019402f832d146628c41da8a34865b2a4419649e780ca017c4fe8a03076a27fa4f1c06500be279c51f83c114910cb64f1832d182d36061da8a18945b289c1da8a2c93cf0eec6c049e380be278c4f34a91878a2a4204ac2a501292a4603283bf1682305c548832d830a0cb26c1c4db0f0d34de3348308982f34dc60b4beb97d60c1269bc3bf00ca2db260bc06500be2e0652583b714892db61e28b6c85870b0c60b4b7986160d8a529cd37184d27ae1e38b788a97017c2a58a53170227aa529c54b00ca017c5298a331b06292a529cd87066e361c2a5805f030a2e045294d8780be152c6c2c3b71461360e0c283369b030edc5214cb5996a17ea2a5c54b1afa0ecc1df8d73019a032403284e716f9152e1df854a9527198c184454b819a03240328a928a8f152c2de85469aeb032405d8d749afb01945b7c3c5077e2d02549c4e71525291e5238d7d078601945c08b6e98cf071c6334d7f87e615d26beca471af7017c0328b81149935e625c84e49aef02ac2124d75831608aa523c3bd076a0334064805f09ce291a6b9c185094535c61bc83e29adf1bc433183029adb092c612430f861e3022540c0c90176058c1158a8098cf024c633812a9ad713342774d698242083c0c74d678722329e34285fc93c701944f183bd07862a424f1c06500be27941da89e29503018402f8a8085c70dc4653426384c60b8a5c0c0cd0192139a58bc685071d2a6e02f8a52950329cc54089e100c2017c4f6c16513d9))) (q (ReplayFast.packedGroup 6 0xe2c176842508be239a3b7c3eb011636942ee84d50afa179c32085ef0d960bd40948a2d190a203c1a18199049a0d6453f8a47011a0e2c212845f08c61dbc06a4da58252177426a88cf0b0217bc3588a41134125c62be85ef17b21ac4241c309060a16e428e84828da313546d8451f841e0db220cc4190da2147a40dca3312e2133440d84d112e328cc6d2882f1b4a265c6d285f90bba259445f857f011e179c3208971125936965198db5108e17e45198db51256369451f83fb087a11246d988490bba20042c08dbd908a36ee2e68c2c9b4b17e45198db51b4a1ffc2ee83dd10421a8c4204da5946636926dcc24d1b6f0bb41814da58bba3692351c38d0afe1c042f78a950d461b2c20c82a113ed36d66da8db11395353e1c08d4e9a6f34dc2f34db58bf217746d8897d0afe23640478a7f033228b26d9cc170a8e16a44f986fe99db11a40cc84bc990b28b464288a8916715f44594a3f805e007451f4971945a06640e548cd99da179a45ac8cd0b0a160c45a48cd919a161c4b848b38b0215fc4594a3f870628fa6d8c129126117e62fc8a2d035e36be26684d1105d36b602780ae9b571334268881b899e206a41ac2150e1517e641a8997146620d441785f9106a24b42ee89650afe35f62f3836b8cd219fc10a836b06da0bac16d8d7d0605369e10a836c9a63092c44d4cd1849621a24eac2db056124962bf857d124924c669889d4906b28cc6d585f9146624c442485dd17d630b42e7883497d715fc41149318bba17e45f58cd1124e15fc09487010d6629044984cd18bba04a4668892897d7177410a8beb025225f42bf8da70bcd0dae320867f042a0d241a18199069a072c1b5808d05b60aca6d5c9cb108e2fac49e4da78cfe19045b781cf033202341a382b3069a369a6d4c57f0afa25ca5f5cbeb05b635f46994da785b60daa6d2cda30b5f179c3808697185a19a435986f10b5e2e2c23f851d1085368e2bf857d103d33462bf8cd09afb09141584d75893e2c1a5f5c1291a622faa699c1291a6225fa63ac08b0a42149c1c182530061305e280852297d7085461f4a9788f206cc25e49d3887a0fea2d9c6670cd21acc2f385b3090524ae1bd844507f517e651980218bf2008449580d1195d24ae49585f90042367c4e982f50e060d8c17285a893a7367c1a481b7005a100422484250b52261e60e8526925717e41a188fb8b8a148233dc1b718e917e601083dd0bf219ea413c2ed08de1b9233dc92d1316261c41745f98cf623ec01080d10802367c016801d02860f742fc882691f707e40fe83468bf3203c212808d0bf20d34101834905d6305c2ee84f90afa1c0434b86c10de223ec2368b870dca36244d648fb91f62e3c4dc45f9901e0d1c0cc85f8900724d45c389328bf317742fc857d13a61c0434b86c10de232e44018b8f1075209e5f5880f85ea0d6c1a1467b804219ec1a3834905f60bd41b180d305ca10044ca82b08cf700841ee81991aea06dc6be8a9705fa0d0c1a6880f0cf61774496892b0afa209a495c5e70cfe1994417480f87ba00b4200845b005624ac2ee880f1b460b6c12d82b5011a34cc5d283670afa19e441b86bd1971203e2ee825b056a023449c857d0e02274c3608cb9101d34ce10a81cb1a660daa6d1ca17056136861a18283840606da010c0211b3e022c1f783eb145a06cc0d88d9b00be01945e48015152e08b424f82829b37311c6ca8251056134ce31d8678804328b46cd8015152e008420d8da0804300540108d329b4308b4032805f05060f5424f4d9f8836169c1594d9d8662063a6cdc08b07d628b40d881b307de36666238d911b2a0ac4159823b08360d0c16c85a89b2f0bb46b74d95988e00c46c9c0a905651c662ee84f90afa1c626c8cc471a0a03526c7c43d091211cc2388400911715842aa888a9b1b123c09a845f094525fe4bf85da9b1704c40184d898ba223d23e6c7cd1021361e00e80a91b0b100422d84249b0303441b14d7d83f208a40db80c1005a10026bdc215134634944d84d75803200746b9c1b701a210026b2cd51021e123a600c34f1801358600587709863002c6184d5580161dba3b1c00b0ec53546244848f093a04ea695c5cf1859347e101836099af1af466b4cfb82420c12259c0ab19f607740908199060a16e42594cd38046334a61fcc3f0bb532de65b85db0b9e268a687c9c319d7157444c4ce3843e0352669c0cd080133266bb8cbb887a32ba65bc6f10dee1abc3648cc8996b17846954caf880232b61c1852093ab176c37886630d5e2752652c2450a491ab65c386ad1481328e65f8b6e99270d343324c8583322dba636c215039d319e6758482988b0d7c35d8b8713552a4e1ad8328930f31144c2497f95261bc2413c82712fe261a2fcc9b1134611b42fc492b936e11b44954c638b4e10924bfc2151a4a25fa622c2151a49265600e825a832f065c0ca45f9938a17e4421492b908e04a44954981828e12622fcc1290bf124ae4d589cb0bf3173c2fc482b88c2109233dc82b125626544c086650b9e32ec33d4c179272271447f8c1710852fae4e58905108e0bb40948beb171d30c6032805f17921dc260bc215180330c45c74bef84a614925e4c45f07a92de65ec830496e307e406a49d78bba338a3e6c2130f990a0e030805f03220a0c4eb4b6f842a07225b6c3c90a8d2a5e0878142952b) (q (ReplayFast.packedGroup 6 0x287c352876711661e562ee85ef0de62f644218b8b049a20023b3c6a50bba22cc3b385ef0de62e4c49947679166008423884bd033217741ee85ef0e021a5c5ec86f30c7e19e43b387190b1608545b7836d02420b6c51d843d0b511d9e23884bd033208540e5836d17160a94468473d9aca117c247804d08491a960108471097a06c454b8a1f011620241f783eb0ece1a9426888410e7a365400d8d650ed31fe42af88168d4b1d9c40483eb07de008423884bd0362066454b8a1f01160f746cf8795126e1da4352479581160f743ca88410e7a1a923cac5dd01161e542be8d7c8f2b08543ca8c471b2a0acc17d808d0686072c1a6863f17cd1d9e404802108e212f454b8a1f0ece0fac1f781b108e2022c2688d990e5700540058d650e551d9e40483eb07de008423884bd03622a5c50f89250ece15f4045876b11c6364448fc2f506b20d0a3b3c08b0ece365400d8d6510ca158448f492587d60fbc23884bd03622a5c50f808b124a1cfc6ca801b1aca1fec2b08818924b11c425e81b1152e287c2ee836b0bce15f43cb8d9500363594448856112a51a9662386a50e3120260108471097a066450f8809144a249449f4a2589a2133c410492588e22124406cda90bba1c0431f8b6f024204942458b6b12fa1fac22b849d12b520260108a1f144a20244068809124a238a661c49d0915238e2ee893911c617bc1768bd919a20c0a404c021143e208c404481f899e134440f48098042287c2ee83010bde1bcc2f3836b171e2022406c4cf09a22032512ca25196f24e4434c55d10d1289650f8a248fe715743f94a25944a208e26784d1104532b62678974944b0c0417a85dd0bde1a5c5ec867906860d341b382db05620acc1228a25061203040908a3a98fb2dbc54ac121091d264e238812380a2123a010c1230042265a4c1c98b0992259245fc57f0afa2572412c4c509a22092413cba505b616a214ec4c5104d008614e898319760a740918983152a26642ee8123053a2f344c584c5004228fc45f84010b0211246d98dbb132531262aa8948952b2f341fe843d089236cc4cc85dd131625944c984c50afe36ea4c1c123053a260c4c583dd098a2a5261ac08b01a603441f4803106c6302e17e8342952b15f42ee89858e021b045c389849307048c4c8497188de260a455c5850d2d21364d48b871369203e235899a8db70934125884c8d5b1b0c34945af824e1202259c12712fd048e09186ad053a12cc5e686db147e0ffc200845b089236cc26683dd136e272c42389c7127a173449885db02421bc437c86bd0cfe32e40cc81db0b5e0d1a28bc5170dc91b6e4e185f5899a26dc46b89cb0bbe16142fa44b3853a133425980210b2112ce0918d0f13950c062bf857d12e9048e356829d024612cc51f8401179a11241ff845b1b66034406985dd07ba133418088d91372160438086c10db50c0626683dd101e0c042ee8c2d0e0217342e886c11202302c65c430188da17741ee858111a622ac40084fd0b9a24c42ed81210de21af43018cb9060206641a381db069a083c68b480f8bba232c4d985811b7512ce25981228c6f11b469444b3899a008414e8590804312cc0104591995a0ffa259c29d1991067e2ae8888824712cc356829d07ba25c426685dd0246271446c857d049a17bc1af8bd90d7636dc65c8c0b120d048e23684cd0bba0ce461a857d0e322a54407835f058e048c35d84af197210ec0f8819f0c6e1b0c2a78590986b1774468858106be30b435d85d1197223fc605c19918e525c626685dd137226c4465857d0beb09342fa46db9972066428fcc7d068d131e22f8d768967177414e83dd098e133401086db1a8e271449f89b905b615f42f7869706be2f6433c86bb0a3e12ca36dc29d004202ac15a82450db615f42ee85f48db726c42368cb6898f17741ee83fd084e1b6c4e289b912fa36a426385ef0d9634c44fb46db867225c414d857d099a177454a85ef0e322f6437982c70a9e164436d8c0b186a08cc5c54971936225d42368ba309b6268a417c199068d1ab6368829d07ba04a44dc86ad1359203e2ee89708d430bd41a4880f036d19ee2bf897c8cb706dc33d8346882f196c35086d5055a105c2b782db08a61a962c585a8890b34bc24245f9849621522d7c20f19850a762d7829d146620ba14ec5af125a16bc2fc83dd053916de2f3867f0cd20c0c2db82eb0ade162c1a185a9069a1a922b8c4d10d2d0a764cb88bf133217742c084d1042a179c36c85ef1a7e19fc33486d50de616b41b68571053a2e2a3b7c55d110116be2fc85af14661dbc4008849108e13342ee8581145b179c2f78dbd0cd21bcc60b82451715206e2eb832a8edf17e4094876f09aa24f445585dd0b021c043598a4112651dbe2fc86d111b2085409489cb09aa17742c085e70e02190435981c919da1202111c0fb05d2033c11145af8b5e272c2d7876f103617e44e28a330ffe09342be85dd07d6022c1ee873d099a1c642f386d90b1619a43678a2d1b6e291c0d8880707160bd440b834308be0d642d48c49084916be3b785af1466211a6b7c24d190b365c5c74a7f849a0bb46b785da8b5f1dbc53f8a330afa177426685ae94ff28cc42148e7899a24c23b7c76f0da2272a3b7c5f910361b443b78da50bba13542be85e70c8217bc3658bd9025228b46428199049a29fc5238307011a) (ReplayFast.packedGroup 6 0xf744db867b0bbe131462246a586be1aec42644198cce32ec01084250162334c20c8d871aee261c141848f05621a841288c35195d106665d84250832272c4d585cf0e2519ee46b85851385199e0588021139611c425e8a1f108e24f40cc8471152a13442db8ca30d4a18f232dc63d0c822f642f385b5060916de2688b6e8a3f11bc25741c982922a92058c0b10cce0ffc1c0801d005a00bc1fe8cd3004207242db848f18ea0344069825b056a075428f45b78162199c1fe865b07fd0726058866703920ffc51f8da907fa10f41ee8869138a177436c86d5127e236412685b68ccf008405886670cf622a4462c4730802116c6bb48a98cce19ec395cd77004236346c74719891e04d4251467b8cce00840e480b10cf6171c23480b1039221a41ee834903321cac2ee835f143a26e233dc5dd0e3219ec4e2857d10d217bc4548827082d22a61768906902f0934466467b997619ec17d88168e330bd438c881690d313144dc483b8bae14342e44817891e10940ea83488ccf00840e480b10cce0a0c40f85dd0afa0d7c35d85ef17b2205c1ee848f024220ec420cb87135920ee61488f8904f09341258852902f1a8424746678162072401088170506271424786a10242367c212808d1b0e207c6698d4d130e0ac41228251186a10041c185d90b920bac18386670c7e2124636893e903f1314268883a902f072405885dd07ba10644d788cf098a16041af86bb170e2682350c2f50d42043c1a44803814e10923f9c1d5091d1c6621e8d8f08020e046c6467b99a632ec51f867b084a100417a80a7186919ee65d8a3f084a10041a480a703562f022d6c0d31b010d2e1768d38839302c41a583ff070200840e4857d0bba1da4180c4c5099e25b20e4c0b10696072401083010b590c3e22b84ec86030ffc1c0848f02420e0c1fe8449087a2f342ee867b0ed215fc180830f1a9a25d2180c97f048a1494180467b87020e0c38c867b0b9617342e885c9195a0bd46d989008cf7123c090897f048a19ec15a4719898a133c51f89688b5b0ffc1c085dd0042208c5f58768869716b401080b103920d2c3f988690afa17741ee87190b161da42e38473068610041a6845b104d1fce40b8803179a131446587f30b9e26723f9c24d0ab6253422f83d1093a1f9c4bf82190242345c247834d0b8e0d0a1a5c57d004217743f987690507171c23a834b05060d222d6c1c9103e205c05881c9103e16b44208020908b160446248418bba0f7442089b111a216041af86bb170e268a420ccbb1a9a1094389882f8b9a173c4d3481f9086353440cc8450aae1fea2d6c0210b5a1fcc66484c51361205e6cf8d768fe7131441e45ad8fe616b2401c4c51269153628685d70a991fce26289b11976353421289b30b9a1c4e670867a8a9b09bc2a6467b891e04840ea85db06921bc417587128b5b10642628836839300842d680b109a217742be87010d820f74401857d0bba179c33f81bf0cca0d341a5882f03910d2e2e3847308ea35cc1a545ad816216b41fe83ff037e196e06880d3005a196a2d6c02107ba1fcc26885ad0cf5200650b865a8fff17141a145ad9b3e361c0df8cd301163534212808d130e0ac41228251171a123c09083090cce19a431f86f9039e08542d647f3837e13441ee84190cf51cf636385da8cf735ec49c4419997628fc212840101a6030406880ad0032196a20bcbd9152a0c1a058c02108e212f40cc8a1f082e02c45128849127e177463e86410cf6179a058c02108e2287c25e873d07d60fbc20b80b1152e022c20c8d550ffd106620c8a1f127e2124238848f024212f40cc85dd16de19042f3872b8b02236220cca1f09a2212220bc0b1004211c425e8a97143e022c20b87f307de0fac3958471091e04846a68a1f09a2200437884190bb5200633183091002203612487fa8e5711c43ff84d10e551fce0108a1f1045105e2ee84170fe51ffe0d88d9a8fe700842388769891e04843b3cc2d0bde1a962d88b78882f00842388a1f097a105c39e80b11a9a1a942c086cb915a155446946a5804211c425e83eb07de06c454b808b1862366a20bc0b1082e008450f8beb0bba28b220cc5cd1089105e0108471097a02c40cc85dd082e10646a685dd0bde1bcc2d6c93b0b9a176a20cc7010c7e11c463e44178afe24a42bf80211a9a0c3c23884bd033232fc63e430f8b9a25da058c0210b5a02c450f8848816313440108a1f08e212f42d6876701621cf43b4893f08e212f40cc81c98afa0722058c76709f215f40108a1f0d4a11c42d685dd07ba02c441088130ffe09342f786d90d96105c52383890826122440b849d061e08643da40b1804211c450f8a970ece13e42be86a50b5a0f743f989271152023c1268419071202c4244848f1242127411387cf0276084c40647f3804216b43f9480d932629823f9c471097a066440647678b5a27120e4c5dd0e02085431f8a95039116b62d68021143e1fcc23884bd0ece1cf440f855b1031207e50f88428fe713442d6476789a21d9c40f4795952a0c223b3c4cf0fe516b635280210ece16b40108a1f0f2a15f42c087fc8b5b11c450f84bd0e7a16b449c855b124516b62ee83dd108217bc5ec86f30b5a2e2c126855b115916b623884bd0332177434b86790e0218fc61688d10b5a08540e589d7053e0db2420c57d1013160446847678042)))) (q (q (ReplayFast.packedGroup 6 0x23962ab889891ab2c2451c8b291572000c57048d3899a133c4b2427d851209f450748cb8b460ac2464cd830f1d21f60d2812d043e076235acb8d006204c424543998732226c4ad855913910e6643e86b5073222242ab89b28d6b1ad435986690dee2e2a463c1e103be087c0de48c582aa064245ec21f0419228e612890c913f02ac210436596762c9c1b28ade8f970d3c3e547e78fce136c3f1489d95f609fc51148178442338a404c1fd06c11b6636c8afb050e288a3f2c7a90eaa155c3cf479580c203241b083248edf11e425e4769866e264a36cc285051e283a36bc8a301611a8e0d784c08cf716fc24445f5866e0c922c8c0bf017a0d8a20cc2d106c5105e2eb854484bb0e3412e429d913a0d7a04bc609012d09761c58940839311b44b84021883200844e1802108320724262825d118a26c212ec4cd004210644c841c9839217740108419101234ac4d1424d899a26420e4c6a3004317d40e48021049a0bd417585c7091e04842c88d38849b00840e485f50b8e2de446a88410f2a26d426286d6804317d417a802103921644126879511ae1a942c288171209093626688ef14fe22f20e4c1c90bea0bd43ca84df049a131433d88ca849b1e540e4857d0bea0bd417586d90ede15f42ee88b4839313e42be85dd0bea0bd40e488a5118217543b4829d11910726010857d0bba17d417a82fb05d6171c20c824d082e17bc2628795133623e4666825d091e04d43f28983066607223cac7690be91b3e28589e48beb1e542fa889f0d9d230e2c286d6913f13145b588d68f2b17d4367857d098a177c3ca857d15491e5669588c28edf177c69586a1113d18de07485ea8beb10642fa88c50c6e1b3c35289b709be26742e7855b185a25343b783008cf72dac33d855b1ade234c472876f8162315233dc67b14fe23da36cc67b16d6231c61646d7849a17bc5ec87948d9f1b3c1a48199098a177c5bc835f0d7630e44d646cf804223144dc467b8b9e174447846378afa19ea2fac021173226143b785f50afa18dc5b588ca80430084351c4191389008646c8999099a2de442085e70cd2008417a8db9120d00864e58999177e2de442084cd0db21b3c1af86bb137209343518a4712fa0e2c4ad834903321b5c26c8020977f2e643b4c5c70ed12e660d7834896f316142be88d496df08643854637899a22c428e863696d71614552c24d11612a56340860694c311942d446a38bba1a8a4fbc2f50685265e05381e08bf309342fc4985899a13144c5498399fe05744b3c2fd06911a8e1f086a28ed306bc3b48cd492c30e2c1cc48c78bbe177446349458892353c20048b5849a3502459c8b3116924de1bf83b091eb17745df89f691d70b5c6a943a1892a0e8235fc5cf0d7d23a60688466915f04640ae48a3888e0ff244ec6bb0961213610c8d3a8fe725ec2604419926e1fcc20c48418bba272a3f9c1af14660d242e384c1147e13d622383fa883324dc27a841913711b061768be28833106430188e9109a210227ac93709ea106430187f30d4a17bc5ec889d0b6217344d985010d8122763528c2c89eb24dc44e84190c0613d2360cca5060513d62ef88a309ea1c0435088af0d8224141f08b8711e913d62ef84f4915f177c35088ec9147228c45b82f508da177c38086c10692066461c8b991355228e45b82f50bbe1c043608349033230e44b3489d913a106445785df0c06265c1f08984913b10644b24603899a260a27ac6030ba213d2301c89d0b0e15fc45144f588da0bb42ed86f10cc6180c18184f51949227647585811139238e5ea85da915f22bc2c3857f117922be4b08581115d1b5e23686d68d4b177435248b191c619a418185b50b6230b23f9c7f30afe1604458487d989225142b0887c9477141c12a4a2d85f60d0a49bc937146606bc3958a1d89ce275e22083eb083926be4928342934f0ea42a349378832137c49b8021804231524d0c5d10b9a240249bc4df126d264e0ad8324926f10640108423010e029c29085070a0a358449b49878e3212224bdc44709cd25de490834512d707f40ed496981120d1a49ec0b9018608ac5634937924a00c4494c1ab0691249617d82fd0061248e044808703bd24860ed81df01de08aa474c5df0bba26d2471c6f91981234e26784c511d123366c2842288331064462c471143e06bc3b4c4c1088e1cac27344198ece10643b488b7916e15fc45cc581117122de46b858712f5106620c88b7060226e42ef884192fa272c1af83e10d76210245bc7670ed122a626d8cd7170d10663b3876906021062434c05918292136426857f0b0222da426c8d50b0e25e2423c1351073127424847f3918e161c4b546d588d216e436a4769884614842e185c50fe60d2220ccce108311d9e141844713ba1394395c20b068d1c4e0908d388dab33ec247423d847a0952352c5df136d1a862e88c2c8c6f177c31b46678cf20db22d5c2a5061116462e889048833123c090836b8ece16ac2da8d388507199c14180b1083216441b583dd138226d44bc85830bbe1a922c8c419050602c433389b70162199c1b583ff070200842ef897b1386160c3b444198cce0a0c2c8436b899e13144b542838162272c010866708321b5414180b10e26123c350893d108e24141b586f9171d1b560108667083223143954419883202c433386d48e27134426288388dab) (q (ReplayFast.packedGroup 6 0x32606580c906c22ef205dc0030f521e1c19b801e816f14a43f240658616000c3d487870662007a02ac6870721007e00f875d17261bc433185cf00c6018402f82ed0ed636dc69c824502422a04392818f041e30fc16d827d0ea9007e065806300c2007c3ca40238a1215da00fc2f50655005600a806100be007c0c8820f0f52002c3b8878700ca017c2e78b930dee1b2402a88c919ce008c3bf405589de1cf4262877f19ce1e3a00fc0c90176018402f8725045626d200ac003003e00540908055016e1c9409d87a90f0e033406484e700c2173c5298b930ec21bdc50f86c911921e3c54d8ac3098a05a427740b78f0e04840318061026a1cfc3d485cf1a722e4c17582ed0df21d7433f832f19261daa02ac78702421dfc52086b30dee1e1c5c987a880071ea4001876a804713345df84f28007000c46480030046085402a40238006008c268800300ab172c2ed86f10cc6136439f87630ea9008e2e585db0df219fc1b686f70d9213cc075805506d20afc0fb842d0b7e1364378863b0cde1c3c32785fb097a066425d800b019a017c01185eb08060fec05b822d0e7e072c2db81250076105403589cd185902de2b385bf09b233542e585db0df219fc1b4836d057e07dc21680eb00aa1bc431d866f0e1e02dc33a8663067e0d3c3b0433f89b20afc0fb83570ec6309432f833e8e1f32f43874729899e1a5a001ca27019a03243c3872909ce1dac18585cb0bb61be433f806300c2017c3b2836906ce083c16d88d506322c3451e800315751d962e585db0dee1b24571873f09e20c2c37786b70de2198c0b187550ec61e3c23786bf093207b4602875b0c460d445c047638b7a16fc66a8761184a091412585230f2d1d6e2ed86f70d921bbc35b86f10d7a131423786bf170e13b424c8081085221a2394c75d0eb6172c2ed86f70d922b8c0058a270b7e018402f82ed0ee234e4394812117b61dfa278c6f90cfe1bdc364821b09e203ac1b6472980c2017c24e8cc5045a1ca40c882ed0e251d6e3c38a270b9616fc030805f0eb61d8c1768ad70eca1274662822d17da34e256bc5db0de21abc030805f14821cf40908ad697b735ac56bc20f1b39289e05d80c9045603340328063144e175c3cf876b09ce1c9410c8ad70a5e2ba2513c0bb019208ac06683330ed6139c392821915c11c4609a8cc28e1f1c3c5138cd50e21042e085810509012f561768b78843b038410e8c2100d52efe22983d28e7b133439e4311893a33d2179c2f3069e0c425dec06500c601842eb89650b8a0cba5d6c7ff0aed2e6629f82d6971713146924b1d83de2c72412c0ab08451ba62668824812b037404a45e3810a2ef2299c059181101a629986e900d116ae1e1803900d50aae0258be4855316ac2f182a90556199a2d5c6970bde19e45ec85ab06d901e60248078970318c468849e793ce2f6c6134b79824a34e25b5c2d31a352b8e10a84d109dd29ce043808b0845291e5718b809477166c2d449ed8b8a16f419449e18c6217f229ec53d0b9125962eb8548927b15b44e345cd924a25921d6c4cf1a550e666b085cd07320ad412883ad127a094c523493d924604d449e4965971a259401848f18a0e094429143ad9a9a0eb20dec1f903790eb61cc85cd05660e6463185cd07320acc2938245175a31fc29085050b4e127c1d688f09327264c49f48ad88b6352238cc03103560d1a365ca7313f227b44f0439b873626b22e6cd4d0d960e6463f87190042246c45b85cd16d623622e6c8b7115a1734238848f0a42149c09c8a3a96d7226c4be891d0492133c52e491b8bc2177448d45cd8d4a0c0461685cd112a092445848a9898a22a2485cc25121524562ef85e112292ca6239848e921313142678908947f164c2bb47198846109451f8d8f119a11c438c4a6381120d22365c6cb18fe008442089cb11b2266444d891d0b0213345314abd84160d12456c8550ac222b2552c4cd09e52a864bb83fa9293169c21046cb98fe353436589490edf15842aa8894835b06b43b74a4b81a6292a474c0bd11d129fe100815a94eb033c5fe4a4b81820ba2502c03f15790566100811502b127a60158cb0936b26d454289e902d229d24f8c105029926d64da89f102d62a824dac16502ce2812477c32b19320c9a1ccc52718fe26d41578251013e02ac02783991a9a021c29085c30a0a123c09888ee948f2e344c345f788e2261a181c5f70605288e63f802082f70c9c0bd832e93cb0b5413a49b5809e266a4cec2d90b3d0e66293804f0732266e12a85070a41264e48e834f120d26266ac85a891ef0fbc20e43998a42140c2838977014a02ac04383991306358401843998a42140c4bb80ab1a9a19642938245055e262424f839891df2f040188467019623da1ccc39911de0f141db8a4a9313323c1d585a8930711e40d6898309ea13024c1c4bb097a0fec0d68bc0901f0724407898892ef14142904971835212f24b2c6b5026206ac08f81db02ea25da10fc1a706b6087c0aa820c92b3175c44e85c8929325244ac8957099a17742c08dbb12b509fe4ab855710e109f613e8a0b04fe2bc24a1c32b023304642e44941817e02f41b046cb8d962362482c9a11859227617b890484fb09f444e490585f200c247cc44108cd23de2cf85a885af0b5c13a48f193d623ba170c2cb05c123be4a4895912b6250c266857f1161) (ReplayFast.packedGroup 6 0x340239cc1eb1a411cde223878e829f1e240a7411d889e139a002c11b023a1502000c00100091cd625e84008a8314e42a085c88a7b14dc29e473382ea2e7a397c3b518e110d6025825b0a02172a170c3c91775046621a82e0822f045c08c472d8416139a393c5390b9103de02f80f701a91c8e0f482bf0c9d1c8604182c50c2d1c7e22184e68e3b0dfc5d3471786f62e9a325cc9713c50e060fe879c85330b1c14c4009888e0e02000c0010012192a38ac08508520012308c5dd0c211a8649d8919069e240233bc8ff12720d3c48b46578f8e1f2c3e846118bbe1784489458b86e2340229fc44d173214fc01783b08adf006c0574191880a06422b5c44d076115564d2855d1109144e32b84588197164c06544e5801e0e72241c483050e0a04505448395e20a34507440d8692080c1a142a38f66049c4144237854608da1b5c4cd09a21fd2151c21904261fc211bc7b9042a1eba05cc4e511920352014c0b9136a00a405c89b51411050e07c807882831b6c43240b985160a341408a0c80530a14503402794a20efc5bd40258eb202e40138025005235343af4029818a030c490836312d100963d6856101720094014857f0ee60a8c3bb40298f2e1e92012c025098a009c05c85df0f46305c1228a5c804f1eb42ab80b90a260dac01285550e820a8c3a183e10afe13f42628027018a14a413a85df018e022c014835f0cee15bc2c583b10d4102e63d687590aba1e6a012c0b9046e05040448017004a050c04381dc82831eb438d84830e3602e40908141026a1cd4539877509a21e5c3c685dd0afe149c1228d36846f02e40a081210f5a103409a88c911ce1de205cc237018602e44918228881b030c05c8228846f08dc3d6840d09071e2c2ae8746881b08dc3cb878d010e02240ec873509a21eb4043808903b21cd43978a570ad617746958780846f08dc6a687ad010e02240ec871b081a120c6d887ad0e8a155c3be44838f5a1c9c2ab8738846f021c04481d90f5a08dc38d87ad090604a438a44838c221cbc52b80870112076438d840d0f5a15ac24187158ef615743a244838bba1c042f786b317b233e424187828c231eb43a7873f0f2615743a84589971e2f845c442a388be27820a0c9ff01160504151858918aa289a2c4c08701121c6c50981d9081b13442668732854705044ff808701120a8c262876d14260764268872c854705044ff87ad004a005c2b08721010e02240ec84d10e4d05064ff8025002e050438d8715037e04ec39782a314e61c5a1b5c7510f2e1d2a151c715024a1eb400b8025037e04ec4ff872f14ae02e4043871d04260dac52a82a3081a1c7c2c486110dbe300c4ef471f802e009c289851b04b629f238ec12514b61eb238bc7ad0e3a1c5c1f087230f2e1c7a397c08b010e022452c8a3f1592071c52f471582821c6c4ff87ad010e022438a879714e61cdc0ec87350e761cbc2ef857f116236ec1228c170e711cde4ff8025002e1c86563813a8e2b27fc56387ad046f1cdc2ae8726828327fc3d68087004a005c044814103b21c5411b89310e651c7e38f873f0a9e1c8211bc08913fe021c00b80250282076438a84a1046d296e51f8a570ad60daa51fc08b010e022452c8a78947b04941b54a27899e13143ba474f8e9e1eb250dc3370651284e38d8025002e05024ffc0c3017208aa4f0c08b010e107a4e6c08705691b4e2e085c50a851596019856500da1b4c302483589a220d24e0cadd02d22aca4dac287051e0a3457744b188de12c24bcc5c113fd24860448c7291ab022c2bd48c98116022425f8869818e030c27342ff805e00b417f47e58bba15fc26b86968f6f0b441a4820301a91ea6268883c8f3f00c40d983468f2f022c634479585620ad407880ae8f1f12e45d946138c2601823c3c0a3056d1dfe309806e8ee31a2c341476b83e627c22d5c0e50b551d962eb832e896b027c15b4381870212d42004763864e0cac103894302b51d862278b6a8ebb0fcc51a475b840a2af23aac46f14ed1cfe2848a3e8e7b106c0268cee8227043c08984bc8e632cd42978afc8e4b00e41b9840b1ace01b606c806c8e1f10fc1d746ad8d5a0a2c1408afa8d5b2bcc1428af08d431a84588852b16291a86297852d16ed08de52d8a7b03862a12034c237087201a2152c24b0492228211ec04b0479093e01e82a5049e025218dca3702d22ada13cc27904ea0c6c120414d82120532344c109034108760f38169043919d625381b6873f0de4218839e8cdf00cc035465f8412057a328c6890c2118ee07c8c9a8b97012c290825a8ac707ec11544f19436012c05f8c0289df24840fd81da882b045453f435780922f2a19fc44506f60ec2176c52d1abe1944369856285bb0b743e8821310290b7610c82150f6d09f6356858e845b038c131806c8423136c67441cb898a321428d86a0832310a422c40cd89a234ea065c5090a8903261fb84ba817727042c18978816f07e404480fd181d019601a8107038203840d089e100d5018e50983b1126e00bc18d827680c310c41bc839c803f041c0f281a0802b03cc21e841b015e00741fc400b984e34b4520400380ca000c00a87a90f0e007c5c986f90cfe002c2e7806300c202dc05d8163030a062c3ae87710eaa1e7c24e876b0efe13346d8873f01920bd4398832f11921e3c1a684f10e7a0d9c10882dd0eb5))) (q (ReplayFast.packedGroup 6 0x1c660018718902f000c40b45cd8006173235ac0030d692276001889c924b000c492495180062a424a3c003188d24f60018cb291d7000c5da40d580060352018c0030061224e0018b8c90df0a842bb483f89b61b1a2ddc4bf08ee274a28bc1290015145628b85150a3216ea3ffc55d0a9e21b23b8c00319ba06cc66d83f30fe215e45da8463013a1082368c7ff0af502ce05986a3809a123a307c5c70d4509764a3825d12a103260018479019200c2150c00314c906f600c80a5056a1ee402881bd03c10a5e2ef8ba0807b00f415082330122183c14b467381560ad220bc26f082d045e08b815a8c930dc41c745f3894e0fe22e5c0b500d5145e28b8d288b670d241a385c505ea082c38185768ab316cc2ac89bd0abe25522acc5590aa625422d9c86f111e154444945498b8a17042e3854911d61b4a182c5b3060a16d42dc8c6689e3141c11c8522886b20fc368898c80f702245b8405f809608e402f807b017e10d469142d796fa0eec5c1406380c61b82062c413007e0ed41b8873b0ee20e42031c9a50c55017e27881470472012c53c8a1104ea279405f8c0300be0634339405f847229e416b8a11009609d405f8c0304b6352c0b180d3019e031418589e50c9213c40a3805f0ce62ec42e585051996018c08185f316622d9c5908b7f15da07cc04180e7141210dc2738b848be70f4413a82b901a6033c4f280590766117c4e984e715c624f45be8b2f16ca2dd457581f30be524f60fa843b1412052c3158695127a039c596858b165524f6573858b15c9178e2e78d8889e308e427885e3086a08e4025805f142209d40a9825b018a332c2e5467393da172a2f1c2390bc60f3c21a823915dd178e11c843509e219cc1e5845d08be08e43248a1104ea279416b80cf09ce0ae406283b30096017c12a825b0b96352c48682b311f6170c28289ed01da0fec5d88181035a047c0cc85e315322a745518a9f0a5624f22f1cac5136e26ac5548aab155a14ac073805d0bc526de0f481eb157526ae56089ab0d7d17ce07385f2935701740418aaf0ada039c2f98abe8d7f26ac4e586bf136d19ce11c83d1173216a421a866c83df04dc24641a383de2c7419d86730c62068a557caa9156215b45574af38b9211e623c8477006129e611c8434800b0e94002803093e7170c53c44f18096300c05f8d23047213c429b85ca89e32bcc278804b180602fc4f98d2295e7012c60180bf1a4608e429c85ca812f025c3534aef8c920b5c2d449f3847227cc12d4ae38106021458f4ad78af611242bb4ac9809e096a563c5e112392b0e06080bd09cd2af628885768e0f0204383426381c60a3c1318caa8e2b0a1c1e387149537136c4a54a9389b611bc61c821109320664107814704192a161418cc695030d7449283488eff0ee463880390efd16de2db84d119b129fe2e085c50a890dfe15d80e706fd29f61458c2494f704a44c5490d8a42332c12985269017202c094890c94f3047c3674a77842a033252fc2c914b70b1457c4241866e0902183cd2d060d296636888428237046c0dd493b8baa241a09bc12f026e00c23aac0fd127501960f280648e3f082c38f44c989921d5252bc1ff0455260e015898294ab10c46b84a138792284a265c49d09951cbe215872e8c1b060c306473383f61cca3a3c1fb0e8d0d5e0438bfa82df05bc1ab466f81b219ba036c03300d929461688808803f070400f47a583ae1e923c7c3cf0f1d0aae02f82aa92870be44a148f58b0623d251fc4d51a65260e00c89828233016c08c483b85ee20ea058c5670161222e2ad888a905702744154a2786fa123a509c43f0de928360288be4829b07b40a64a0984ee09d418582b90a65186e25c8bb88b170edc2c541f783ee186a503c45d0b320e9c6d949ff827204c4367487f90fe15744c649e18fea0ada4efc9770a42170c283848f199a362a4e0cd9312491b1e3638b92820301d404f8100930311a44c08778936b07fc5e149a58d2a1cea4bdc4710e21132e09b848c8337132c0cd829c9277110c31c493184f60d0a329c9c1145d135e496812910290ab604784d7173a0ab21bfc0830ca50bfe17f837e84830ca419582d5048124661ae8b3a92272b545538169141d239e57c833b15f909ee16a827a910b10ac22c4651807e0e3c328809290cb01742f948298d3e15123fac2b304ad1fc6532857a861f133c187406582d601923edc1b50376081425d42a3854604a409287da87270a3428e806f194e0e4a3e8c43d07f11f2e2198d148f8f077402681da8f73014402781de8f6726741a147af8b0615fc4e147ad821e06da3d2c0ef0f470134057479b90e215744a9479785ba089c56f45f38b1610e42f94793807e036c0e18d1303411e3e0c181428f1b1cfc5e6438387060ffa3c5c15505ea2a4a3c4c59718dd1e0e22f84248f0300b400e813a8efb022c2238d188ef703845fc47798b7e171c1944777882a0ca218dc31b15bd1dd617a876c8ee711ac1c684d308fd1db666a86a30eb625ea3afc31906c51d661f9857a8ea32e342474741883a108c07980ac8d3f17142de83268c730b6468e463581ce1d02306c0491915001e21680df080e12ac0d086390c6a1a7c30683e3000e024a3a7c0e919111d2e2208c568e8f05d40ad47458ada0a623a1c6ff0569090612082748e830b0430b473b88560ed461e43bf877e) (q (ReplayFast.packedGroup 6 0x9a42eb80cb12362b1424b869f12f217c417380f1084a0c5224bc5610002175c065869f05ee25e43c684968d3f175c0bd83d9074a175c1978c9102a611ea2f8c5d70f1a15841d28001058a2a4408582690b36032c48d8ac5004a03540aa876505ee227424b82e90be218a6054841e8be30bac48d8ac50c06221c2b9846b185a14542d7c7af12e9125e54f841d062b180c2d742698bae151453f869f065e05ec0bb83da821715840008a91058a175c0658ac50616009417a828313ee0d34204835901ae01d418a86f3110e32dc5c986f10dde1be435786b70cfe0da42b983d502c614a41cb8c9108d2125c24d810b083a234a085c1f517a633e40858bf90dc218a42f884e9143209a451046f3819615142e18a98862b158400080251522102403a831507a915ce440855d13210d960c5817506550c5618a841d0ac20e942eb80cb0d4a00040128a91081201d41ad82f5158a180c1b289470b5d0d965628c9108f6285c01485db0de2221c440887911221abc3b943158bae032c3528561004a2a44204835b158a16a44a380f115461ba4616841f11650b261648714858b15840008a910bae032c562802508be11941628409062a166c2d2863901aa347c37989650b8614342b984c306c91bce48d845f158a0f2c1e488c50242176c37886f3110e234c3578cf9117e17ba18ac5d7019600942b08a9108ca0b14204891b069a117c56285450a8e170c286892b0976180c2ed86f90cfe0c5435cc2db0a670d9c65b42c58ac2119454880010bae0094162854712f2166c532832e858b158422f85d701962b1449582c50b8e0bd417b8a7f0b4a12ec1b2c91b0c060c5654f85ae858b158422f85d7019624ac1cb846500022a44012832f028e055406a859b0a8a170c56285db0dde1adc25d86a50c06221c4fa88bf185900062b085d7000211742cc83a71522150c2508808800300042b085d70616009416284a10d7217141908315063a2adc27381ff040a2b3c040810906ca2d641e8831515be03a418e8b3b06422adc0f9830b074a14fc44e8b5d085e0b34299831b02ca0124547436596762adc0f987690a8616941b28cb68ed32b7c55b83cb146e0c6c3bd8b468d73128416280010ac21ae4404872d0bae2aaa35cc2c504e200042b085d7004a119439680d50412286a2fac3970a8211a435c42c580021cb427382090be900062b085d70942000422e8599074e2a4440485428233234c34e40018e7e2b142ed86f90cfe1bbc35b84a1066e00042b085290ed20464190831d16362adc59d8083058a016443d8b3b16b62d6421685a916ba0b6c0fb8cb701d20db208cc11910f714fc1e841198bae20242e4846916b22d6c01285430b520e5c08c895109d22b7a404c53907a11da6250833700022d645ad85d710f615144a1859b0ec60bd42748adf10120c940fd876890f72c1c5ad85d70b861714285869f065610541038acf0e6a056c5aa84c3142e043425587e715ee2a3c093828110f51a7648d85af916630b2204c35915c9000639f800084fb04243bd4119958a175c19481470936221a000cac50bb61bc435784a1066e2d6c2b0846508be0ecc2eb802515c60464000827101aa2c6c13e853f169a10241908ab7092a221a204c4a1066e2d6c2e4846917362b3c2dd89450c061f9c5aa85af0956262a13ec9db0a522d742a182c712562d545a3856d06e621fc34e84d3081230b2000c46508be0ecc2eb8529004a15144b28b070b3616941e5892b01aa2c9c51b86d916aa078c07182bd0866000208cc5290b8a142c4e98b550866046429c853716362d345ae82c70ada09f41cf41198bae14a4193832b160e10541038c23159e30dc5ae81f1164e046458d4ae38bae2b8c138877715cb0d6c06a4ae385ea0c9c1958359190d2b261ff80a9119924be62c83d48c3b18741ea46b98d72221a431c8630aba24ba562c5cf110f268c2ae88869583122455fc473157704dc2484aad8a1a2ab2558c4df09ce2abe10284c0955b170c28581ee95570cdc1948209022d108625f81a901aa118c21084bb013a11e23bbc2f50eee0d1254fc2b115920aca3cdc2151b4515863cd8561153d2aa640b8133031d2a8e1ad89470041277e10189de953f156c44848bf917e21fa393c5d706421c9a54ec8b30d2d2a6625d84bd0506347a548c599074e151a51ec4d114792a2e10580d4947b049451e851b12fd2a062f082ef0a2929e62e38ccd113929be09889c0855b161c1564a6d8bae11a42e185c712ca0cbc1cb8147093529ae2eb82d105a620a235ac1390d69257626784cd12b912062ee89c2860f11ac0948307090129960aa80d4941b02ac0ee459d8b3a356c2228ca8819b136c066494f8aae253a1d0cab3145e2cf459c8a8b166a00d41d04a09817e2eba4ffc9ff1412101c2028a6a94132d0c2098a6c93ff29bc5a9840b168925ae44e832a918f02ac463407b840625aa001c00300f527ce0018af2800b000c0024479800611e24efc00313e507be00181ee9383000c5064137800604da486c003121926f60018a80936f000c4ff475580061d524d7c00313bd26ae00189c08fe3000c3f8477d80061df2367c0030d9d1e260018788934b000c6084639800618e23a8c0030ea11ede00187b692b3000c4ac479f80061e7a4c6c003199502e600180b892ab000c4d740b7800602da3b0c0030ec1) (ReplayFast.packedGroup 6 0x1242eb80290da6150c19485c3082a08243f984de80530cdc0148001158a01242eb85391556171c1758713091d04062eb845d0e5a137c2738471041227b42a183c9091101262b083370002175c012804901a6034422e83a70b3a087c369854d05060d84194815b003204343a84049958a01241a6810102f616a2080c0490ac2000419b8101064609c456285d70616009422f8465000a10240f181fd040627bc08c85430b86123c13ec121122a25fc5298909185a146c48b42698b8612320ddc5c3136e123a08cc3cb07920c6c3f38ab914722d24568827d15c104062eb854514fe170c1958415040e056c08681010b52042e1a48c3682032db424640498ac2000456283370bae0094014826f020216a408586d30a860ca42e185090a1610543bb891b0e6a176c62a86f10232208c54e894702ae00c41ea8049091d04664db84ee82170cdc01481010b520b6c08c8a750ac20004012826f074a14e40d685d7066e042c0dd8779091e1b8c0dec04d056906ee56285db0dde1adc1cb8001028e1054190872713de17d423487e70936218c10c8c3e835b224c4ac411b87b601242484119804a175c2b08337005204041d2853904e216a456280f7128e0d5c08b825706520bac44e871300a5042e53c85c90652224c20a811703f61f1a080c337005209bc138856100022b142eb802508a6117c00281010da6150c19485c30a1610540ab89ef006233342ed86f70d920b7418084f2820315840128337005209bc00083a507921e5c065c6b50921018e11381fb14f20ca2014c5d71051000600084d90a520c2c56285db110e00a437886ef0dee15cc35786b70d9235ac23584cd14822f4c24c806309d90326562845308be234c4714029910e280c2b9400588ba119406a4001800a042c0008593023500062b0810b01920b14141821f0ac2000456285db0df219fc37886af005200141918317069a00942048075110e32dc2b983691ad22902064c029000a0c8c18b831d04de09c42b080010bae009408085090b3a164c2a188170a822e5406580c900e62aa2080c10b000a00a413885610202034410f828306c10406085856100022b142ed86f90cfe00a40028317063a0d3413782710bae00940808d1f023614fc29982db153e06b430e811908f206ea08dc2690b51042e2b08029000a09bc012845f08ba1194204873f158a176c37c867f069a04641b5853282031e2c21a40058e7e00144fb85610002042c014826f04e2009408081bd02360b1648d820d958a176c37886af110e15cc2668d2b17a6146452c41ad8a7a16a208dc11b035906f61f5821e835b06b406a842110560fbc018410193ee246c0148ac50bb61bc413781011b562a7454f82db037a2b142ed86f10d5e221c65b838317a630b410a8519108506f645f86968203001408580010ac2175c01281ad020216641d385430d9e01cc1ea41018002001408d89f7005215840858271158a009408081188237055416240058e7e27dc085802904de00042b085d7000a046c0de80d10b320e9c10f81b90b521b4c2a183e91496170c5648bc102a6047c194818503020f5a0dec5610002042c08d8005005209c401281bd01aa1ba456285db0dee1b2437786b70de21af435788870ae633e45498a7b107906f603a847b0b5203c4212411b800a27dc08585610bae046c2cc83a70b52292c3398a1708fd046e00289f7005215840008ac50216176c37886af04e2009440b80a101aa05541068199034a046c17588870ae6261435f8cf9037a048446341bd910e11ac0cc8915158a176c37886bd083a0f746958cb90a2a211208dc271004a028406a81a504de175c08d81bb928a107208dc5a9092e0ba2002c9f700521584000810b04de2b142eb8025062a2a7c16d81bd128e00140aa81bb023608341078383987e32da0ddc1550bae09bc19481bb041a062c0c383da83772a7c17381bb0032285c05782b4837b16641d3821f0706150a002c56100022b1408589f7062a00a41378a9f04e2175c01288170202055410681a5092e168c01286d3037a001224bca9f0196168c23fc0250a8606f43674315922a0c5223dc53f07a910d60808020843f16641d384508203205c06a89470201042e2b0845f000211740148271004a119406a815508a6042c10f82c51b562b142ed86f10dee1abc3648887196e15cc67c846b09e608544058a8110850dae16d8a9e858b06a445e421f8e7e18443018ac50bb61bc437786f70d7a1adc3648887185a2a4c3d7896c8217158422e802904e2009423280d508be114c00082f5043e042c0d8834482172b142ed86f70d9236ac39f83450d4a066465b85730d7e30b43cd8aa481970e9423d854080532b142eb80cb0216246c2ed86f10df2198c357867f00520d3444385730a6611ac2668d2b08fe14644488a7d122d09a61a68ac502f7176c37c867f0d7100a600085610bae009401480730be205de1938177065d00a616280010ac2175c014897902f60f62014c02904d2168c53f42698ac2000416285d702f60f6a014c561074a09a456285db0dde1adc37885d70196042c48d82c5004a16a429a888714da20ec4ac8a9f04ae00a424b8425014e0dac61688550b0222ac21a4497925612ea134c56100022a44162802504d2166c24b807500e603540aa87650be325e41d2889c892f158400082c50216))))) (q (q (q (ReplayFast.packedGroup 6 0x35342b0423d883a23dc3b34237990a21720cfc9391386234448b82930b11065636785448327205c0f041858bba271a0a9cbcd07a104b6499883f1269018e2ee86970fca22e2000c001004a06140cf80630a4225dc2e185bd14de123a031c00118fe0654096819f048a0614000827100c6009447d8153004224a44864153905e176c378866309420cdc4ed8193004a0c04486802d1306137c5ad88a309661f9a096c18504e2211c0008c7f033e09140c28195000209c4031802511f608dc486802d1306054c0968929105e176c37886630d4a064c6168ce1023e066435f857f121508de417819300420c520c9c193099a133c2ab8872830b06540008185046e14842e185bd047a0a34247423d91f6090211bc185032a128411b418584e200040c281ef893a07ba0c2c195000209c40c2819f105e176c37c867f01a6348c06080631b5a091401288fb0a42170c2de8505047a24340a9832f069a0acc16d8367054508f622e8a4b047a16a40dcc56b07a9067e2938000830b09c40128001063624340a9802d0032065403188fb0a4231fc29385c30b7a067c1fd8185023e09e4197899d040606e44a38a61081109e613c8321017e02ba0dcc20303722fa425d43218cda0aca0c2c1850302306218dc1950002009413888fb105e018c2908c7f0a4e170c2de850513d224dc15583d508ca0c6c18ec40913ed0c6e6d5831592360c0645b8c2c854724b451f881482ef02b460e898880c705dc29085bd0b86117c6a688fb04820a8c250806307b50a8e0128753135e0a320bbc5210b7a170c63f845f0a4e353447d82a307b60f4402f8177047a109415785a9089a2672151c52108be149c6a680250546067c0c682e997920b1619f841c85471484283850508be35340a9817900622f24027833f083d0a36086813b00a2149a13fc4f5050509f66d682b283df25dc01285210b86141c0f7419f8b8a16f40cf4237866e089c09f8a8f15be0a8c2ab8236833f0cac0cf832884e3065410f426992ee1d4c2908507026d0966231845b01a9087e3b7827e833f13c44f241959a9a00020c9c4cd099e257a0bdc5830e510006000812e82db00bc00e825882af153c2ae858310ed04be080812e82ab153c2ae80f7075a21da0a3c8830aae267a097c8910aae26fa08cc96f0aae21d2080c54f0aba225207bc54f0aa901d644587ff1116253c43540738afa2142038ca2f051a2bd2029c5d7064e0ca41388157189d01263e08891147a1fea014c4710b9100060248561000200a424e805300e221ec0388561000200a402480530b36166424e802500e604641ec896512f21b3c03a8153025e277c06a40738ac2000401480f702aa0e94038849d0bae00941ed8073113a0cac0c0849081ef01c42b08029000201240a3805280e3158400080290092014c2c9859b0b321274012845f08ca1d5467a83fd190e01c413785370a7e0c5c08c819311260e1409b4071804a15840008029093a01c408c89650d9e04bc1344071804a158400080290092014c2cc84650812166c24e8cf5000a1d5422f8ac5079609f44624053893a175c012805302aa07f407b8aad0236105c03840f7893a175c01280f7063a0c5c0ca81930e3a01cc09786cf0a8503de24e80250201014e24e816d004a00142d480f700a60f4207bc025093a05b400285a9152203dc1ed416d8bae00941388101955a1512024c561000200a424e8025009216840b6815502020f420b6c561000200a402485a1028f16642cd849d004a035403a83da8233127403983d682030e9429f87650b8e132c44e40718a860e940d6404980521584000849d0bae0094038856100520004024826f093a00941d28aba80e32ab42a1405384de09c41d283a70a7204dc4a3835701ee06b412b80528093175c012854514fe170c19784cb02a61b3a014c0290b320124273820b000200a42b080490b32139c26f8209066e0404192853f19ca304c1ea40498ac200040148ac50b3616642eb8049069a04640a3817b04de14dc18e807103fa080c29e83d107aa121c62c85db03b205b2038c02501aa1724449807107a905ee0a38025000200a42cd8049069a2b1419b896514021434285820702b60d8400c85cd02f5051e01285d70ac2000401485990b3601241a68ac5066e0e9429f8535028e2504643832b14f205ee2ed816d8df232dc16e8708828f0bd43b14119809215840008029158a166c2cc83370bae0c2c012845308be11943aa8005190e078c10189ef0232280429b831d0b92051c1e784870d960c043f388e2828f0f5c609849080c731642124049800200a42eb80490a6e018c23885c905d62b143898ce480c700942eb8561000200a40808337009214fc29b8ac502f611cc3bc811700c60f440a3841507aa121c0338c590bb6221c0ec86ef0dee1adc31689810fce0b740b6417b8bae158400080290b32166c080804904de164c19b8777158a05ec19482f90bb6221c37886ef0dee1af435b86c9043e2a4c0cf89b0843f009406a821f058a02844158d50858b0c0434e421f804a251c54f417b864214f2080c5a1005101260008ac5066e175c193832512f2051c1cb85db110e1bc437786630d6e1b5424d4029866e158400085d7009204042d48029041605ec2a185c309b2082c3968c3709be221c223877518aa0b7441186c682f70e9c2734029866e) (q (ReplayFast.packedGroup 6 0x9419080c9015e251c57e8a6903c60b2c140823100fe037c12f401b967e2bd46a6801b034a30bc15a8b370a8e02a449540098012168c031800905ca06ec10f800103b2012462a823d00f50126031800100120b940ec82e7043e0094190820c8013018c0dd8007043e353400085a90b3605dc193804902a6315424e82830dc600242474049942e0004012804902321fd40178dad0b222552024c0010662046c025849d0db2178c02441d98b8e17046a98a7e8377087c0318007000200940a881bb1a9a169c2d081d902ee09b454f41d996da19ec2a241a5803630bc5998b1915fa14742b68281111906161428c5a82af0af462d415180c6087c2d3846508be09f208cc893012e04ec3a84097893a1222003c007043e0614263806280f70a0c30d834880d3055c08c857f111a155c4dd4007830a06fc031829b043e0ecc000802500d20cc403d8151121a23c400c802d13060ffc00380d301a2109c1b18719034a149c1228c33046e2ce459b8a69080e037c04b8458834b018c03d8151030a0094486802d0002001c06980d106c623c400c871903b1001e0008063030a01a403d8151004a24340d4802d13060ffc0818331037e0d7411f82e5128e078c0d28287048a30cc0ee81ff000e08de3508557046d001e59c8b37167a2b340038a68850f149c0a8423f80c600040c28025121a06a447881d984ee0cc41588245046e00041ae85570d422bf41428b22835306ac4b34151825e01ee000806300d20cc40c2821f004a14a403d890d140e23c460b8019005a260c1fd815105ca0b9c4a38c2f18660bcc0f1887d06ba300c2508a3716aa2c1c5ac8b3b01ca0b220a8cc17048a087c0318025121a00644788a0700020cc40c285a90b3609cc26f81a906ba0acc04f80d502a2300c1614151834a054445e415580a2076203dc07b0b46055210dc273047e103203dc1550b361664031852900020cc40c2829b043e05dc143807b06360d745918afd050a0a5465b830104362262143c02501aa027c4f0407b800200940d385e30bb61bc4357807b068a15241d28925014a1ee415b407b80f604842b98a41110d05de139823905610556031828d000201a4198821f0b520b940aa80d1074e0d8c2a4824106860c6c57a8b330bc614744ae82a482ab018c2d48529043e0004012894703c6032453f85471256103418d835d02aa2ce459b8afd167e0f341658a2f01ca1c52064c5a9004a018c4a382e50a520a6c0008273047e00bc117840d07f60c6c1ae8b39166e2cfc58c842f0e8901a62d08063019223c4000821f030a0094486802d08ba0fec1988d4d04ee006423283b302ee0b944a38527186621f460183b109422d345aa8a3716ba2c1c58d8379050e01a2179c2fd041905de03180c911e200040c28025121a353413b8527048a06a40008331043e05dc1e782c38db208da0d4c02d00320b0c0d589bc819304bc2d38063043e061401283230b360bcc0d484d901910bce10f846508ba009403181850646166c06a8603064e0ca4000835d06360a341988295166617441794329834e2f4454f43278562018a191c00106620ac402f829b06460c6c1ae8b23145e2cfc160826316650c8e02f845d08ca0a6c012832304b60bec11c840d16da03545938a37168e0ae4131432380362a7a02fc3cb00be151a152c2a518590c8622e80d30b322a442d482730ade1d0a179cc2d0a3216ba152c7af0a3625d2151c1b1054612fc2e3875a854706c4260420d881a251a0c2c0010bc6018c0128185121a083415185db0df219fc161834d1032199415242c3805a00644aa42a38002178c2ed86f90cfe206415182a5042a0da460086a10aae2182152c4d11b6224b2106cd4d030b0a34106417786ba2c1c59d8b5d0a5a1a820aac001063624620a3c3c9070903de2a787dc80e701cc0aa83ad023101ce07b814680c7018c0bb819f030a22dc4698021123601cc000890485470004480855710b9067e01289ae830b05dc031821f08be149c401899a82ef01cc097406380e6087c097881909a2018c22f817680c7206445b80011342241403188e5030905de2128527009e05da039c073004235340cf88b312360a8c656855d099e21e20cfc073004201cc0cf821f08be1094050880318aa211c6a6800118060f545e68ce506ba0c6c19a8c2b180e194c12b80710f81067e6a6819e835300140d485bb12e1067e0cf84cd0ae50a560008294848316a437f8546833f01cc0108d4d0636067c12082c3054a0cf42d882f2833f174448d8c2d171e1bc40cf88ab0afa235a0fbc43b03ed0c6e00083158cee157465b8301069e2172180c8610aba245a179c28d04820b0c2c08c2c854b000442b855d11b501ce6a68073054a0bcc2ae84d10ff90bce26887ec854b0a942ae82f30002134440242a5854a35bc26887f6854b000426887ee80e7087c152830105861744039855d0ffa0d2c6d88bd5024222ec41c87c280e701cc42743018b021614120888d05e7092464242c3800222842ae884a854b0a34151415388be315467a81528547000461685d110ba000415288b0852b21742ae88fe851b177467584808483000447e855d10b5087e120821e80c7176c03186f084fb09f4158427989aa04a4242421b971e1be433f86ef0cd617441a7858918020bcc1b382950586086c5e2427192aa0acc17283628483) (ReplayFast.packedGroup 6 0x126e1b9840b0f962a54049449988822a2a08fc5c30b8a047a041c08318f1125e25384de891b04e44494333904e223c12488ce84270d3c1fc4125824a084c4f3431386260cca240c25304a200c223fc215109111ee23d85210a0a140c4e983d488f731fc495416982d216aa23cc05d010a10c430b414184321b6c0a08249114d11ae4a28c4a851b0a344d14465869217142bd4463848a0322230c3b5110911661a08d0a886f1a044f144358c421a2c24a843709ca0cb2210c0d50c3207f43bc43ab8b7e0eaa20bcb01086e2c221ffcc3705650ff64f2834287b3170c5f78892815b02b4027852687af0cfc387841c860f092418340cd8bbe03321e3c04b02f225aa1dec25908490e262eb83888777226c2a989c887731e04594432b936a0caa1d6c4cd13310eae2e185c70ec50c8620a832107350b3623782cc81970be406543a79776108a1d2c97d071a26621d0c40918150a9615289c8873711c41424393899e25f20e5c4d103950e2640d810d11dd047608e802084bf097c2bd84490c710b7616e841c870f033c068859e870b0d843bc4101800e1cfc080438387e2107208eccdf0b860472050c461014104761f98d7f0eba0a8c08e434f805e265204bc49d157e025a0b0c0070e7e15742a78007069e0e141c1885902c226ca1c2c54f0ab6255a1c1c3f318a90dae1f6857881e30ac415a828b010e02a449280730b5a03c219ec28b175a0d0c1a385a306790da6464836787e615ec36885c30ee10d5e1f98471198e33741028a1c869f04bc122834f190a23b21a7c12f048a160c26788b0863714244ac412f800e0c6c39f812e8397133c0e5428b8a1e0a2a17cc4730911014e17c8052859b177c36641939246064a0fbc2cd03ed0d2e1db8864860f1354183433d811226aa0abc3c502ad054e0f2879281e303c40a9432b83f227ba194c795037a006400e8ce5065217146d08348865315ec56b83f8864f0fd4141432381a62fc20e8c47119ca07441424321841227ba18dc9fd000d0c064c689f284871724121889285e703441fd42ed867e15ac2bc401b809e006a05dcda901750b7619f83d0819b085406642cf98fe001a152c39b12b50976152825c837b06f43ca42cb8f1215da164c03107ee1fc2014c71b005107be0f7841c858708641614029854200a2161c7cf0426204a15ec343081a0d8a14cc2990f690ade69e84790979009e01383c707762932152c2a5131e0e1c1c58972854b0e241c58962853308543e74295875633cc2bc428d89b626c2140c4df05010a2e1f8857a850f111c2bc42858fe612f2140cb5b04e726e426d89ac84ab09541e083c5149d09b61368a0e84e309c4296852f16a109c6580852b161509b658083bd1609097e2bb857901160a8212acb73078e2912120ca9b129908de11b8b46847f084c424423d96a214bc5854237946e0ee45a642319a0e1b3c4ac421f8cb2283a10dc9cd128e12d406a420d8732148422f85270a0e200c6bb8254826f04d453181e3026d07be19f83d283b317740ec41e385f60d2420687ac83bb2ee414141d98b0215c20e5c4c5103906ee1678a6a80eb01d42ac41b98b9e24ea0d2c50d082d066e07e8a56830b00b44c141778bc2066a0b0c5df0395055e01b839282a7021c3db415181ce1c8a096c1eb0e9d046e4b4879e8193178452e407b89a623d2039c96912a901c603882150f9901c640882190f6101a626287a880c71314268883680931334267887280370abc67e40098b9e17444794007843e001c024819f00120a34031805b0035018e004821f000e01240cf845f00d20a3403940498012001c10f81510092016e0a98c55093a109419f892e8093000400489a100c60544003821f004a0124486897703de149c00c847500b60b6c1728bcf18660f54038892b0bb60ec463586f91032208c16e80d1193e12f433f8da7025901c600c82f301a209c202dc9770b52356460181b880930a34004801b80d201ca004c0630376353429480010662016c2cd800906360d7403d400980b6166c0318d4d0036000400481bb0092168c038825b01922f4408cc2030e0501c64018070819328b412d407186620074052804b04fe1b644ff887880b7006c03181bb00020cc410f8d4d02360c6c1ae805a8037018c0dd80010662087c6a6852902ae0c6c1ae81190002018c0dd821f02ae0d741988d4d06362bd41d98b3f00362bf414082ed0a3a2cca00dc00100c606ec10f80070012055c1ae83311a9a0c6c59c8b3f085e16a400d82e705ca14a414d82730e8619cc58c802b005e08bc28680c9053203441d3856d02c2150c59b85bf07fe13d438884bd18061b7403883a082af232c08dc0250b520b940ec804915220832024c21b04e60d8c516400980c606ec0008331043e3534294800906360d74024805b0233166c03dc5a316720a6c5918177153e03ac57e822f057a061202dcb39076600942d48241167e0b941738c330dfe0e9c21780d514d22c6457e81e300fe037c163805b0bd6100c209840712562d82024c0490b36000403181bb00120d746a6831b06622bd459c85290b460a6c5918177153e03ac1458afd045e055a024c00100c606ec004835d000e087c6a6831b06622bd42d482e7003601240a9849d1666300c28e8071112101260008063037600241ae8331043e353418d8b39167e10bc2d482e70a52))) (q (ReplayFast.packedGroup 6 0x12741d98aff090e11f400780d7079a283c07280390b5600942fd85fd0c0a18bc34286ab01ee104c2028a6716061e9402687a317560dec495833f15aa06fc0ea8131094e0c6c56589ef1906079407f40f7801e1f641ca8705000e153c58585930fad025657f8033160a11f400780d7012a2c043068bbb141e2c0c1e180390b5610141b9806c812b2bfc0198b0508fa035c1da8371094604d40b8817f03061e8c5538ad5141e299c01c8169082601b658b85fc8067035c019806d012a317447c8b09198e2c1c3c78d450481025604a8b06818b2c041e58a0e812b01b4243849d018a0254663406d95fe00cc23e800f01ae022c21e8467160e1e3c24e83c9141e11ec580837102ae2bc407b87d113a6099c0368487001e0c84553849516121cb457e83250bb22704605865681ef2c1c3c78a0f001e11f457f803301ae10f423383c916020dc40ab8af100a211ec63040c5801e137c3f38b08812b2abc64a4091829a2b2a02ac6130cdd00ce2018033160e05fc02a8ad480db1f7c07b87e080ab11f43c78a0f15fe0f1407080550072003c03585fd0d0a19241c78b0106de317a02ac039001e0ecc1e4806b160217f434286488067117c0a18a0f001e2bfc2d386d9078a1eea007c00f160d00462d28afa801f003c56a8163044e02545078011078a2bfa008c06d037e003c56a8011160a01540198091074e284a048cb0b00aa299c04a8a0f01b2015c03f8011160a003c56a81630a8e09c443686d907022bf40fb819b161100ce02a8a67012a283c01980d900222c140078ad50b4a110c57d86f5051e100c61d406d80aa299c04a8a0f00660044582800f15aa035c1d983c9004a117403685a50c722bec36c8afd057e0a7c116406d80222c1422f8aff16020ecc0df805514ce0254507803301b2003c56a8b0b04e210e42c5868d0d261a5430486c30c0a024c048828f00da102c14d8afb09062c0c5ef847b15fa297c0b6858f0ace274a04ac011160a058c31d8b0680ab003c56a805503ae2a2404a8a0f02ce2a9c58380110e662c1204ac011160a058c6ae83cf160d01560078ad502c6035c112864d141e003c56a816303f62a9c0b38c9d151100460078ad502c6089c008800f15aa058c06b81d71512015450781670ac62a9a02ac64d002100fe4a885a88023004457f403d882a2a9a00bc0df0a26024a008c16301ae00441d983c300fa283a008ca67001e2b540b18011002e030c3ce4017801e2b5407a841301be005c14d85131941005e0078ad501ea104c06f8017037e144c502401782c6003c1118ad4802300445078afb14ce005c209860b053e1b7a00bcafb141e17fc147401194ce104c01f80fb002e00640258af10a3a00f40628afb0d5a0254127860b00220152062c0c516020f34583403d82c600f2062c413007e003c56a839706e203141c88b0704e21a0c3b0868b16121cbc24a813f8e8e2a9a07dc16301f503d6217842d16161d84584400f82c6035c0078a0f01ea2a9c0b286fd151103ee06b8c0281eb003c507816301ae2c1c6408c41161200f41e783c0807b035c03e400f841e058c033816b12262a24583810d01ea2c2401e800f02ba056c1c480d1075e0f241e0400f80ce083c07a8b0902d62a24489810d01c2058c58080fb15960adc007813f08fa27bc57f8d4500720dc409d8781009a299c0e1849b0ca2104c58184030fa22c12007c10d02ba0c2c5658417161206fc1038afd03d6038402b81a315fa07ac070805700ce003a15bc067041e0c0207dc067041e10ec489403d80ce083c07a8b0902d62a2448980e102c6171c2e080fb14ce00cc17b830b063e2bf457f833b007a2c0420b84cb161207ac07081c315fa2c2402b82b703472be452f81a2807b04340ad841501862b2c0e1849b16060dec4e08af1007a2be219dcaff0066019c1d98d4507862eec5828c5f082a2c0c3c08acb037e126a17bc067041e05ac5448bf712250ade57f8afd00fe015c638868f14b6185a07dc067041e03d40b58a891226038402b816301f60adc615400f96022be45b48721001e1a3c6a2839c856f08045658081040e2bf40268087161207ac086830b05ea0bdc44e813b06de06fc15b8af914be0cec0d1890f09562c0c1bd8b01082e351469341a38676020426e81a281f717142e080fa878313a4582411789d22c2207fc1a102122a9a07dc163022e244a07ccc5715a903d656a80ff141d035e56180bd017e030407c8b05161213a456a893d14ce134c05e80bf018203e458284e915aa24f453380fb15f60a7c05e80bf018203e458284e915aa24f453380f5141e10b41e080d70a261b7a272c4db07c50a7e14f8af889a7104c57f428f851e01b2265c415159510ee0b18414878303e458283c115fd0eb60f281e71596290c553430982f22a9a07cc0f90553168458541e983d607a4584871f15f903fe0b1891302d6310c54440f9855203f456a81eb01e6299c07c8a0f087603fc57d8aff00ae2d7c2ff8caa8603058c489816b0dda2a22154cac3161109360d784ca80930eb4003824d009231fc4ae4049849a1574024424d800236bc10681610499094e128825306010a9e0c58226839f0aa40e7863d0c7e196c5ec867d06120a9c1b644cb8b6628ca25ac6731a8e285c2d185a7100621ba1d5c337075512ce2f080c9048a27545d242c983660b2218ac3151325) (q (ReplayFast.packedGroup 6 0x16ac2ff80e500ae2c1c0628aa700da07ec5658081010607c4584844718ad020e215808b01ae185c15c80d508922c2c0418af8818b10ac58380c5001e2bfc03f8a0f0b5617ec31085ff01ca015c06b832d161227743be8acb057202040f68616818b00445448103020a04fa03fc06714ce2c1c0c48c5880cf00445838a8900fe2b2c0e2801700ce02560c4863a80ff2bfc58380111512003c0368aa7020a1cdc584807f012a2c0420b832d092a18ac34a83b718e102561708b0680ff2c1c0368aa70e6e2c240fa80111512041402c807f15fe010c00780d7160a005c06f81bf018a10b458084451776000c1d983cd05722fd404a40c5876a10ac048c32d092a01de315869518e101b608a8746802f2c1c0368b0501be0044544803b011a005c58083cd17762c0c20380930c0e1a0403b407d822e2b5203bc3cd17762c0c582800f15fe107c4f184a709be2c2427484db15aa06243ea4017960a0044544803b08562bfc20983b5002d01b6582800f141e292457f406780222a2456581c5141e003c57f8a49160a2c1c1708b011a8a0dc433785fb0d160efc154405581ae08aa01ec0111512071c01d800f154e041401e861f025611f458383cf093d00f60088a890c161e142058afe8067100c1ee841b00fa2bfc533860b0c1201fc06d8625007a2b2c38b8032807b00445448453001e041c0a988a9029a2a9c0bc863a806700cc10284b9175100ce580805d00222a2400780d71612105c0f5803d0c2a27c415c8aa70402269200ac43d01ae00540488a0e802b01dc58080111512003c06b8067018a17ec300868b0c8e00cc0df81c714ce005425c8d45161210d45538201172233fc48f89a48067003c06b8aff0b162c2c2d281e900da2bec4d28055006503160708011151200d4033800f01b101de0088a89001e0314507803501c201dc32285ff01b3351403540779602031450780e100222a2401a8acb038210f422983dd001e035c23383b300d6019457f85fb0bfe22a4345862100ee05346388aa70412105a062c43d01ae02461e7846680fb0044544840308361e14533407781ae26940088a890c662a0c03b8afb05a2239a03bc0111512041c0f286330342129c06b89a500da2c2c583807716020dec1e48bcd1a1a1424647407783ca020402e84390c6901b600782d305b22bec57e805581ce313201ec495007a12541848b0680a30f340c4807c808b06ec00086d90f7d00e62258d788067080c57e40238cde036461d4011808a00445338023037e2bfc03683b3001e00cc5808371160e1e3c507866f0dce17ec3458d011616169414f8afa80670f245834011804601140088aff00da1cf40eb81d505362b542d38acb03ca168457d80811616039c160826306960312011c011008a035c011841b0f45008e0228023141e1e3c583402380da299c57f8033004600e40368067008a004422f847b142d008e03683b3001e19bc2fd802d0d16019c0228011087a2bfc36c845f0b4a0fec58580230b160cfc580403380ce00cc02889fb0905014657f806d006627ec01cc3b314ce2bc428e812f0ac9004657f806d076600cc06b8b030022043403b8a0f160e05c401c813d009a014402a8a6680732bfc06b801100ee283c01c8b0300da0ecc00781bf0122299c33780d9081630ea048c011160e04340b88c4116122c0c022806d07922c0421880d700ee283c57f800f03ae075456a8acb097e038425582e30f7a09c42d286d880232a9c5818011160d015657884830a3a1c92008caff008a01b41d9800f0f1e0f245078b010862004402a80610efe299c34886d90906189c0488c1c8023011403683c9160210c43c78a0f00b2021457f83b3092a2c242208011037e03e407bc44100722c040128059001e035c07081e7043a003417185fb04e218bc327871f05722bf406a8351040a34445654011808a01b41e48b0108622bfc3c78a0f007202141d980d7012a17ec345839f04e21c7c57e80f715aa054400840f782fe138a04aca0f001e01bc33786d909063074533409183aa0242022cb07160a003c04a817f030605c456a8a0f154e03ec5808aff0b5617ec34084e9161203dc0228aca81ef112c4ee82050c962c0a022c00f0b5617f434285fb0c42009401c8b0103ce015c07480d713b20204084814d0dd6175407f812d0c9e2c24217842916162c0c4758b0f06f62bf418681430bda08bc018805102662bc407b804482870dd41bb870c81ff035c15c8a5f15fa13a4584844b151503ee04a8183072e0f5403640f781ae100c20987a314cd025601984a080f3060c03c406d9aea00ce5838033160a11f406b848715fe025424e806d080603dc37e8a0e81ef03dc00780e5007216ac2fe86050d0a1aac324838f072a2c041b783731606022c19f87050a3a2c2c5788b0f0a76270204ac0fb0806025207dc033160a2bfc07b847d001e03fc0c180fa81ff00cc5828aff01ee11f400780d700f203ee50780390b5617f43428649071e2c041b98bbb160503de06b83b507862c043068a0e80db01b4007849d0fc501b657f8033160a11f40078095076603dc580837101f603fc507803900da16aa07fc49d01ae1bf207dcaff01ee2c0424e80d7081e104c202841114ce1e9402687a315aa06fc0ea8acb01f6300c50740fb83ca003c2d585fb0c5e13a45848c43154e124c14b868881ef) (ReplayFast.packedGroup 6 0x7c00a801115122a9c082800316062c041bc843100ba003456a80850046018400986230d32182452a83e5094e00d458484ab159600e40df81d314ce00ec04c85ed05222be201cc00d15aa07e41d981b7003234245834035954e005400986230c1218c401a8039037e00fc01e8aca807f06fc0068ad500222a2404481d30ec2299c57d803b01ba024a01ec00d15aa07fc57c8011151204140078a7118ee0ce45e38afc806b2c040018b0306f210c4553801500460e8c00986230d320f9427e8a5500c20ecc00f80111512041402e808501ae276458585310ad212b457880410bda08d401a84a9159500e60068ad503fe035c114403580ba000c581808500222a240828379008217b40068ad503fe035c114801115120104304800d15aa06fc0e98a67048e0262009c00316062c045538015004601841d983790862007c0088a89020a0174042800f01ae0cb40a6876b16122b2c57e84ad15e2010401a83e50d36004c1198af8806b035c04488eb0006350a011c011151204140018b0306f210c400780d70d1a1a4434c862707ca0cb40a6876b16122b2c57e808911d6350a00fcaa71602000c58180111512003c5078035003e35140118060803f283c00a8aa71602003456a8495161207fc00f8c9504d9007e0088a89006a000c5818b010862003c00f8b0501ca198403540338b560394019401f801a1d2c56a401580222a24553810500062c0c5808431001a2b540078015160a2bfc2058a67003e3514048874b1611008e34886950c4e18142e589f0803f003456a8047176e2c1a00ac0031606101457f400d801a0f0400681eb00062c0c0088a89001e2bfc0218039160e00541d983cf0792283c58080e100d617fc23c4015802a11f46ba401580222a2457f8043001a000c581800f002a2b2c08381c10956007c095401595fe000c58180111512003c011820111d22a9c082801514ce00f40088a89020a0164201803900062c0c57f8373001a10cc0f58085001e303430a869909c900f6070821e8047022400680030022008c01e8ce5091e170c2d08575000e09ca011caff141e0f14011403d960e2bfc0018b03001e00fc22d865914ce102c01e81790fa500fe00180d708ce1964211401f8e92007a01cc03915f62be416385a5161500e615d8af88047000c581800d08660044544800f01ae015c01a80e100d617ec34586810e720ae406a8443087e2c2c580837900c20e7c26d858d07cd0056205854a801b2c1c0068b09002a2c041db8afe801b2c24006802301b6038410f8a66804700e4220800316060054580843106f2003457f80230c86188c2fe80111512010c02e8085001e035c0358a0f075a185415c803f154e04140a58045010e035424c820515fa2b2c1aa8c1e808b035c01c844100060034514403f841205e4627403980062c0c00a8b0108620de40068aff00461a9c58280e90321008e34c80031606035c0118b050882119c201849707c5008e34c849713c500361d9800316060054580843100ba02140088a89001e035c57f802308820f3c50780e105c6003401282710bf607a432782b901aa08141048acb154e070407b4023802a2bfc0018b03160a101407483b31602008c565820508c21aa4353868f0d321cec4f18271094e306a011c00316062c1407480111512276401181c103ca041c202804306f2017404286a90d4e1a3c34380130c62018439d839105e213ec0d0846f0ba6146427586e48047000c581840508c100560018b030022003c57f8015160a03a401183b3079a283c2d580338c0a1aac0c8402388960ea41be80110037123c24f401588960f241d48a27093d000e0088a89160e000c56a801b14ce071c00b82e10036299c0018ad500222a240e3801715fe010c583800f002a100c0198a0f1a8a008a00dc01b08362c140018ad5022e00fc580800315aa2c1c0088a89177600e41d983cd1596283c24b80648073081401c403f80062b5400d841b160a100c57f8067159602040f2806d008a00fc04580d7057203541058a5f15f901b61da842b00ba18da033c03f008a08146bc40458036106c582800300f900fe00d841b160a000c56a8447022d006e022801b160a000c56a8b0700222a2401f806716022eac5dd8791094e0f345658065141d019e0338a0f01da0114001801113ba076a033c01b160a10ac57f837100ba011426c800315aa03a40088a8900860f7400789d90b560b8c2fd868b0c5e1cbc2e984eb13ba2b2c040810703ca07040d08a830bd2147c23782ef09fe2f72022c00315aa006c08b8b04807f2bfc1d983b517762c0200dc00315aa2c1c1708014800700445448aff00862c1c007806714ce000c21e841b14261bd458083b3079e0174507803f057216845858b6d04e2162c21c87a105c602d4507800f0d1e1a5430b860501c601bc57d801b090500fe5838003087a019c533841b0dea0ecc5098b0115fe022c0088a89001e035c3be80b70c322c2420b8acb154e125408380770659000e57f808b001e035c582807f141e015c07285ab0bf601b45808445007e03543be800303fa2c245658afd085a297c383403f81ae003c0458b07160a01fc0368b01088a0cfc0228aa715fe283c2d585ff160a283c0728057007e2bf40f98a3b01ea1c8457c403f85b200fa022c17503f6057c022861880db003c57f807f141e)))) (q (q (ReplayFast.packedGroup 6 0x9c19581d08027131c67a811d007a33941ab80350622008c3c181d7000e0cd44c9835d00262acc03f803f02922c644d482931181009e0038335004d00d622f8034806f20cc0928910806b10940688c5905d200dc01a8425015210745398d7701a20ee40268509008206b2026cc59012500de01a8425014602a4539841d1aee0344672847111ee0fac41d803107420cdc0798052806b00d438d88f719ca1e0c026889d01a22f5c238803707362fcc098823100b5024e5e683d4806b034401a8c590f0500d601a83d5179a315201ac41d07e203442128c5914e600d4244848f009a0c6c07c83d4806b03442128c59006a121c1ed403581a210945398035009e1d4411c83aa806b10942e1857714e610741f880fb07da159c292809301a20ecc2b3842518b2089c05b83370b4600d2049c5c30a4a024c2df80d1084a316453983b30142200c3a88c7b04860cdc1358421006a0504543816b141500d656c8ad313f200d456d40d181a2117c24e873f05b9034624e88470912171c17c8839062204dc07f845f083a07bc200818102de034c068838481ff12741888a73158212242e385c30b7e09bc2358c5481f7171c351889c81f30f2416240f388e22fa407989ef022606d207bc92113ee0c74475828681eb001c63f816101be23fa079c72d040612f2075c0cf056503a606782b481cf31fc00a40e58b0a22d2070c38b018500ae288802b05f602143ac8da081bf0c2c0b080df0aae224206fc0070e7e0c2c0b089be81bb03ac10b84f281b711c43b640cf813e02944fb82f508120d2456b81ab0541031e67b805980b2128a061c0c3000e256a061cc7f12a6256c2ae887081830b946a3401989aa0062007cc7f001d02460fa8495029d021617d834880f3273c15389d0802f001c06d8a25002a247406482450a4d003e478800f1a9a09da007c0150662001c6a6835d002e176417f800f13920d744c980170ad614b459f401b800e353400d80c300f231ac016890c80f3006c1c389c911e2033c13a820b041223ec1388331065e16f4290401b91f600544788be909be21a42738c9501a6112c2278db3010a09d429085c30b7a0a145c8832f0035009e03b8012802b005426f8003004e031c00a84df000633840138065098206cc03c85c50b7a094c29340798366148c4bb8480804f33845508ab0802b14842e28343012216b406085c514c6170c14184bb01ba110c2268015000209cc4ad802705ae127c03c848e802b16b4293844d0886030406985010a0a16f469183d5002a314c0c683c681bb170c14184bb012216b4068834d0b8a298c06e843f083a24342d482db021606ac00081cb0d4a24fc06d8ba481bb030422885a708ba116c1cc827c8123171453185010b7a170c14188f10f6624dc25d80dd128e16a4048840901e60aca06ec7b306b6024600389310121036e4be857f13950366001801f05060fa43ad84e081af0b9c3c34085841a0212062c331032d02fe2ef80ac810f021c32e40b98d96063c3f540b780ee040403840b58b5a1cb2056c9b9000e22242ab873f136502762978b4e81330b241a44095841a12d2049c03d092102461398b131391021e3ab80870f56157463f8798810f001c3d54085830a2432041c6d108ca04642bc408190420854493407f91c208643e2401386ba004a03ec12304b501de161829880eb06e44d6406f847636845e8403b835e00ea036c1ab05160a84039806b823215da033c2450435007e00f827e806b0a2401a4065888e0c9a030c8d50595017608889fa80b329cc1344057908e261a02ac20308b1014650b81b6808f0b9415940418b262af201fc9110f92052446e403d893a1fac1678001093a05843f4401f8006077200cc1290609000e1b4800305ea0d2401e836900060bd420688c9083a247c12c400380320474464801f00a2000c1518423045202b402780408007232400f8051003a001c00c811d07d60a0c26c861b069217140018257008e282401f4051817e02f404e83bc808f1cac05c40039a9a000c292401f803204743a0828311920fcc1f583ef0c361cb449283448007001c508801f0662272402382610005011e00388e11206229440382df042a0764333401f800e225c42988670bba160400f40438bf2224412488d08083001c01fc33106660114569403d89720a0a00cc019007a00fc02180ab008212dc558404588fe24fa021c9d7007d010651584c080330fac01f84b9011600643958946803300641f7803f0972022c1588bd109022a7a00cc03f07de0fac01580190e5a046a01fcd3d06ce0a0c01f85a7083900fe20e84bb08ee34f454b803d015200c4158823904a2117c22d85a1134e01d201ec949056500ee3078348807306641a68d62806f013408781d5027500d60718d03006e1952019c0a50565008e0ac865f115e12f200fca770ff1006e0038331002f27244c98730802b113422183d0801b0034296823c8027264c56e400f960e00541d9800d141e004c0018b03001e0f24582803315fd0056009801507520df4008801b160d005657f800d141e004c0018b03001e10fc2258b0516120f0c2d5894b0bf6136c21b400d960e004c0068ad501ae0142009c00d15aa004c0fd8b0702ea003402a8ad480272c040068ad501ae2a9c00f8013092a2c24583818909c606fc62c800d15aa299c04a80168027) (q (ReplayFast.packedGroup 6 0x137c36b82b5139a06a405285a3142a0c5c18c819501f5003606f804905ea01c403a82648013115c061400580060d340028c7f048a003400080090b0601fa006c5b5017e0214181824d0089002639f8103000213dc122804901f22e5a002c34d000609140298015016e02ec0048005035e2f443dc825a800b001402a8012800b0d34001824500a6005405b80bb001200141a4801b014a0552004c0010092002403d800c8037005417d825a802702b400a8003017602dc02483490332034c062829c8007000c002801301ce28346a38d3500aa169c0314013805a117c009801b002a34d40018a17069e01bc00f86290061006e0098053002a00042be8003015a177c024834d05620b6c00d403580920d3417a83490bce2e940cc864100d6135c0e6401398fe34d401a80d701e20d6c009831c806b31fc69a828b000a00d42e385c10b8a0bd417e805d0aee2b5c2c882ab05b2321c01fc331017100d663f8003081a01441a4402d805a039c000402d818600b4029873f0aa2040a019c0d7004603c2016c34d0ace000c056806900a6177400a80db000215f42f786b100022584006c92d106a00fa004c0810e160282002c1fd000a10640fe800505ca0b9c006892101aa1e7416d834d1aae00b417a89210f121cfc55e834915ae03a42bc83fd035616f4150804b087a11141b28008805b039c0008053016e032c2be804900372e94042400d94a200160fe800501b200140fe80b119e2001400d80010eaa0d746a382b1048a2a7c0d28abd020602ec065804900690016159803306b200340168cf103fa027c49e822b030e062c00283db04aa030a002c005087e291c061403386620032016c1fd0121006e073800d03fa02c407e822b045205f40b9820d19e21d541b0835d06460ffc48682d51a960c640e9802d030a047c00d85450762034c5898102801b07f4006803301610366504836081632f1c2d4403383fa00cc048c0b1045100ce01981fd012208ac058c0ef0565024667888170b5a03ac0068cf10442205c2d682f500c6014c04880b1146a02b40698b5707c201fa058ccf111d616a2048c77d0161018e04a80d9113d00360fe80fd045608a4678800d00c606240198499134a28d407f403381ce00ca031c1fd01fa08a400680e700c600ce02382b10066074c646406383fa03f4114800d01ce33c43aa800504b212644d280d506c6109c18580630af2032a031c0fd18ba030c0798b2516822d2c5a4823714620b0439984a501c62ad454681050121003600681fd06c20b5402fc6d9012d00360fe80fd045233c43aa836106460b546a382b10dea017c1e5800d020500d6064855300c5005e00b80530bba00042be80cb01b6044401a810d0185044626c8a8501a500d60298017000215f406580db0bba208c0888cf500690446426803c806b034c03980ad006a014a086c8230e021b2469d830f0101036e00b8053000215f4065800300d2034c26f8283083a114c02985dd0df5032e06580db01eb000c26f82831049036e065801700a6000403b80070afa19cc12280c9098a17dc05640cb80a6005c000857d01b6043404280cb00ee03d4259410d80fe04442fb810d00e5044604280170002014c2be8073099e014c2ee810d143e25ec26c884d020d043602980ad01a6314206dc053002e00042be80db0bba013407a8d410217092c04b40db80a601cc17a80db015a034c01ac46f174601fa00bc035033e005a084c215039d000600089c4809b000402640b9800202e2083c0010fd501d6000807481030004040404580020112081c0011391040600082a481ff000414040fb80020eea07cc001074903d600083928177000405d40f38002097206fc001101d034e000827281a3000456340cb8002264a062c001039102de0008840814f00043d340a380022442050c001124d025e000889a8127000446c4085800224fa03fc00112f901de000891c80e700044d640718002241a036c001133101ae000881280c7000442f405b80022122029c001139501060008832807f0004416403788e202b201ac007018d009e53987508047248439f831d01ee0a2c14a83ed0b2a116c22840138f120daa004c9eb07a6030a000c00101e9001e00382cf006a001c0b080090082004c0318027015a00fc2ed80230de1001e01387eb0082001c00980ad18aa0f7401b823f1715009e0138839093a010401a878317fe301c5f980c4804f117c013404d85de2472013c035002629cc04b88f1007e127424484690082001c20e83dd009a0584013404d86ba137c056881f1326271414b851916c501060208a73135d01060098007006a211c26f803f06ba010201fc03f04e5010619a8315167900fe0b0828c800f004c003803f014229cc01a848f1652170c23a80410ea20134055802100e601ac042404d94e60784466825f00e501060508847014e265c0ef81a7045500fe0038a73002604c409c803f019612340188783015600841f883830542051a01fc13914e600d4017803f119a01b4042403f83aa0212003c01309be00d4539800704e600fc41c81e3012d00fe19a8077044e2b82013c0df00c60a3440288f311be08543634007806a05845398013015a31541ee8007005631fc04b80df00e22e2c47940238d7a238c229841d07ba12bc28f85b910622de43ee401386ae0c4401a80130006) (ReplayFast.packedGroup 5 0x1ac400d880b1482028a00dc00b000a00b465a400b801601fc2c1857f000231fc029400b803e00ac00d800b000215f402985e505de01b40708279090a016c09081270156030408388ad032500ae00580010b0a0074049401f801600042c280928037002c00085850126000c00d8076803b000c03b401b80e601b428b84c700b5002e106801b00e601b402d8129001601da00dcc7f00a616040018092802f009c24b8b7c802b00ec0074011908e041a007c01d09ea007a001c003010a005c007801101ce000400180530afa02dc0028014801f0214008805b01ce000400180530afa02dc0074015805a011a001c00312d2039c00889f70da22eb41a183470b2a171c2e082fd002a232c01981f90402006c015828b055600fa019cbad0b2a25a43c4894700960aca00ac0e700021cfc08184f7000627dc1a182fd00221b444b4801501e206f200ac5c105d6171c1ee8005138200cc00a404b86860bf41a386d1017a026c33a80151249003e016800e808f1b04038402d805a01b201dc10f0fb60bcc0a2403988d200dc26d84c5052d00860088a23001b0044010873f001a040a01ac08b003900ce013807300ea0b32008c0330022000c1a3403381ce00042ef84c5006a014c019807f0b06000c1a18bad068e0bac2ca8597034e019c6a04035806a00cc03f40358ace032c036846d004e2e8a019c003067a03d2017c0e1000100b6094805a80570d3c2f94029806e122a013c4db00e5008e2af80c2803f12f4056401d898202b200dc1b1015900561fb80ac802706cc0564011835e02b2007c5b7007220d2002c4d100b5000e0018005002e0212002c73f0206003c490835b000a0acc15a82e7128e19b407b80610f12143c2bc82ed07ea034c58940058006001400782f506920d641ad8921019e0ca407682af009e00440d98099005208e43af805e8023000c002800f1242033c1948c7f06b20d6c400400f800600142d68591016a003c009824d010600441fc40139b5a0ca2008c73f067e02d42ec8591020600bc00e847307ee353c13d80af00ae123c0698313013a0042007c0030b5a001402382b5057a17141a0857b13de003c1094005800e0a2c01980050046020c045800f012a00ac0098047057a171c03e40138056022c0548031004e043c4b3400585ce3412001c0030e7e040c00289fd001b00042a980968007014c2ee8015000602ec00282b1056a023417282e705b627340068013057a02d42e383410506130a009c409006a019401d400d80a6005400084f90bba000c05d800505620ad404682e505b6003415e803501a6005400180bb00a6177400084f9001a001415882e5057a))) (q (ReplayFast.packedGroup 4 0x44000800b14e6001c6a689af092e009c02283d702022ba45a782a7002d0046049858700fd003600685df004e00840088a77008100460068021019a016a006c001001601dc0128073004e26bc237817700b5000600e8085001a01dc068800b0002006c03f858300e6029c267817b0bce19e4362866900260d4c1a8801f06da004466780dd0422115401b8d6d1186021a008c00b0022006200fc0850016006410c8010802700340688085000201dc00d807f0b06133c1af86bb0bce19c40058073004a029c00c801f020e00f409a8711005200e4009804d004e132425883df045e2e943858c6501ca06741bf401f96de021200cc0190001007600d8005003a000403f85830216032200ec01d0036016c049807f011e010c0428045003e0ab416f8096803f002c2ef8037016601e4244401b8002002c00380198046025a009c49d157d003e0188013001d005601b80148017006400d806d0092002c2f087010d662f4c03940198032008403b40198036002c036801900b5006e042806d00360084005801f009200ac03f838d0002149c231807680570834263802e803f006c005802101a2133400f804d1a81007e12285270085006e0058005003601b4049802d003e34dc084880c803f16d40398097060e016a00dc06d00060344002800b0bde) (q (ReplayFast.packedGroup 2 0x49400740058002002c00280c700fd0016002800d00020024001805b008a01dc27986c50cc61f946128053048a27f2006c085001a004400b800f801600dc00980010a4231fc29385070a0a1d34091800f0029005e006800b006e004c4d780008027022401a4011801a000400580370912001c02c400d801a) (ReplayFast.packedGroup 0 0x4005819f001a00040058005000e23c4001802500b60f6403b8489007a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22524 : (runProg 6 (evenMask 217) (s22524,get4 s22524 0) p22524).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 46] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h44 h48 h52 h63 h64 h84 h85 h90 h98 h107 h120 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u112 := (R u48 Z2454 48)
  have u116 := (R u52 Z2666 52)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u128 (R u126 (R u120 Z3292 120) 126) 128)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u96 := (R u128 (R u126 (R u120 Z3305 120) 126) 128)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s22524 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4936 u63 63) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z742 71),Z6787,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1923,Z3355⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u52 Z974 52),(R Z7072 u28 28),(R u52 Z974 52),(R u52 Z974 52)⟩,(R (R Z2159 u44 44) u58 58),Z3620⟩,⟨⟨Z386,(R (R Z5502 u63 63) u127 127),Z386,Z386⟩,⟨(R u26 Z1296 26),(R Z7590 u28 28),(R u26 Z1296 26),(R u26 Z1296 26)⟩,(R u121 Z2535 121),Z3874⟩,⟨⟨Z586,(R Z5757 u107 107),Z586,Z586⟩,⟨(R u65 Z1703 65),Z7831,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u62 Z2781 62),(R Z4592 u107 107)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5010 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z795,(R Z6824 u85 85),Z795,Z795⟩,(R (R Z1974 u110 110) u118 118),Z3422⟩,⟨⟨Z288,Z5216,Z288,Z288⟩,⟨Z1082,(R Z7198 u44 44),Z1082,Z1082⟩,(R (R (R Z2291 u107 107) u112 112) u124 124),Z3675⟩,⟨⟨Z440,(R (R Z5596 u96 96) u124 124),Z440,Z440⟩,⟨Z1381,(R (R Z7684 u44 44) u85 85),Z1381,Z1381⟩,(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122),Z4032⟩,⟨⟨Z621,(R (R Z5805 u107 107) u124 124),Z621,Z621⟩,Z1790,(R u128 (R u120 Z2912 120) 128),(R (R Z4707 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5045 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z853 65),(R Z6857 u98 98),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u71 Z2012 71),Z3458⟩,⟨⟨(R u71 Z322 71),(R (R Z5283 u107 107) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1139 7),(R Z7274 u44 44),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2346 u110 110) u125 125),Z3739⟩,⟨⟨(R Z490 u90 90),(R Z5661 u124 124),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1485,(R (R Z7741 u28 28) u98 98),Z1485,Z1485⟩,Z2659,(R Z4144 u84 84)⟩,⟨⟨Z653,(R Z5858 u124 124),Z653,Z653⟩,(R u52 Z1830 52),(R u121 Z2957 121),(R (R (R Z4767 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z926,Z6932,Z926,Z926⟩,Z2069,Z3547⟩,⟨⟨(R u7 Z339 7),(R (R Z5441 u96 96) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1194,(R Z7450 u28 28),Z1194,Z1194⟩,(R (R Z2449 u107 107) u112 112),Z3825⟩,⟨⟨(R Z545 u107 107),Z5713,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z7770 u98 98),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,(R u52 Z2686 52),(R (R Z4418 u63 63) u127 127)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z6738 u28 28),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,Z1879,(R u62 (R u57 Z3131 57) 62),(R (R Z4874 u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4965 u63 63) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z749 71),Z6795,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1930,Z3373⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5171 u63 63) u84 84) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z982,(R Z7097 u28 28),Z982,Z982⟩,(R (R (R Z2183 u98 98) u110 110) u122 122),Z3641⟩,⟨⟨(R u1 Z398 1),Z5534,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z7594 u28 28),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,(R u121 Z2544 121),Z3878⟩,⟨⟨Z590,(R Z5766 u124 124),Z590,Z590⟩,Z1724,(R Z2795 u56 56),(R (R (R Z4619 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5016,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z808 u96 96) u112 112),Z6832,(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,(R u7 Z1981 7),Z3428⟩,⟨⟨Z292,(R (R Z5245 u96 96) u124 124),Z292,Z292⟩,⟨Z1092,(R Z7227 u85 85),Z1092,Z1092⟩,Z2304,Z3691⟩,⟨⟨(R u26 Z459 26),(R (R (R Z5607 u63 63) u96 96) u127 127),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1390,(R Z7694 u28 28),Z1390,Z1390⟩,Z2613,Z4062⟩,⟨⟨Z629,(R (R Z5812 u107 107) u124 124),Z629,Z629⟩,(R Z1813 u107 107),(R u120 (R (R Z2927 u116 116) u118 118) 120),(R (R (R Z4730 u63 63) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5056 u63 63) u124 124) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u26 Z875 26),Z6864,(R u26 Z875 26),(R u26 Z875 26)⟩,(R u71 Z2019 71),Z3491⟩,⟨⟨(R u71 Z327 71),(R Z5290 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1146 7),Z7301,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u62 Z2356 62),Z3762⟩,⟨⟨Z503,(R (R Z5671 u63 63) u127 127),Z503,Z503⟩,⟨(R (R (R Z1498 u85 85) u94 94) u125 125),(R (R Z7745 u28 28) u98 98),(R (R (R Z1498 u85 85) u94 94) u125 125),(R (R (R Z1498 u85 85) u94 94) u125 125)⟩,(R Z2663 u116 116),(R Z4166 u84 84)⟩,⟨⟨(R Z675 u30 30),(R (R (R Z5868 u63 63) u124 124) u127 127),(R Z675 u30 30),(R Z675 u30 30)⟩,Z1849,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4824 u124 124)⟩⟩,⟨⟨⟨Z162,(R (R (R (R Z5126 u63 63) u84 84) u96 96) u127 127),Z162,Z162⟩,⟨Z943,(R Z6992 u28 28),Z943,Z943⟩,Z2083,Z3570⟩,⟨⟨(R u7 Z343 7),Z5456,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1229 u84 84) u96 96),Z7471,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,(R u48 Z2463 48),Z3837⟩,⟨⟨Z551,Z5726,Z551,Z551⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7797 u98 98),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2722,(R (R Z4462 u96 96) u124 124)⟩,⟨⟨(R u7 Z713 7),(R Z6744 u44 44),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1898,Z3317,(R (R Z4893 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4985 u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u48 Z768 48),Z6809,(R u48 Z768 48),(R u48 Z768 48)⟩,Z1936,Z3380⟩,⟨⟨Z268,(R (R (R Z5182 u63 63) u84 84) u127 127),Z268,Z268⟩,⟨Z1030,(R Z7145 u98 98),Z1030,Z1030⟩,(R (R (R Z2188 u98 98) u110 110) u122 122),Z3647⟩,⟨⟨(R u65 Z421 65),(R (R Z5557 u107 107) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1363 u28 28),Z7612,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u121 Z2551 121),Z3919⟩,⟨⟨Z594,(R (R Z5778 u63 63) u127 127),Z594,Z594⟩,Z1735,(R (R Z2850 u56 56) u63 63),Z4676⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5023 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z814 1),(R (R Z6840 u28 28) u98 98),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u7 Z1990 7),Z3443⟩,⟨⟨Z296,Z5260,Z296,Z296⟩,⟨(R (R (R Z1124 u85 85) u94 94) u118 118),Z7247,(R (R (R Z1124 u85 85) u94 94) u118 118),(R (R (R Z1124 u85 85) u94 94) u118 118)⟩,Z2318,Z3710⟩,⟨⟨Z473,(R (R (R Z5623 u96 96) u107 107) u124 124),Z473,Z473⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R Z7729 u44 44),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124)⟩,Z2630,Z4082⟩,⟨⟨Z641,(R (R Z5827 u63 63) u127 127),Z641,Z641⟩,(R Z1817 u107 107),(R u57 Z2941 57),Z4745⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5069 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z897,Z6875,Z897,Z897⟩,Z2024,Z3506⟩,⟨⟨(R u71 Z331 71),(R (R Z5302 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1163 71),(R Z7359 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u62 (R u48 Z2364 48) 62),Z3782⟩,⟨⟨Z520,(R Z5696 u124 124),Z520,Z520⟩,⟨Z1555,(R Z7753 u28 28),Z1555,Z1555⟩,(R u52 Z2669 52),(R Z4176 u84 84)⟩,⟨⟨Z679,(R Z6063 u28 28),Z679,Z679⟩,(R (R Z1865 u98 98) u116 116),(R u57 Z3022 57),(R (R (R Z4837 u63 63) u96 96) u127 127)⟩⟩,⟨⟨⟨Z180,(R (R (R Z5137 u63 63) u84 84) u127 127),Z180,Z180⟩,⟨Z961,(R Z7009 u98 98),Z961,Z961⟩,(R u121 Z2115 121),Z3596⟩,⟨⟨(R u71 Z363 71),(R Z5473 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z7491 u28 28),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,(R (R u48 (R Z2479 u44 44) 48) u64 64),Z3859⟩,⟨⟨Z576,Z5739,Z576,Z576⟩,⟨(R u1 Z1663 1),(R Z7802 u98 98),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2744,(R (R Z4510 u63 63) u127 127)⟩,⟨⟨(R u7 Z720 7),(R Z6760 u44 44),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1903,Z3326,(R (R Z4908 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5001 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u48 Z777 48),Z6813,(R u48 Z777 48),(R u48 Z777 48)⟩,Z1949,Z3386⟩,⟨⟨Z272,(R (R (R Z5189 u63 63) u84 84) u127 127),Z272,Z272⟩,⟨Z1046,(R Z7190 u85 85),Z1046,Z1046⟩,(R Z2212 u44 44),Z3663⟩,⟨⟨(R u65 Z428 65),(R (R Z5580 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1374,(R (R Z7643 u28 28) u85 85),Z1374,Z1374⟩,(R u52 Z2572 52),Z4010⟩,⟨⟨Z599,(R (R (R Z5788 u63 63) u124 124) u127 127),Z599,Z599⟩,Z1770,(R u120 Z2857 120),(R (R Z4691 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5032,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z840 65),(R Z6845 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u7 Z1996 7),Z3449⟩,⟨⟨(R u71 Z318 71),(R (R Z5267 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1129,(R Z7254 u28 28),Z1129,Z1129⟩,Z2336,Z3722⟩,⟨⟨Z484,(R (R (R Z5642 u63 63) u96 96) u127 127),Z484,Z484⟩,⟨Z1447,(R Z7736 u28 28),Z1447,Z1447⟩,Z2655,Z4104⟩,⟨⟨Z649,(R (R (R Z5837 u63 63) u124 124) u127 127),Z649,Z649⟩,Z1822,(R u57 Z2947 57),(R (R Z4755 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5097 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z913 u84 84),Z6895,(R Z913 u84 84),(R Z913 u84 84)⟩,(R Z2053 u56 56),Z3525⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5312 u63 63) u124 124) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1175 71),(R (R Z7424 u28 28) u85 85),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2401,Z3817⟩,⟨⟨Z540,(R (R Z5704 u63 63) u127 127),Z540,Z540⟩,⟨Z1590,(R (R Z7759 u28 28) u44 44),Z1590,Z1590⟩,(R u52 Z2676 52),(R (R (R Z4188 u63 63) u84 84) u127 127)⟩,⟨⟨(R Z700 u110 110),(R Z6411 u28 28),(R Z700 u110 110),(R Z700 u110 110)⟩,(R Z1869 u116 116),(R (R (R Z3069 u107 107) u124 124) u127 127),(R Z4857 u124 124)⟩⟩,⟨⟨⟨Z189,(R (R (R Z5147 u63 63) u84 84) u127 127),Z189,Z189⟩,⟨(R Z968 u84 84),Z7062,(R Z968 u84 84),(R Z968 u84 84)⟩,(R u121 Z2128 121),Z3615⟩,⟨⟨(R u71 Z367 71),(R Z5486 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1277 121),(R (R Z7568 u28 28) u85 85),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u57 Z2512 57),Z3864⟩,⟨⟨Z581,(R Z5748 u124 124),Z581,Z581⟩,⟨(R u1 Z1672 1),(R Z7823 u44 44),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z2769 u85 85) u118 118) u125 125),Z4560⟩,⟨⟨(R u71 Z733 71),(R Z6783 u28 28),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1919,Z3337,(R (R Z4919 u84 84) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4958,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z745 71),Z6788,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1924,Z3357⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5159 u84 84) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z976,Z7076,Z976,Z976⟩,(R Z2161 u58 58),Z3632⟩,⟨⟨Z387,(R Z5504 u124 124),Z387,Z387⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z7591 u28 28),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,(R u121 Z2538 121),Z3875⟩,⟨⟨Z587,(R (R Z5759 u107 107) u124 124),Z587,Z587⟩,⟨(R u65 Z1704 65),(R Z7843 u44 44),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u62 Z2789 62),(R Z4600 u107 107)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5011 u63 63) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z805 u96 96),(R Z6829 u28 28),(R Z805 u96 96),(R Z805 u96 96)⟩,(R (R (R Z1975 u98 98) u110 110) u118 118),Z3424⟩,⟨⟨Z289,Z5218,Z289,Z289⟩,⟨Z1086,Z7201,Z1086,Z1086⟩,(R (R (R Z2293 u107 107) u112 112) u124 124),Z3677⟩,⟨⟨(R u26 Z450 26),(R (R (R Z5597 u63 63) u96 96) u127 127),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1384,(R Z7688 u28 28),Z1384,Z1384⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),Z4036⟩,⟨⟨Z623,(R (R (R Z5806 u63 63) u107 107) u127 127),Z623,Z623⟩,Z1791,(R u128 (R u120 Z2913 120) 128),(R (R Z4708 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5046 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z859 u85 85),(R Z6858 u98 98),(R Z859 u85 85),(R Z859 u85 85)⟩,(R u71 Z2013 71),Z3470⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1141 7),(R Z7287 u44 44),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2347 u125 125),Z3756⟩,⟨⟨(R Z491 u90 90),(R (R Z5662 u63 63) u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R Z1495 u85 85) u94 94) u125 125),(R (R Z7742 u28 28) u98 98),(R (R (R Z1495 u85 85) u94 94) u125 125),(R (R (R Z1495 u85 85) u94 94) u125 125)⟩,(R Z2660 u116 116),(R Z4148 u84 84)⟩,⟨⟨Z654,(R (R Z5859 u63 63) u127 127),Z654,Z654⟩,Z1831,(R u121 Z2961 121),Z4778⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z5118 u84 84) u96 96) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z938,(R Z6934 u85 85),Z938,Z938⟩,(R u120 Z2072 120),Z3564⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5442 u63 63) u96 96) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1205 u56 56),(R Z7461 u98 98),(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R (R (R Z2450 u107 107) u112 112) u127 127),Z3830⟩,⟨⟨Z546,(R Z5715 u124 124),Z546,Z546⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z7773 u98 98),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,(R (R u52 Z2689 52) u56 56),(R Z4422 u96 96)⟩,⟨⟨Z705,(R Z6740 u98 98),Z705,Z705⟩,Z1893,(R u62 Z3181 62),(R (R (R Z4875 u63 63) u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4978 u63 63) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z751 71),(R Z6796 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1931,Z3375⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5178 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u52 Z983 52),(R Z7128 u28 28),(R u52 Z983 52),(R u52 Z983 52)⟩,(R (R Z2185 u110 110) u122 122),Z3642⟩,⟨⟨(R u1 Z402 1),(R (R Z5541 u63 63) u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1341,(R Z7596 u28 28),Z1341,Z1341⟩,(R u121 Z2547 121),Z3879⟩,⟨⟨Z591,(R (R Z5767 u63 63) u127 127),Z591,Z591⟩,Z1726,Z2825,Z4628⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5017,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z809 u96 96) u112 112),Z6833,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,(R u7 Z1984 7),Z3430⟩,⟨⟨Z293,(R (R (R Z5246 u63 63) u96 96) u127 127),Z293,Z293⟩,⟨Z1095,(R Z7231 u85 85),Z1095,Z1095⟩,Z2310,Z3696⟩,⟨⟨Z462,(R Z5613 u96 96),Z462,Z462⟩,⟨Z1391,(R (R Z7708 u44 44) u98 98),Z1391,Z1391⟩,(R u52 Z2619 52),Z4074⟩,⟨⟨Z631,(R (R (R Z5813 u63 63) u107 107) u127 127),Z631,Z631⟩,Z1814,(R u57 Z2938 57),(R (R (R Z4731 u63 63) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5058 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u26 Z879 26),(R Z6865 u44 44),(R u26 Z879 26),(R u26 Z879 26)⟩,(R u71 Z2021 71),Z3498⟩,⟨⟨(R u71 Z328 71),(R (R Z5291 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1148 7),(R Z7322 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u62 Z2358 62),Z3763⟩,⟨⟨Z514,(R (R (R Z5679 u63 63) u107 107) u127 127),Z514,Z514⟩,⟨(R (R Z1499 u85 85) u125 125),(R (R Z7747 u28 28) u98 98),(R (R Z1499 u85 85) u125 125),(R (R Z1499 u85 85) u125 125)⟩,(R Z2664 u116 116),(R Z4168 u84 84)⟩,⟨⟨(R Z676 u30 30),(R (R (R Z5871 u63 63) u124 124) u127 127),(R Z676 u30 30),(R Z676 u30 30)⟩,Z1851,Z3018,(R (R Z4825 u63 63) u127 127)⟩⟩,⟨⟨⟨Z163,(R Z5132 u84 84),Z163,Z163⟩,⟨Z954,(R (R Z6993 u28 28) u98 98),Z954,Z954⟩,(R u57 Z2086 57),Z3572⟩,⟨⟨(R u7 Z344 7),Z5460,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1235,(R Z7483 u44 44),Z1235,Z1235⟩,(R u48 Z2469 48),Z3840⟩,⟨⟨Z557,Z5728,Z557,Z557⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z7798 u98 98),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,Z2729,(R (R (R Z4466 u63 63) u96 96) u127 127)⟩,⟨⟨(R u7 Z714 7),Z6745,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1899,Z3318,(R (R (R Z4903 u63 63) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4989 u96 96) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u48 Z771 48),(R Z6810 u98 98),(R u48 Z771 48),(R u48 Z771 48)⟩,Z1937,Z3382⟩,⟨⟨Z269,(R (R Z5185 u84 84) u124 124),Z269,Z269⟩,⟨Z1032,Z7155,Z1032,Z1032⟩,Z2204,Z3649⟩,⟨⟨(R u65 Z422 65),Z5562,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1368,Z7615,Z1368,Z1368⟩,Z2560,Z3974⟩,⟨⟨Z595,(R (R Z5782 u63 63) u127 127),Z595,Z595⟩,Z1736,(R u120 Z2852 120),Z4680⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5027 u107 107) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z817 1),(R Z6841 u28 28),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u7 Z1992 7),Z3445⟩,⟨⟨Z298,Z5262,Z298,Z298⟩,⟨(R (R (R Z1126 u85 85) u94 94) u118 118),(R Z7248 u28 28),(R (R (R Z1126 u85 85) u94 94) u118 118),(R (R (R Z1126 u85 85) u94 94) u118 118)⟩,Z2320,Z3713⟩,⟨⟨Z477,(R (R (R (R Z5624 u63 63) u96 96) u107 107) u127 127),Z477,Z477⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R Z7733 u28 28) u98 98),(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,Z2632,Z4084⟩,⟨⟨Z644,(R (R Z5831 u63 63) u127 127),Z644,Z644⟩,Z1818,(R u57 Z2943 57),Z4746⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z5071 u84 84) u124 124),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z909,(R Z6878 u44 44),Z909,Z909⟩,Z2030,Z3519⟩,⟨⟨(R u71 Z332 71),(R (R Z5306 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),(R Z7401 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u62 Z2365 62),Z3800⟩,⟨⟨Z522,(R (R Z5697 u63 63) u127 127),Z522,Z522⟩,⟨Z1556,(R Z7754 u28 28),Z1556,Z1556⟩,(R u52 Z2670 52),(R (R Z4182 u84 84) u124 124)⟩,⟨⟨Z680,Z6111,Z680,Z680⟩,(R Z1866 u98 98),(R u57 Z3032 57),Z4849⟩⟩,⟨⟨⟨Z182,(R Z5138 u84 84),Z182,Z182⟩,⟨(R Z964 u84 84),(R Z7043 u28 28),(R Z964 u84 84),(R Z964 u84 84)⟩,(R u121 Z2117 121),Z3608⟩,⟨⟨(R u71 Z364 71),(R Z5475 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1248 57),(R Z7512 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R u48 (R Z2480 u44 44) 48) u64 64),Z3860⟩,⟨⟨Z578,(R Z5741 u124 124),Z578,Z578⟩,⟨(R u1 Z1666 1),(R (R Z7808 u44 44) u98 98),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2757,(R (R Z4512 u63 63) u127 127)⟩,⟨⟨(R u7 Z722 7),Z6761,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1905,Z3328,(R Z4910 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5002,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u48 Z778 48),Z6815,(R u48 Z778 48),(R u48 Z778 48)⟩,Z1954,Z3388⟩,⟨⟨Z285,(R (R (R (R Z5192 u63 63) u84 84) u124 124) u127 127),Z285,Z285⟩,⟨Z1076,(R Z7192 u28 28),Z1076,Z1076⟩,(R Z2213 u44 44),Z3665⟩,⟨⟨(R u65 Z430 65),(R (R Z5583 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1376,(R (R (R Z7648 u28 28) u44 44) u85 85),Z1376,Z1376⟩,(R u52 Z2573 52),Z4012⟩,⟨⟨Z609,(R (R Z5794 u107 107) u124 124),Z609,Z609⟩,Z1773,(R u120 Z2858 120),(R (R Z4692 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5034 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z845 65),(R Z6848 u98 98),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u7 Z1997 7),Z3452⟩,⟨⟨(R u71 Z319 71),Z5271,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1132 7),Z7262,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2342 u110 110) u125 125),Z3733⟩,⟨⟨(R Z487 u90 90),(R (R (R Z5646 u63 63) u96 96) u127 127),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1461,(R (R Z7737 u28 28) u44 44),Z1461,Z1461⟩,Z2656,Z4108⟩,⟨⟨Z650,Z5853,Z650,Z650⟩,(R u52 Z1824 52),(R (R u57 Z2948 57) u58 58),(R Z4756 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5098 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z6897 u44 44),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u120 Z2059 120),Z3531⟩,⟨⟨(R u7 Z336 7),Z5425,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1182,(R Z7434 u28 28),Z1182,Z1182⟩,(R u48 Z2402 48),Z3820⟩,⟨⟨(R Z541 u107 107),(R (R (R Z5707 u63 63) u124 124) u127 127),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1591,(R (R Z7763 u28 28) u44 44),Z1591,Z1591⟩,(R u52 Z2680 52),(R Z4318 u96 96)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z6555 u28 28) u44 44),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,(R (R Z1870 u98 98) u116 116),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z4863⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5149 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z969,(R Z7064 u44 44),Z969,Z969⟩,(R Z2131 u107 107),Z3616⟩,⟨⟨(R u71 Z368 71),(R (R Z5487 u63 63) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1279 121),(R Z7578 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u57 Z2516 57),Z3866⟩,⟨⟨Z582,(R (R Z5749 u63 63) u127 127),Z582,Z582⟩,⟨(R u65 Z1698 65),Z7824,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R (R Z2770 u85 85) u118 118) u125 125),Z4568⟩,⟨⟨(R u71 Z736 71),Z6784,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1920,Z3351,(R (R (R Z4920 u63 63) u84 84) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4960,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z746 71),(R Z6789 u44 44),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1925,Z3359⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5160 u84 84) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u52 Z977 52),(R Z7078 u44 44),(R u52 Z977 52),(R u52 Z977 52)⟩,(R (R Z2162 u44 44) u58 58),Z3633⟩,⟨⟨(R u1 Z389 1),(R (R Z5505 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z7592 u28 28),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,(R u121 Z2541 121),Z3876⟩,⟨⟨Z588,(R (R (R Z5760 u63 63) u107 107) u127 127),Z588,Z588⟩,⟨(R Z1706 u98 98),(R Z7850 u44 44),(R Z1706 u98 98),(R Z1706 u98 98)⟩,(R u62 Z2790 62),(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5013,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z806 u112 112),Z6830,(R Z806 u112 112),(R Z806 u112 112)⟩,(R (R (R Z1976 u98 98) u110 110) u118 118),Z3425⟩,⟨⟨Z290,(R Z5220 u124 124),Z290,Z290⟩,⟨Z1088,(R Z7205 u28 28),Z1088,Z1088⟩,(R (R Z2294 u112 112) u124 124),Z3689⟩,⟨⟨(R u26 Z452 26),(R Z5602 u96 96),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨Z1388,(R (R Z7689 u28 28) u98 98),Z1388,Z1388⟩,(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R Z4046 u63 63) u127 127)⟩,⟨⟨Z626,(R (R Z5809 u107 107) u124 124),Z626,Z626⟩,Z1794,(R u120 Z2914 120),(R (R Z4720 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5050 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z864,(R (R Z6859 u44 44) u98 98),Z864,Z864⟩,(R u71 Z2016 71),Z3471⟩,⟨⟨(R u71 Z325 71),Z5286,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1143 7),(R Z7289 u44 44),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u62 (R u48 Z2351 48) 62),Z3759⟩,⟨⟨(R Z492 u90 90),Z5667,(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z7743 u28 28) u98 98),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R Z2661 u116 116),(R Z4152 u84 84)⟩,⟨⟨Z657,(R (R (R Z5862 u63 63) u124 124) u127 127),Z657,Z657⟩,(R u52 Z1834 52),(R u121 Z2962 121),(R Z4811 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5121 u84 84) u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z940,Z6940,Z940,Z940⟩,(R u120 Z2075 120),Z3566⟩,⟨⟨(R u7 Z341 7),Z5446,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u120 Z1212 120),(R (R Z7464 u44 44) u98 98),(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R (R Z2451 u112 112) u127 127),Z3833⟩,⟨⟨Z547,(R (R Z5716 u63 63) u127 127),Z547,Z547⟩,⟨Z1614,(R Z7791 u44 44),Z1614,Z1614⟩,(R (R u52 Z2692 52) u56 56),(R Z4430 u96 96)⟩,⟨⟨(R u7 Z707 7),Z6741,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1894,(R u62 Z3191 62),(R Z4881 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4980 u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z754,Z6807,Z754,Z754⟩,Z1934,Z3376⟩,⟨⟨Z247,(R Z5179 u84 84),Z247,Z247⟩,⟨(R u52 Z986 52),(R (R Z7129 u28 28) u98 98),(R u52 Z986 52),(R u52 Z986 52)⟩,(R (R Z2186 u98 98) u122 122),Z3644⟩,⟨⟨(R u65 Z415 65),(R (R Z5550 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1353,Z7602,Z1353,Z1353⟩,(R u121 Z2548 121),Z3881⟩,⟨⟨Z592,Z5775,Z592,Z592⟩,Z1729,Z2838,Z4636⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5019 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z810 u96 96) u112 112),Z6834,(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,(R u7 Z1986 7),Z3437⟩,⟨⟨Z294,(R (R Z5257 u63 63) u127 127),Z294,Z294⟩,⟨(R Z1102 u30 30),(R Z7232 u85 85),(R Z1102 u30 30),(R Z1102 u30 30)⟩,Z2313,Z3707⟩,⟨⟨Z467,(R (R (R Z5616 u63 63) u96 96) u127 127),Z467,Z467⟩,⟨Z1392,(R Z7714 u44 44),Z1392,Z1392⟩,(R u52 Z2620 52),Z4076⟩,⟨⟨Z632,(R (R (R (R Z5816 u63 63) u107 107) u124 124) u127 127),Z632,Z632⟩,(R Z1815 u107 107),(R u57 Z2939 57),(R (R (R Z4732 u63 63) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5060 u84 84) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u26 Z882 26),Z6866,(R u26 Z882 26),(R u26 Z882 26)⟩,(R u71 Z2022 71),Z3501⟩,⟨⟨(R u71 Z329 71),Z5299,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1149 7),(R Z7353 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u62 (R u48 Z2360 48) 62),Z3778⟩,⟨⟨Z515,(R (R Z5686 u63 63) u127 127),Z515,Z515⟩,⟨Z1553,(R (R Z7750 u28 28) u44 44),Z1553,Z1553⟩,Z2665,(R Z4170 u84 84)⟩,⟨⟨(R Z677 u30 30),Z5971,(R Z677 u30 30),(R Z677 u30 30)⟩,Z1853,(R u57 Z3020 57),(R Z4832 u96 96)⟩⟩,⟨⟨⟨Z164,(R Z5133 u84 84),Z164,Z164⟩,⟨Z956,(R Z6995 u28 28),Z956,Z956⟩,(R u57 Z2089 57),Z3589⟩,⟨⟨(R u71 Z361 71),(R (R Z5463 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z7485 u44 44),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,(R (R u48 (R Z2475 u44 44) 48) u64 64),Z3854⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z5731 u63 63) u127 127),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z7799 u44 44) u98 98),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2735,Z4484⟩,⟨⟨(R u7 Z716 7),(R Z6754 u28 28),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1900,Z3319,(R Z4904 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4990 u63 63) u96 96) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u48 Z774 48),Z6811,(R u48 Z774 48),(R u48 Z774 48)⟩,Z1940,Z3384⟩,⟨⟨Z270,(R (R (R Z5186 u63 63) u84 84) u127 127),Z270,Z270⟩,⟨Z1038,(R Z7163 u44 44),Z1038,Z1038⟩,Z2207,Z3651⟩,⟨⟨(R u65 Z424 65),(R (R Z5565 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1369,Z7622,Z1369,Z1369⟩,(R u52 Z2561 52),Z3976⟩,⟨⟨Z597,(R Z5784 u124 124),Z597,Z597⟩,Z1738,(R u120 Z2854 120),(R Z4686 u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z819 1),(R Z6843 u28 28),(R u1 Z819 1),(R u1 Z819 1)⟩,(R u7 Z1993 7),Z3446⟩,⟨⟨(R u7 Z304 7),Z5264,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R Z1127 u85 85) u94 94) u118 118),(R (R Z7249 u28 28) u98 98),(R (R (R Z1127 u85 85) u94 94) u118 118),(R (R (R Z1127 u85 85) u94 94) u118 118)⟩,Z2332,Z3715⟩,⟨⟨Z479,(R (R (R Z5631 u63 63) u96 96) u127 127),Z479,Z479⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R Z7734 u28 28),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,Z2651,Z4092⟩,⟨⟨Z646,(R Z5833 u124 124),Z646,Z646⟩,Z1819,(R u57 Z2944 57),(R Z4749 u124 124)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5072 u63 63) u84 84) u127 127),Z88,Z88⟩,⟨(R (R Z911 u84 84) u90 90),Z6886,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u48 Z2032 48),Z3521⟩,⟨⟨(R u71 Z333 71),(R Z5308 u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1172 71),(R Z7413 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u62 Z2367 62),Z3801⟩,⟨⟨Z525,(R Z5700 u124 124),Z525,Z525⟩,⟨Z1558,(R (R Z7755 u28 28) u44 44),Z1558,Z1558⟩,(R u52 Z2674 52),(R (R (R Z4186 u63 63) u84 84) u127 127)⟩,⟨⟨Z683,Z6151,Z683,Z683⟩,(R (R Z1867 u98 98) u116 116),(R u57 Z3034 57),(R Z4850 u107 107)⟩⟩,⟨⟨⟨Z185,(R Z5142 u84 84),Z185,Z185⟩,⟨(R Z966 u84 84),(R Z7049 u44 44),(R Z966 u84 84),(R Z966 u84 84)⟩,(R u121 Z2119 121),Z3610⟩,⟨⟨(R u71 Z365 71),(R (R (R Z5480 u63 63) u107 107) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1274 121),(R Z7522 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2507,Z3861⟩,⟨⟨Z579,(R (R Z5742 u63 63) u127 127),Z579,Z579⟩,⟨(R u1 Z1668 1),(R (R Z7812 u44 44) u98 98),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R (R Z2766 u118 118) u125 125),Z4524⟩,⟨⟨(R u7 Z723 7),Z6780,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1911,Z3331,(R Z4911 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5004,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z779,(R Z6818 u85 85),Z779,Z779⟩,(R (R (R Z1971 u98 98) u110 110) u118 118),Z3390⟩,⟨⟨Z286,Z5211,Z286,Z286⟩,⟨Z1077,Z7195,Z1077,Z1077⟩,Z2283,Z3668⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5586 u63 63) u124 124) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1378,(R (R Z7649 u28 28) u85 85),Z1378,Z1378⟩,(R u52 Z2576 52),Z4020⟩,⟨⟨Z615,(R (R (R Z5795 u63 63) u107 107) u127 127),Z615,Z615⟩,Z1787,Z2863,(R Z4702 u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5035 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z847 65),Z6853,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u71 Z2007 71),Z3454⟩,⟨⟨(R u71 Z320 71),Z5273,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1135 7),(R Z7265 u98 98),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2344 u110 110) u125 125),Z3735⟩,⟨⟨Z488,(R (R (R Z5649 u63 63) u96 96) u127 127),Z488,Z488⟩,⟨(R Z1469 u30 30),(R Z7738 u28 28),(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2657,(R Z4114 u124 124)⟩,⟨⟨Z651,(R Z5855 u124 124),Z651,Z651⟩,Z1825,(R u121 Z2955 121),(R Z4760 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z915 u90 90),(R Z6920 u85 85),(R Z915 u90 90),(R Z915 u90 90)⟩,(R u120 Z2062 120),Z3545⟩,⟨⟨(R u7 Z337 7),(R Z5429 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1187,(R Z7444 u28 28),Z1187,Z1187⟩,Z2412,Z3823⟩,⟨⟨(R Z543 u107 107),Z5711,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R (R Z1601 u96 96) u127 127),(R (R Z7765 u28 28) u44 44),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,(R u52 Z2681 52),(R (R Z4366 u63 63) u127 127)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z6723 u98 98),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,Z1871,(R u62 (R u57 Z3129 57) 62),(R Z4870 u107 107)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z5152 u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z971,Z7068,Z971,Z971⟩,Z2136,Z3618⟩,⟨⟨(R u71 Z369 71),Z5495,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1280 121),(R Z7588 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u57 Z2518 57),Z3868⟩,⟨⟨Z584,(R (R (R Z5752 u63 63) u124 124) u127 127),Z584,Z584⟩,⟨(R u65 Z1700 65),(R Z7827 u44 44),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u62 Z2777 62),Z4572⟩,⟨⟨(R u71 Z739 71),(R Z6785 u98 98),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1921,Z3352,Z4931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4964 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z748 71),Z6793,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1928,Z3372⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u52 Z980 52),(R Z7085 u28 28),(R u52 Z980 52),(R u52 Z980 52)⟩,Z2166,Z3635⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5508 u63 63) u124 124) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z7593 u28 28) u44 44),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,(R u121 Z2542 121),Z3877⟩,⟨⟨Z589,Z5762,Z589,Z589⟩,Z1723,(R u62 Z2792 62),(R (R (R Z4618 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5015,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z807 u96 96) u112 112),(R Z6831 u98 98),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,Z1977,Z3427⟩,⟨⟨Z291,(R Z5241 u96 96),Z291,Z291⟩,⟨Z1089,(R Z7217 u28 28),Z1089,Z1089⟩,Z2295,Z3690⟩,⟨⟨(R u26 Z456 26),(R (R Z5606 u96 96) u124 124),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1389,(R (R Z7693 u28 28) u44 44),Z1389,Z1389⟩,(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122),(R Z4052 u84 84)⟩,⟨⟨Z628,(R (R (R Z5810 u63 63) u107 107) u127 127),Z628,Z628⟩,Z1797,(R u128 (R u120 Z2924 120) 128),(R (R (R Z4729 u63 63) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5053 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u26 Z869 26),(R Z6860 u98 98),(R u26 Z869 26),(R u26 Z869 26)⟩,(R u71 Z2018 71),Z3472⟩,⟨⟨(R u71 Z326 71),Z5288,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1145 7),(R Z7295 u85 85),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u62 Z2354 62),Z3760⟩,⟨⟨Z493,(R Z5670 u124 124),Z493,Z493⟩,⟨(R (R (R Z1497 u85 85) u94 94) u125 125),(R (R (R Z7744 u28 28) u44 44) u98 98),(R (R (R Z1497 u85 85) u94 94) u125 125),(R (R (R Z1497 u85 85) u94 94) u125 125)⟩,(R Z2662 u116 116),(R Z4160 u84 84)⟩,⟨⟨Z663,(R (R Z5865 u63 63) u127 127),Z663,Z663⟩,(R u52 Z1837 52),(R u121 Z2963 121),(R (R Z4812 u63 63) u127 127)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5125 u84 84) u96 96) u124 124),Z141,Z141⟩,⟨Z942,(R Z6961 u28 28),Z942,Z942⟩,(R Z2078 u112 112),Z3569⟩,⟨⟨(R u7 Z342 7),(R Z5452 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u120 Z1224 120),(R Z7470 u44 44),(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R (R (R Z2452 u107 107) u112 112) u127 127),Z3835⟩,⟨⟨Z548,(R (R (R Z5724 u63 63) u107 107) u127 127),Z548,Z548⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7793 u44 44),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2719,(R Z4446 u96 96)⟩,⟨⟨(R u7 Z710 7),Z6743,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1897,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R Z4882 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4983 u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z758,(R Z6808 u28 28),Z758,Z758⟩,Z1935,Z3378⟩,⟨⟨Z267,(R (R Z5181 u84 84) u124 124),Z267,Z267⟩,⟨(R u52 Z989 52),(R (R Z7133 u28 28) u44 44),(R u52 Z989 52),(R u52 Z989 52)⟩,(R (R (R Z2187 u98 98) u110 110) u122 122),Z3645⟩,⟨⟨(R u65 Z418 65),(R Z5551 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1358,(R Z7605 u98 98),Z1358,Z1358⟩,(R u121 Z2550 121),Z3899⟩,⟨⟨Z593,(R Z5777 u124 124),Z593,Z593⟩,Z1734,(R Z2848 u56 56),(R (R Z4646 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5020 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z811,(R Z6839 u28 28),Z811,Z811⟩,(R u7 Z1987 7),Z3441⟩,⟨⟨Z295,Z5258,Z295,Z295⟩,⟨Z1114,Z7242,Z1114,Z1114⟩,Z2316,Z3708⟩,⟨⟨Z470,(R (R Z5619 u96 96) u107 107),Z470,Z470⟩,⟨Z1393,(R Z7727 u44 44),Z1393,Z1393⟩,(R u52 Z2623 52),Z4080⟩,⟨⟨Z635,(R Z5826 u124 124),Z635,Z635⟩,(R Z1816 u107 107),(R u57 Z2940 57),(R Z4733 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5067 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z887,(R Z6874 u44 44),Z887,Z887⟩,(R u71 Z2023 71),Z3505⟩,⟨⟨(R u71 Z330 71),(R Z5301 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),(R (R Z7358 u28 28) u44 44),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u62 (R u48 Z2362 48) 62),Z3780⟩,⟨⟨Z519,Z5693,Z519,Z519⟩,⟨Z1554,(R Z7751 u28 28),Z1554,Z1554⟩,(R u52 Z2668 52),(R Z4172 u84 84)⟩,⟨⟨(R Z678 u30 30),Z6043,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1862,(R u57 Z3021 57),(R (R Z4836 u96 96) u124 124)⟩⟩,⟨⟨⟨Z165,(R (R Z5136 u84 84) u124 124),Z165,Z165⟩,⟨Z958,(R Z6996 u28 28),Z958,Z958⟩,(R u57 Z2095 57),Z3591⟩,⟨⟨(R u71 Z362 71),Z5469,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z7490,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,(R (R u48 (R Z2477 u44 44) 48) u64 64),Z3858⟩,⟨⟨Z574,Z5738,Z574,Z574⟩,⟨Z1659,(R Z7800 u98 98),Z1659,Z1659⟩,Z2740,(R Z4506 u124 124)⟩,⟨⟨(R u7 Z719 7),(R Z6756 u98 98),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1902,Z3321,(R Z4906 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5000 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u48 Z776 48),Z6812,(R u48 Z776 48),(R u48 Z776 48)⟩,Z1948,Z3385⟩,⟨⟨Z271,(R (R Z5188 u84 84) u124 124),Z271,Z271⟩,⟨Z1044,(R Z7167 u44 44),Z1044,Z1044⟩,(R Z2210 u44 44),Z3661⟩,⟨⟨(R u65 Z427 65),(R (R Z5576 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1372,Z7631,Z1372,Z1372⟩,(R u52 Z2563 52),Z4008⟩,⟨⟨Z598,(R (R Z5785 u63 63) u127 127),Z598,Z598⟩,Z1765,(R u120 Z2855 120),(R (R Z4690 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5030,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z823 1),(R (R Z6844 u28 28) u44 44),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u7 Z1995 7),Z3447⟩,⟨⟨(R u7 Z317 7),(R Z5266 u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z7253 u28 28) u44 44),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,Z2334,Z3716⟩,⟨⟨Z481,(R (R Z5641 u96 96) u124 124),Z481,Z481⟩,⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R Z7735 u28 28),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124)⟩,Z2652,Z4100⟩,⟨⟨Z647,(R (R Z5834 u63 63) u127 127),Z647,Z647⟩,(R u52 Z1821 52),(R u57 Z2946 57),(R (R Z4750 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5088 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z6889 u85 85),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u48 Z2041 48),Z3524⟩,⟨⟨Z334,(R (R Z5309 u63 63) u127 127),Z334,Z334⟩,⟨(R u71 Z1174 71),Z7420,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u62 Z2368 62),Z3806⟩,⟨⟨Z531,(R (R Z5701 u63 63) u127 127),Z531,Z531⟩,⟨(R Z1579 u63 63),(R Z7756 u28 28),(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u52 Z2675 52),(R (R (R Z4187 u63 63) u84 84) u127 127)⟩,⟨⟨Z689,Z6159,Z689,Z689⟩,(R (R Z1868 u98 98) u116 116),(R u121 Z3059 121),Z4854⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z5143 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z967 u84 84),(R Z7056 u85 85),(R Z967 u84 84),(R Z967 u84 84)⟩,(R u121 Z2126 121),Z3613⟩,⟨⟨(R u71 Z366 71),Z5484,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1276 121),(R (R Z7527 u28 28) u44 44),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u57 Z2509 57),Z3863⟩,⟨⟨Z580,(R (R Z5746 u63 63) u127 127),Z580,Z580⟩,⟨(R u1 Z1669 1),Z7822,(R u1 Z1669 1),(R u1 Z1669 1)⟩,(R (R (R Z2767 u85 85) u118 118) u125 125),(R (R Z4552 u63 63) u127 127)⟩,⟨⟨(R u7 Z725 7),(R Z6781 u85 85),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1914,Z3333,(R Z4915 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5006,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z785,(R Z6823 u85 85),Z785,Z785⟩,(R (R Z1973 u98 98) u118 118),Z3415⟩,⟨⟨Z287,(R Z5213 u107 107),Z287,Z287⟩,⟨Z1079,Z7196,Z1079,Z1079⟩,(R (R (R Z2289 u107 107) u112 112) u124 124),Z3670⟩,⟨⟨Z436,(R Z5592 u96 96),Z436,Z436⟩,⟨Z1379,(R (R Z7674 u44 44) u85 85),Z1379,Z1379⟩,(R Z2585 u58 58),Z4028⟩,⟨⟨Z620,(R Z5802 u107 107),Z620,Z620⟩,Z1788,(R Z2877 u127 127),(R (R Z4706 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5043,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z851 65),(R Z6856 u98 98),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u71 Z2010 71),Z3456⟩,⟨⟨(R u71 Z321 71),(R (R Z5276 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1137 7),(R Z7266 u98 98),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2345 u110 110) u125 125),Z3737⟩,⟨⟨(R Z489 u90 90),(R (R (R (R Z5652 u63 63) u96 96) u124 124) u127 127),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R Z1472 u30 30),(R Z7740 u28 28),(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2658,(R (R Z4118 u63 63) u127 127)⟩,⟨⟨Z652,(R (R Z5856 u63 63) u127 127),Z652,Z652⟩,(R u52 Z1828 52),(R u121 Z2956 121),(R (R Z4766 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5113 u84 84) u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z916 u84 84) u90 90),Z6926,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u120 Z2068 120),Z3546⟩,⟨⟨(R u7 Z338 7),(R Z5437 u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1193,(R (R Z7449 u28 28) u44 44),Z1193,Z1193⟩,(R (R (R Z2448 u107 107) u112 112) u127 127),Z3824⟩,⟨⟨(R Z544 u107 107),Z5712,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z7767 u28 28),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,(R u52 Z2682 52),Z4404⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z6733,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,Z1873,(R u62 (R u57 Z3130 57) 62),(R Z4871 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5153 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z973,(R Z7070 u85 85),Z973,Z973⟩,(R (R Z2157 u44 44) u58 58),Z3619⟩,⟨⟨(R u71 Z370 71),(R (R Z5498 u63 63) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1282 u90 90),(R (R Z7589 u28 28) u98 98),(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u57 Z2522 57),Z3873⟩,⟨⟨Z585,(R Z5755 u107 107),Z585,Z585⟩,⟨(R u65 Z1701 65),(R Z7829 u44 44),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u62 Z2780 62),(R (R Z4586 u63 63) u127 127)⟩,⟨⟨(R u71 Z740 71),Z6786,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1922,Z3353,(R Z4935 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22524 ok22524)
