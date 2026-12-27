import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s30283 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3416479) (lf 90117) (lf 90117)) (node (lf 55528894275589) (lf 139649520484396) (lf 55528894275589) (lf 55528894275589)) (node (lf 110514274869385) (lf 9150539933640156676168) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906480301) (lf 134703328460868) (lf 15906480301) (lf 15906480301))) (node (node (lf 900803498022609030) (lf 17046683659) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1433647) (lf 125359358771296) (lf 1433647) (lf 1433647)) (node (lf 1679561) (lf 1117018059967381604) (lf 1679561) (lf 1679561)) (node (lf 1007675) (lf 108860778528776) (lf 1007675) (lf 1007675))) (node (node (lf 1450129) (lf 1035944471588290644) (lf 1450129) (lf 1450129)) (node (lf 136352328261784) (lf 7527109346167288709164) (lf 136352328261784) (lf 136352328261784)) (node (lf 122610379350171) (lf 134700107235348) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260685) (lf 104459510726678) (lf 3260685) (lf 3260685))) (node (node (lf 1302559) (lf 837753097467363352) (lf 1302559) (lf 1302559)) (node (lf 9445602264933595480224) (lf 1026940568519524404) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1859683) (lf 134702523777060) (lf 1859683) (lf 1859683)) (node (lf 3547567) (lf 999890383050309670) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335431) (lf 83571943833624) (lf 1335431) (lf 1335431)) (node (lf 15503515811) (lf 116560715481146) (lf 15503515811) (lf 15503515811)) (node (lf 120410416455883) (lf 1117002666804592712) (lf 120410416455883) (lf 120410416455883)) (node (lf 2105583) (lf 16443326538) (lf 2105583) (lf 2105583))) (node (node (lf 112711552835717) (lf 837764098019508268) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819226795) (lf 918828887084204072) (lf 12819226795) (lf 12819226795)) (node (lf 1728707) (lf 1130496974085505032) (lf 1728707) (lf 1728707)) (node (lf 2007261) (lf 792710506137124876) (lf 2007261) (lf 2007261))) (node (node (lf 10182981044251920580612) (lf 1144034161180262490) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9224227824150620029098) (lf 9150503889449974857772) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12839366271999406669900) (lf 138001997414422) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 3162395) (lf 828755800259641370) (lf 3162395) (lf 3162395))) (node (node (lf 14966841503) (lf 900803495471939608) (lf 14966841503) (lf 14966841503)) (node (lf 14161633475) (lf 9371810782835944980538) (lf 14161633475) (lf 14161633475)) (node (lf 13134604257418382426148) (lf 1130512369261789222) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3473749) (lf 111063023157322) (lf 3473749) (lf 3473749)))) (node (node (node (lf 2483200005) (lf 12482723851) (lf 2483200005) (lf 2483200005)) (node (lf 90068884532267569981440010) (lf 136352327729216) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13758980237) (lf 1144026463994724428) (lf 13758980237) (lf 13758980237)) (node (lf 2007267) (lf 666607517547266056) (lf 2007267) (lf 2007267))) (node (node (lf 81605370723245044590002182) (lf 139646432870411) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953460909) (lf 918836583665713192) (lf 12953460909) (lf 12953460909)) (node (lf 1098999269653364884) (lf 1103469879031496716) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1153061709118423230) (lf 828750302298767380) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 48929945346069) (lf 1144040758518464614) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953575611) (lf 981886979388424244) (lf 12953575611) (lf 12953575611)) (node (lf 15101321435) (lf 134702523695130) (lf 15101321435) (lf 15101321435)) (node (lf 3457321) (lf 738678305724858400) (lf 3457321) (lf 3457321))) (node (node (lf 123708011454609) (lf 9371954879332323426328) (lf 123708011454609) (lf 123708011454609)) (node (lf 117111747322053) (lf 9371900854828492554298) (lf 117111747322053) (lf 117111747322053)) (node (lf 131407143526599) (lf 138000118513706) (lf 131407143526599) (lf 131407143526599)) (node (lf 3514795) (lf 122059079008326) (lf 3514795) (lf 3514795)))) (node (node (node (lf 319495) (lf 15033171975) (lf 319495) (lf 319495)) (node (lf 103915728511147) (lf 13691076684) (lf 103915728511147) (lf 103915728511147)) (node (lf 1695947) (lf 8412724223781565628506) (lf 1695947) (lf 1695947)) (node (lf 2007253) (lf 7305658325498614562824) (lf 2007253) (lf 2007253))) (node (node (lf 1187857) (lf 954873081494143048) (lf 1187857) (lf 1187857)) (node (lf 1387172460461703188) (lf 1144034160575987752) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 66526963769417) (lf 16845471756) (lf 66526963769417) (lf 66526963769417)) (node (lf 3252619) (lf 765696601867108374) (lf 3252619) (lf 3252619))) (node (node (lf 101165808427144) (lf 126454038577176) (lf 101165808427144) (lf 101165808427144)) (node (lf 35738356162593) (lf 1008916274136809524) (lf 35738356162593) (lf 35738356162593)) (node (lf 1843297) (lf 134702523744288) (lf 1843297) (lf 1843297)) (node (lf 3506485) (lf 10738139168) (lf 3506485) (lf 3506485))) (node (node (lf 11208532131) (lf 15435874344) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 981890278997311552) (lf 1630279) (lf 1630279)) (node (lf 109412288176133265261609002) (lf 138001998348358) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3482023)))) (node (node (node (node (lf 286731) (lf 3539325) (lf 286731) (lf 286731)) (node (lf 94569074278532) (lf 13690830900) (lf 94569074278532) (lf 94569074278532)) (node (lf 1663051) (lf 981894677043822664) (lf 1663051) (lf 1663051)) (node (lf 69826438324303) (lf 1103512763743715396) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 352267) (lf 9060122664) (lf 352267) (lf 352267)) (node (lf 7449485359) (lf 139653010145376) (lf 7449485359) (lf 7449485359)) (node (lf 1843401) (lf 16845283350) (lf 1843401) (lf 1843401)) (node (lf 1007725) (lf 9127526408) (lf 1007725) (lf 1007725))) (node (node (lf 1812127763) (lf 1117009264881107028) (lf 1812127763) (lf 1812127763)) (node (lf 32439015923739) (lf 9371783753541599313964) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956933029675210) (lf 137999044263958) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244303) (lf 111056580591638) (lf 3244303) (lf 3244303))) (node (node (lf 6375612447) (lf 981868287690702872) (lf 6375612447) (lf 6375612447)) (node (lf 4765294659) (lf 1026943867054456884) (lf 4765294659) (lf 4765294659)) (node (lf 7181492323) (lf 1130512369127571492) (lf 7181492323) (lf 7181492323)) (node (lf 3293511) (lf 909820589123387434) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597579) (lf 1116976279532273688) (lf 1597579) (lf 1597579)) (node (lf 22542605918217) (lf 126456320278586) (lf 22542605918217) (lf 22542605918217)) (node (lf 981897982156300426) (lf 9150539935839179931724) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 140753462198448) (lf 2007128) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 918828891648401546) (lf 1035922481355735084) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16040583343) (lf 1026915279751708712) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 1130507969201946632) (lf 1744981) (lf 1744981)) (node (lf 1810621) (lf 855760900920426508) (lf 1810621) (lf 1810621))) (node (node (lf 116558434312338) (lf 1035951068926492768) (lf 116558434312338) (lf 116558434312338)) (node (lf 9224227823600260169882) (lf 981879283881033772) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101305045) (lf 134705073340438) (lf 15101305045) (lf 15101305045)) (node (lf 3293467) (lf 7453277323980437848090) (lf 3293467) (lf 3293467))) (node (node (lf 35736342700049) (lf 8412634115505134338072) (lf 35736342700049) (lf 35736342700049)) (node (lf 46734143692867) (lf 8265042167208377647162) (lf 46734143692867) (lf 46734143692867)) (node (lf 125909316706469) (lf 1130525563401519142) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359067) (lf 14899675230) (lf 3359067) (lf 3359067)))) (node (node (node (lf 10000343173) (lf 12886040640) (lf 10000343173) (lf 10000343173)) (node (lf 783720904639398026) (lf 119860189937736) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13758931085) (lf 9371927890719907987540) (lf 13758931085) (lf 13758931085)) (node (lf 2056403) (lf 101164196741128) (lf 2056403) (lf 2056403))) (node (node (lf 1433745) (lf 1026922976333217799) (lf 1433745) (lf 1433745)) (node (lf 1466419) (lf 1144016568389681192) (lf 1466419) (lf 1466419)) (node (lf 14967005383) (lf 1130494775330652172) (lf 14967005383) (lf 14967005383)) (node (lf 17249067201) (lf 738671708655091732) (lf 17249067201) (lf 17249067201))) (node (node (lf 18143619751945) (lf 1144050654123114616) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953575599) (lf 1116994970222805044) (lf 12953575599) (lf 12953575599)) (node (lf 17114603743) (lf 1130512368456482842) (lf 17114603743) (lf 17114603743)) (node (lf 3244331) (lf 792721501253402656) (lf 3244331) (lf 3244331))) (node (node (lf 1008911880453079184) (lf 9371981900930087698456) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 117111478853765) (lf 981886980462428218) (lf 117111478853765) (lf 117111478853765)) (node (lf 130857387704518) (lf 1130534359763107882) (lf 130857387704518) (lf 130857387704518)) (node (lf 3457381) (lf 130855440597066) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1630343) (lf 15301640203) (lf 1630343) (lf 1630343)) (node (lf 103915460059277) (lf 123159530176596) (lf 103915460059277) (lf 103915460059277)) (node (lf 13893198023) (lf 8486529214475047567450) (lf 13893198023) (lf 13893198023)) (node (lf 2039929) (lf 765686709349597192) (lf 2039929) (lf 2039929))) (node (node (lf 2214731785) (lf 981896878281670732) (lf 2214731785) (lf 2214731785)) (node (lf 12416606375) (lf 126450951569448) (lf 12416606375) (lf 12416606375)) (node (lf 12691792317210304249880) (lf 137998641578004) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3326211) (lf 999883785980035094) (lf 3326211) (lf 3326211))) (node (node (lf 10404224882845061103626) (lf 774702701744554008) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 106115691421873) (lf 981896874993221684) (lf 106115691421873) (lf 106115691421873)) (node (lf 53332555800609) (lf 1130512368859136032) (lf 53332555800609) (lf 53332555800609)) (node (lf 3440955) (lf 882806693040783396) (lf 3440955) (lf 3440955))) (node (node (lf 11476983971) (lf 11543150636) (lf 11476983971) (lf 11476983971)) (node (lf 12027736546106338197510) (lf 1116998268758081600) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315742821) (lf 2007224) (lf 7315742821) (lf 7315742821)) (lf 3252619)))) (node (node (node (node (lf 548899) (lf 3441023) (lf 548899) (lf 548899)) (node (lf 1026915284114751620) (lf 15301640244) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979623499) (lf 9150593976835685220424) (lf 58829979623499) (lf 58829979623499)) (node (lf 17114718439) (lf 1130525565549002822) (lf 17114718439) (lf 17114718439))) (node (node (lf 1400971) (lf 116557292929064) (lf 1400971) (lf 1400971)) (node (lf 4228243495) (lf 139653278580836) (lf 4228243495) (lf 4228243495)) (node (lf 1008919579920498832) (lf 1130484879457419272) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 2056429) (lf 7453178237092054122508) (lf 2056429) (lf 2056429))) (node (node (lf 12013756563) (lf 1026940570868416602) (lf 12013756563) (lf 12013756563)) (node (lf 11585104749883086422042) (lf 9150449846254446313516) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9224371956382669815962) (lf 137999849668630) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195157) (lf 828750302701420570) (lf 3195157) (lf 3195157))) (node (node (lf 4228112407) (lf 83569997676568) (lf 4228112407) (lf 4228112407)) (node (lf 6644392003) (lf 1117018059967332404) (lf 6644392003) (lf 6644392003)) (node (lf 15369789603) (lf 16443015204) (lf 15369789603) (lf 15369789603)) (node (lf 3244363) (lf 12349472816) (lf 3244363) (lf 3244363)))) (node (node (node (lf 7158066364012550996100) (lf 1105960) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1333091880732508168) (lf 109964048269376) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 51132458688581) (lf 9371927886321861476428) (lf 51132458688581) (lf 51132458688581)) (node (lf 974899) (lf 16846143582) (lf 974899) (lf 974899))) (node (node (lf 253969) (lf 102258474123275) (lf 253969) (lf 253969)) (node (lf 91880723694654925561987088) (lf 1144008871808172072) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 102762974726248130400632900) (lf 134699301928968) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 69826438225983) (lf 999876089399148556) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10256524826167014998022) (lf 1144037459110920203) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105565801365676) (lf 9371954890327439704108) (lf 105565801365676) (lf 105565801365676)) (node (lf 53332690034767) (lf 134706147213334) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195173) (lf 12349292570) (lf 3195173) (lf 3195173))) (node (node (lf 10625756950164884619280) (lf 8486457120597125791768) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 55530505183301) (lf 7822338323837052616762) (lf 55530505183301) (lf 55530505183301)) (node (lf 1099004218327990436) (lf 1130500274902138922) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3342685) (lf 999903577189843006) (lf 3342685) (lf 3342685)))) (node (node (node (lf 11074117765) (lf 14227767303) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 13422641224) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 9150593983432754987092) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 6272586614173472079880) (lf 1728691) (lf 1728691))) (node (node (lf 1695883) (lf 102261695397895) (lf 1695883) (lf 1695883)) (node (lf 3959840803) (lf 112157300195368) (lf 3959840803) (lf 3959840803)) (node (lf 1818822) (lf 138001058463756) (lf 1818822) (lf 1818822)) (node (lf 2105569) (lf 93468420816916) (lf 2105569) (lf 2105569))) (node (node (lf 88520954912905) (lf 102264782405656) (lf 88520954912905) (lf 88520954912905)) (node (lf 140200686117023) (lf 1008911876090232884) (lf 140200686117023) (lf 140200686117023)) (node (lf 14967070927) (lf 16442933274) (lf 14967070927) (lf 14967070927)) (node (lf 3178801) (lf 12349341728) (lf 3178801) (lf 3178801))) (node (node (lf 2617548835) (lf 12482723880) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311429) (lf 9371972912422530613306) (lf 125907840311429) (lf 125907840311429)) (node (lf 1071983720075411622) (lf 1130514568956166192) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3359083))) (node (node (node (lf 79790579942186610048679940) (lf 868359) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 103915460010125) (lf 136353669906516) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714439) (lf 1144034160576118874) (lf 16040714439) (lf 16040714439)) (node (lf 17181909236) (lf 101164197281800) (lf 17181909236) (lf 17181909236))) (node (node (lf 10805715085) (lf 1035940073810214988) (lf 10805715085) (lf 10805715085)) (node (lf 12752191666) (lf 954857684640104492) (lf 12752191666) (lf 12752191666)) (node (lf 51133398212635) (lf 1130491477332590612) (lf 51133398212635) (lf 51133398212635)) (node (lf 3178761) (lf 792723697592205334) (lf 3178761) (lf 3178761))) (node (node (lf 102815008776339) (lf 1026904284635398168) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115691323553) (lf 112157300195380) (lf 106115691323553) (lf 106115691323553)) (node (lf 1585320401323098144) (lf 137999447425056) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3244351) (lf 999889283538681892) (lf 3244351) (lf 3244351))) (node (node (lf 15235113123) (lf 112161729380396) (lf 15235113123) (lf 15235113123)) (node (lf 15503843527) (lf 918844282260521032) (lf 15503843527) (lf 15503843527)) (node (lf 7315693613) (lf 1130514569895690302) (lf 7315693613) (lf 7315693613)) (lf 3449251)))) (node (node (node (node (lf 1204357) (lf 9329000455) (lf 1204357) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 17046683700) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99739700883462732043010058) (lf 9150611991234194735176) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17114718383) (lf 134703731114058) (lf 17114718383) (lf 17114718383))) (node (node (lf 81000834017446539126980612) (lf 9060565032) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702695) (lf 17046683754) (lf 11879702695) (lf 11879702695)) (node (lf 14698586323) (lf 1103469878763061256) (lf 14698586323) (lf 14698586323)) (node (lf 2105581) (lf 90169349013516) (lf 2105581) (lf 2105581))) (node (node (lf 46732801122323) (lf 119853881704459) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015911276715) (lf 9371846803936382615596) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241869901) (lf 16845832214) (lf 6241869901) (lf 6241869901)) (node (lf 3227927) (lf 6272640667264605274138) (lf 3227927) (lf 3227927))) (node (node (lf 12819112095) (lf 837753100688637976) (lf 12819112095) (lf 12819112095)) (node (lf 15235326147) (lf 1144050653250650164) (lf 15235326147) (lf 15235326147)) (node (lf 1876069) (lf 1130500274633703462) (lf 1876069) (lf 1876069)) (node (lf 3359055) (lf 999895880608448560) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2483101701) (lf 425995) (lf 2483101701) (lf 2483101701)) (node (lf 58827831894059) (lf 123158187999296) (lf 58827831894059) (lf 58827831894059)) (node (lf 59928551710733) (lf 9150611993433217990732) (lf 59928551710733) (lf 59928551710733)) (node (lf 811059) (lf 7305541231908302716936) (lf 811059) (lf 811059))) (node (node (lf 385035) (lf 126452897726516) (lf 385035) (lf 385035)) (node (lf 106114751783085) (lf 136347495333928) (lf 106114751783085) (lf 106114751783085)) (node (lf 102762974726248130400518164) (lf 16845438984) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 14093884496544365527102) (lf 909808493555531796) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1252017190627065862) (lf 1144039658738401380) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 69823350956063) (lf 9371972904725949218860) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825364451359) (lf 1130494776270176282) (lf 69825364451359) (lf 69825364451359)) (node (lf 3227943) (lf 909811793030365210) (lf 3227943) (lf 3227943))) (node (node (lf 123708011454623) (lf 981868288764755992) (lf 123708011454623) (lf 123708011454623)) (node (lf 125907571876035) (lf 918836585679126586) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029808136231) (lf 1130511270018580522) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342687) (lf 13154058308) (lf 3342687) (lf 3342687)))) (node (node (node (lf 13221798021) (lf 14630469639) (lf 13221798021) (lf 13221798021)) (node (lf 24741897609229) (lf 119860458373196) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 9371981933915436531796) (lf 6375989319) (lf 6375989319)) (node (lf 958549) (lf 720650713075810312) (lf 958549) (lf 958549))) (node (node (lf 1433759) (lf 1116994971498381370) (lf 1433759) (lf 1433759)) (node (lf 12550824099) (lf 1144030862041055272) (lf 12550824099) (lf 12550824099)) (node (lf 53332287332377) (lf 134699570364428) (lf 53332287332377) (lf 53332287332377)) (node (lf 3187075) (lf 108861583835156) (lf 3187075) (lf 3187075))) (node (node (lf 828750302635262088) (lf 116558433779736) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 17114325167) (lf 1144019866924613684) (lf 17114325167) (lf 17114325167)) (node (lf 140202699612319) (lf 1130493677161185312) (lf 140202699612319) (lf 140202699612319)) (node (lf 3375413) (lf 107762877497376) (lf 3375413) (lf 3375413))) (node (node (lf 3422871587) (lf 14227767336) (lf 3422871587) (lf 3422871587)) (node (lf 8412634141899923931268) (lf 9371846814931498893376) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 59930565173291) (lf 16845766704) (lf 59930565173291) (lf 59930565173291)) (lf 3506539))) (node (node (node (lf 684626317392527492) (lf 16643981319) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8707655931444491223180) (lf 126458467762266) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15101190345) (lf 9371981940512506298464) (lf 15101190345) (lf 15101190345)) (node (lf 2056315) (lf 104462731952136) (lf 2056315) (lf 2056315))) (node (node (lf 11879456905) (lf 981901276328181844) (lf 11879456905) (lf 11879456905)) (node (lf 12953526425) (lf 94565113954348) (lf 12953526425) (lf 12953526425)) (node (lf 104576584825608357357961290) (lf 1103475377126588436) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293449) (lf 96762929217558) (lf 3293449) (lf 3293449))) (node (node (lf 981871590588432522) (lf 7379472332187444281368) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 141300197695649) (lf 1035944469373550644) (lf 141300197695649) (lf 141300197695649)) (node (lf 141302345490593) (lf 1130534359092019232) (lf 141302345490593) (lf 141302345490593)) (node (lf 3408193) (lf 104464745218086) (lf 3408193) (lf 3408193))) (node (node (lf 29140078370853) (lf 125355869110316) (lf 29140078370853) (lf 29140078370853)) (node (lf 40136939708425) (lf 8265096218100487585864) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941709) (lf 16443228222) (lf 1941709) (lf 1941709)) (lf 3187075))))) (node (node (node (node (node (lf 155653) (lf 3441021) (lf 155653) (lf 155653)) (node (lf 88255274378863047984037892) (lf 12482723892) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490512009) (lf 9371900862525073948744) (lf 13490512009) (lf 13490512009)) (node (lf 1957999) (lf 1103503967650562116) (lf 1957999) (lf 1957999))) (node (node (lf 1138699) (lf 17046790270) (lf 1138699) (lf 1138699)) (node (lf 3288719403) (lf 126458870415456) (lf 3288719403) (lf 3288719403)) (node (lf 1843405) (lf 1144039658134257764) (lf 1843405) (lf 1843405)) (node (lf 2089211) (lf 8781541966586139164680) (lf 2089211) (lf 2089211))) (node (node (lf 1204243) (lf 1035944471856726100) (lf 1204243) (lf 1204243)) (node (lf 1531963) (lf 8043618180232095678508) (lf 1531963) (lf 1531963)) (node (lf 122610245066955) (lf 16442884116) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293453) (lf 999903577189629974) (lf 3293453) (lf 3293453))) (node (node (lf 2214846491) (lf 900803493190074392) (lf 2214846491) (lf 2214846491)) (node (lf 9445602264933327044768) (lf 1035947767908483124) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 6913040483) (lf 138001058660388) (lf 6913040483) (lf 6913040483)) (node (lf 3211591) (lf 11140792358) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597575) (lf 954846692946640920) (lf 1597575) (lf 1597575)) (node (lf 15503581351) (lf 119859250413626) (lf 15503581351) (lf 15503581351)) (node (lf 120410282221763) (lf 1144024264971468872) (lf 120410282221763) (lf 120410282221763)) (node (lf 1958065) (lf 16845979722) (lf 1958065) (lf 1958065))) (node (node (lf 774698310208405636) (lf 918828891312324652) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040452267) (lf 954857684640038952) (lf 16040452267) (lf 16040452267)) (node (lf 1728659) (lf 1130500272620437512) (lf 1728659) (lf 1728659)) (node (lf 2007229) (lf 96766418878476) (lf 2007229) (lf 2007229))) (node (node (lf 117108257235091) (lf 1144034161448697946) (lf 117108257235091) (lf 117108257235091)) (node (lf 9224227824150620029082) (lf 9371864818334892130348) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101305051) (lf 138002265882646) (lf 15101305051) (lf 15101305051)) (node (lf 3195163) (lf 7305676349792728727578) (lf 3195163) (lf 3195163))) (node (node (lf 999903581619609754) (lf 9150485864056349065240) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 15235375299) (lf 7527172404258653405242) (lf 15235375299) (lf 15235375299)) (node (lf 13134604253569890156580) (lf 1130514568285077542) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3490133) (lf 13557497930) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630683653) (lf 12483387450) (lf 4630683653) (lf 4630683653)) (node (lf 102816082665643) (lf 139650862661696) (lf 102816082665643) (lf 102816082665643)) (node (lf 112713566560397) (lf 9372062994310682837068) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007251) (lf 81372987424776) (lf 2007251) (lf 2007251))) (node (node (lf 1187979) (lf 918836587625283642) (lf 1187979) (lf 1187979)) (node (lf 11879686289) (lf 981886979388424232) (lf 11879686289) (lf 11879686289)) (node (lf 1098995421161226388) (lf 1130491476795719692) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17249067257) (lf 7453205263087864905748) (lf 17249067257) (lf 17249067257))) (node (node (lf 18143619768329) (lf 136348502524010) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115691405487) (lf 1008908577555300404) (lf 106115691405487) (lf 106115691405487)) (node (lf 123710025195727) (lf 138001058578458) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522857) (lf 90170691190816) (lf 3522857) (lf 3522857))) (node (node (lf 864779649745617040) (lf 8486529178191163850776) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 125907840344261) (lf 8265123232001670463546) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143526567) (lf 1130525563669954602) (lf 131407143526567) (lf 131407143526567)) (node (lf 3375461) (lf 999910174259609674) (lf 3375461) (lf 3375461)))) (node (node (node (lf 581639) (lf 15033491552) (lf 581639) (lf 581639)) (node (lf 97318390292621) (lf 136353133035596) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695943) (lf 8486511200076538052698) (lf 1695943) (lf 1695943)) (node (lf 8523817079) (lf 91268592222216) (lf 8523817079) (lf 8523817079))) (node (node (lf 1140957193) (lf 1144024264971190283) (lf 1140957193) (lf 1140957193)) (node (lf 11363716796102272647188) (lf 1026943867054456872) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332287234073) (lf 1103512759985618956) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260675) (lf 855768595756695574) (lf 3260675) (lf 3260675))) (node (node (lf 1269787) (lf 10201415704) (lf 1269787) (lf 1269787)) (node (lf 175926223028272) (lf 1117002666804314164) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690051161) (lf 138001058627616) (lf 53332690051161) (lf 53332690051161)) (node (lf 3522869) (lf 91270471270436) (lf 3522869) (lf 3522869))) (node (node (lf 11476967587) (lf 868392) (lf 11476967587) (lf 11476967587)) (node (lf 43435608825923) (lf 9150566950839874437184) (lf 43435608825923) (lf 43435608825923)) (node (lf 109412288167125515646877738) (lf 138002266783818) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3359091)))) (node (node (node (node (lf 548875) (lf 3359103) (lf 548875) (lf 548875)) (node (lf 125355869642914) (lf 14227767348) (lf 125355869642914) (lf 125355869642914)) (node (lf 50033081294923) (lf 9150566955237920948296) (lf 50033081294923) (lf 50033081294923)) (node (lf 69826438291535) (lf 1130534361507938372) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 614411) (lf 102258474024967) (lf 614411) (lf 614411)) (node (lf 3154468903) (lf 126459138850916) (lf 3154468903) (lf 3154468903)) (node (lf 15101141137) (lf 1103458883646619656) (lf 15101141137) (lf 15101141137)) (node (lf 893021) (lf 81373255860236) (lf 893021) (lf 893021))) (node (node (lf 10403094675) (lf 1144030862041055243) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957909034) (lf 7822284272944942678060) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9224371956933029675162) (lf 137999446966294) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260687) (lf 122052099637270) (lf 3260687) (lf 3260687))) (node (node (lf 2080595991) (lf 1008889885857579032) (lf 2080595991) (lf 2080595991)) (node (lf 5033730115) (lf 1117015860944044084) (lf 5033730115) (lf 5033730115)) (node (lf 6913024035) (lf 1130514568150859812) (lf 6913024035) (lf 6913024035)) (node (lf 3342663) (lf 111062083518506) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335443) (lf 1116976279800709144) (lf 1335443) (lf 1335443)) (node (lf 26940786663433) (lf 12483117114) (lf 26940786663433) (lf 26940786663433)) (node (lf 981896882577490058) (lf 9371900864724097204300) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1007735) (lf 2056280) (lf 1007735) (lf 1007735))) (node (node (lf 918828891447050372) (lf 94565113888779) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1450033) (lf 1035922479140667432) (lf 1450033) (lf 1450033)) (node (lf 48933972369429) (lf 1103490769484300296) (lf 48933972369429) (lf 48933972369429)) (node (lf 9445858999802391134396) (lf 108861046964236) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 954846693886673028) (lf 123152416636939) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12953559227) (lf 9371927868729675431980) (lf 12953559227) (lf 12953559227)) (node (lf 15101305037) (lf 138003608223766) (lf 15101305037) (lf 15101305037)) (node (lf 3178785) (lf 792718202718519322) (lf 3178785) (lf 3178785))) (node (node (lf 53330676293657) (lf 9150503878454858579992) (lf 53330676293657) (lf 53330676293657)) (node (lf 55530236715075) (lf 8412616119798322495546) (lf 55530236715075) (lf 55530236715075)) (node (lf 130307497435301) (lf 16443031590) (lf 130307497435301) (lf 130307497435301)) (node (lf 3391835) (lf 15973417070) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11074084997) (lf 13422878792) (lf 11074084997) (lf 11074084997)) (node (lf 837765199746654346) (lf 123158724870216) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14832738445) (lf 8412724220483030745172) (lf 14832738445) (lf 14832738445)) (node (lf 2056371) (lf 882780298318888968) (lf 2056371) (lf 2056371))) (node (node (lf 1695889) (lf 1026922976333217803) (lf 1695889) (lf 1695889)) (node (lf 3959857203) (lf 1026926274868150312) (lf 3959857203) (lf 3959857203)) (node (lf 14899888326) (lf 1130496974353940492) (lf 14899888326) (lf 14899888326)) (node (lf 2105593) (lf 90169885884436) (lf 2105593) (lf 2105593))) (node (node (lf 48930482233365) (lf 10200875032) (lf 48930482233365) (lf 48930482233365)) (node (lf 12953575583) (lf 1144016568389681204) (lf 12953575583) (lf 12953575583)) (node (lf 15101321375) (lf 1130514567479771162) (lf 15101321375) (lf 15101321375)) (node (lf 3260715) (lf 882806692772347936) (lf 3260715) (lf 3260715))) (node (node (lf 8265006124671624741008) (lf 1143997876692402200) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 125907571875973) (lf 9150566947541339553850) (lf 125907571875973) (lf 125907571875973)) (node (lf 130857387704486) (lf 138001058758704) (lf 130857387704486) (lf 130857387704486)) (node (lf 3506533) (lf 14898937944) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1122313) (lf 15301959780) (lf 1122313) (lf 1122313)) (node (lf 103915728511141) (lf 125358553464916) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966972619) (lf 1026940568922259546) (lf 14966972619) (lf 14966972619)) (node (lf 1693419988264583256) (lf 792708307113869320) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 3288473609) (lf 1008918476045942860) (lf 3288473609) (lf 3288473609)) (node (lf 12819308711) (lf 139646433312808) (lf 12819308711) (lf 12819308711)) (node (lf 1794139) (lf 1103466581033435156) (lf 1794139) (lf 1794139)) (node (lf 3449251) (lf 101165807435798) (lf 3449251) (lf 3449251))) (node (node (lf 10404368998033136959498) (lf 83566373699608) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115691421857) (lf 1008918473160097844) (lf 106115691421857) (lf 106115691421857)) (node (lf 1585320401457348696) (lf 1130514567882424352) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3506491) (lf 12349374500) (lf 3506491) (lf 3506491))) (node (node (lf 12013854883) (lf 102266124582956) (lf 12013854883) (lf 12013854883)) (node (lf 13490512067) (lf 9372062987713613070400) (lf 13490512067) (lf 13490512067)) (node (lf 7315742797) (lf 2056376) (lf 7315742797) (lf 7315742797)) (lf 3375481)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539327) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125355869642884) (lf 15435874356) (lf 125355869642884) (lf 125355869642884)) (node (lf 50033081278531) (lf 9371954905720602493000) (lf 50033081278531) (lf 50033081278531)) (node (lf 16040911055) (lf 16443293766) (lf 16040911055) (lf 16040911055))) (node (node (lf 1663115) (lf 125353386082344) (lf 1663115) (lf 1663115)) (node (lf 7449468967) (lf 136354877866086) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 134699301388296) (lf 1728595) (lf 1728595)) (node (lf 2056413) (lf 693631314334793740) (lf 2056413) (lf 2056413))) (node (node (lf 14161240211) (lf 1026940568519524363) (lf 14161240211) (lf 14161240211)) (node (lf 105016045559963) (lf 7527172396562072010796) (lf 105016045559963) (lf 105016045559963)) (node (lf 1810525) (lf 138000118136854) (lf 1810525) (lf 1810525)) (node (lf 3227925) (lf 720660608680460314) (lf 3227925) (lf 3227925))) (node (node (lf 6375596055) (lf 1116976278525083672) (lf 6375596055) (lf 6375596055)) (node (lf 13356277955) (lf 1144039658134208564) (lf 13356277955) (lf 13356277955)) (node (lf 15504007363) (lf 16845668388) (lf 15504007363) (lf 15504007363)) (node (lf 3293515) (lf 104465416306736) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1089541) (lf 1138728) (lf 1089541) (lf 1089541)) (node (lf 1333091880732491784) (lf 112163071557696) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 59928551710789) (lf 9150593979034708475980) (lf 59928551710789) (lf 59928551710789)) (node (lf 1007715) (lf 1130534363252768862) (lf 1007715) (lf 1007715))) (node (node (lf 385041) (lf 119852807651339) (lf 385041) (lf 385041)) (node (lf 11215841098488869093392) (lf 105557411659816) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 102762974726248130400632852) (lf 137997836812296) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 14093884496544902529118) (lf 9395961868) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10256524826167014998022) (lf 1144037459983581280) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1564735) (lf 8486529189186280128556) (lf 1564735) (lf 1564735)) (node (lf 69825498701915) (lf 138004682096662) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227941) (lf 855768597501820954) (lf 3227941) (lf 3227941))) (node (node (lf 87046201075363972919787536) (lf 954846691000483864) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 55531042054213) (lf 8043699252721969889338) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074083391570215076) (lf 138001058709546) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244383) (lf 12751405118) (lf 3244383) (lf 3244383)))) (node (node (node (lf 13221601413) (lf 14228185172) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131685) (lf 136352864600136) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214727) (lf 9371954912317672259668) (lf 5302214727) (lf 5302214727)) (node (lf 1126034062429536434) (lf 7305604282303086018568) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 1302663) (lf 102261695397899) (lf 1302663) (lf 1302663)) (node (lf 1532083) (lf 1008922871206674472) (lf 1532083) (lf 1532083)) (node (lf 14899888326) (lf 1130507969470382092) (lf 14899888326) (lf 14899888326)) (node (lf 2105537) (lf 792714904183635988) (lf 2105537) (lf 2105537))) (node (node (lf 101715631349909) (lf 105563317338136) (lf 101715631349909) (lf 101715631349909)) (node (lf 12819325103) (lf 1026926274868150324) (lf 12819325103) (lf 12819325103)) (node (lf 17114587355) (lf 16845586458) (lf 17114587355) (lf 17114587355)) (node (lf 3211569) (lf 855771896036704288) (lf 3211569) (lf 3211569))) (node (node (lf 2885984291) (lf 12885426216) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182341) (lf 1116994970223198266) (lf 125908377182341) (lf 125908377182341)) (node (lf 61030211084387) (lf 138000521166896) (lf 61030211084387) (lf 61030211084387)) (lf 3391851))) (node (node (node (lf 79791760533807327459983364) (lf 1106026) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 130303739076749) (lf 139652204838996) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040845519) (lf 9372063002007264231514) (lf 16040845519) (lf 16040845519)) (node (lf 140754200461496) (lf 12349145096) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 11879456909) (lf 112159515033676) (lf 11879456909) (lf 11879456909)) (node (lf 12349489318) (lf 981879282806980652) (lf 12349489318) (lf 12349489318)) (node (lf 52232909905947) (lf 1103472078591655956) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211529) (lf 90165859352598) (lf 3211529) (lf 3211529))) (node (node (lf 120409073901723) (lf 83569997578264) (lf 120409073901723) (lf 120409073901723)) (node (lf 141300197744801) (lf 1117004865827602484) (lf 141300197744801) (lf 141300197744801)) (node (lf 15101321437) (lf 1130525562998865952) (lf 15101321437) (lf 15101321437)) (node (lf 3277119) (lf 11006574628) (lf 3277119) (lf 3277119))) (node (node (lf 1351717) (lf 116559775957036) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 9150503904843137646664) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315497005) (lf 134702925807678) (lf 7315497005) (lf 7315497005)) (lf 3473785)))) (node (node (node (node (lf 1335429) (lf 10201653272) (lf 1335429) (lf 1335429)) (node (lf 10847144904496058220550) (lf 105565599039546) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 99740291179273090748661770) (lf 1035937872572366920) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140203773452495) (lf 138002265997386) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 9887797121270329483274) (lf 136348502523944) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12819243183) (lf 139654620758136) (lf 12819243183) (lf 12819243183)) (node (lf 14295916739) (lf 1130491476527284232) (lf 14295916739) (lf 14295916739)) (node (lf 2105565) (lf 747674509863337996) (lf 2105565) (lf 2105565))) (node (node (lf 46732801155093) (lf 119856096428122) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015911276699) (lf 7822338316140471222316) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510321749) (lf 134702925594646) (lf 6510321749) (lf 6510321749)) (node (lf 3277079) (lf 7453232287984164061210) (lf 3277079) (lf 3277079))) (node (node (lf 14966595743) (lf 864774698452910104) (lf 14966595743) (lf 14966595743)) (node (lf 13624729795) (lf 8043645209526441345082) (lf 13624729795) (lf 13624729795)) (node (lf 59930162520101) (lf 138001058676774) (lf 59930162520101) (lf 59930162520101)) (node (lf 3375445) (lf 11811881008) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4630585349) (lf 1138740) (lf 4630585349) (lf 4630585349)) (node (lf 90067113590792198824411146) (lf 125357211287616) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 59928551661581) (lf 9371972922318135263308) (lf 59928551661581) (lf 59928551661581)) (node (lf 679987) (lf 630578720528236552) (lf 679987) (lf 679987))) (node (node (lf 647179) (lf 126453166161972) (lf 647179) (lf 647179)) (node (lf 11879702701) (lf 139646432870440) (lf 11879702701) (lf 11879702701)) (node (lf 117112149942421) (lf 1130534357481406472) (lf 117112149942421) (lf 117112149942421)) (node (lf 140203773386943) (lf 81369766215700) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1253401) (lf 1144039658134208523) (lf 1253401) (lf 1253401)) (node (lf 11732417495893935505438) (lf 9371981911925203976236) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 12913153249393756454942) (lf 1103475377529241626) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3260711) (lf 999883785980543002) (lf 3260711) (lf 3260711))) (node (node (lf 106113677861009) (lf 8486511163792654336024) (lf 106113677861009) (lf 106113677861009)) (node (lf 117111747289283) (lf 9150503897146556252218) (lf 117111747289283) (lf 117111747289283)) (node (lf 65427854647335) (lf 1130512369530224682) (lf 65427854647335) (lf 65427854647335)) (node (lf 3408225) (lf 122058944790596) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1105927) (lf 14630838362) (lf 1105927) (lf 1105927)) (node (lf 26941055082509) (lf 123158993305676) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 1117009263874359380) (lf 7449731143) (lf 7449731143)) (node (lf 958517) (lf 87970057289736) (lf 958517) (lf 958517))) (node (node (lf 1695903) (lf 900825487650652224) (lf 1695903) (lf 1695903)) (node (lf 12550824083) (lf 1008926169741606952) (lf 12550824083) (lf 12550824083)) (node (lf 66526426865737) (lf 1103503963892465676) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195139) (lf 111060607123476) (lf 3195139) (lf 3195139))) (node (node (lf 87971199090824) (lf 119856968712216) (lf 87971199090824) (lf 87971199090824)) (node (lf 17114325151) (lf 918844280247222324) (lf 17114325151) (lf 17114325151)) (node (lf 17114587343) (lf 1130494776672829472) (lf 17114587343) (lf 17114587343)) (node (lf 3391797) (lf 891800693055733792) (lf 3391797) (lf 3391797))) (node (node (lf 6644097059) (lf 14630469672) (lf 6644097059) (lf 6644097059)) (node (lf 8412670170696942895236) (lf 918839884214009920) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 59930564976683) (lf 1130534360165761072) (lf 59930564976683) (lf 59930564976683)) (lf 3244397))) (node (node (node (lf 7379382255801213173892) (lf 16644104312) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8707709976289488486540) (lf 14630600794) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1695945) (lf 1117015860944126048) (lf 1695945) (lf 1695945)) (node (lf 1040507) (lf 7305793433487435923464) (lf 1040507) (lf 1040507))) (node (node (lf 1187977) (lf 1008922873824018516) (lf 1187977) (lf 1187977)) (node (lf 16711688377) (lf 1116987273641361452) (lf 16711688377) (lf 16711688377)) (node (lf 104576584825608357357961242) (lf 134702523645972) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178765) (lf 11811553302) (lf 3178765) (lf 3178765))) (node (node (lf 981886983952621706) (lf 7822194189957278826520) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 7121298999747529801888) (lf 1117009263874179124) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15101304993) (lf 1130494776941264932) (lf 15101304993) (lf 15101304993)) (node (lf 3440961) (lf 108862791794726) (lf 3440961) (lf 3440961))) (node (node (lf 55528357437477) (lf 126455380754476) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933166964745) (lf 8412670170690432434248) (lf 48933166964745) (lf 48933166964745)) (node (lf 1941677) (lf 16845881406) (lf 1941677) (lf 1941677)) (lf 3219847))))) (node (node (node (node (node (lf 286725) (lf 3473789) (lf 286725) (lf 286725)) (node (lf 125905692565667) (lf 12885426228) (lf 125905692565667) (lf 125905692565667)) (node (lf 13490495625) (lf 8265123239698251857992) (lf 13490495625) (lf 13490495625)) (node (lf 69826438324327) (lf 1130525565414785092) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 106507) (lf 94560953106443) (lf 106507) (lf 106507)) (node (lf 3288719399) (lf 15033253984) (lf 3288719399) (lf 3288719399)) (node (lf 15101173905) (lf 1144050653250650218) (lf 15101173905) (lf 15101173905)) (node (lf 2056411) (lf 909801897425715208) (lf 2056411) (lf 2056411))) (node (node (lf 1543675923) (lf 116555346771979) (lf 1543675923) (lf 1543675923)) (node (lf 34638576115739) (lf 837764095804915756) (lf 34638576115739) (lf 34638576115739)) (node (lf 122610245066907) (lf 16845537300) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162383) (lf 12751192086) (lf 3162383) (lf 3162383))) (node (node (lf 2214846487) (lf 918817891967991832) (lf 2214846487) (lf 2214846487)) (node (lf 9445602263833815416992) (lf 1117012562409111604) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7181475939) (lf 1130507971080994852) (lf 7181475939) (lf 7181475939)) (node (lf 3227975) (lf 96768432144426) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1204363) (lf 981868290710913048) (lf 1204363) (lf 1204363)) (node (lf 1035923583015338118) (lf 123157785346106) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8043708269824413548682) (lf 9372062992111659581512) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941681) (lf 1103512764146368586) (lf 1941681) (lf 1941681))) (node (node (lf 918813498284261508) (lf 1026915282100977708) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12819226791) (lf 981879282806915112) (lf 12819226791) (lf 12819226791)) (node (lf 14698569923) (lf 134702523547656) (lf 14698569923) (lf 14698569923)) (node (lf 1941725) (lf 101164465717260) (lf 1941725) (lf 1941725))) (node (node (lf 117108257235077) (lf 1026943867054456843) (lf 117108257235077) (lf 117108257235077)) (node (lf 9224227824150619963546) (lf 8412670155297269645356) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832853205) (lf 16442392598) (lf 14832853205) (lf 14832853205)) (node (lf 3244315) (lf 7453250302382673575962) (lf 3244315) (lf 3244315))) (node (node (lf 1318945) (lf 9371846792941266337816) (lf 1318945) (lf 1318945)) (node (lf 8338874188302428700867) (lf 7822320309438543102010) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076771388835266596) (lf 134701315194918) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3539285) (lf 122058139484248) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4630814725) (lf 12886007872) (lf 4630814725) (lf 4630814725)) (node (lf 102815948431523) (lf 112163608428616) (lf 102815948431523) (lf 102815948431523)) (node (lf 121509793849485) (lf 8412697198885266473044) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007219) (lf 720650709317632008) (lf 2007219) (lf 2007219))) (node (node (lf 1187975) (lf 918836587893719098) (lf 1187975) (lf 1187975)) (node (lf 12953460881) (lf 1035930175722176552) (lf 12953460881) (lf 12953460881)) (node (lf 9003002017000365523092) (lf 1103472078054785036) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105599) (lf 720657310145576980) (lf 2105599) (lf 2105599))) (node (node (lf 48930482233367) (lf 136348770959466) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115691405471) (lf 1035930175722176564) (lf 106115691405471) (lf 106115691405471)) (node (lf 140202833862875) (lf 1130507970409906202) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162411) (lf 747685504979615776) (lf 3162411) (lf 3162411))) (node (node (lf 1008894837821472912) (lf 1035911484293300248) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 112713432342661) (lf 8412697184591615311930) (lf 112713432342661) (lf 112713432342661)) (node (lf 127008828350631) (lf 16443064362) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391845) (lf 13556711498) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1122439) (lf 15033524320) (lf 1122439) (lf 1122439)) (node (lf 103915460059301) (lf 139651667968076) (lf 103915460059301) (lf 103915460059301)) (node (lf 1827023) (lf 9150593986731289870426) (lf 1827023) (lf 1827023)) (node (lf 8121147495) (lf 6494019600652427411464) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214731789) (lf 1144024265844047944) (lf 2214731789) (lf 2214731789)) (node (lf 1387172460461588500) (lf 1117018059967332392) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 66526963769369) (lf 1130534357749841932) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293443) (lf 909811792090447894) (lf 3293443) (lf 3293443))) (node (node (lf 50031738740763) (lf 136349643374616) (lf 50031738740763) (lf 50031738740763)) (node (lf 175926223028256) (lf 1144024264971190324) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332690051105) (lf 1130507970812559392) (lf 53332690051105) (lf 53332690051105)) (node (lf 3359035) (lf 93469494558756) (lf 3359035) (lf 3359035))) (node (node (lf 12013838499) (lf 16643981352) (lf 12013838499) (lf 12013838499)) (node (lf 12027628456416746422278) (lf 8412724209487914467392) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 109412288176132714901618730) (lf 16443179096) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3391859)))) (node (node (node (node (lf 286739) (lf 3383707) (lf 286739) (lf 286739)) (node (lf 1026915284114751620) (lf 14630469684) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829174317131) (lf 9371927884122838220872) (lf 58829174317131) (lf 58829174317131)) (node (lf 13503584176538449985582) (lf 1130514570432561222) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1155211) (lf 102263641554984) (lf 1155211) (lf 1155211)) (node (lf 4228243499) (lf 15301689444) (lf 4228243499) (lf 4228243499)) (node (lf 1646737) (lf 1130480481410842632) (lf 1646737) (lf 1646737)) (node (lf 1711434936395595868) (lf 76971719704588) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 12013707411) (lf 1144030862913814612) (lf 12013707411) (lf 12013707411)) (node (lf 11585104751532957909018) (lf 8265006130714777223212) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9224371956933029609626) (lf 134701180551190) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293455) (lf 720918) (lf 3293455) (lf 3293455))) (node (node (lf 4228112411) (lf 1026904284635496472) (lf 4228112411) (lf 4228112411)) (node (lf 5033746499) (lf 1144037459110920244) (lf 5033746499) (lf 5033746499)) (node (lf 15504023779) (lf 134701180977188) (lf 15504023779) (lf 15504023779)) (node (lf 3162443) (lf 999892582073565226) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597587) (lf 1143997877296545816) (lf 1597587) (lf 1597587)) (node (lf 26940786647049) (lf 136351925076026) (lf 26940786647049) (lf 26940786647049)) (node (lf 981897982089117834) (lf 8265123241897275113548) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 974947) (lf 134706147213400) (lf 974947) (lf 974947))) (node (node (lf 139275) (lf 94567328989228) (lf 139275) (lf 139275)) (node (lf 35737416622121) (lf 94565113888808) (lf 35737416622121) (lf 35737416622121)) (node (lf 51133264076821) (lf 1130512367248523272) (lf 51133264076821) (lf 51133264076821)) (node (lf 2089087) (lf 909804096448970764) (lf 2089087) (lf 2089087))) (node (node (lf 116558232961156) (lf 123154631311456) (lf 116558232961156) (lf 116558232961156)) (node (lf 12685107373) (lf 8412724198492798189612) (lf 12685107373) (lf 12685107373)) (node (lf 14832804045) (lf 2007062) (lf 14832804045) (lf 14832804045)) (node (lf 3211553) (lf 96767358402586) (lf 3211553) (lf 3211553))) (node (node (lf 53330676293649) (lf 9371864807339775852568) (lf 53330676293649) (lf 53330676293649)) (node (lf 55530505150531) (lf 900822187169611834) (lf 55530505150531) (lf 55530505150531)) (node (lf 1099008066820260036) (lf 16845684774) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3440987) (lf 108864402407486) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13221568645) (lf 13422911560) (lf 13221568645) (lf 13221568645)) (node (lf 837764100167843978) (lf 125357748158536) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 121509793800333) (lf 8486511196778003169364) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859795) (lf 891787497707847688) (lf 1859795) (lf 1859795))) (node (node (lf 1302667) (lf 1035930177937129530) (lf 1302667) (lf 1302667)) (node (lf 3557187619) (lf 954875276826345512) (lf 3557187619) (lf 3557187619)) (node (lf 1818834) (lf 1130500272888872972) (lf 1818834) (lf 1818834)) (node (lf 17249018081) (lf 91269397528596) (lf 17249018081) (lf 17249018081))) (node (node (lf 48929945329673) (lf 94568200896536) (lf 48929945329673) (lf 48929945329673)) (node (lf 17114341567) (lf 954868679756480564) (lf 17114341567) (lf 17114341567)) (node (lf 140202833862863) (lf 134700509888538) (lf 140202833862863) (lf 140202833862863)) (node (lf 3309867) (lf 891813892027105312) (lf 3309867) (lf 3309867))) (node (node (lf 1008911880453030032) (lf 11543085096) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 125908377247941) (lf 9371927876426256826426) (lf 125908377247941) (lf 125908377247941)) (node (lf 127008761233574) (lf 1130507971886301232) (lf 127008761233574) (lf 127008761233574)) (node (lf 3539301) (lf 1071978764487606360) (lf 3539301) (lf 3539301)))) (node (node (node (lf 40134926016521) (lf 15435874315) (lf 40134926016521) (lf 40134926016521)) (node (lf 97318390243469) (lf 126458065109076) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714443) (lf 9371972930014716657754) (lf 16040714443) (lf 16040714443)) (node (lf 206716307161204) (lf 96766150443016) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 3288604689) (lf 1026932871938015243) (lf 3288604689) (lf 3288604689)) (node (lf 12819259559) (lf 864785690750517292) (lf 12819259559) (lf 12819259559)) (node (lf 52233044189259) (lf 1130488178797658132) (lf 52233044189259) (lf 52233044189259)) (node (lf 3514795) (lf 87966836064278) (lf 3514795) (lf 3514795))) (node (node (lf 10404369013426501148682) (lf 918817891967893528) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 106115691389105) (lf 1026932871938015284) (lf 106115691389105) (lf 106115691389105)) (node (lf 12986944728738600517664) (lf 87968782680096) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3522875) (lf 108862657576996) (lf 3522875) (lf 3522875))) (node (node (lf 15235080355) (lf 105564659515436) (lf 15235080355) (lf 15235080355)) (node (lf 15503794375) (lf 8043699260418551283784) (lf 15503794375) (lf 15503794375)) (node (lf 7315742765) (lf 1130511271360757822) (lf 7315742765) (lf 7315742765)) (lf 3408249)))) (node (node (node (node (lf 1106053) (lf 83571943604235) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 868404) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 8486529204579442917448) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911023) (lf 16845946950) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887652990688889487364) (lf 126452897726504) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7449600047) (lf 139653412798566) (lf 7449600047) (lf 7449600047)) (node (lf 6107603027) (lf 137997836271624) (lf 6107603027) (lf 6107603027)) (node (lf 2056381) (lf 720652912099065868) (lf 2056381) (lf 2056381))) (node (node (lf 945853788618653843) (lf 1035947770123173978) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 103916399648923) (lf 7822320301741961707564) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510321755) (lf 138000520839190) (lf 6510321755) (lf 6510321755)) (node (lf 3162391) (lf 7453223280784909303834) (lf 3162391) (lf 3162391))) (node (node (lf 6375858207) (lf 1143997876691959832) (lf 6375858207) (lf 6375858207)) (node (lf 13624713411) (lf 136347495776308) (lf 13624713411) (lf 13624713411)) (node (lf 15504007331) (lf 1130534359360454692) (lf 15504007331) (lf 15504007331)) (node (lf 3457357) (lf 108863462883376) (lf 3457357) (lf 3457357)))) (node (node (node (lf 872488965) (lf 11543085063) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 116561118134336) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 9371954907919625748556) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007667) (lf 16443621486) (lf 1007667) (lf 1007667))) (node (node (lf 647185) (lf 119856096297012) (lf 647185) (lf 647185)) (node (lf 11215908654132681342992) (lf 123151745187880) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 102762974708232082422267924) (lf 1130525561388253192) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 14093884496544902529086) (lf 1071933684510818316) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1252013892092182534) (lf 1035953267681312868) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 69823350956091) (lf 1026915280154820652) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701903) (lf 1130491477735243802) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162407) (lf 8191210137324945391642) (lf 3162407) (lf 3162407))) (node (node (lf 106113677910169) (lf 9150539907251877609496) (lf 106113677910169) (lf 106113677910169)) (node (lf 55531042086981) (lf 8265060181606887161914) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099008066820014244) (lf 1130507971483648042) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3277151) (lf 108864805060676) (lf 3277151) (lf 3277151)))) (node (node (node (lf 11074183301) (lf 14227767307) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131661) (lf 139651399532616) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 9150611997831264501844) (lf 6375989323) (lf 6375989323)) (node (lf 991349) (lf 693629115311538184) (lf 991349) (lf 991349))) (node (node (lf 1433735) (lf 102263910383674) (lf 1433735) (lf 1433735)) (node (lf 1466531) (lf 1026937269984591912) (lf 1466531) (lf 1466531)) (node (lf 53332287332425) (lf 1130512367516958732) (lf 53332287332425) (lf 53332287332425)) (node (lf 17248821441) (lf 12349243412) (lf 17248821441) (lf 17248821441))) (node (node (lf 101715094446217) (lf 109961363914776) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819325087) (lf 1035933474257109044) (lf 12819325087) (lf 12819325087)) (node (lf 14967070879) (lf 1130534358689366042) (lf 14967070879) (lf 14967070879)) (node (lf 3244337) (lf 104464342564896) (lf 3244337) (lf 3244337))) (node (node (lf 6644080675) (lf 13422362664) (lf 6644080675) (lf 6644080675)) (node (lf 8412670172896167502018) (lf 1144016568390074426) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61030211084363) (lf 1130525564072607792) (lf 61030211084363) (lf 61030211084363)) (lf 3441003))) (node (node (node (lf 79791760605864921497911300) (lf 868363) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 6936768500368374268044) (lf 123159932829786) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15101190349) (lf 8486529217773582450784) (lf 15101190349) (lf 15101190349)) (node (lf 140754200461496) (lf 7305766411889671651336) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1187981) (lf 1117004866834595916) (lf 1187981) (lf 1187981)) (node (lf 12752191654) (lf 1008900880973856812) (lf 12752191654) (lf 12752191654)) (node (lf 52232909840411) (lf 1130493676355878932) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227913) (lf 11006148630) (lf 3227913) (lf 3227913))) (node (node (lf 120409073868947) (lf 1143997876691861528) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115557171361) (lf 981901273039798324) (lf 106115557171361) (lf 106115557171361)) (node (lf 17248821471) (lf 16442982432) (lf 17248821471) (lf 17248821471)) (node (lf 3309887) (lf 96768163708966) (lf 3309887) (lf 3309887))) (node (node (lf 29139809902627) (lf 119858310889516) (lf 29139809902627) (lf 29139809902627)) (node (lf 1646665) (lf 9371864833728054919240) (lf 1646665) (lf 1646665)) (node (lf 13429720636300764741676) (lf 138001460691006) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3506553)))) (node (node (node (node (lf 1597573) (lf 10201686040) (lf 1597573) (lf 1597573)) (node (lf 10847144907794593103878) (lf 109963645616186) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291233317385855918090) (lf 9150620998433449492552) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 140203773452463) (lf 1103503968053215306) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9887797121270128132100) (lf 139646432772107) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16040468655) (lf 94561490010152) (lf 16040468655) (lf 16040468655)) (node (lf 14295916691) (lf 1130493675550572552) (lf 14295916691) (lf 14295916691)) (node (lf 2105533) (lf 765688908372852748) (lf 2105533) (lf 2105533))) (node (node (lf 46732801122309) (lf 1117012563415990362) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015911211163) (lf 8412634126500250615852) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321741) (lf 138001460477974) (lf 6510321741) (lf 6510321741)) (node (lf 3293463) (lf 747682206444732442) (lf 3293463) (lf 3293463))) (node (node (lf 12819095707) (lf 7822320290746845429784) (lf 12819095707) (lf 12819095707)) (node (lf 14161600707) (lf 8486367067296275890234) (lf 14161600707) (lf 14161600707)) (node (lf 59930162274341) (lf 1130507971215212582) (lf 59930162274341) (lf 59930162274341)) (node (lf 3391829) (lf 12752191550) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1409392645) (lf 12482723847) (lf 1409392645) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 126456722931776) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12249124504285601153092) (lf 1035940071595622476) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 111830139851395718072385586) (lf 828743704423596040) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 385055) (lf 136348502523956) (lf 385055) (lf 385055)) (node (lf 12953460911) (lf 864793387331960872) (lf 12953460911) (lf 12953460911)) (node (lf 121510330671253) (lf 137998104707084) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153061709118554334) (lf 693635712381304852) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 18143619768341) (lf 1117019160485757030) (lf 18143619768341) (lf 18143619768341)) (node (lf 11732696719620923834398) (lf 1116987273641803820) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 105785658228184424664121374) (lf 1130496975293464602) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3309863) (lf 10335485978) (lf 3309863) (lf 3309863))) (node (node (lf 123705863905425) (lf 1008889886529028120) (lf 123705863905425) (lf 123705863905425)) (node (lf 125907840311491) (lf 8265096210403906191418) (lf 125907840311491) (lf 125907840311491)) (node (lf 13208400242012121219142) (lf 1130514568553513002) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3440993) (lf 111063962566726) (lf 3440993) (lf 3440993)))) (node (node (node (lf 73735) (lf 14630469643) (lf 73735) (lf 73735)) (node (lf 11068532859376786243596) (lf 125358016593996) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 7449862223) (lf 1144030862041235540) (lf 7449862223) (lf 7449862223)) (node (lf 2040053) (lf 738665111585325064) (lf 2040053) (lf 2040053))) (node (node (lf 1695919) (lf 1008911878707740736) (lf 1695919) (lf 1695919)) (node (lf 29140480991253) (lf 1035947767908483112) (lf 29140480991253) (lf 29140480991253)) (node (lf 48933972287513) (lf 1130525561656688652) (lf 48933972287513) (lf 48933972287513)) (node (lf 3219847) (lf 9932832788) (lf 3219847) (lf 3219847))) (node (node (lf 101165808427156) (lf 123155503644696) (lf 101165808427156) (lf 101165808427156)) (node (lf 9371810785588751483038) (lf 954873077803057204) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 17114587295) (lf 1130496975696117792) (lf 17114587295) (lf 17114587295)) (node (lf 3424565) (lf 108862389141536) (lf 3424565) (lf 3424565))) (node (node (lf 3422904355) (lf 15033172008) (lf 3422904355) (lf 3422904355)) (node (lf 8412670172895966150788) (lf 9150503900445091135552) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61030076604459) (lf 138001461477438) (lf 61030076604459) (lf 61030076604459)) (lf 3162479))) (node (node (node (lf 900799099506311300) (lf 16643981323) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707709974640019669132) (lf 136354072559706) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1843407) (lf 9372063005305799114848) (lf 1843407) (lf 1843407)) (node (lf 1007723) (lf 882780299661443080) (lf 1007723) (lf 1007723))) (node (node (lf 11879587985) (lf 1026937272333533268) (lf 11879587985) (lf 11879587985)) (node (lf 16711622809) (lf 1144008871808237612) (lf 16711622809) (lf 16711622809)) (node (lf 104576584825608357357895706) (lf 138001058529300) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3195149) (lf 12348751894) (lf 3195149) (lf 3195149))) (node (node (lf 981886983751221386) (lf 8412490000317058220056) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9445602264933595545776) (lf 1144030862041055284) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 17248821409) (lf 1130496975964553252) (lf 17248821409) (lf 17248821409)) (node (lf 3506497) (lf 909818390100131878) (lf 3506497) (lf 3506497))) (node (node (lf 55528894308389) (lf 11543593004) (lf 55528894308389) (lf 55528894308389)) (node (lf 48933166948361) (lf 8486457146985404858440) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676941) (lf 1130534361105285182) (lf 15906676941) (lf 15906676941)) (lf 3375485))))) (node (node (node (node (node (lf 155659) (lf 3506557) (lf 155659) (lf 155659)) (node (lf 125905692565637) (lf 13422362676) (lf 125905692565637) (lf 125905692565637)) (node (lf 110514207752328) (lf 8412697192288196706376) (lf 110514207752328) (lf 110514207752328)) (node (lf 61030076833871) (lf 16443277380) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 221195) (lf 94567328481320) (lf 221195) (lf 221195)) (node (lf 4228259887) (lf 136354475212896) (lf 4228259887) (lf 4228259887)) (node (lf 1679505) (lf 137998105485324) (lf 1679505) (lf 1679505)) (node (lf 2056379) (lf 999873890375893000) (lf 2056379) (lf 2056379))) (node (node (lf 1812111379) (lf 116557561544788) (lf 1812111379) (lf 1812111379)) (node (lf 34638576050203) (lf 9150422824656682041388) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245001371) (lf 1130534358286712852) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211535) (lf 13288128534) (lf 3211535) (lf 3211535))) (node (node (lf 4228128799) (lf 954846689523826712) (lf 4228128799) (lf 4228128799)) (node (lf 1597507) (lf 1144034160575987764) (lf 1597507) (lf 1597507)) (node (lf 6778806339) (lf 1103490771363348516) (lf 6778806339) (lf 6778806339)) (node (lf 3260743) (lf 12349423658) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335435) (lf 1008889888475185176) (lf 1335435) (lf 1335435)) (node (lf 26940786663461) (lf 125356808634426) (lf 26940786663461) (lf 26940786663461)) (node (lf 927853687049044106) (lf 954875278302806092) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2105521) (lf 1130534361910591562) (lf 2105521) (lf 2105521))) (node (node (lf 7527046280383705464964) (lf 1026915279751708683) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040452263) (lf 1008900880973791272) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 138001058430984) (lf 14698569875) (lf 14698569875)) (node (lf 1941693) (lf 12349177868) (lf 1941693) (lf 1941693))) (node (node (lf 83572884127876) (lf 1035951068658057312) (lf 83572884127876) (lf 83572884127876)) (node (lf 9224218816401005428890) (lf 954857686116761644) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14832853197) (lf 16845045782) (lf 14832853197) (lf 14832853197)) (node (lf 3277083) (lf 765696604954247194) (lf 3277083) (lf 3277083))) (node (node (lf 53330676293663) (lf 7822338305145354944536) (lf 53330676293663) (lf 53330676293663)) (node (lf 1613893) (lf 8043681238323460374586) (lf 1613893) (lf 1613893)) (node (lf 13134604257418382180388) (lf 137999850078246) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3178841) (lf 1507416) (lf 3178841) (lf 3178841)))) (node (node (node (lf 9463472261) (lf 12885426187) (lf 9463472261) (lf 9463472261)) (node (lf 102816082649251) (lf 116561655005256) (lf 102816082649251) (lf 102816082649251)) (node (lf 14832738501) (lf 9150566961834990714964) (lf 14832738501) (lf 14832738501)) (node (lf 2056419) (lf 792708304429301768) (lf 2056419) (lf 2056419))) (node (node (lf 1302673) (lf 981886982677020730) (lf 1302673) (lf 1302673)) (node (lf 864788446912544912) (lf 102261695397928) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1098999269653250196) (lf 1130493675819008012) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17249067233) (lf 87970862596116) (lf 17249067233) (lf 17249067233))) (node (node (lf 48929945346057) (lf 139646433312779) (lf 48929945346057) (lf 48929945346057)) (node (lf 140200686117051) (lf 102261695397940) (lf 140200686117051) (lf 140200686117051)) (node (lf 15101321423) (lf 1130511268944838682) (lf 15101321423) (lf 15101321423)) (node (lf 3195179) (lf 765699903489130528) (lf 3195179) (lf 3195179))) (node (node (lf 1008911880453079192) (lf 9150620972045170425880) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 125908377215173) (lf 8486484160886587736122) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407143297191) (lf 16845717546) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424613) (lf 1071967769371279434) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1368199) (lf 15301640199) (lf 1368199) (lf 1368199)) (node (lf 95119232770189) (lf 119860995244116) (lf 95119232770189) (lf 95119232770189)) (node (lf 1958095) (lf 9371954915616207143002) (lf 1958095) (lf 1958095)) (node (lf 8523800679) (lf 7305676339897124077576) (lf 8523800679) (lf 8523800679))) (node (node (lf 3288473613) (lf 954875280517398604) (lf 3288473613) (lf 3288473613)) (node (lf 12819308723) (lf 1144039658134208552) (lf 12819308723) (lf 12819308723)) (node (lf 66526426767385) (lf 134700106694676) (lf 66526426767385) (lf 66526426767385)) (node (lf 3318163) (lf 84668301131798) (lf 3318163) (lf 3318163))) (node (node (lf 50031738707987) (lf 139648178307096) (lf 50031738707987) (lf 50031738707987)) (node (lf 175926222913568) (lf 954875276826345524) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332690018337) (lf 1130511269347491872) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391803) (lf 96768029491236) (lf 3391803) (lf 3391803))) (node (node (lf 15235063971) (lf 17046683688) (lf 15235063971) (lf 15235063971)) (node (lf 98531217785703672605851654) (lf 8486511185782886891584) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941613) (lf 138003608961118) (lf 1941613) (lf 1941613)) (lf 3506547)))) (node (node (node (node (lf 548883) (lf 3408255) (lf 548883) (lf 548883)) (node (lf 125355399856260) (lf 15033172020) (lf 125355399856260) (lf 125355399856260)) (node (lf 50032947060803) (lf 1008916274808094792) (lf 50032947060803) (lf 50032947060803)) (node (lf 13503584176538181550126) (lf 138001997561926) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1269899) (lf 112159246352424) (lf 1269899) (lf 1269899)) (node (lf 7449468971) (lf 136354743648356) (lf 7449468971) (lf 7449468971)) (node (lf 1843345) (lf 1103463281693196296) (lf 1843345) (lf 1843345)) (node (lf 2105595) (lf 6272586616372495335436) (lf 2105595) (lf 2105595))) (node (node (lf 14161191059) (lf 1008926172627337306) (lf 14161191059) (lf 14161191059)) (node (lf 11585104751532957843482) (lf 8412580083304722071596) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9224362949183415074970) (lf 137999715434518) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178773) (lf 6272613645666841002010) (lf 3178773) (lf 3178773))) (node (node (lf 6375596059) (lf 1035911484024455192) (lf 6375596059) (lf 6375596059)) (node (lf 5570650179) (lf 1035953265466703924) (lf 5570650179) (lf 5570650179)) (node (lf 15369789635) (lf 1130525563267301412) (lf 15369789635) (lf 15369789635)) (node (lf 3195211) (lf 11409227818) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597603) (lf 1143997877564981272) (lf 1597603) (lf 1597603)) (node (lf 1333091880732508196) (lf 139650460008506) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1679437) (lf 981896876067078220) (lf 1679437) (lf 1679437)) (node (lf 974931) (lf 138004682096728) (lf 974931) (lf 974931))) (node (node (lf 139271) (lf 1116987274916986924) (lf 139271) (lf 139271)) (node (lf 35737416605737) (lf 1116987273641295912) (lf 35737416605737) (lf 35737416605737)) (node (lf 48933972254741) (lf 1130514566271811592) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826975227967) (lf 111060070252556) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 116558434312324) (lf 1117015861950873696) (lf 116558434312324) (lf 116558434312324)) (node (lf 12953559213) (lf 8486511174787770613804) (lf 12953559213) (lf 12953559213)) (node (lf 1826911) (lf 2056214) (lf 1826911) (lf 1826911)) (node (lf 3244321) (lf 101165405241370) (lf 3244321) (lf 3244321))) (node (node (lf 10625612834976808763408) (lf 8265096191712208519192) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 46734412161093) (lf 9150485882748046737466) (lf 46734412161093) (lf 46734412161093)) (node (lf 1099008066820260004) (lf 1130534359494672422) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3490139) (lf 909831584239665214) (lf 3490139) (lf 3490139)))) (node (node (node (lf 10000375941) (lf 13691347020) (lf 10000375941) (lf 10000375941)) (node (lf 837765199679471754) (lf 126457259802696) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8707854107422429315212) (lf 1008922871877861460) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859763) (lf 74772696449032) (lf 1859763) (lf 1859763))) (node (node (lf 1433739) (lf 1035930178205564986) (lf 1433739) (lf 1433739)) (node (lf 3557187603) (lf 1026932871938015272) (lf 3557187603) (lf 3557187603)) (node (lf 1720518) (lf 134702523580428) (lf 1720518) (lf 1720518)) (node (lf 17249018049) (lf 765693306419363860) (lf 17249018049) (lf 17249018049))) (node (node (lf 48930482233353) (lf 10200973336) (lf 48930482233353) (lf 48930482233353)) (node (lf 140200686117039) (lf 981890277923356724) (lf 140200686117039) (lf 140200686117039)) (node (lf 140202833862815) (lf 1130525562596212762) (lf 140202833862815) (lf 140202833862815)) (node (lf 3391789) (lf 101165807894560) (lf 3391789) (lf 3391789))) (node (node (lf 1335331) (lf 426024) (lf 1335331) (lf 1335331)) (node (lf 117111747289221) (lf 1026922976736215098) (lf 117111747289221) (lf 117111747289221)) (node (lf 130857387475110) (lf 1130512369932877872) (lf 130857387475110) (lf 130857387475110)) (node (lf 3457383) (lf 15972810840) (lf 3457383) (lf 3457383)))) (node (node (node (lf 40134926082057) (lf 15436177510) (lf 40134926082057) (lf 40134926082057)) (node (lf 103915728511117) (lf 14227947604) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966972615) (lf 9371981937213971415130) (lf 14966972615) (lf 14966972615)) (node (lf 206716307144792) (lf 891813890416492552) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 9731940489) (lf 1035940073541779532) (lf 9731940489) (lf 9731940489)) (node (lf 104465954128038) (lf 918828887084269612) (lf 104465954128038) (lf 104465954128038)) (node (lf 52233044189211) (lf 1103469879568367636) (lf 52233044189211) (lf 52233044189211)) (node (lf 3383707) (lf 765702099425329174) (lf 3383707) (lf 3383707))) (node (node (lf 85232590957989897410068490) (lf 954846689523728408) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691389089) (lf 1035940071326974004) (lf 106115691389089) (lf 106115691389089)) (node (lf 1585320401457315872) (lf 134700912541728) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3211583) (lf 909817290588504100) (lf 3211583) (lf 3211583))) (node (node (lf 12013887651) (lf 109962706092076) (lf 12013887651) (lf 12013887651)) (node (lf 15503777987) (lf 8412634141893413404744) (lf 15503777987) (lf 15503777987)) (node (lf 7315693645) (lf 1130512370872401982) (lf 7315693645) (lf 7315693645)) (lf 3424633)))) (node (node (node (node (lf 1138821) (lf 123154362793995) (lf 1138821) (lf 1138821)) (node (lf 10846892702916925472774) (lf 16643981364) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 58829979607107) (lf 1026930673317609544) (lf 58829979607107) (lf 58829979607107)) (node (lf 17114718415) (lf 1130534361642156102) (lf 17114718415) (lf 17114718415))) (node (node (lf 9887797105876965343236) (lf 126450682626059) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11879702699) (lf 16643981418) (lf 11879702699) (lf 11879702699)) (node (lf 1745107) (lf 1130488177992351752) (lf 1745107) (lf 1745107)) (node (lf 2105589) (lf 738667310608580620) (lf 2105589) (lf 2105589))) (node (node (lf 1220629) (lf 1035947770391609434) (lf 1220629) (lf 1220629)) (node (lf 103916399583387) (lf 8412616112101741101100) (lf 103916399583387) (lf 103916399583387)) (node (lf 6241869909) (lf 16443179030) (lf 6241869909) (lf 6241869909)) (node (lf 3211543) (lf 738675007189975066) (lf 3211543) (lf 3211543))) (node (node (lf 10805829787) (lf 7527109335172172431384) (lf 10805829787) (lf 10805829787)) (node (lf 14161584323) (lf 139646433312820) (lf 14161584323) (lf 14161584323)) (node (lf 1035953273856082082) (lf 1130496976098770982) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3490125) (lf 909823887658270768) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1409359877) (lf 1105972) (lf 1409359877) (lf 1409359877)) (node (lf 58827831877675) (lf 119859653066816) (lf 58827831877675) (lf 58827831877675)) (node (lf 51132458688525) (lf 1026932872340865100) (lf 51132458688525) (lf 51132458688525)) (node (lf 811091) (lf 16846274670) (lf 811091) (lf 811091))) (node (node (lf 253963) (lf 125351036878859) (lf 253963) (lf 253963)) (node (lf 11215908654132681310224) (lf 126450682724392) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 102762974726246480931749908) (lf 16442785800) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 14093884496544902398014) (lf 101165002047508) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1252017190694215686) (lf 125351439925259) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 69823350956079) (lf 9150611975841031946284) (lf 69823350956079) (lf 69823350956079)) (node (lf 69825364451407) (lf 1130493676758532122) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211559) (lf 107762474844186) (lf 3211559) (lf 3211559))) (node (node (lf 123705863954585) (lf 9371900836136794882072) (lf 123705863954585) (lf 123705863954585)) (node (lf 117111478853827) (lf 8412634134196832010298) (lf 117111478853827) (lf 117111478853827)) (node (lf 1892455) (lf 1103489672254357546) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 111063828348996) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221666949) (lf 14228217940) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416811) (lf 116561923440716) (lf 59926672416811) (lf 59926672416811)) (node (lf 7449731147) (lf 9371972926716181774420) (lf 7449731147) (lf 7449731147)) (node (lf 958565) (lf 828750301493461000) (lf 958565) (lf 958565))) (node (node (lf 1695879) (lf 1116994971229945914) (lf 1695879) (lf 1695879)) (node (lf 1466515) (lf 1117009263874179112) (lf 1466515) (lf 1466515)) (node (lf 66526963769429) (lf 1130514566540247052) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162371) (lf 882786896731209748) (lf 3162371) (lf 3162371))) (node (node (lf 101715631349897) (lf 112160387203096) (lf 101715631349897) (lf 101715631349897)) (node (lf 17114325179) (lf 105560230330420) (lf 17114325179) (lf 17114325179)) (node (lf 140202699612367) (lf 1103472079396962336) (lf 140202699612367) (lf 140202699612367)) (node (lf 3309873) (lf 882793493800976416) (lf 3309873) (lf 3309873))) (node (node (lf 2886000675) (lf 13690830888) (lf 2886000675) (lf 2886000675)) (node (lf 7822338331541218279556) (lf 9372062984415078187066) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61030211084331) (lf 16443113520) (lf 61030211084331) (lf 61030211084331)) (lf 3457387))) (node (node (node (lf 110511187370117) (lf 1138794) (lf 110511187370117) (lf 110511187370117)) (node (lf 8707709976289488486564) (lf 125358956118106) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1695949) (lf 9371972933313251541088) (lf 1695949) (lf 1695949)) (node (lf 16712106168) (lf 855758701897170952) (lf 16712106168) (lf 16712106168))) (node (node (lf 10805715081) (lf 1117004867103031372) (lf 10805715081) (lf 10805715081)) (node (lf 12752142502) (lf 1035922479140732972) (lf 12752142502) (lf 12752142502)) (node (lf 50033349713947) (lf 1130494775867523092) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260681) (lf 93464394285078) (lf 3260681) (lf 3260681))) (node (node (lf 837756402512576650) (lf 774702702281457688) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115288670369) (lf 1008922871206674484) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101321377) (lf 16845635616) (lf 15101321377) (lf 15101321377)) (node (lf 3350935) (lf 12349390886) (lf 3350935) (lf 3350935))) (node (node (lf 55528894275619) (lf 123156845821996) (lf 55528894275619) (lf 55528894275619)) (node (lf 48933166964805) (lf 8043735289215570313288) (lf 48933166964805) (lf 48933166964805)) (node (lf 1941733) (lf 1130525565012131902) (lf 1941733) (lf 1941733)) (lf 3539321)))) (node (node (node (node (lf 1204359) (lf 83565568262155) (lf 1204359) (lf 1204359)) (node (lf 11745419427) (lf 112162668904506) (lf 11745419427) (lf 11745419427)) (node (lf 99740291233317385788735498) (lf 9371981927318366765128) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1144045712428351662) (lf 1130525565817438282) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 112711552868493) (lf 837764092583575559) (lf 112711552868493) (lf 112711552868493)) (node (lf 11745452199) (lf 864785690750451752) (lf 11745452199) (lf 11745452199)) (node (lf 1794259) (lf 1130494775062216712) (lf 1794259) (lf 1794259)) (node (lf 2007277) (lf 93467883945996) (lf 2007277) (lf 2007277))) (node (node (lf 10182836929063844724740) (lf 1117012563684425818) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 102816351084699) (lf 918828889097732140) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241820749) (lf 138001863180310) (lf 6241820749) (lf 6241820749)) (node (lf 3326231) (lf 6494019610548032061466) (lf 3326231) (lf 3326231))) (node (node (lf 14966579355) (lf 8265042148516679974936) (lf 14966579355) (lf 14966579355)) (node (lf 15235342531) (lf 864793390150582330) (lf 15235342531) (lf 15235342531)) (node (lf 13134604257418382426180) (lf 1130511269750145062) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3424597) (lf 13289062470) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2483134469) (lf 12483354682) (lf 2483134469) (lf 2483134469)) (node (lf 90068884532267570048622602) (lf 12885770304) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13758980293) (lf 1117004865827848268) (lf 13758980293) (lf 13758980293)) (node (lf 2056437) (lf 7453151213295266594824) (lf 2056437) (lf 2056437))) (node (node (lf 647215) (lf 136348770959412) (lf 647215) (lf 647215)) (node (lf 106114751766673) (lf 900822184887795752) (lf 106114751766673) (lf 106114751766673)) (node (lf 1098999269653364932) (lf 1130488178260787212) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1153061709118554302) (lf 84672327663636) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 13745439023113) (lf 1144040758250029158) (lf 13745439023113) (lf 13745439023113)) (node (lf 11732696719070832476190) (lf 900822184887795764) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 12913288357382577569822) (lf 1130500273828397082) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3408169) (lf 1071941381092212762) (lf 3408169) (lf 3408169))) (node (node (lf 123708011454617) (lf 9150593950447406153752) (lf 123708011454617) (lf 123708011454617)) (node (lf 125908377182403) (lf 954865382698156090) (lf 125908377182403) (lf 125908377182403)) (node (lf 13208400242012121219110) (lf 134701583630378) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3490145) (lf 13288276038) (lf 3490145) (lf 3490145)))) (node (node (node (lf 188423) (lf 14630871130) (lf 188423) (lf 188423)) (node (lf 97318390292645) (lf 126457528238156) (lf 97318390292645) (lf 97318390292645)) (node (lf 12322920488879339946054) (lf 9372062998708729348180) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 2007269) (lf 90169080578056) (lf 2007269) (lf 2007269))) (node (node (lf 7600842271574581133446) (lf 1116998270033264704) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1387172460461703204) (lf 119853881704488) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 66526426865689) (lf 16442818572) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227907) (lf 130851816718356) (lf 3227907) (lf 3227907))) (node (node (lf 101165338624136) (lf 125354526933016) (lf 101165338624136) (lf 101165338624136)) (node (lf 1581121) (lf 981894675969933364) (lf 1581121) (lf 1581121)) (node (lf 9371954918371161129118) (lf 1130500274231050272) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3473717) (lf 909815091565248544) (lf 3473717) (lf 3473717))) (node (node (lf 6644129827) (lf 15301640232) (lf 6644129827) (lf 6644129827)) (node (lf 8412670172896167501956) (lf 8412670166292385923136) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 109412288176133265261609034) (lf 134703329247300) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3285391))) (node (node (node (lf 900803497552822404) (lf 16644137080) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8707709976289488437388) (lf 139652607492186) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15101173961) (lf 9371981942711529554020) (lf 15101173961) (lf 15101173961)) (node (lf 1007707) (lf 891787498916200456) (lf 1007707) (lf 1007707))) (node (node (lf 1319057) (lf 1026937269984591883) (lf 1319057) (lf 1319057)) (node (lf 136902151184537) (lf 7084387488397454164012) (lf 136902151184537) (lf 136902151184537)) (node (lf 104576584816600607743361050) (lf 1103486372243030036) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3244301) (lf 1507350) (lf 3244301) (lf 3244301))) (node (node (lf 8043618172539877081226) (lf 8486276976612030644248) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9445602264933595545760) (lf 1008926169741606964) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1153045214564941984) (lf 1130500274499485732) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3522881) (lf 111061815083046) (lf 3522881) (lf 3522881))) (node (node (lf 55528894341157) (lf 136350985551916) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490512069) (lf 954873079279550536) (lf 13490512069) (lf 13490512069)) (node (lf 15906676909) (lf 1130512371275055172) (lf 15906676909) (lf 15906676909)) (lf 3391869))))))
set_option maxRecDepth 524288 in
private def p30283 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34f2668ce3705d60a9403386950d1e1a1c34180891b9633441c2835d018e06040d0819d1a32358c6f39091027604f403c804919f933466e58e37014e0bac85482a50332350c66850c580e2378e00181309a8734640338d430316042402f80e704aa0a3c0448de301fe037c22887569bc7024c45685dd1bc5350e8388d42a0cf1bf43a9c7fb0ea5372e1758dcaa0af1a146658d7d1a7a36f46e1825b20cd029e17580a7054a38dc82b90cb030206840ce81992189433e3f48718a18b02348628d831b96433c028806700f204ec6f3c2891a32358c6a1805f021203b40988de70e321fa438450cf9b063464848cca700be0a240758d631a86379c0a181092121432e1529057014e0784046806701be089432384630b911d5e06087090dc21c6409c46e781821c3415ac2b50dce1d5a834d0691a9e064c68450698316063c69550658bba348a6c1c087011234f2594c1e1074b014410440a7854a023486280671c6e1a5434886870d06192c3248277219e2ca41ae835f05d6415c06f907120d2419408a8d831b6634646e58d43051e062c0438451011a1924323805f20da03ac653804708c2118c053901108920e92864cd3d0316344a6c1cdcb2192360a832c08d20c943261298db2a18f1fe438a506985d6432c02390c896531a5434882a5011a431413b8e37018e06040d0819d03324344044828f20d22ca417590c7008e028a834c0671afe343c69b8d591b1e03b422e9095027604f40a18cf5193a013c03c4b299c6e0a9404690c521a20a3c0448199033a06840c080c70d2a1a4413b86851652357c69f8d151baa11748348ca3008e029c2208dd10bba13d456f509580be4252834c05f007203a40a18071018241a43784b299c6e0a9404690c521a2074c0cc819d0342060406d86950d2209dc12982eb21a6023434280af01da2ca483f8d6aa1a70a3c04490d30ea21b643828de79a32379c02f845d0181434e14782b2a1a30bac6d950cf8036432a866c7df0e4d2ca614780890d0a115c2ee8b29047a1d1c36e8707018203b469a84f51ae5432e34a8691054a0234862827705d6415c05150c99b06431e6e5822d194d415e34a868f0d0e1a0c06380f120ad2b163438683046e2b243028ac4a18b1a1c0f4824ea1870ffc1ec50c181821c24370873920dd42fe1ae90bd86da0bca85dc28500c242e606087090dc21ce410b5085a10a1cd285bc18b026142d615282f2a1670ac480d8216a1631fe439a50af80ca01e2856c7fb0e4542ae08484f502d542a634a86910d0e09ec13f90a781220a8485150a584fe428e0f1824ea1431fec383509f83321a1c341829b06e30dc41ae509d8e5606c282cc6950d1e1a1c3419058a137192c03382f2a133031c16350978d0e1a0c0cc836f06b94256084909381824246384908f8dc21c64099508d833a4122845c71b0fbe1cea844c13100e2421e38a90858ff21bc2841c72d0e231fec38850818d0e084e0488212a0ff110421450098126402283ec6e70e7941ee81084d2a0f3055c0238078a0ef203c83ac8010fa541ce39e80c10dce1c32109c2a10495082e105801b042541c6343868502f7023c0bd506f83ae085a836c2b120d703043a890698ff21c12833c4f513e9419602780a2a0c71a1422c845520c3385c8108e26a0bf0a6c314505d8c92133203fc06500fd416e03382a503c2089282cc0c901f2415e1c2835ca0ab1a44323863f009601342d950538cc61ad47ebcfd70cd54146299856aa09f0074826c02f0411412e0268ff08ddf202c37787fd8ffa1a32824c6870d0a05fe047817e9fb3198c7ec504781b60d7235fc6c50c221afa81dc2f905aa0bc21e0c661078214b425f41eda0761d920f5c1eb03da194a376c6ed0fe94116332866aa06b198c81e475ba06a1d92375c7ed0d9f20043ad46758fde1bac3bd836285f7197436782fb0ce9410e32e86cb0ce141060f38030a07f06ac1b2503d8cf61ada81dc80d0eb14036170875d8d1a40343ae50398bf21aaa3cfc7f10f3d40de34186be841b015410647a9901a1ea281ac80d0fd540ce32e8670a0631fc43ae42bd858a0af406f502f805600b42cb502d83e20a8c124502b853e09223dec56b0fde1fc43de50298cbe16b435284be8ce71b0c3395027803200b41eb502583ca078c80c502380ca03e403c4ff987363fe2810c09308d20e6c216501f824e00ac107501d8566406e39a87f90ea10c9e343832d064d40663438326a02f0cbc35550158196036c0e250138fbe1c6a808c0d101ae00c2807c68d0f8e40363f8880283cf07940f38652a017024c65a900988d610b2803c47301bd401632684cca00703dc032815700f1400606281cd81a607220e3c1cd018e071a7ffc65d0ce93ff6341868717a93fee03280f900f93fe60498469084915f62be857b0d5515d62ba8ff78ae61aaa7faccaf09ea32d27f4c093072a3fa27f9c46300d20ffc1c983f29fe3019407d840500f93fbe0cd857708ca157a7f6c06508c6100c1f94feb80ca03ec202807a9fd310fc23084249fcf1a341b187ff10021de27f2c5190cfe10442f58fe389f21a343d48fe1901a1ff27efc6550cda16847eec7ed0f8b20043e24fdb8a561aaa245c67f0a32104427f447988f2122c06f4fd98cda1ad47ebc7eb1fab20344054fd3822605e27e8c65509c219ba24ec49b093a00c2335c6550cd5) (ReplayFast.packedGroup 6 0xd9a80ec33506c51ade6a990590d6d33d614b824e99d31a1c88649cb822e056a35bcd5300d61adc82b815a8d6f354c04786850d0e1adc88d81490286407467449bd99ea187a35bcd53137a067c0ce86b706be1a0c4e5910f223a347469586b121da34ca88ec6871aa6023c34281af2223040c0be510f8d06272c6b28d730d6243b46bc49bda0e2354a4dcc80f0ecf20043b341af80ba03a40c281af0262266e867872e93331f7c3a549918292342a35bcd5313c64474887899b0d6e0d8c116911113211ade34289b90d0e266434189cb0d2619e434787790efe20043c0876710260c3431886b70a5e14cc2bf89bca23b446c0a4814320ae33a288dcd0b027e33c682b8cf0a2330b04104510f8d061a1c887511780aa049a381c74d0f6e1c0a69bcd37222b03cc13682c6a2271fbc3bd51118cf21a0c34389cb1332266c19a81eca21f272c4cc8335133544360f4829f049d442e50a8963023629ba884c3f91a8d1b963a680130f6e1b92880c66d21ff1a343f688010ffd1d063f08740a1ef192426950f58fbe1c2a6b8cd711a16053c64a4d71828e051464d4d279a4e35c40a18cb2a1db1a543478623070143ae1f684d28ddb1bb43d150e98cc619b26f3cde71b311eae40087aaa1bf14bc26647ef8fe21fba3cec8010f3942ee32d82cb05c1425e32582f6a11b0b2c16f506d9be2115c6fe5059832e41c282bc08f0d0a1a1c80ec10b02f9202e406880b20693fd669e85dd1a951b863708dea9afb031c07b90589ab73fd464b4d0f89a633f634286831fdd33b623380de955b11cc2af4aa580be370c67e819302711b8615586e11bce0aa4552909719da0bac6888d5b155a327c0a1894c955b01245564cf788b2115487b4ced8552425c1758cec99eb171c2694ced9a22356c8368cf695d7042c8464aa585561b846f3833305fa180c57546e186661b843018aa505fa2baa648c6830d0e415a0f6c65b03d92bae33c868313d228044ff865b1fb12a9655286e10552425c1558aad0092012c87a894d15d633d409e8d0e955b019487f4aa59afa1b841549097210243c45528019211a360c676901d155a08ac8818c9b192a0154648906d827a2532676c6e105521a0c3438cec954b1b8415486830d0e2a94676cced20af0be41ae4ced83424172552d081154a42346c186e10552425c8788d7d203a33b4556501d99423574689822b028625a2556c2a9050a018434181d72176114430f85b7203a434a552c6e10552425c8788d7d050a085403090810d0a1a0c0158025005a41b406380db0342187c21685b7033a028c6c182092206415c3428aa5155a41ac20a90dea0db00b4012802b0dc20aa484b90f11afa0a1410a806121021a14341868706ba0d7c1049103154a2ab4442906d08a2105430f842d0b6e437c6de4d7d8dc20aa484b86850d0e06040bd8ae883db0b2c0f64ced845632e2574d0ed1a12060c68549758ba2408486f4973826204240828cec912f08f440fc0c121421d1a3a2c7f90e891b8615590ea8db335f48748cca8c1738dc6f38897197203b4343822b0c160244150824b049e42a4010802b005e423436c910d010e207c0a18d088db31a14228845708ba10b470f80f50342037a305c22b01da01843418ae90dc2114422b845b2182182c36c86f12202348c0a189750c1225ca880c685204243cc6908035028601c2860c6851b7a40846dd4ae98112207c0a18d128dc308ac076806105121a0c06087050e121b6437086f10e722b14689814300e225d44b980050c0a0862562c0610512430244bcde700c238dc14480a70d0a191c880910921e2326c115910b1ad640842e88d6908b616e444b8ae9221a3574562906aa2170184144808b08ae030438486e10e72442c6ae910d81220a84343824f039e42ea885c061051241ba884c199212e0dbc06481c2a20f075c2dc821ca20b04243ab5103844e08ac64e4d7d84b609546be5101a20206641b780f70385440603290f521ff03ec03c50f5808e012c8548cc31ab2096c575c22713991bd63f486f48c17018414486830e0a1cd4060845708b6439c11590d30c0e182c57550e78d0a32bc8108caca0f3018411590e69bcf029c6f390790d0a1a0c68890f5030a064c6ad8fef1b51379e3438083010e022469c8d97033a379a83cc0e101da03ac6ad8c9f00ca41e287ac0a71a2243d471b90f905121d5a87ec05f026543ee0a181aea1f31a1422b845b21ef368c8108da08eaf017c3ab507981d6039c64f9079199143d6081810921e907b616f81ed06191d964068764a1eb423469c50f38d0a024c810842908823352878c0ed01d6326a877c65b05be1bac33650ed830a062c69a47538e8e1d4c15950eb8d221a3c31450e984a6331a873c03700e14396325909705e5419e83380988dfb1fec37e506ba0d60aca7f0c63d0d1a3f843f146ef8dde1ada871c6550dde40d236ec08b00c21c1c38486dd0dc21c8c39c8219001a05aa870c7fb0e8d437e6d18caf21a603ac80e50dd8306030404b90db8e0a1fe437d507f88c241fa86cc45708b6383286bc709018143563f487848f131cf43db8788a1a7075c10c507f811a1a1483f50cb8c960bca848c38d07d1379e82482a10056093a6e5c68508ae116c6e890211b9d33468108e10814f029c854908105d633446d94d438d0a1a0c22e8fef1b8533f60818109211a)) (q (ReplayFast.packedGroup 6 0x418c060870b0fbe1dcc19d41dd835e44a4053915b0dce26446c1818101b6033402e8685228e07746aa8d792266066c6998e330212418c06087070e121fec3f487230f0a05bc27a8e27204210b470b8387072a0f941fc8e0a83bb01744c881af0dce029c894915b228e360c0c080db019a1a140ee84f70bba106c06087090fd21e1466889bd1a9640842168d49070e0e5488483e499a3106c06d80cd00ba1a143588605190e066c6b59021085a35a41c3839507ce0fe46b34c8781b6033402e86851c3e40842168e11070e0e54702441b8d0a44f422e841a937b0c1c4c881af2252360c0c0805d01821c2c3ef8773067d1abe084816889ef360c0c086850c92357469e8d43033603046e1870b0fbe1ed429f89bc83bb360c0c08d5303ba35746a181dfa20a344a0eec181018e033434283071ffa1abc35881dd03be1d1c3fd8707018244f420dc45b0336334212bd0211c3d077e343823f055e2b1a0eec6850d0e2f2433c845709e213dc06087070ff61d1c3c78241047e00440ef81dd04a2095412b841b1fc210bc0548c86a28f44a46c18d45a27635146fb8d1d021206048a38756a11f042484746e78d1e1a443738628a293050c88d50d9a1b2385c2298e2696531c1406046e78dce455c12a8251035e452c8a48b2919c1452e373915704aa06bc06d80d90d06187c2e389912252360c0c0805d1c2a452c670845320fe388a8abc1af15ff44a46e346e7835e44a46e38691035e1a548948aff04f641fc06d80d90d06187c2e381a51322360c0c0805d0506455c0d08dfb22ba0d846a48d4b08a61b9a8aec2830d1e1a440d7869522522bfc13d907f034a26446c1818100ba1a1434383811bf60d8418386e717362e7c20a8e2295ff06bc0d2912913221a5434786870dc20e046fd8d531b8e0d841838afea2b7454c1438db4a29744a46e3828301821c143fc8751229637ec8acc2eb1bd5455e0d789911bd60bac0d1515581d6188c6af51478d0a115422c8df1204237ba6ced14705260a546ce51479b5e0a446fe5143a0fe3392668ccd11c3d38168a38e04a2830944159453f8d6213d429f50738076025a697c5dd179108668398218835f06bc697513f81b2033434381cf03ae093c689513d8d0a115c22d913ea03717746da42b7a0360ada89dc19b034235920d7d089035e03646fd90e51aed444640087e50c794226325907b86660bda6a7cd4f033634d210dc05d045200e403841af8436050c0d789911aa506be08481ae9b270c1c19d47558dea1d526bfc109010e44e269bd08f0e49086e1af821b1b5933c604a8cc8999b00d404a421b9322354c0c0860719e2050c074805d010e446c38a871b0ff21f7c378870b0e76086c6668d7f006a08a40384607828603a411582850df1086e02e81430302446c38d87df0e761c543fc86f101d2036c06c86830c0e364c37c80710526001401c8d37043616dc30f4d93845244f269bcdc9224e3652303c05d0286060488d871b0fbe1d2c39d870b010e03a406d80c701b21a0c0eb828b018208742db82c70c3e094411e823b2276181c18381a11bf933c60a180e90302036402e8cf1010e446c38a871b0ff21f7c378870b0e7634dc11582291afe44546c94d7f8302036c06c86831afe075c14580c1043a372c2db861f1bb534de0a180e90302036c06c805d0d061be4038828505160a4c00280391afe086c89785b70c3e3722678c14301d226440c080d919e21be4142828b1a7e44bc69e4cf19322036411582291a6e34fa4c8d143033e036c06c868322524224678899108ba1164831861f0b8e3852678c6850c92022404589bda0f636f24c8d129032e067c0ce818100ba26446da8d5d01d226f467880c0937b44a406d80d90d06192414a89bd1b9133c66978197225244446ae49919a5e065c8a08991028633c28a0d1411a5e06740c080db01b2034c066805d0d0a1a1c0be802b005a040c21681310e361f7c385878701820a3414782251be237f42db85c7212237ba8a0c19700d603a487880e32282357a8a9c28d050637328a0c1630d6e065c0748cc320fe45046b55089a25234bc0cb819f033a060402e8df71ae6370c0748089051a422406091118e121fa438c9110a113067c06d80cd0d0a1a1c8a890891c3d454606d80d90d06114c22b8e111c66453e2e3861ea287450c6d64cf78d0a33da8a6c2951b9145062ee9140a2970d8415b5149845a364a8a3c3f907cd43162db82248c1f1ac43075089885a00b40be46f980ba1be43db873d042e003400290888df3017437c871d2189451622e9062a2870674325821505ed45063118d78a27f35ac8108d68a27b364c8938dc6a2230604066805d0d0a1a1c0a19111026144ee14581d701121a0c385873b018208742db86070c3e418c719513982d2446c89bd0cf0e49428600980c121421b6a89ac7b70e9935fe3438d7f1b62428e04890a2a26744cc6aa512783c6449a899c3071b9144c60f1827a8f171ddc3c5512f811a1a1c131824aa1b7436c060512d83c60822895c707018125ce342868712e604c40479110a253024467451278d0e024412f824c932304fc4c8512586da0bda693cd711a4d448e31185caa2430c1c0b4511f80ba038c04a8073223b1bd437f511b821204c2887c30704754436341868721db0674874c29b06b94166044823aa0af19548744367855e) (ReplayFast.packedGroup 6 0x41b41838bcd179213dc3048d789a3305ac0b68109060e3472668c0d901b606bc19d81a11a8a26448948d83030201746a18e0501811abe68e8d23082e3ff220dc0d901b606bc19e86e71a6d0cf60d79129067a334406c80db0676351471b828f21a10cf666881af03ba0cec12b8167132244a46c1818100ba030419e82eb1c6e26440d791291b06060402e80c10e0e1fec3c781670d0a106c35790211a32003c0848ffd1a4534666b18991035e44a46c1818100ba030438487e90e323462357c33b1bc1106e0d791291b650cf638387fb0f1e1c8c6c181810d0a05b40b5800f067a0c1c6f78dfd20423ff46f8433d8e161f7c3da8db51aba370c6e486b10a7a159c6e04167867607744c881af2252360c0c080db01b2017434281670332066c38d8d45067a095c18380c10e0e1c2c3fd87df0e461dcc668841b20421abc831cd2b09ea348a68fce3309ea26f220dd129067a0c1c70b90731c21059e19d81af0302036c06c86851a3e06846a2816720c634dc81086e720da0c1c83084f70835418669984571a4513de02e84f69a6f068419d8991035e44a46c1818100ba35a469090610212050c69b5063a25236ec3738d429a8b3514146828f1bde1b9c6fe4d45a25236d46dd86e71aed059e68f81a1067626440d791291b06060406d80d900ba1a1406087070ff61c8c3a3906120421b9c702816702d20034084824120ca34ca0b3cd1f1c0a1c243f48719034206040b383071a8a3592702c7090fd21c6470250619a4236ec6f781092241106e20d8d789a87430422b8dc89a3f0cec0ee8991035e44a46c1818100ba0cf412b8d1f1c6e0a3c06087090fd21c646a18d2b229235ca6a1c1af22520cec19e89911a3e38dc14781dd04ae360c0c0868509ea41848108d6b1a86348a830c33b132206bc8948d83030235a46908d438286425268fc1af1322068c175833b01b603643738de084af1a1431191451c22454412b49bd8d0a418238dc6851bde37dc81084f51be10cf686084f51b850cee4c881af2252360c0c0805d19a2350c19d8d551a7a418c14780c086770cec66881af22521a14343833d137a1c6c5e48d4f034236d46fe90910bba37c238dc33d137a0cec0c0805d0e36068489d84f71a391c6e19e8d4319a226440d791291b06060402e8e371a3e0304147871b218b04246894d1f867a347a4dec33b1a8633444c881af2252360c0c0805d218a26f406090dd1a9d26f619d8991035e44a46c181810e0e1fec391816b021226f468e50c58676350c6688991035e44a46c1818100ba059c86280c10e3643760d08db5051e37f238dc1af2252060406d80cd00ba1a1471b828f1aba344c6e184f5190e36f438d842d0fbe0e1c1ca878707ca0fe46dc50c58676060438487e90e32347c0d0913b1a8b321c68e4d1f8e121fa438c81af1322060402e81a305d6358c8a48d43035e036c06c80d3019a1a1469584f51a4610b46a283951a3d42464c881af2252360c6a1818100ba0cec6688dfd1b6a0a3c06080db01b2034c0668685085a35141ca8dec9a33321c68c50738d620cfa831cd4319a206bc4c880db01b2034c06686850d6e10b46a283951a8d33762178428990f01740a181328a7f036c06380cd0d0a10a40528cd709ea337219dc991035e44a46c18d43030201746688d7701821c2c3ef87b50e121fa438c8c870d6e0cec6e48dbd0a7e381219dccd1190e1adc4c881af2252360c6a1818100ba35dc06087070ff61d1c18390630476094419d506399a206bc1f080d901a6073c32385c904490cee6688c870d6e0c1c4c881af2252360c6a1818100ba35dc060870b0fbe1dcc0ee80c701b20b1c1af833a9feb1abc69546b7835e44a44c886b71fea35527fec5dd083d38160d791291aba264469e818100ba45246894d7f8d0a1a0c35884f514fd14fe0c0819b0a7e370a6bbc28d2299321e6a18cd1132206bc8948d830302036c06c80d3019a01743428409085210b421f907f085e321c6e48db9052a35140604c87805e321c2978d4f87c243da6a2c7090fd21e141c3802f00ba0fe486283e6990f26440d791291b06350c0c0805d051a030438487e90f0a03640698d45033643146434d45932206bc8948d831a86060402e828d01821c143fc86fb1a8a359c8398cc29a8b0a346a18991035e44a46c1805d1a8a347c65e8d09007643726a2c991035e44a46c18d430302017414680c10e121fa438c87050ff21bc40a1911b1a8e00ec1fc80729a87334422d8e3699a3188c0ee4ba1a27637dc0cc8d72937b0bac68c46e78d06453a20bc28d060e003c008816f082e09020eec1dd1bb113de0a18d7e867b0f84324819b09a507764c881af2252360c0c080db01b2033402e86850d06077430f85b70b8e0cf414384f703361b9c06087090fd21e1470a90911c460fa41c3842c8dcf385422c8e3089ef1b9c6bb433d8dce35dc0cc8dfa83bb1b9c4c881af2252360c053915b1a8a07740d79129014e456c37389911b06060402e86950d061a3c34384f70836030419e87091a6a35741c087e9060e2e845cf87850bba334220dc45708350cf60cd86e7035e029c894915b03ba13dc4c88d8303020174060870b0fbe1dcc19e86b11a9e364c6e1433d932206bc8948d83014e456c0c0805d01821c2c3ef877303ba0cf227bc991035e44a46c1818100ba35e4899819b1c66))) (q (q (ReplayFast.packedGroup 6 0xccc09980e101d203ac071840b0dce023423289bd85ee2646033829901bd1b9e34286831fde330a205c6850d063fbc6af42b38d0a1a0c7f78d5d0e6a330a140cdc90e6a339210cc7230e8e0aca099c4f70266024c342846b0d0602cc2af8483085104ce10c8307031a021c02e81331a46386c08481472271059e15386e6826713dc10c81330d0a1a0c05984510abe0c1c343840b082a120c5dc413384320a340c6808700ba030438387090ff61fa439187470e32059c1598d23021204cc0a38e1a82cf059c10c828d010e063402e80c10e121fa438c84f705021f4c84482a70dce38523e9c05d1a66042409981471c5d0a0623784731c2d059e10c828d010e063402e80c10e121fa43c287070ff61d1c391830702ce0acc3e9828107c91f4e1fd8e1a85031c8c14045bb88ca13da140c08705010ace183828d031a021c2ee8d588503003c0b4416782ce388c10c828d010e063402e80c10e121fa43c287070ff61d1c391841705020a9c159416782ce08641468087031a017406087090fd21ce438387fb0e8e0c1c27b852f0cf21a0c34389911b4637440eb822b048208ec86985ed0b12177c2dd87d31002203c3598ac8932308641468087031a017406087090fd21e1438387fb0e8e1c8c20b83e507f638aa0b3c1670532388c140c219051a021c0c6805d01821c243f487850e0e1fec3a3872309ee105c140416787c213dc32386831322389c239829d02cd264610c828d010e063402e80c10e121fa43c287070ff61d1c39184f7082e0a0414e82b387ca0fec717428180ba1a0c23283e507d20fec2db861f1c5d08660c684f7010e1a1434382190812024c810846b085210b4217802f072a0a043a88ce90676093c126829704a226444de8da11b9e37fc115803b21e6419c15949918d0a408422d8e0b2286264401d911d01311d46049868508d610b41ca86830166157c214840906661a5434790c11b72116c1fc8dc9074a3fbc23f829d1aba0e046d8836114610a06342846b012610b41ca8387005e4084199805d0d0e0a04674833b049e367414b80c10e0a1c243fc87e90de21e144c8875119e236823a8c05d07ca0fa41fc85b91b3d0a0634280b308d6024c21683870812017486087510f0a1fa438480c105020e946bb4219831a13dc05986850d0606bc6d7821908b6436422b8d4300d2024467490611fde43e46b586071ba20a5c66a42199b5e0a540c6808700ba030438487e90e3208648948d379a26042409981471b811d4602e83e507f6370210ccdaf052a06346f08219031a0a54043805d01821c243f487190ea2017468881090266051c6d3475181220a5402e80c10e121fa438c87050ff21d443438d3f045634dc8a0824c9a6f1c243f4873900ba34da69fc05d1ba634540a3813699e3024438487e90e721c143fc8751052a01743438dcf045634fc159c2950565331e04887050ff21bc402e8687049e078c6bd8039045a01d41fd8da684330244043805d018213dc0598687052e449c39a824b049e094401081cf0432331c66ac46f199b040406f4cc78e0a1fe437d80871b12335401c80948433021c02e80c10e0a1fe437d8cc7007233c402e85b904520862663c7050ff21bec0438ccd198d378614a8087031a077a6d7c4f7035e0ccc3258dc91b37024467482f69acf441469941af831a021c02e84731b3644a415386e71b76095c6b387850fd21c240d780c09b3702cc239818d0c46366c6c78d971b8236c4689814704561be212bc73d04ae36ea39ec3e108a61cf26cdc287052236626c7c2a30679359e341847300ba359c1c683e907ca16dc1fd861f054637026b3c3e10e7b095c6de44f789ee38c239ac297225d1c3604380b300ba1a0c343809119d20a848408da9049e0d741288293039e078c1af8d8f0452085c39e87350f6e1fe4386875101820ac40c18dd5213e35ca6acc241001a05a269fc251049a34de0e7821699bb095466e4d198532334266eccdd0dc9342e6f38d9a99a3024c342846102021ade35b842c89ef1a1427b902121ed2a9638c8aa51a25264602e8daf1c2e376c705822b00760fe403a46e5806a02621d2c09308da1a141d242b784560adc83743a5885a008c1d2433d8d0e0244127802106790e963428093074a10a219ec6950d221a1c048824b049e037c0f1833c8d6f008c06f44f789ea388a207c2530dc10e9624380de867b03d413f433b8d0e0244151824f005e1a14236842c835f0a1c0d7425788ce191c341809119d20a8c0b3c5cd0c3d02ce4c8816701d6038c0598d3f197e41fc31186b6816702cc0cd905c83bb1b9c3118dce835f188c6d840b382ce03a40d780b305d6358a059c16701d2038c661907f1ad606bc8948d5d03ba35e42ee86850d0e3594059830707162f246b3840f08922ee2059c16701d2038c661907f1ad606bc8948d5d03ba35e42ee80eb1abe02cc4c88d831aca0c1c685810904ae35640f0826d0749095e02e803903a61b9412041dd82ce03a48aa4167835e264406d80d90d0a0cec0b38d4920421b9c35b4167867607744c881af2252360c0c080db01b201740b3833d0332066c6a2825701821c1c3fd872302d63464862441b9a4236ec6f78109060e05ba19ec167067626440d791291b06060406d80d900ba1a143418687067a06846a2841b1a6e40846688d190e461fec38380c120c2) (ReplayFast.packedGroup 6 0x31ba0b7c133017e1a14323868308c6174430585b918de1ac471840bf8c46029e00780eb1bb1003e09980b303ba003c22880bf035e05bc71b80a7039e116c87c833d1a8608ac15b416f835e003c0ee80b30d061a1c30182a906ba0d7c0b783a522b20ccc05f84511056095c0ef8cf71b51095e6e884551ba905be154860306661144059816f074a095c6de816708aa20ac6e141af801e077409986950d0a1a0c3478687035e10748a281cf08520c1c5e48bcd0c1238cc7f783811af20d845cd4429801e10748a2868520da38dc6fb902108b610a220ec1af001e1144059909700ce059c15383a5083a37bc2298df0883b114405983a502661a1434383071c462f24463840d01be121c5d941af801e192c0d78e3708b6366c6a141cf9b96376a0d7c00f03ba02cc0b78db5039e43042048455035e370a0e7c4590e7a1d446e1416f88a2363a007c1dd02663484007816f1c6e029c3e981cf1a160ade02e806b0d0a191c341868715862b8456f8605046e17744ba8adc839f0774007816f014e1f4c71b8d210266021c0b180b300ba1a143238683039e0cf46cb822b15c22b7c3028add0ba20f8486090c90dba03020e7c00f03ba05bc05387d31c6e021c02e8465039e03040c7870c839f02cc341800f0d0e03741ae835f1a42118c23281dd02de029c3e987090fd22a940e78cc71b41073e02e822b039d05be00791591b5a34840b7828301661a0c007868705520d741af81df80ba0ada0b7c0b3001e0774233833d1b8d003e69081dd0266021c02e86851a4e425c894915b01821c1c3fd87230e8e1e3c57f81df001e05bc71b8def204237c467485dd1ffa1074008842f047a094412a8cd301ea02a20b7cd2f22b6349c04386850d0e0c1c463816f001a041c084823b04a2095412990f30d5e3382007c1df15fe349c043805d1a42077484b912922b6030438387fb0f1e1c143fc86fb02661a140078e371aca37c4049907f08c23374669400f83be2bfc693808700ba34840ee90972252456c06087090fd21e1438387fb0e8e1c8c09986850d061a1c1838bc9179a231c0b7800f001a041c11d825104aa094c670860507d133866838ce51b2a015469b41dfa12e44a46938d2103ba456c894808703bd2bfe693808700ba34840ee90972252456c06087070ff61d1c3918aff1bf60a9c0338133010e02cc3428687060e231c0b7800d0476095423380df01ea338269bc0f50145331e06e8cc69a4f06340c18d5f1ac50cf6150833c9a4307746ec4d0b8456342a661cdcd1ad6376a3e9ccc31c6d073e06e80d10d0e093c12581cf04a242ca0eec13301661a1434182ab1a4e019c14c87d308a234840ee8e370202037c49186091235348614c83e119a2188c86c47d38fa634fc84f8cfd1ac51f4e69382992252019c09980b30d0a35643e9909f1a42040442f80de9a43021c02e8d371ad20a3c06087090fd21c642318d208fa7356469382992252019c1558133010e02cc02e8d2f03ba351406087090fd21c6468c87d3199a366268cce370202334468c80de999b1a143438ccc9b331a143418dc91b6a1ac4080892301bd34be23284671a6e35a46b88d6b1a5d35c62318dee9ad71a143418687060e1ac45e64d6988ce118c70b4d3788c636ea666c307118e333268ccce91be11f4e14c912900ce04cc05986850d0e34bc3e98d191a6e0c1c5e488c70bba33547064d3780ba34da697c6850d0e38446e18e3320420c1c6978e1e9a4334848a48d689337266c0d94d65871a3ff26b1c18d031e37da693c0b30c961a0c3438d71212d1c363868dc29a3b02cc341829b0d0e0d741b6909f1ac53456145906e99d31a14048901b123510a634284510d0602cc2af813321b2024c2148fe908fe37fc70783fd14913326358872b8e56370a3c1c7830ff61e3a648c091052e037a562c093085120be34286830d0e384470b86b1179a24841838dbb0e570a5c343809104961b9e16180de8c1704cc34286830d0e38446d08e170d622f341838dbb224e36241148ae08b77365c39a8cc889ef334c39a8db4826702cc341868709ee04cc2dd80e101d203ac0718d5f08161b9c14d835d011a0db42328ce88b7713dc05986950d061a3c343860b0b763474152835d05d633f41c245bb8c1613dc05985bb00d633f439582eb0202349c0b0881d13211cae15585bb1ab2182c14c81dd01663464099906d1ac9182e34284f70d0602cc2dd855f0ac2058c035882f0c0635ac6cc8cc31fde348c8108ae92196349c6f3860b227a372c30390608c17180c043805d01821c1438487f90fd21bc439587190c160a84648822b158a01c46f18d129923102c68a8109190d182e059806b0d061a1c1ae8c9106be182c0d9840a9b3335ac34180b30c961a1c6b8c29b217d35ae41786031ab204cc3428def1ad64084836482f89ee16ec0998e370c463474415ce370d060aa430f80b30d0e0d74342855f00d61a5432386790d1e3fbc247838505f6173464880691a4e037c417882b0caa3f6268ec4f7026616ec34286830166157c2b0806b1bea357c7f78d71030634746bdc109190e1c543fc909c9acb35146b24d6b9b3a3596099808700ba34746fa81090316051c8494d5f8d0a1a0c7f78d649ab30f846914d3f82c62ba2691c649099d33c6342842d812610b2674d09b01bd330e14482931b3104ce27b80b30c96)) (q (ReplayFast.packedGroup 6 0x32ca21bc00f195d107e0078cac8837003c6514417801e32821d2c00f193d0e460078c9c871f003c64a4383801e32321bdc00f192d0cf62fe86aa8503021c0838168847703ac83c4219865e09da0eec18d00c2446a059c55f093e143a057c9990e4d026e3db877480f30e0c34e837a80db029c32580b30c960bcc053909f0536022c19986850cf21a0c343836d06ba2ba406680d3018e0684036809b1aa602bc89387352102073c128801b050201e410c82fd14f62a6454b8a6109ea13c429f843921c502be04d8687014e0a6c341836d06ba031c06980cd015e0774023807d090202920eec687014e0a6c341836d06ba031c1638d5303420aac19986950d2618fc34286790d22192413e804b2046086417e8155152e130432a8a6f147e29ec53085170a7e10e47f340af8136029c343829b0d060db41ae81a1001e356c3428a7a813701b4053868705361a0c1b6835d0342031c06980cd213e2ba4057808b066608ec89387352102073c128801b0502086403c813b02aa25cc38a87190ff21fa437d8725013634d48558ba081370944045833d197e077404d433d811604240b5853f0822026e072809a8503003c64b8c9b1ab632746468109007e039404a816b0df61fe4390423b8d0e029c14d868306da0d7484f81a1047617743118e3684771a4c342868f1a7a35746e184f50afe37042b38a7480db029c343829b0d060db41ae81a1018e02bc155808b06661a1433c8d111a12322489f8d2b20c6115416382510476344c036828b17c208f46388bc90e921d3418483630fd21edc3bc87390f26200410e841f0fca199c1c783910c7908ee00780a7192a1a1c14d868306da0d740d08d0920c6322406682ab06661a1433c8735039e32f400d8219146e296421c84371fcd01b6311806c84331a4c3488ff1089d02fe32480be814f029c10c819f20b9086683880a68263041409e813083bf00b41ee41cf8d0e33d20b3c00f194d02fe838819f099902be02f80611a21029e6a980a71bba029c84b80af017e37340078ca901ee44a46da8df100ce1a54349869102ae077c03c8d8504ee011c026825319a613dc6f640bf801e32a407b912900ce1a543488451067a09f4023807902ae3772053c0af074a029c0e7863f0d1e055c3388300814f02bc1d280f70a7a0c1c84b912908b2029c0c680670d2a1a3c348868706be0df40ab81df00f209dc02380bf1b261dbc3fd81671ba21b644f541678432376c6ca81d3047502fe1d2909700ce02bc07b868f08b21a541be815700f24154023801b01020fd4348912903be09dc1af853d060e029c0c68d83054e059c11280bf0b6e33f46c987710eea1dcc3f487b70fbe1e14394874b1fea105c6c581d30501105e0c6841708aa13d41f3841a874b02bc84b9129074a059c3248d0e8a7b02bc84b912908b2019c6d9800f194203dc6de8db10d2a1a4c348815703be01e413b8047009a332c36c8db909ef113c21a89f088b302bc84b912900ce1a54325869101fa188c22c8451067a09f4023807902ae0bc219ec0fd05320cf41634459a2520e9600786850d0632ec7f783a488a3077c0e7433d86ee073a11fc02f07b9073e32582f0815f1a3c05790970d2218a40b38d22815f02bc84b829900ce19240d184cf08ca03e43498691080601f400b8047009a3354227854b092106be1f684ce8347003c65c40bf8d0e018c44588c9113e07ec6c440afa12e44a40578df11b6a188c71b85dd017e353c6f740c181821c2c3ef87b50a7502be7118d63212e0a648948d830c4635dc0d780f9039e0b1c12884f708b202bc0d18e331ae6370c2ee8307047e0cf43a481a9211e34aa0d1c29900ce192427a81a308a2333423184d289ef115422b8e3288b344a46bb8d631b061a1c22c8e331b86177418388d1103e08fa22cd1291aee358c6c184f5034611446b58d6688a30a6489480671a9e34bc6cc41cf81f20a6489480670d2a191c347837f039e0f842e4822500360be403c416788e2059a214c04d1fd51076151861e87cb01941f2440b8806133a1f2c04b00f90e960078ca11ab635ac65a433d8d0a1a1c5cd8b9f09ea177471942b781221a543488687214a092a159c53d018243d43da423b860e021c3a382190476095467242819b7a374434a86850d061a44343827b19ae09540738b0304762c243a387fb0e0e030429b8fef1c3d095e38580c083bf012c80141dd801e325c21a8ff11a8d073e3428687039e0c1c51186871a3e177451541cf9b9235fc6e141af801e32ec6bf8cb482df040423180de82670404070c46501bd026686d8098817f0f84342871b14f502ce85e910c80db01b4699400f816641c40078d52814f454c8ad8db080db1774689400f801e03ac6ec806d001e03a468e406d801e03ac0748133017e029c036840b19863752036c0a7016604cc05f8685212e0a6466880e11c6e37c42ee8adf010e04cc00780b5014e02fc0708e370166425c14c80671a3235c46688df11aca1e443f48785071a017403683e481c3029c18380b30266003c07090970d0e1a14463899108c6119487b40a7814e02cc099800f01c602fc07482b309ee05bc03391290532370c6cc846321ed05be00780e30b7603a415980bf050202cc09980e10d0a1a0c0b781af105e01a439586b11246037c14b8dc6835f1a14323868307c216e42e889151992) (ReplayFast.packedGroup 6 0x4a609780190251343e24c84be9a170e6c1f94d098e9a1f52683c2e30c7216921efc5f70d550f561ea801d07bd33f636586aa99ef1c6c36f4cf58a6614542b64ce98a4a12642604c9f8bd2327a672c79d0f8a167c31b84b099c312642624cdd866a0c3a66bc3cd098933561e38cd3892e130a668c6db0e2a178a1cbc64d0b5e16b402c839707ad333624b84c099970f3429f4cc986660c8a663c591006113f629984fc99871e7c2594cbf8cc619aa65ec2a106b932e665c82e0997716442c78030997318c43354cb589321422659c49f0a151b9e15d86e6995f0cb43554c898a2e3222656c61901bd32a68898364994f1c5436d4ca385960c42650c1e30491327e0458089191932763f787d4993743fc3354c978fde19aa64ac465091e037a646c5850bc5322624a84fe990f023407880de97c300641044ba18a4e143a5cfc05301492e6e02a820e832b06540c58b9a832b065477181931e6906560c8818d032a3ba2406c0ff10192e6e0c7818d1e0503860cd80ff01c11bee01e805f01ca025409890c70df52ca632f820e9607148c29581790032029257fc04701492ba600f817895bb1544561c49f0a112a9628285108e5b025439681b09333064487e4975893e148c2a0850892e705dc0bd81130a111ede37e90e10f6d1d4e12987528b83170432949158b2e194a1cec39f073a194a468c39907ad232623183f2913f125c25f47d38c2e16d210bc1990fa507460e882170435222e36385490b6520be07c87d780921f5a313c5150db107763a490cf03b9189631386250d5520ae06e8490903f03f424886250af920362bb81c8901314b43554807860e06340b44805868a037a3ffc29b0ffd200e0d087128e67074c11e87330405200624b83c08fff068409947fb8362025c396c6fd0e591fe61cc83da8e270aa480346ff8e261bfa3f8cfc708ba3f0a3f4c2cb06151f9e29684c08fcb079c10747e388c61242139c27304e21aaa3f0c44b01491db63b686f08fbf0e4c1eb47dd84221f6e01783d88faf0554857478d8f1a1c3a3e9c15303851f46010820886130c247f047cf83ce08423e4d0850d5d1f1e1c983f28f1f062c3c742178de242c410b47c1809642ba13cc03d012909d613c86a704e91efe80785a48f731ea427c47b7812a001411e476da18e1db23dac39307b51ec602780a28f5f1bfc3d1d0cf21f91e6607f81c48ea70a0c0e9875304791e5e346873506c91e5629581c887330e641cb86528f27421c33c47918d8e15242da478f8de21e3686390fc8e671ccc3a4473b8dbe1c8c2b541398e76404c09c4789828619e2051c0f501451e163c483e68f03042409c460f88ba183a04cc08501311bbe33d86ee8eff0224887477781163ff2031c063220d1dd633d90e28ee7021488f47718cf63f623b7c055203d04c60c2813082df01a40b7476d830a321a303c1850c0d1b9604286e483db1a040f6476380aa08223a8c67b20a51d3e342900a80eb017403a407180ba01c2039c05d00e5179633e85e48bc719f42f145e18cfa17822efc67d0bbd13f633f84fc89f319fc27c45a38cae168a2d2c6570b4905a60438168842f018410b409d810a027211ec089047905ae043816a87cf018c1f34095810a02521f4c06307d105b6043816c843b018410e413980be04e209ac05f026904de02f81368833022c20c4097810a025a171c65b05c50b8632d82e085cb196c17244b58cb212d225cc659097112de32c84b68967196425942df8cb60b7a120c089048119b632a866c8d6719ec359430b8d020c2a27fc67f09fd13ee33f84fa86231a04188430f8d020c3a186c681061919be32a866e8963196425846b58cf61ad235cc67b0d71169e32b85a68b3f195c2cf45a18cae16823a6c7f10f8d1b7640086dc8e8f20043a746bf8fd21afa399c7e90e651c4e3f487128e871fe459446b18ff21ac239ec7f90fb91ce63fc878c8e6b1e043bf47318f021db2395c7810ec51c9e3c087428e471f043df47218f821eba38dc7c10f451c663e087968e2b1f843eb470d8fc21f3a385c7e10f291c263f087c88daf203436b445f901a117a383c80d0fa114863bb85208e0b1ddc3dc46e98fbe1ed235ec7fb0d791b8e3fd87308d1b202434646df900e1a3236ec7ff0d191b6e402868c8db3200c346463d8fce18f236bc7e30c7917d63ed85f48a431ec4290445f8f32117a009c6e900251b0637180128d7f1b7c00946bd8db6004a358c6d700251abe0308d148cf3042402f90b68503060c140467781de011c85746738cb64232338c6830d7d18fe048902c8c17024481545bb8cba19ca212c093084902ae04680aa8b5f197c2d744278126109a215c093085508960338224849f0244127424981220922125c09104950936048824c86471a1c19145b58d061af22d9c6830d81130633084c08a171a14285450d8d0a1432287c6850a1d1426342850887e701a41f9407b80ca01ea040c0650101029604680a48147023405140a9811a02a22d6c65f0b5916c632f85b48acf197c2d8453f8cbe16ca263c661098d130e33084c2897f198425f44c58cc2131203ec06500f914f632e867686531a1c19443258d0e0c92190c687064114460478fd282f3023c0bc4177811e05da0bec08f02f913de342851080db102403641cf8122073a278c00f21cd11660258ffa88a3003c65a4439801e)))) (q (q (q (ReplayFast.packedGroup 6 0xfd406980c5004600540a0878d0952135425784db1cf60f5c574809b0a5607240e282ff125d026e84a806500d232ac20f809b0d560de480085791a85026e03280691c9a04140338e6101ae0354069801f06ea434487e87170e3a438404d907d0e4a394c0bb90cb06060c5c73a8e6705220cfc0eb8241043a1ab430285b70c3e3a0a392c06500d2393408290fd0e2e1bf4011801507ae10bc39284491c711c9601e8725013a0c0c12883308f1b01940348e4d0282045c86a878d1c72031400a80a520e2214a574c06500d239340a0811720fd1e3603280691c9a04145748e5303161e3486950d580d233a42688541208623ee47d84e11211434e01e8120a197034c00f90caa1a301940348e4d01a6007c0c8818b1cea394c865c31302ed429601180150a524292864c03d01ca1bfa862c52d098d3996142828b1cc9421e29d87050e3d0036142822b01d6421c006875685270a4c04c46ed8dda19ba860c64d09a542fe29784d2a17b1cac17250b98a5e350a85bc66d0dd60b827dacfb507fa3efa859c3f907f63ee2700d09b1c01074611481d0a163064437c50ab9016415a852c52b07ad427624b8d10a12f019484b841aa137008c00a86610cbe0f6a207c40f082d425e06b806700ca008c678806d80da10da6dac5171b69373e6e790baa12b008c00a83db0bfa0f5a849c3f91f7141ce296889ea0db41cc808906ca11f18c4170507f82b6206a839d07320fe423a0edc6cd206507660ed81d90dad42463c390d52026435c00390fca11f0194721508d8b0a17a42d050898b1a16ba736c64d099d398e7368e62a10f0a1402d90b8a10b0a4437c441987ea035c06283f907f63ee47e58491085e10fc20c8fc49c1b1b4c706507f87f63b7283cc6cf05c910661c6845301ae034c2db8ff50abe13ac20c83e8a0e701a476c50718a5a3332837c0691f4e0fec7cf506d803e00540965067806a1ebc04b43df8cbe0f7a832c49719af14b466b50638cc61aca3c1c023002a17e42fb83d888331e0c20c5061866a40d282ec01f002a049a82ac18b21292ba60698ae8a0a71fb4816c6cf05bd40ae0fe86728dff025c37f8120a04717dc2d64ddd8be23772801c12b038a0194801501f8bfe1aaa80dc069099d405e6e182de9ce3035c06980691ce2157a808c0692017125c2674e71893e133a724ce71028a3922801ceb7200638f40329007827a3922801ceb700ca395a75bd0030286052475b50039d8204fc7754139827208727fec0d7018a17e42484ffb81a603140e24e6d844e39b27fac06900ce18442e74ff1868e3fae19583809c2b385440d4fe19b5e42ea7ecc0671fa70d5c7e3c2d305ed3f0e03480671e6b16342e64da38d46368a781c39d1fd91f4e84381368e53093c12482d30e070cb41914701808e03bc03d4169a0220fca04ac6c50fa50016282817e80070c1c12a800502d2000c0068702800b1ca486691350e021dfc00280948e070a0c381478183161e02774c4a10746194a771c01b024d38de145821c9c67149c2108adc9c5f03bc03e4ca9995219ba715cd4308f1389e23683a3084d387e36d87150bbd386e38387589a330cac68c4e179422257c08d8a6a9c2b20dc08d88529c23019c112802701bd383e3f687c50b3d3836343832b0d55382e30885b49a0f125c32947a58daa405a25ac3b30f4a12d431b863b0b4a370c17047a58f421e94384872b1a0d38161d98dff8b0a167a6d8c62f0c6236c26d3c34d1b4d37f624f85091a16134a6fdc1991a5d37de1d98ce49beb16342d64df187720f2c01841df8032077a6f7c05301551d7632d875c9bdb16341f685cc9bcf0f1c2034de39f0e3a9c12a8f909bc30ccc81b4ddd83f6169a6edcd330ad9375624b8549099918f631e8dd38e3612c2479c5f311e536e62918db89ba30b846e7c72b0fee19aa456c5eb1159373604680170122009c107827c9b970234048827b04ea17fc6cb4dc98b42370e384875e9b430cbc0468091058236826e0c52919991d763ae86729b7b1fb436786729b7716142d04db98126023c2a2850c91e717b44794db5892a12ca6d6c093011e14946d64db3903a20ec08d88569b6312cc1708daf8e561e926d6c4990a1d36a600b80270411369e36485b28d871b0c8194da3965209f26d0c5fb04f5367e36d87090b3d367638a85e09b3716343294d9984fa365e00b8027041d329e65385e09b2b024c047849f0aa613da6c9c025002e04b26c7c5490afd362e165900c9b13024c0478d85893e143a6bfc03500e64474372492d91d6135c4734907920e135c4964385865e0b041c24cc399861b6267bccf7096135e614f81e9044935de14c8d6a9ae707bc0f886529ae3194c0f890189ad707841124d69884e10b46b3c5271965359604584550e85358e0a381369abf199c35a4d5d81fa356e0cc80de9ab303f40cd80de8f8303dc3e0480b90161faa6a7cfcf1f0616e47df4d479fba19b26a2c5850b49350e03484d088e311c42da470384aa1c0a69fc05502551c0e04a870320b134de0c5810902d134d614d82c69a671c8c36f460d8bba1832697c0910542037a695c38b0d7a1bca3d1c05f21251c96082818b0f461c940b44d2780b200c2691c6c70b6934862c986529a1711a46854d1f846a0c8268ed0310ef534661a082d3064134562c185a09a2714a43554d118a5212fa097c10b02ed) (ReplayFast.packedGroup 6 0x423e1d1842ca00319f42c48665222240026c5c6810cb6362a3adc33520ae1d6c3f446eba1761bac82b508588ee10b2837c46d054641ba83fc42d20e30e8c1ca85ac9b1f0a5c6c741f183e2078c2d7506f849e00bc2164e379c6e2042836c4a30061419e26b84db181d414e1e18df4896719ac3f686cf0f3a12ca824d0530cdd382e33d8e0aa0031fb43364ffd8cc626643ea4ffb8fda19ba7ebc6dd0db21fb4818908f0cd93f06774842c9f6b046c4b34fad8b1233427cad0790fd93c1e25186529cff29045218e7f14793a0e25184d29cff18143a84e7b8c9a045273ac533215539be02c820e99fb197467e4e67803a083a730c6c50b65394e373827e9017202c3354e4d8b1218142f24e4b81aa00c2722c3d11c73081c29f4e378fde415a717c6550cb22dea707c19701bd382e36e8e058fda415a700c11b12b9334633e8cd09b5f135426b8a529b471fb4335484b801a212a25cc4b91b5e0b926bdc6571af5363e15186289b0f07a414f824e9b07065c0e44d7b8cfa17a46bd44b3896618ec1704d7b8b0a33426aec67b0cc6326a6aad0ff0cdd2d1e340867d168d352e26a84d716c52e5e33d867d172d264e26b84d91325000e14380028e5b0394396478b81d21e2a0ecc0e503b1352634f8da291bb127c26640fd81fa237240bc5e9102d1c4e04687129a8b041c869424180c2090269ec5e91c09341e3308d069a730a6c6ae4ae98d8e363a27ec51509f9085e07882168eff0a343bf477788ae1dda031c28f00c51dce01a87728ee319543b843858da60e12406c5e91a891f8607a80a48e9f066c40646e581e21f82098c05f0261107e07186e48677003c3a740d7810e1a140458d4b204235240448d3d225234e419d8d550c8e2ba2011c68700420354127801f01a641246c18065071e0dec0848069083e008c34280d7085a10dc229909700ce0e94142818b014e43946b2d0f10ead249e3648926800b067c00248ad8be622b26a7c6c51c1534ce0238e2e954b067c5524ca3810e02246514cab8192032c124802f084d2bfe23982a301bd2ba62dc85d110d926663f7866c85df0b4c177492f89323442493c34d206d23ee0158019041d23761bb81c8905b1944179482983ae38da413c49f0aa6132a412c6c70b65208e02a812c902b145c40a481f9f463eac2ee8f86902f0ed46a248158a3e29623fdc95912aa136c4b2400582260012389c06501de1c4a3d7c0ef15fd1e8e24c850a8f37067c09747958ca60e643c6c5950061182e0f4860a8f17062c0a18d7a8b17162c3c589e903fa27e23c5c1f903f628422c5c9cd13be07fc4e744198bf60b1a1fdc01d024d0fde0e287a503850cfe2f7859e839719942c18e0f0cd9026e2c1866d0fda1f1488886890b3d0036836809b001a072c1fd8f0c8397019408b8e4f07ee392c0e58d4300ca393c08b857702b639140a5881a85ff14b426242d18a2e125425842819fae1aca0ecc03d0ff5073608b8dc0828334cc2b84097830a1e3202dc2090a7d0036006906d028204fc04d83f9006e0fec082811700ce019402d81cd02b6205485c80971b8215242a08823105a209432c84950cf6145c258879b0f5213e427d8453071a062c87e87170e3e42b435e878b07d2199c2c581d90dae3d141688280839b207c006409781360fec7e5400da172026c006814120da04fc19f811700ca410c414815b012e410c1fa83fb07f2380400780d7018a019c2488ffd039a1aac7c184190c4224f42dc8fce839b0be43ca409781a603141ba81c8801b026c04b90b900ca41b408b8141027e209c0ad81a507ea035c062849107f6424c2238d87102e003c19f806900ce008c00a8f831f8a114c20c89272022353c33283db0c46188433583df1f361fdc1ba800d0e6a23740c88364812f0fd406b80c5092210bc04d814107f641b409f81050cde1fd439190b319563acc07180970ade064c83341cb87ea008c00a81cd20220f5a0a0d06d0396045c0a0881f07ea035c0628491039b41c482188fb09aa136c497414182820bfa0e5c1cb00ca41b408b81cd20fd1e3607687a2839b0cfc40f81cd05f23fea0e6c0c5103e07321bcc6c50d55072e032906d01a6031409d813d1cb20de43c6881f03951e3608b8ffb0af6131c3c6437980ca41b409e8e590276034c062837903891c9632882f686f30fd48368117067e019409e8e59196210e485287af06f20dd439286aa8f5f0194836813b027a396406980c503851c966669094867f01948378e72812f00f408281850f5e025a148c10521f9026e0348f9f067e026c836806905223e54574833f20da026c3928105027e03ac08b83f501a601a4033805b1b0e3dec7de828504761bc486389991f5a0dbc4068d651f81361e0118015087e3fa467483d69acb064c6b24cab818a005422480a495d3026c0348fb4903f15dc6a1478d837e38523c1c22b050a42c2148c7830f1a0a423c1c3f500d21e0c7da429180d2019420f811707ea035c0628023002a2ba47da8491103e0f5c1ec857b098219342d7826b05212ba61bb80d3018a120c0e447d1832242123cac0d3018a1e523c6c0691c250cfe19f80691eb91c960348f068af301a400a80211652361a19fc09b20da052417fc11700ca41fa148c0150fa1026e032806920da026c73742418112075c35e409781ca025a04dc06900ca39fc03280691c9a)) (q (ReplayFast.packedGroup 6 0x137c4d0520797fe139c4d951ad83fe46b22efc5850bbd1ade23686b6a40b0d5c338520386ae222a900c67b0cfa31728fec3b523f947fe2a48d4ea3fb0ecc5f94485876a0ecc5f64475890a11d406f51fb8da60e028dfc67d0a3246fa8d5d1ab0b4147e6329878d8b261e328fbc3bb09891f7602c87dc8b4b17c42d24cc98fda1fac3d58fd5199213ea405c6631015169632b81ff0b4a1b6288ec52f223916963a6903105ca0b7c08b86390b4a13126ddc5e91b7547d602c87cea3e7127c5d04d5589ae146c32b8d54a3e31b143088d4f20731ffc3144fdd8d8a40da6ddc66b1fba36ea3e1c6c520711ee63dc87c28d6f024c35b514583fe45128f7c2db232545168a28afc8b4b0e9c2d24cfd8bf233f28f6c5850bc135c63438d712325456e33e915a92d707ec4b551eb89aa0ecc16851e983fe405e80b8dba98d719fc33e8c6a9b3b1b6c2c28d9ca1a740fc58fcd1d05c110f6208843c963b2c7458f500f8cae434a40bc67d0cb2403c40b51e7899a133c237855ea3cb16b402c8208a3831a1c8e051e389c630028f0c0db0921357632a8d5ca3bf11ac5624ffd8942194a276c4ed1ff947766f885aca3b70bf429e504d80b241341eb51d98c16475e1758320a3ab19ec33e8c848d731b7440786b8a3a7127c32951d188d6109a8e7c52f0ad546d62c68d4aa25f14bc897511d8c0616d26cdc1d30d7e1d2482c429783c60a5a2b3c58d0acd352e1f685c898cb14bc2d94b718bee42223d0c5f70b5d1c2e24a841109aa0ebc258843d0e161e82593c7bd0cd52c6e58d85f30bd62c9a58dcc270bda2c6a57cd11d16e22be2629c01b005e0f5a608c65f1b352e2e33e91b489b313644d14b7b89ae136c26f899e89b3136426e8c1096c7314c2708c0296c3314c27289b696bb146c28b8c64937f0abc1b149b5936a2d8c5c584d516f526d64da8d4b09c22d724dacb6109b62dda4d1c9bf134613544da51cda3860c82623c515188d472e32a8d5496e317cc5b851c98a3a14545b451c786460c9404891c2a38b023c0488324a3870b6416d8030a01b196c8065085a10a113a14bc29704914706190863f0ca5420e0909083036146fe3fe87a909150de632f85f706f146f63318dd0967b2cf42f585ed16412cf659e85f3187d425e249863b212d46ee0fc82de9a3f0b4c68f44eda0ae382c3f58fd509da1aca8dcc2a70b99414e2fe9052a12f425c26251b783ce08228dac67b0cfe31c28d9c2d306ae0c8267bc67f19ed46c628e8a60a35f0e5421551ada0ae40b67ef87ed0c7240b28d5c631202d46a60fe89e2a34f125c26551a58bf632ba8d1c5f70b6134566e18d14a3432a342f889fca3131a1c8c44aa783fe07f45534d0f8a4a343a8cfc2990c51467629986b2a3371654329519983fe07f45575197950e145453e4b6b96d614645bf51958bd628228c9d01906460a841245191941e1454506518f8a2a276a8c6ca890a2a29fa8c5ca370a2a28e264dc655193546261698d06a30f149424c84bf19d20e548c2c05707b13ff67fe911ea3070e548735181893214948bfc3cd097d45f62fb8df4a1bb43743328a94a2f706ac4b2514183f22b8a406d141101945e62f485ed13f145de24c84cc9b933724172517585a60d4c190517394c6147454351719502147452e516f8a3a28ca8b6ca890a3a29928b5ca0f0a3a282281ac5250932204602c805509891eb629987ad102213f4664d03502c6332202dc5f700b545a61578fe6a2cf312428c8c2aa2cb196c36e4ad583fe2b528afd15f14cd19d633a866ca0ef17ac83b51638f7a32fa8b0c2d30651457e28a8a689a8f17a46a38dfea0ef447c83b86b2a2bb17c436e4dd39ba61f2a54fc1ff03fa2a7a8add00f1bfd456628b851f16d14536395914ca2af13541d984b0a2ab145c28f8c30a2a701641ed51518cca4372359c6050cce1aca67bc49519ed453e46e902109a1453631882dea297145c28d8a74a2931184562514788c210b256ac1f915a945160fe8ab0993b32742ef51438b0619947ef4cc78b6216bc1e88cc6a283370c172513f8cf6198c86e513d89ae292a67bc65919ed44ee8198a86a27312045294097820a025a89ac51b141d44ce318866c96b319441944b5596aa2d62897c5b50c06177a893c6650cd942f685e868ca2431b6c38a911e963b17a458e405b805e007402d511f8b1218142ef511d8bda17ac577511b82020b1a61bc46d01bd2cd619582d306820c8a58fcb350be217bc58f4b35966a17cc61b4b1d8bda17ac58e4d8f9b1e092202dc3a3072a016a887d10f14ae1474534510f8a3e146c52d510d80a2029225bc0f504f50b8e3e587cd0e561c6c25b82e29b63135c259cdb10965442613b827b220f01443f04b558c0a2d5225bc63b096d44162f585e9187143e62f585e914b943de23090f5a0e2109a879c163196543c61a38e60a1cf118421341cb8bde072a872c3570b65438e24f84caa1bb196c64d4fad8bd63eb2234c39b08d2109a86dc67d0bd63f9a6afc6051abd43662f486dca1ab0d5419050d38cfa16142f490d1a01e168270fc67d0b0a17a470f4caf8d0e32ba865c6830ca542e62968497087e12fa64bcf950cd5050633d81408ed31da43318c96a167195432b8b9091b7003446d48bd8caa196c45e50b1833a0d72852c0fb00f9425e08b82e0a12b12840184c8d8bd23232849c3011b01) (ReplayFast.packedGroup 6 0x4b56321901aa5a7100c69952d18c86133a967c643035d4b3630a8ceca59707f490550f1833643c2281c31f154a47021d0c3a10a0610b2962c79b0a1137863018de0a58707fc8164da3a586136c9624ce599ca368a8dcd1b90b911f6e00d87daa5674acc6664d4b8c22352a964c1fd20594b1e2ff85aea2ff14b48bf52c5897e26ba92fd25f006140e636285f72071419e2399066a587136c24b89aea47f15742d94f63833e48fa731c5270a1108b61168e631cbd08b6116822b04523d9a116cf63045a3dd28fdc05d01d646b61418256856301c411682b08377198c2f891ac80f347ec1a6903700f206ec30b52c18cc21a1429286aaa57f14cc8315083820a061484152bd8cb6285a95dc6a50d5209ea95cd237072a029a95bc49709991ee628b84950b0a0ed419f84110f714ad66e085292567015c25f52b18bfa16c2957c10b021e142a956c091054633b203ac0e300e93f26151824e9f7b03fc2bf4f7f9efe3ef42dc8fc8a557007403e52a995ca2ae40ff8aae972307e40fd8b9080e300e40384e49807201ca723ce49029e050c77e4145828a053c0a18ef8828b391c0a28e6aa54f07ac11252a580520f62951d20d024d4a860f38b9a8eab04240b542b18eaa0ac21b4c3690c494a7e2c68ff280e308b403843e7871a114c1f3529d806a01ca94dc4090a114a5600c9294a533067c0bb52978112021c7475295805a0f624cdc185133643f2949c04b041e0824948c5ff0b594a3e5418961035628f2095c04902554a36080840300f94a2e5218a890356259a944c45d0ad508662fd82188b3717642cd52878a46151428551ab8a861184284502da05a18b48d5502da05a19b2942c67316014a0e940921b05e54a062c983ef0b9949fe326850b0a1e0e8c8e8527d8ca213328fdc1b5069601e2882c4a3099d367619583250702065c6764c81865e0b048fd4c3f8cae3672360d105190217bc61f404587160114360437183320dc2443c091011a09d4443527b81220a7c06f4373820e060c0b5436b86e60dac355442581ea118422080a5003a109293bd2770ef11e8e29287a298cb31942b64733866631922cdc59b0e6546f616591bca4f3147436e456f8fea1c8c0d6856ea4ef1d9c186c2cb061949d61e39022a4e7193c17952718d020b2c36b50978d9e1a0416586d70dba144c84b524b8bf61b4c1608628a3db193c17b515f8b8e2fe22efc5e90bbd452e2f491ec86f31a0c1bc4e45a296457a6ffc6011c89332e2f48dfe8e2717f4665436f83421c4a13cc0e504f1085e1b78216a2b317fc8ac52478cf6491a8aec67b249542ce32d90b28d9b1b3417e8ffe8c1f0a54307409b8cae026a848c05f21211bfe01e86fea0ab021c82a42bf8cae457215cc2bf0572037a937c5190db149b630e9036a073353c30890390ce149ae02b83d699db03fc6764cad822205e230bc617195949a62a68094a0cf0a746ac434f86a20d3c06f4b1f963e48a2627c54120ce2ffc2708c4ea4cf013403f5265811a024c2275263811e024c2875261899e48ac266525fa4363c1a92ec4cd24b7194417851c987e2184c2e44b6ba3922daa92cc58f077e16b292bc5170a3e23a2001c0e7000533de28b8cf69c97033c7255255a13e029a929c64f05e14946297857ea49f06841ae51598b2208142d741f183e2093a895c82b049d401e56280a68f6f1edc8954eb79ee63a241148f829c7b09f413f82bb049d2dd610481e105e52d9e8ac8b750a322d9a70dceb71cae401c71e4417846e487c70d85e08707106c20b8382a49b0b2c91e524b8d0219f45ea52498d022d2a923c67f0d022f325e1c3bf093613125dad247178614645da4bb98be617b45dc52478a2a14745d952458c6240f2921c2350fd1490604780912031489e19a9226a47f068419152218d0a488291ec3350619084e20d80a704260e4291dc51b0ae148e606180cf058d488690d91d2a3cb02cc28651e180b6109a84cc2370615420606391e0990b01642d64c7d81b2426220bd0810dc2095420b424d83c609320f2c64f03ca4792415c0c9105531ce0ce817e97c300ac5f04c5fa04e16b25decf7d1d0a08ac7cb4ba998be2ea426d8bbc98bf135c910470b98be1c2c63e4c43858209fa385cc85184a310c3858c7296930a84127440f96922bea109c213081d48de67880a6a46b1d9c88884f3061938be32d8e2ea4670bcc1789231854a0892917c2a90c3d48b679583611e2548ae23783f2a4530cd41b25227937e347433952258caa481c2f68e0a812f022c22b8096a43b48743145223a436194a117c1f9045d48862708ba4a43f07e43394b958192031c1ae4b49969208dc5ca521b85aa486a904c06701aa4822800c655200148762338490a4370b5c01851e388ca12427c9cf931cf208ac7bc4bf9854e08924cfc99f133a13945fc499f89be135c4cf4b579f1e3ecc1838f3c8503198c14049a38602059a26cc4d91346478c6284b5596aa2d5a385c5eb0e1548667398f9104563dda909cdf12423128c16b865296c7484c9088b62a42f133426884a107e548561659048a427309462f84d518f9484626d84d71825483e19a830aa41b04340878652a41736f482b520981a60d7417a51678a96134a71bce3720c520161a18804a2ab45548b34dc9894a109a4bdc1ff1b9125e64bd84db09be25e24bdcb1509ce25ea903d20709b6))) (q (q (ReplayFast.packedGroup 6 0x183e1fe8e490de2431c6ba8d2d0f1235420b7c40b0032007c01282c30c1e1b9c0b780e3199e11dc052416f9a2e102c16082c30cbe23ec6c0860f003e0094373878f1ac2050c081876d02dd1e3e23e81c88c1f00dc330860f027604a2307c0db0816007c01280370cbe23ec6c0810b1a82183c69c8d6101d2345c081878f02dd183e32282f0806f183c32e82c1006e0c0432f88fb1b0233ec32f86611c2e253c679c1fd1295183e20582c10cba00dc18080bd817a33ea09fc2c10cba0c046f440bd827e345a01bc40b0cbe23ec08186450c8604ec05e8181022a065c3078cf31a1a355c01b90fd01d2404c37b90832135183e15d802b017a19143218115033a102c0cb82f7044a16dc0cf813b0206188c841860f0de2392468dc0e91ae9183e0c090c70e7a43f46988d1b0c1e34a205ec2bb017905be8418e48817b007c012864302de04cc26940b1817a02c40c881d11be60bac6d24cfb8cba0c0467d51bf813633ea205c2c3196e006403e8643081532c60a98cb10136323a84dc073029235d2841d2411c0e190484186230b920fd432f86a30cc217ec84d83d5089246fc8a980910c8a190c17b87ff09a5454e32f86a30cc209f46a49152a37f35e46bb827ca10746fc92083f50cbe1a8c33082bb0bf609447038cb707aa4b84841862300ba10bc21f801b002e00cc02c8cdf1c6a38840b7827d01c6115c127818101320d5414a8df8a48349041fe8e28a48346fc65b51e58cba0c046524d49805e00746a451e38cba04ec1808de4a37f0fd4161807d0092340c8a0c09b1c51420e02992e08c1b0a3c3064fb5864e06741904f95836e15fa729c96114da046c5094e39833e14040bd4e2b9f6a28620f2c1e50415387e28d89d89baf0bdc16983309b47157c62580de9b1304440bb4acb95662a7c5654b138bde2c4a664c0f9198f013403e4369a3fe0da247cc5eb237d0da62c6861106d21722427c519109d0c960498091011e0c9419486a90ca2143a474c5fd11d123ae42b851f0a36213c241886491d314b41e69264918f19fc34088c691cf239c475851511d1239e28c851d121d1f8e92b88f90a32239a22cc30105e1111e1e3889e86d316342e5865f0d06033406186710d8a45f42fb8b710c520bac1ff87e3088e11641b481c902c1312e34280d1019a024c04791e4987f08dc61f4b89869a222a592c6571c3d2c7e1658b1e9237231c11b891a95eb0b4c9204ad58122023c1698326956b17dc3144aa78122023c1ab916095470244047832b064913de24f84f6937b17f466349b583fa3e5482b49b3944a146c51049b1805a12945d092990a11269e538851b150d268634592c8933b146c53549959446145c510498f944614545124989806205d48e349838a3a28924c0c5ff07a638e23d3c27d01e602920a6c33524ee48a20a5c19905e1026e6f487a7029a026c96f80fc826b17bc816409b829a026c0ab814b027632dc6968dd7006e041407580730de2431c09a496f8c8a34e44de414b8f4e053404d86410d2e1974330869f0c860fd400689b525be133c266846f0296055c65b83fd1c0e03fc6c48ff3259a18a4410c9910b950ae608281348297045c351869f02be03dc69982b900fa360400b804d1bbe12bc729814a8f832a440fe89e68f4f0534321857709991bfe55a8b8903f62bd231dcaa722822cb2274c1fd13b912ae0fe89e4860b18e416f414d8136045c0a6815a82970c1432f866102962a8a182c65f0cc22b520a6c14d095e412c703414d9aea053404d813b0c86133c26684031a66337c69680e501f6478c082842f0dfd0ae632f804b041e078c10586a30d3e34cc22c827a829b158415c8d7501f6026c09d814d07ca34cc03e8cc5006603948418d0c8573158404d80411aea0534699813b19be03948418d2c829b026c09d83f509d21e9c86381311a59052e0fe8b248137026c0a58d7501360c1426f92d509ca4b5c351869f029a19dc3e080f7010212ac31d92df1c56070c06e8821057209fa410c65f0b1518ee32f866118962b4c0fe8b76829b026c0a68cb689571f046c84305a5b24b7204dc09b0cba259204dd2d70cbe1914351865d0cc218ec4c38993104226344c584af095612b426d92f11306265497686630a5e15044c492cf131e415c855809b0fda33243d58981060a13ea31dd2f513424b54330896f03fa1a8431d83a7136626c4967899d09c20ec46d18483134d26ce33091430bd226ca31dc66112de07f497989b10cca4bbc31d90eea5e74b5c33092cf133a13844d792f1136e198c6a389b29343136c25792f525ae4bdc97986631a8e268297bd2f525ee12ac25792ef259e26ea97bd2d5095a12ac25792f525ae191435192f125da14bc2a0894b12ce256c96590571992254297ac65f0cc2385a976c64325da132a979d2d50cc2267c97889a4a1ff43fc89352c38be24b0a978c6a111161e4457482a925be33b2977c5830cca19b404d87ed05ba1f142d14e2b9c56037a96cc65d09be4b625cfc0f508922e7a976c3ff1c0d4bae0c88290a5d3160c6cf52e7836e152c2bf52e5a29e14228adc5e922b54b8e2ad80949b131a8432f86610d3e005c014808d018603446c483db210a1242970c65f0cc21ed296fc64303361332715c5471c55313662684e513614b7632e866114e126ee26b84df13754b6e53892d98236285a96bc6611b65) (ReplayFast.packedGroup 6 0x125c666900b097e049409183ef24361e5213cc2ed15b60bb42e3890f0cca318c43187b70f0a0bb42e3835b06b2243c43185ef185a121c13c47b785da2dfc17685c7121e1994631886325921e1681c8c6085db171c17687908b8f0bb433186310c5a319c2e38c6d170e2b840fe82df0ebe1c242d185a10f0a17bc606848118611e4e6e185a28f0b0ecc3c287928f1f1a7435492e68b27164c1f785c88c270154025815e8b8f1edc331878f0cca31bc2c6865f124624842e483f10c263e9c2e3917c8c27198c3328c6f07da30341f883ef1246248426d8613189201642e38497243637ac2e147b78cc619945b88c6e8f1f198c3328c6f0b1a172a309c4db0c261e1624b8c488c27136c3c742ed8cc61e146338663170e180c3328c6f0c2631c43db8b7122fa01640f9858d0cbe248c49086310c5a0bb424482df0ebe1c542e3928124361f4c0188205165617b42f08237179a1a1c8c4848311a11f4e783904b0345171e174822105d64ae440c42ed8cc619946378c710f6e2dc48be80590b1a197c49189211bd61f4c11085c705da206678383a085db194416982d705da459c5e68fc902ee0c1e7ce8f87060e3cc23e9c66312461994637892125051ede3318b8718da198c57085e90c6207f480b4793874e0ecc3c7cd1118911e2630582f68f0b19943088a788abb157426943fb805a0fea3bbc11b141d1dce533811b14191db60498067054e30da12ac9bb1899094e12a8ea31d32094c74f475385820df20a3ce47028d1cf624b917e8e7317fc29f46f381da41aa378cb5d188e3142320c69b0d32028c227425b8552356a12cc10b02f1095612a8f8504b23d9a12ac25b04aa3d92280c50102f1183e03480df00520fca09cc0fb0271183614c8e108b8b093c38182488b87171432945b98b86194a2bcc7030c160ca229cc46d1ad113666b9824e80e303ac038413988064aac7f64007800e002409c44d583ae0874845878088b7308463d84d518b5102e044828d21ad0e861cc8d26871311ac1d04387887e460a193c781226e34da149c9bf1a3a46ea13cd2e301bd02c633e80b084db13644cf8b7b09ce13844d7423f8be217bc59141df97ca135c5ef41479e9e395c0a38eea830303a487d4151865a3ed20a7c4d7147104fe5858b0d09ae2c42098d21b05e104ae4a689f3023627a205ec6c5247d02c633f8681179100de07687528067020c14785dd08ae20643db401185820044019803723ca32646588011194a00de01b80330cba0b04058830102ae33bc04d8d6e816337948df8037806600dc33082c30fae04ac0a88d60806700dc1608033016204c4330812b017904c60d28033016200dc330815d01fb012409640b1834a0044160816123c900ce0198011196d00ce4178d03105e00cc1758251013634940588df300be0414098826304da34cc38b8dbf1b1a438404481d3051a08f402086bd070e188c24090e71c5a177470c40bd8cba0c0467d809b1bc900ce968803300221914330825105ee02f46498c8b0df6323c6c980690c861ffc26640bd8c820b0c31184630806172c03e801d07e502c666c8d250df63402019d2d100224b4c65b4011806635d469680e900220b0432e8de9060204ec0c290830fa63922039c06b139500ce160865d1bd20c040398263011a004401b864505860aec05881b7017a0c9c01982f708fa2642019c2eb06e200cc41892691a7102f6350864302f246ac96a896e816337a432e82c10602054c039826300220b0c12880b11a0233e467381d301fa360c0c0819919d6358c67f80b58e2e43843bf40b19bd219741608301027601cc13180110586094404d8dbf1a4a074c08280b121fa1c5c87080fd1b0606646a6877f1be501ce039813b027d01ce84182510ee6337a019c2291b5500460a781df04be352432f86610bf600448a9805909020f72008c65f03be365c0a780330576420c00880730c46338c22e845b19b615e40704073a106004405a82c1006e00cc0ef8073029e097c6a482511afe10bc87386230e9e02f4712845d1c3902f622b84351c1100460a78cdf058200dc0ef807304a2038c0088d7e80e71974330813b060234fc05e4011829e337c217814f03be097c6a480330cba0b0412890e71c4210d46db86231c12004409d83011bbd00462ee828f006a021402e80730de21d1439c873d0e861d3c11e860d1c06004429c877683bf053c66290830582077c09d82510ee5077e32e9092829f09b46c8403385760b0401980e901c6355c88a8cc080c7015c096403b809e04b2019cd752106188c32082bb058200ec2e582511b2244540f08b290066015403180730de61bf466f82791a05018e0a791e2807700ec6bb8d908077077c841862305760b046c8911504be3524031803b0042005459440639192381c71a8dab1b8a384c1c4845b00c616e43c2403b8c46077c6c8825f05820aec88a8d4900ba0944240847b084e102c0c08e071c6a337c7108dab007610d422b829283bf197c0ef823f1cde364211fc65f0cc2006c11f440b8cbe1a8c16185fb0dce32440468d9883bf17ec240844922a6097c6c840378cbe23ec6c8802d0032197c330803703be05be24083da806f102c160865d02de00dc18081531a36381c160865d02de0c0409d803702a6042c205860f058219740b78301027600dc085840b1a9a420c69287931c91)) (q (ReplayFast.packedGroup 6 0x1b9c31484870c2a368a6bfd05f06b935de2aa8c51093e1a8c34a869d0d4e36241ce922b185e170487686289ab711a42674d59952e17a45474ca58dce18a23b4c769249930be35186950b860bda595cca5197d26ae0d58a24932f12cc4c2ca2102362542220d04318a20cbc19689ab24121a5435186a9130a26c44cb849f24c62cac22082ff0062486c09882f3022a088c8584441965626ac34a86a30d520cb44c28801136226a4617849f15c21dbc2208ceb021a30f62e182f288832614197832d135648243548e33093e498c26985550dce30f42208274987b32f46c382f496570cbc19689ab24121a5435186a9130a20044d88e33132e1a7424f92630d4e37f463685552436028481a89ad8dce356a4d5c6950d461aa41968985100226c44d4832f060126a624f8ccd1ade402c5708d0d1a15265e24f82d503d60bca4c2c49f065a1aa44c28ce915c2045c34e889f076e40cc617845b065a298c50f845b1412297485d872b0fee116c24f85e9224e47448758c3c930b30bc19686a9230e2caa4b6c3011c3626144d489ad1356265c965896c9657127c5708b2b252a1312617c6a91a1e0efc61791591add30be354832d1a1e0f341df849f19d233ac57091d1255d2606351869513024a8a22dc49f065a1aa4353842f1ab2116c8ac92591ade30bc2628ae108d247442694d6f893e498c6b4cccd19c7404467c4c2f9ab2116c1e986a724b21a74354832d206610bc413832f0d461a541808c2e989f338c5424c2f893e498c904922124361634636487392aa28c40d58a4a88b7410c4398d590bd6313c46e8c2f0a82116a627c8dd189e30be46e8551093e1aa493185530a8239c42aa86e70d4e1a74314848d01be0a9c40191ed093e1aa493186a30f42408c10383b9244121ce5c68d590bd610bc24f832d0d521a9c4398d61185e16c40f985ad0b1e439c62385090aa62a626b1ce270a1135862f58a9690e721cc217849f065a1aa48139183165530be33787f50e4623742978541185e2892439cd5922b217ac217849f0d52498c34e86a71ac2408c8be91a30c9e163c135848d0c5221cc8738bf90a12200c17b4d619ab20ee41e585eb093e1aa493186a31ac216a443992209ac31a9c2d78b711abb3fcc7364d5b98f618a25c6c5eb14292d4619a880a96872d0c5a89061171935662f78d578bd62a326aac6450c96194426c44718ab611c2595cb2b0a1d0f0652583c114b5354e088817c99f3048c0928030989b060c67c425b81fe096a2dfc6670b7d20660d58c4c8a730b5c40c43a3874614e26a8c51b22ad26c621189b0830306140c04d4d811247ea68bcd170ce1000e0c6800296171b4c58542ed8ac20bb26a4c52d23ed0e0e85483829a83038c94e42198582086203ac03500e90dc614d83709a7f019c93d4c438bf6310a2a6c6c70a99246e04292968dc3125c95a46b7833203fc34282a90d6e008c12d8e23011e354c3418fef1c6213d4343909f1bb21a540468691255a09ec370891b1b8d34de340923489db19542764d3183c644aa31ec6590c7934a62fd8e3c9a4f17a480b4d258cfe355240bc5ef102d346e2f691e89a2f3fd48f842138d0e084a689c68523a5310e1978c429a1b0b548cd4291a10e0a42680c6550cb62e1267fc0f1014933ee02a904099f303940d84cef85323562675c1270252015c687444380a60e5422183d88a03067c085850099cf141c8044ce58726430a671c963035628fa65ac51d076a135c67244338caa135c24a86df19ee1c8421984f8989b48a48898c4c904f154c292882708d232d266fc5531bf92d763648b5c99b708946bb85910b5d155e3088926812b155c04a4c318bf60b046188c4299b304941e484c2999f35e41904cc58f8a16042cf4cc185a60d5c1784cb38caa382a657c601195d32c632f901e84b7119c12d49218cc22482652d113245132661e6917c992740d43e74753865e1b4c3a94c8fa096056a2dfc5890c0a16fa645c6570cb22fea641c595049d31ee13f8275065a3f22638c3c32045225e044889698df0e1c4ba4c6d85e20bcc15292a696bb2d742d94c6786820b4c1784c638caa4402630c21520f52dd6827861324362dd262dc1fd0db531462a988dc8db7196c36d868d0e121cac58f4c498be207fc3e286cf163f0c142d04565866a357465f880b0fee15946244569859619ec35484c1022e2c7c2b4900c989b139465f414d866a198c0a6903d1016204c2b48c498e6a48a20a6c52f0aca32cc0b1814c988f36f465f4c3789c232fa55fd2c9157d30c6105820f0bf644c2617c51d0ad530b632782d705aa37c48114c0d823628d25efc67305ca046c5104bcd87f6165c8178ee2970f138429a916296ff0d3c05e86168a9b153430dc61b0b692dee1e192b096bb1b241bf837d20ce40da595c17702fa067c284473b805600bc62989bd07b510ce219873a83bb075c0ee877e9653030c06681c88c671b64319859e821f043c84a4b238a8e118c2684b118bde17ac6414b0b865e17ec9604ae1a58a36123f0c04f0fc12b6e02780a49397135c64d49bb809601fa4d7c1a10ce1267e0fe82cb21dd25be2968cfc924717e43688fda92431b44689490f8bde17a461748318cb63f9a40ccd1906821f4e6bc82f6880316c42d784011cd90bfe1e782fe8b8f18cc7ef427985da171c3328c6304f219c23dbc6830f0b) (q (ReplayFast.packedGroup 6 0x516196832f0d521a740a2883b106e06a42b78a188353280c50281a903b6285a0d4c6a90d3a0a220b2cfbd038615fa0a2c14d065a0cbc354869d0bb20a5429781450666059440581db14590596354869d052a0cbc196814d0bb214bc0b28b51073637040d4439b8d521a7414a854b065e0cb434a86a3029a1764356814506ba0a6c06a80cf197a04a41fd84971a221b8490d8b9f0ca609d42d4876e82cb1aa434e82950a960cbc19686950d4605342ec86ad028a0d7414d8cbd095a0e6c24b8d110dc237041d38b9f022e049c13a9211147e07cc2d4880d14750516196814d052a152c0bd869d0d520cbc2ec84ad0ac2094432c8165092e34443708dc10852045c82e8127004a04340a290bb0eb21cac36787650fee1de465f866703b62902333c335249a48a473b878b1e01051650d81451e260c9c7764145828a39dc0a18f00828b0d840a281330c130a6417b41658a9605ec09486090cb60e6c0b281a88cb315dc14ac69d0d520cbc196814d0bb212b414a857f034a4adc09486090cb20e6e51b8a35181a0e6a32ccb2b0353076c0d44609930a3aec1938ebc8bb318242ec8843145e20fc2b7460990be216c2b78a7e8bb30b2c30485490bb229cc6e0811705c21cac3fb90330cde2a6a304cfbd0afe070c0cc923f0bb24adc53945d99c560e6a256c81d12a2206c25689670adf15242da85698b66142e12d8ae8895b076c4a9896505132cac5a881a524a106a653e828114e20e6c51641658cc619ac3f686cf17be05944ca899714410596331866b0fee1cd43f687670d9e0b2c19a90bb0ed22cac5a8901d06161d4408d877302ca06a429b84ef0512074c4288d37227e176444b43f786ca1de43bd86cf0fde32e21cdcfe11b690a5635486a30d2a1a743538fbd0afe065c1fb4281a5b625920a6cd770299095e26b8a0a829b349c1968c510736053412b8a9b18a22a245178a730d02146c26b91ca84af0534693832f065a095c1408c51093e33a408b8ceb021a133c5218a89143228bc4b382cb09ca434c6e883330cca30bc54a4281865a1aa44dc82951b09095e6288a9a829b26e4693832f065a0e6c0a6825714820a04543849f145a15a450b4295893e1aa425f83950d461a544d488011ab50a0612b86a9093e142c2978d851a4e0cb41cd86a30d2a28b419a92bd097e0e5414a82810dde35bc3338d0d15250a563548d85093e095c34a86a3065a349c51684bf072a33a408b833522e620045438a170596434c4d48964850319ec543917b1bb5095e354849f0a16349c1978a411a4e29c4197832d093e0e6c693852f09d6095c5438a2d1c5e269c19a86ef0cce2a4c0d78dae84af38bc33d89a70ffa1d945168a411b320cd435c86ef0c5e18c4185828f150e021c36e87bb1bb64a240d381ad10f229c412b8cc3219a0dca0a6c6a9093e26e4285852f073619541978c510cf6053414084410dba203c83186030aaa15449318e7119490a060a6832f065a286c140811719d10a06140814d065e0a542708a05059612b48b78801146112b633d839b20190a560a6832f237a2812140c14d065e28e20a6c6550cf61aa424f89b90a1614bc6c2832f065a31441cd814d05022d0c40786dd0cb245ac85c8b768503053433d86a9093e26e4285852f065a0e6c5019061066a203c3ba865922d6282c4008a0709c215920b6c1eb05ed0536354849f1372142c2978d27065e0cb427586a30d2a364c256851d0a360534510883d1082287c4d88801145628742708c370502202c2b782950c120ce412b89a9219a071c4a8816d03560c0478844ad9b261aa424f89b90a1614bc6d2906105962d4440786cf05c2045c2568ce914d136961968a249b27195433d86a9093e26e428585550aa214bc628839b24c61b7440790631ce236aa4dcc32d0736127c354926302c6237429785510aaa1e6c0bb801f1b2619546d2867b13721b7440790631b57180c65249b9865e0cb43548dab141e289451c9061137249326d5c663093e14746d58a330882131483283a71476351c51f4dab8a3636ac6748a0a9b571474331849f029a26cc50f84c520ca0e9c5138d471455369619688dd0f3631446d28a890a3633a45394da5865a31445178c5114321a041cd832d18a2364c32a87fd0eca058c186833311ba15546c4879b093e133c6748a8914e6135c61790dc9b27349c6288a9b065a23743cd852f02c6349c197839b1b25366619a867b0ffa1bbc3b286312479364e674867b1c5e269c36e87fd101e1d945168a41066a491491e4d8d997a09d261ec6a30d2a30f2652c69d0d4e32926bbc49f0a821332693c69d2065196632c91350db9342e2208335136526b634e86a7135925b63278c6c88b70b2c0fe8d26888328d428d8a388737410c6bb839b11ba15542a0832d18a2127c3549263065e1a8c34a86a70882456422d8e7112da344c685927e92db193c16b91dc88b71a543538df518223f0c16b8df088830e6c24f81af1aee0e6c46e832d093e1aa41978441099e0fac3a78fed02b611a45704441865e23742a081c7088204a46bb839b065a314422d849f099e0fac7f6896c9b07175c11e4d819e3e3c3c78c8ee10c0e3942685c74f0f363624685830102b63c0c2674d7789020e6a685cd8918d90e6e197832d11ba15042aa849f099e1aa46bb8d851a160e6c34e8c511ce2154493186a7084e) (ReplayFast.packedGroup 6 0x42748088123012e1e344b640979a0e025c90d4047813a0cbc196804703b6370408b8dd5143629043758a42816b48ac736409d865e281204bc393201501c6351869516e216341df920d19f5011e1978a3503b6011a02fccbb040e16c2023c32f0066122452084db14610116033806901aa133c1ae8724807f00fc00e83eb00f900fe196832f0076184c03b80472456088c17a83711b1900ee067921b03b900e6197832d02a6482401c837106ba32f415282f305ae00ec41182748073054c351869524a60bd49088d3f025a00ec411801719de09d2019c32d029a05143c7817b00663cbc022832d029a05143c7817b04de00cc1358251007e01c401c403f9dce3a4c78b803f0276158478981850e5900e60198145065a05343c7817b008a09847938f33051a09bc48d8e9302760cbc3a7815302ae3cec75e8ee709a2065472a92eb00be408407190cf00723ce2039c12d02bd0116196814d028a1e3c0bd80331dce3cac09d8561065e09447978073008a025c72a80eb056202740c88137056a1c7204ecf2f1e660bac78e822b157a07b455940978276055c0aa8f131d7a03b4082899a80e70a1c1428f3305d63c72022c32d029a05143c7817b00663b9c354869d04a2011472a815702aa15fc789922d1d7a1bec7998e93084a0dbc04b4045865a05340a2878f02f600cc7738f2b02760cbc07580451e660bac78e860704563c4c37c874f03263cea022c32d029a05143c7817b00663b9c02f813b065e0ccc0c8922d026e06f43a790cf1e76134493e846305ee408469f8f391e4e1154205403988aa435a019c039028a1a7435480330afe15840a684d12042058c0ca813b24ba054c7e58edd1e1a3f1427a8455052100e601c81450d3a1aa4019857f027615840a6832d09a24084022807186e2188c3c840459f323e5c0388ef88073051434e86a9006615fc7de8561029a00e4268804520423f12022cd43027613442318dfb00e60274785818f08aa01143748d4d0169027609d8d4309a2118c6fd8073031619e438f90130e0a011404e80c11a9a3a1c0ab8fa48183115c20a8fcd10ee096a04ec6790e2e42b40c5875480e73e3477b8071831e030201cc1450d521a74019857f027615840a6825100721094134827100e6063404e80e500e23e340608ef681cb3dc477980c189ea1154843867880e304ec0e9877f0e921bd486780710cf202d672781571df902767c48f6f1e12074c05a867880e73ec47d7818f09ea115429d87b3219e19e47804039828a00cc09d8561029a00e47d8818f1e02134433c90210e3e3ebc382804589ea115429d4039828a1a7435480331f2a15fc7de803924ba039c143818d0556051434e86a900663e542bf8fbd027615840a6815709a2118c022809d00e640845de8f091d0a1f447be409d9e163a1c3c18f80808b039c143818d055634fc13a81e122be4084022807300063e32039c08709ea1154060905500ba393a022cf090fe2415201cc28702763ac4752815302ae3a2c7468e3b0cf203ac80990550dee115422e823b1d5a3ad43b68e9a806702740198ea5028a15dc01980e502c100ce04e8577010e00cc0a2813b029a011402e807303623a54762842504d209c4137803b173e3d7c7a38f411e92040c7ab81d3007234ac03841b18ac205142a58549013a011409d832d065e09440c180e903623a3433c87170e3a433c80990e120fa1cbc37b81b306c23a84130826b1d3a3a5c0e9821b0efe3a6c754829906b90d8603883611d2e3aa413282eb1d3a3a6c11586ae836315dc0a2804500d6056c24187e0808b02742bb8145027615841cd8045202619e40d8439b828a027409d872f219e19e472780e51d1901162b081450aee0274022813b073606c67768183036203b4746826f1df10e6e3a58117013a15dc2a4854b028a04ec2b0818b02b60e6c072832d065e094474a81b101da3a841308e9d0efe43a4754439b831604ec2b0839b1d2a06c40768ea104c209ac74e81d31d2d0e6e08b815b01cb1ebc23f8d32808b04ec0a6839b0cf2433c809872f008a03940aa8e3b04d209c473481d31cb90396745826904e23b3c0e98ec8808b03941cd818b0212017c043813b008a055476280ed0361011671d842504e22e7c7428e5d008a39f2072c0e502aa3a2c1378ed281cb38ec1378e6a813b15dc0198145027615840a6832d04a2039404e8183189a1cb4397803d006a433c33c839b9d760554727409d8a92491c2bb852f02763bb433c8717202642b437e87110dee02740aa8e59083e350421783f5052a3d5c21a83f91ebe3fe47ad4295a04e018a04eceed031604246b6813b1d8a323c0b58d45007a3d5c28b8495013a10ec21a8fe281cb04ec07241dda16a04c2019c145029a0cb4128909d1fd24adc2bb8dc10f361b842b0803302aa3cbc84e85610dc2370495b85771fd200cc0aa8b9f1d4a37040aa92b70aee04ec2b080e59dfa19e4867872f189a3d3a019cb9f0d461a541cd900b0246125c0348ff3072607742e091f901223d847c78fc51d663f3c0c180e5006507760b0813b05ce0a5467c81eb1ae6077214ac09105d2077614a8e8d1d523a740ee8e9a852b0a542148e4f1dda00d439644298cf2433c3978c4d1ea63d1c0ee8f4487371e6c79e4295831a062c78042899fde4ada0d4c4570ead025e7898ee71e723cac79f813d012d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x117a0a2c14d0066391434e91cf0b6504e633787f50e461a7465487330ad904563918c6481d71aa408b8ccd006629a401986a9022e3334038814d1c8a0114165868114ea125433791cb0fda1e74168904901830e9c0f9859d15021ce4542858d20022a0a038c6a9022e333401980711496136c53440718d52045c66684d709c2291a023c1170cd200cc3548047199a09b2023c071008e06ac3348033065e071c1808f4e80e3212c023804505961a0408b814d0d521a544ad89550a2a01c44af80c112b203ac729858d1fa21fb4824879d03e60b441d3873881d7125480089628183207424b84c5178641941e98957243630444b080c112c501c66799048808f00cc7008863008a1a0408b814d065a0cbc354869514d2219453a8497098a011c0388a8107a62f0c1e6921b14b6304428c928f22a217ac54240718066011416584e92091011e3548497098a0e9c43288630d3a2cac5448ca9066648fc81b817b0c222a0c82287ed0f8a011c5408ccb1509011e3548497098a1a8c1e98bc32436432c08a8cba808b1aa408b8ccd065a280c1968047029a288c24a8033144a01144c78071143a03ac1d386ed096103ae33f832d0d4e120450f80eb144e17bc69240eb9bea28a451580c18bd64542038c32d008e27440a68a23092a20f44208033144a047408c898502761aa41978a1b008a263c35186950d4e3f443f6879d096235441d383af0752289c8be8a1f145228ac80082c9059a0b7435f86bd0e921c5c15c8071089e11847e0407184a209a4138826f1de23bbc1569058808f0cb451040458d520cb40198117199a288426b8a24807f2e7c63d40399fe64302019c32d065e04e48ff803301a60112019c139208600e40238033066a1224247848308fa1a8c34a80c1007e343403880eb099a14bc2bb815b0f5e0f940a240eba08603ac0a380de80e3152c266403f8072011c01983350272123c23e9043065e1aa434e807101d605942a5803f0afd0596326816501be13248dc40eb865e1aa434e80cd02ca14bc0754071890611f432880c10272410c0388e2f0072011c01983350912123c34086a30d2a1e3c0c2801711d6234403e917d02b6069407e86c10f2d061632680df020b088c30a85ca818301c409c91ff091e120c23e81290fc21e3c0828651094604b441180170182037c0a9c22305ed041609c848308fa01c4082848924d645f4094878f00661f848218039008e0cd435186951a1a13342978b9b028b03ac4d640718072011c0198335027247fc244848f090616dc0a6832d065e1a5424b86e11b824274808900b256e0a24672854b0f3630442c68b7100e201f44c0826b04ca033c0a9835d028a39e47aa8f050c0e3de2019c13923fe120c01984970dc2370484e9011030a33948054185910601c2019c13923fe123c821832f0d521a740c2857f006600fe01f81c2806700cc354869d0afe350c09c90430912063423e878f259a32920c2c0330272410c244818d065a0cbc2a5804503090636472890d09b625220c2c47d192a051e30a8ca48273051c2a58139213a055e7f9900a828f055c26841398d3a1aa4197814702721d3c0b24147865a0cbc354869d15d215fc591854b091e051c0c2835d099e194417b8d3f0c1a064a0a3c03316461aa434e848f0afe152c09c832f019e03540c68147099e194417b88031949051e34e848f09121a8c34a88c9003a0e7403d818f05ce051a0c7c18f05e9063606a80cf16461aa434e857f0a96063209cc78f027211f424784891a7e183490b8193019e04e423e8489242e1e3c2478d3f0c1a019c0c6819282730cbc09c81910e9e055a0c8c32f0e9e134209cc78f065a0cbc3548ae9091204e42678651032a064417b4139919204e4082815a832b1aa4197832d0f1e2ba434e86a70ca235fc17b419380ce32546b5808d04e90646154835c831f076c18041479ffe051a0c6c2a71949051e0a387fa830b123c244860e82af133424484a11191054e174814ba09605820a2cf751e5a3bec7c2828b09a9040e1ae925c81fb0d94889905681d742ac43f40c1865a0cbc8748d8c80bf017c2d6409d9c5629ca01fc19924fa116201cc1db065a210c1968a2d00720cb404e8549018205343518695007e37040ad8c8f01d603f43278e6d0b1a3c0a07ec32d029a03ac031873881d726540758a27145617a4659406381f612241f2403f80720cbc196803f013a15240228547022e0cb4351869501fa040c0318489020a052c1f9858d242205120a5c4cf1cda128c0a2c8230e710416016801d0259018e03184a324224a7c26741038dc242740918cbb012d03f60758a27140626d44e840eb95922d2c5ea8bd10bd24b2201cc32f060200e2072c64f1cf5030604e832f0e9d027601f86a90d461a5434e8fbd1a8649f480284d108c6037c7fe809d05ee0aa424485cb07e502761118489119100fe01c832f0d521a742a58f95060100e6354869d0072152c2bf927d029500e601c832d065e1aa435186950d3a05942a49209007e125c3708dc1213a0fec04b921b1cda30f4636403f807200cc19689511442137c5164039865a0cbc35486a30d2a1e3c072809d00e6030432882d724fa133c07385490a8e00e406f803f02bd01ce00a801f00ca01ca073c15d01fa0582072c1bd01f60582060c2f105e60a941ae850b0f21027624b86e11b82) (ReplayFast.packedGroup 6 0x254450e83a71002111c1db8a1f144e33e40e58d0d1451045641f8a231086125c4c78115135625446668123024a12fc09087ed0d9e0b8416491f902ad048641f88430cd632fc3328a2f0f6e28a208ac3f7066604846e882e10cc61d8408a8a2e824318c433587f50e4615b467a852f0b6628ba04bc125092e402c04b83930c9e05b467c411f8cca2e0a08ec0330d521a8c34a8a0f107620dc08e84e509c2135c4a78a071416333444f8447076e284467c880114120e9c24b81cb1a1a284a08ec14d141a00cc507832d14060cbc5029191008e286408f811d129d047e7fd86a30d520cbc0208033065a280c0a68a0d140a283c0238a19106e20ec3ce8db51416125c80587b71fe612fa089c199247d01160be8113005a0482020c041029a01140b28a0c808b00cc0208147023e053c0a69191008a0cbc5a6898703562064272813916f90596020811f129e01043348033028e047c0a78993029a4644022832f140a06ac02381391431053e5bb87771315047e0a380330082047c12b8a0e823f00cc0208a0f0082053408f8a0d065e010450280450082011c50c411f828e01040a7811f1415053e0a680411419047e09d8033029a01048c880450d3a19bc0a787ed020e1e741688043023e1c3c86386791e19053e24a8681239619bc3f687670f5613ec644852f0b660ccc18785db1429051e3548117199904866a9817b01b6067c269819d185e0fca07ec65522b503ae00b92a48083045c0a6832d065e1aa434a804101d603f424b84c5088e2f0c1e9884911b6125c90d8d07182232ec072817b01b6067c1f984d281fb0cbc0208a35065e05340208a37092a00cc0a780eb2316011416586810d4e03f40f985b1211216bc1d38a3d0b02199431e40fd865e05340208a37092a00cc0a780eb0b32462c02282cb0d0219cc3ae8c470eb21d843958a430f521d9438d87f705a219ac1d3866502ca28f2075c041008a00cc19780eb029e28ec4e981fd242903ae020832f01d628ec19780410d52045c32a8497098a0e9c019814d2316456c51f40eb865e010451a4071866a03f2020c14d00661aa408b8041199a391402286810caa01c44ec812114da199433687ed0d9e1b7433981f303fa03aa090c85310ae05340198e45028a29ac62d80c18bd229ba038c14d00661aa408b8041199a3914022807110c6219453a849513ba030425781210fda19b431686651506051454081fd0f2619ca090c03310ca218c16586cf0ce607f454081451506400454240c19ff6125416586810caa1b3c3ce86dd0ce60304168411d835604e2075ca6b16f629bc2f58a5680e301c4075869d066616cc297814681d7047426b851b00e201140a686a704a203ac41989db092a048416586810caa19948a8866b0fda1fdc367876722221cd4339830b06c60a0c2cd40eb8236135c28d8071008201141658117029a1a9c075895b209204e40f981fd034a29dc200815a81d7135c02282cb01d641220b2c6a71bea0612075c071008207f4075814789ae146c3de866e81d71a7429785b50b6607cc26b84a9022e19a40a6832d065e0d6c0bd80eb1c2e0c0479784f51f420e8c7f4873881d714bc26b851b099a134425083ed027206947f6815a80e3045c01986a900e233340758a8909ae29ca075c1170d523334022814d01d6135c0a3853314cd051e19a90aa81d7198c0228335029a00cc08b86a9199a3914165865520ae1a043f687eb0ece1b747ea830b0d6a175c5424071808a0b2c340865500660534128807101d6218454483350cc62cac5a88cbf0ea214dc623876903061fb43fb84ef0ece1b7469b8735061607542e9901d050603b444b40eb81d619ba0a2c6a30d2a1a9c8ac8df50b1a484a075c045029a00cc03880470a2a010408b87ed0fea1b3c39186730ae207cc019832f0d4e0694945815b08021f02038c2cb10b2217453a8a7f066a2cac5a88cbf0a6a1da40d381ad0fda1fdc083816502d5010602282cb029a01c40758041023205140a3833516562d4465f85350ed2011c0d381ad0fda1fdc043816b10b205963b38735219a0c2c8d6901c828f295453f8495028e2a4424a866f20921fb40f9879d05a20e9c39c858d1532400454a41478dda35420a2c041109601c40a680330d52045c6668e45008a0b2c3408145149219bc82491cb0fda07cc3e2814702ca063653b81fd13b505960a68a7b029a29e442f884b065a1a8c34a90010bd6124c52c92e302ca0ef41e883f324361574329817b01ca32ea0b2c6a70b61051e42f8a7b1a7a40e453b41458082212c08e811900e2053401986a9022e3334722804505961a0424a866f2092472c3f681f30ece1e743d58ca305a20e9c2ce814507520ebc0b28147030a163439c4185951a19c46a783330a5e0c2c2ed84f882cb19bc0f987ed0caa09443329001222216040ea873910ce1afc2fa4147829a0cb435486a710de2a2c52f87390c9a163c2c888c9210a1574050817b01ca00c20a2ca4d0e7229442c69001149d048668b89e0808303ac03886a9022e3334022814d14ce011c0208a72808f14cc5a8404181d601c433787f70e6a1fd439187ed0ece0114165904900821fac0a680330d52045c0238ccd1c8a1a048e58855148e2144533813b04a204e40d381ad028a0ccc186830b06c6041c0e9828302421c3c3a286b10e86360c209853107c6)) (q (ReplayFast.packedGroup 6 0x402c2a482e11201019616e884b05220bf41588065113622544488665057207cc5bd888f1132147c33e85eb051a326a15cc29105fa226c16e88950cca212c15888910912222443182ad09ae3f643358dbd1119019603382e705720bdc199831b108a0a4417e884b0562242445e806700ca2dec11688f512860aac28f90da8637005401082090636193480d431b8bfe0b9c15c829105fa212c32f88bd004601a432985ad09260f0c47a84d1093e14bc48e8fe512850b9e03382e706660ae417b430d942a0c2e2f58c6285cf212c158806700ca005401082e7055608b410485ff00d2019c0328489055a1b143148f930d761342173c84505ba212c1b1877b0fde449c480828d0cdd0b7616e884a85c3135c43142dd9fea122415642b98ca2406a15ac67f24dd0ac603480651bcd0ab60348e7109a10a962f78cb4852301a4033882d099d0a3626b848910c50a261508d54850f1a2c25c42858b2207842d7428386b602f213acb7f069e3f72138cccb1a12177a137c99d150109a631d86fe84c3023c707425789821a4c2e141ed87b60f5c2fe90888097012c0f690a4847b02140458e9084770cb4190422b899e39b4324865104373ff492f41eda09607842018e6d2525077667c84c283ab1a140ea41d78d8e49b20eac6530397129c0e541d3835e128483641cb894a00c20e1c6c70ad106f6028820e836714744ee41b18cf61a045eb41a783ae0a2c11e419982f20ca20cac09115fd064e0ce831b1b1106463308808816b02d4802418fa28a2aec0fd81fd15f90596538851f14c5017e2ff805f22b237c2002c0050f3638e4260414f829e30e42f98b36829f17c42f78b20829b07f468a902a827307cc33940e58a8a2092022c35924d901068bf864d0e2500ce35480410272410c019816514e100ce821832d008228b43408033029a465c0a7804501ca2a3c62d89e481cb0114821832d008228b43408033029a465c0a780e503e61d72072d043065a01045168681006605348cb814f0cb6011436f871914fa0394531818f074e10f454b418fa08601040728a63029a29f424a814f0cb61ce454b864d21be3f92072c14f0cb6410c0208033065a28b4340814d232e011436c879f031d011602287230e36410c020814d14fa00cc54391970d521a8c34a869d0d4e03941398a970bd6298c2408daf05a20e9c22790850ad6408425090be81cb410c02080e5151e011438d8185031f0104821814d14fa00cc54386a7090236bc16883a70b610396022871b029a410c0208a7d092a00cc54385ef1aa244e45314045a08601046ac87610ed6053c821832d008228b416582df03e606140c881172086010443d887f029a0cb435486a7090201140c787390b1e039484280a11975063e821804100662a1c2408daf029e053453e849510f621fc1968a2d232e04e434e83a707a20ef4258921b0f3a1eec0c78a9b25c6064c81b82f70c324564112419386660d641ad87e901be1b9c11a809f04e906468218041065a28b40a781910ec242ea0c8c03300820534821919714fa1c6c5438db51b5e053c1968a2d05961a048068481030b35845314165892e04540b284be82d719fc3408b40829f349c0a741578cae456a0a7c041142d05160cf817a8273053409c80411a4e29f209cc04100661a7489d869d065a01040a785150cfe04e48198a2d10fe21ec0a28a8f02ae12ac3ae41578bde12045314139a0861a741968041065e04e40a7815710961454516887f12ca294c0b58a71092a36bc0c287bb031e2a6c8e78d4e831f145482841858d9e1e743398d5103e62dc4547416b8d521a8c34a878482af055c271904314a5055e0d5815706ca0ccc3389043145a48a454d41578a2a1df43918cf50ada14bc6a790431535053e8198a16827340cc5204115892e045208ec39308e20fca08ac4bf201604e495b4041823a010408a90bb0e561fdc04b8033029e3f4453484db0cdd053e08e8041022a42ec39587f7012e003416580330d521a8c0a788650dd642dc3378a890cca139c54187b712b9053e08e8041022a42ec39587f71fa2025e08e8115008200cc0a6832f0d521a8c34a869d029e055c0b5809702ca227a0b6c9570bde257a0b2c3ff2015025e24b90bb0d9e1de4425884d1492145404b903f02ca255204bc84d109642ec3b0872306660cd452a85b30a5e025c6e7856d0cca21cc3db8a4e812f213424b84e5199a12fc04b895482d7010408e814f029a00cc7228db1022a0b2c340900d21761cac3fb885710a6291c0b58a6b028a449c536416b8bde120452b4157829e04740208033029a0cbc8c581571b6228c451a811d00820454019814d065e462c1658681201a200451d85ef0bd22f6a0b2d00b256e048425f83931a1a48aa073c15d01ce00ac251810d035e48ca0abc033029a0cbc8c5814f023a01043548157088e28c20abcdb11469053e08e8041022a42ec39587f7029e00cc4318a4b10ca05148938a82829f00cc540814f0bde00cc525848114b5053e08e811505960104019814d1b16391424b90b704f214641e041478caa3f5a08ac033065a28940a6832d0066263c08e8041022a051c26b8a20828f0cb42598a2082730e4c9154115865a0cbc08a8a1a8243125c666900b19f20e4c25f4115892e05341968033023a010435486a30d2a1a74421883f022a13942708ccd097e) (ReplayFast.packedGroup 6 0x1d4a373c59119c51b7e2c780b48daf0a6495346bf890e11dc06f40cb8196036c0e445d987061764036454f86b6153c2d946bd8bd6104489046b98096101a35ac6031fb91ac681792108d4f17bc93c416382c6359a333c2d30ccd19e629186aa8ccf333c17b42618da6119c311848d04c20e022acc6810ab119663d1846b0c7505860ae81610092429231ec5f90c5118ee24c852515c1186e24f855509a5185e06380cb0abd184e1978c308c1f0b4c306c3410f123462260c6610ca61a4c26046078cc21a1424c86528bfb01b41c143c18cc20f0425645c988f617222fac35306aa037a2edc03304f9172624680de837b09dc0de827a8993193426485c88bb30bac0b345d3856a299a2e6c6630a2a14cc59345cb8d4a1a6c314459d8dc20f6484e4569893215a22cdc1a101bd15c66d38473124d070e2a481c28a831504871456d8ce6347480e41c38d8e070a2b5c2210b9913561a684d48ad319843428c928ab319f45e7453b8696037a1b7c3ed20150d8625084b086bb0d74523430999ea0ccc0d28c80832b0e9c84e40ff88ba41aa00ac4df0029025e169819f0af20bda04ad04314a60ae40ca8661012a0cac1a380971b4e249c59a85031a31025e15c8095068e3204195867106c22a8c52682c10bf6293c8a181f304ea03c413f4095949a0b8452680ff06120ae41b7834d0ce229444f78a4f109a292404b8665012a14ec6dd430981fe293418482b906de249c30180c513de292c5288515187d0dbe4938619069a369c6d080e119010c261848a4c812b1b146d382f9012a156415e80788573294c1b7856d06c20cb415c836f0ada0d841968b170bda305a1b0c5e70d8a0654341819106c21b140ca85e70d0606445f785eb182d0dbe36281950d0629342b685e70ad215ac1b745698d061b142f785e70ad229122b7c3a7022e334a2b6ca4d140e4b244ea456b866206422b4c0330321157611b914a89ab0be426a455b892e12c20e1c1c30b6914ee529895509ca292a29bd1c1206d14d6525851d148914c67e4827a8a17156c30d439b98e648fc0bf41d786b2075a173c1e71cdd03fe6ea8194817b0d1c551832b0d924b8c05e8275057a03fc1c042c5858a09d69718274832b291c361819484e3127c972419587360b9c138400d801a0652130c00d04c108ae006822a83ab00340ea41cb801a072a0e1c00d0385086e006821a83bb00340ee41d3801a074a090c00d024113ee0068cfa89f30034677405f801a017a01dc00d007513a60068b7484b7003412d44d5801a2d7225cc00d185912ce006873a821f003408744b1801a47e213ac00d04e90e8600683a08263003409844ad801a488a255c00d131112a60068cba894f00346d14079801a01e2252c00d2071127600692ac890b00348e6434f801a0d3a23fc00d19d911e6006861688eb00346ce4471801a2012231c00d08e9117e006921a88af00348e1443b801a471a21ac00d137910ce0068794885300346f84425801a324220ac00d1a5d104e0068d38881700343734401801a321a070c00d01c10fde00687fe8267003409942bd801a0af206fc00d01bd0f8e00684788063003401843c1801a1272138ca5304e20e6c6458a4d06ba0b8406286d90fde41149028a4e874717ec68b439ba40609c21b8c545250e3724286427198a209c21b7c5f116250d862f785e917e10d7628d8a4a867f25cc286431b8aa6369a152c51f076a0a94316862f1ba60cfa138c6c304e10c2655f8b3e84e309c452342b98be227ba138c271149a292415c82e7a27a294a15cc2b905c317a452842dd849e3f2415090368573145c15c4271890609c215cc0c52396294a156c00d192909c63618a45191609c46038bf7090a147c8ad8c0884e30ab46458519057217bc1388bff11c23004208858519a208dc58a82dd0bf6345c5fe4271991609c42f782b11a9e14bc28c80c5184210cc8ff8c0e84e3322c36283b50bde146417087b9223a09c2170c0c525d2306a138c41104e10b7606290fe857314641568c8b018a2fec60c8495182e17ac20888f91fca14bc6a78c150cca16241848fac855b2eac5d78ba7174a0ed428f85ef175a104467b82ad16490ac61da851f22b50ab6301879117510a463328c62851b3eec7db84f51e6d03561cb850881a730048fe8c18818b19f45284097940e07fc52640738a8a348a034c31d02f5019e11085ca801b410c00640658bf2064200fc651099d005608d8dce801b212c00f801505f2003200fd0110912019200ac48901a6031400f801500ce04ec808900280cf4044039881a80cb218c43d8e1510a6146c6d8883680471494670400d8522003482183008043112c355400d80ca0b7414882fd117a003444d88891126225489386650b061fac15882ad1fb2223434082cb0dae124c80d400d85220bf443d802300420054032820f001a211406a806900ce449c33287f70e6a0a34268900b2036127c29788fd0ca2244417b867f0a2e0ccc63190ab137e19d42f38939114a0aac7ec8097049e09da146c0230cca0ac415c88368047019416e829105fa00340118935117224f496492d50be217bc14688a911de1fb404b86cf124640ac1568fd911990ae64258291055a3f6417e858303fa0ae42d085ef090223d44cf88c285731f34384872b0fe640ac89388d685631224425428d80d219bc82b893f09a2))) (q (q (ReplayFast.packedGroup 6 0x36b424c8d0f1a1a0f0237ccb710df122e617b88b9198124461808fa6917b013c45e490d892e0772333c3570ccd24268ca8a14884f1954336842718c5240606e904681cf0be40df80e689cf13842734775892e0efc93044e789ce27021cac3d3077e1bd2097c77519d2343c1ca812e836b03341a581b491fb0be4633460b8c160bd247ccc530dd123d6294811491cf125c4738ccc91e7125c8f348ef832e1e62473c3fb24c121961a08b4882ff21940bf48e185a60d0417b4819903228523ffc7ff13f903e607c827e91b732cc50c48d78bfe09fa0cfc19f01bd057633f8a7e81ef331c07b815c919b144c0e148c38c562662439c4d710e522f63d38adb0192093a33cc6d10cf122e66bc91d68f7b1ef460184df13491b5636a867885a3136c168482d8cc619ec82b8c630fda22e415f85ef15411ea63d48bb9105922e655485f3159d22b64c18a1e845b033404880c3019e034470890af045922a624780de914b024411644a989520752116c08d0459221e5dd8411179508b6129822d110d1f0e34187c28b672f745f4841117c5140638185010b65228e0f38914854b277c4ee89d9054a275a225c5fb01920aec15086f7089609ea44dca7d0a32298a44ccf831ee63adc113882f1f35225e7a18ef50286397a3ddc1c507011c963dd8a80875f1c9435940d3875e034a3dfc6570f7d20162518804912b1a0433e8bd291271f6c1cc8596833b05ec0ce819f0b65043e08784cc8f631ec484248158caa326c33584278f3e20543f784269123153c23c488f8a92485a11fc23f111d05be014816f24c91d8631688768de71d84539445d88ba1bca0d5ca4103562a1a447cc3b0be62ce2124c0d904924352446cc2117e6104460548838be629723d3c7a704ed0ebe44183af18a9222647988ad11450ebe1d783b31871220e1d883b3185121ee457823711b121e628d895884ab09544e346798d0a19e243bc65721a121ce26f89c090df19448754867873a133a432c19f09a10af62a5854705790d86783836100610f6e01683da90c7066c556485f897e1a9429f485da2060e92374c5f70b2214fa1c2c6e90709216e296844e90b308647e4924a90af015c1ed47998afa1e62374cda10dd1071606480d903890a5e12f829681f703ec0404853a4620bca37ac4a90de9213e427885e8ba7147428c8a74884f174c52b437198de427219fca1f0a32288a0bbc54f0a4603942a28073067e11b42138371005a05da28bca0d0a2e282a426c9db0a2e2762072c35701c9212e2f78cb2908b29bc28d8a848c6719b43f687ef0f8a18ca41fd14f093e398a13ec091011a09f241ec5ed2395174e2f585d2907717ec6e648378bd62eda2efcc9f0bbe32341478d9a90673f241449036905b17ac580481d9b5a239a40dca090a32283216cc4830f05064e0c9865282a30cb40a842598cfa195486c415185b2091480c815104b1206633e8c62832b06546a3481795a20ad456f480d8b1a341a405c5fb01920b0c6aa827690132a7c56581fb15d9201681790ca8b8f17b42e346e3a2d61b72101c6e30405200e04a8c028fff17ac4f847a997722c1236fc7a914b101e617c807882e300940b843558b1a1b7a04bc355012d1fee32d9270854b135c15246ed851e360a259c62b096512ae01384aa800f02e40034435863210d2033c59500cd01a60ce806886d30da4252454f8d8e153a18cc58f0dd908f6043823c85130c64144449b893635220e7c6950d2209fc0e7827c8e17196c84b45038cb643fa18ec31d0a051bc6378870a8fe319f465346338cae18ca3e8c655257911d655184748b8f146c4e540798da601e214cc29919b512ce34485c68957006c2594007816e001a192c32509551d76340875c8b0f147c40b4485a38a12121d5c3ab0b0e167a3e6c19708011f0636891a48cb317ec490412f8c76109c06d812f0cb1064e3288193250d0f761cc805707b912ee3298399097649aa3dec4db09ce26da3ddc51514ed1ee653d851914c11a6634c869d04ed1ede08b80228f6729b428d8a828f53145452d47a39416147c504479f94de147c530479b8a4a111a3cbc3c72345143e0b9843b0a1a19447b1443b82e6143a0b8c32d005a0064242843b048605c406f4795a182408a3c9c6810cfa2b1a3c8cc5909ae31e23c7c17523251e360ba91ee8f1729cc28f8a648f0b28d428f8a32836706cc4eb478394d6147c52e477fa2f246823bed1b115091c4e38989d88ed71dac70f8ad28ea3148c3a84777869e48ba078c0f104f512de25b921c8eeb18ec67441938a8a064c412455b8cc2156a3b9cbe102f11db653b851914b91dae28d89dc8ec3146c544438387064ae237bc6f704ed0dfe3688628836b1b4c1be837f036a0af23aaccad05ed1d4632685451ac601ca387cd790e1d1ae635c8f348e9f44d4505474b806212a47fe474985061ce42e44745894649823a1c7390d7d1cee39c82830d7d1ce61ac86191fb90f061df83c08e67154c561454192ea11a42a04725a23e14bc94d471f86fe0fdc2bf47138a3e275a388c5a904351c3e112829904ed0f062c683d3078100fe8ac803f0b6117f62fe80a68dff227c29286ff09991c260d0855e8e0b08945fc919e8dff06848f346f98bee1be42d846fb89460ffc26746f99aba16ba37bd10d04f51bd622f8d068ddf125c26046ed877a408a374d24b04b6) (ReplayFast.packedGroup 6 0x39437c9171104e065a11cc0e50df237041b881170721065e5408a770cfe472c63184e10cca29341b78a8a832b1be40728a1082af06540ab80e50df210da0cac0e50df21e0c32a81931966150463584270ffa1c1c31680e50df22a341d88a908327039437c8d5682af039437c878319662a045358a9109ae472c33f8c5114ed051e0198330825f22f471e40e5825e051c0728157259206cc2ac41778caa1de43bd88c30db90396072819282af03945044147828e04bc0728dd514c9051e09780e50cc60654530412f81ca04bc8878a0914c219f42f4815723964b240a384af159904be0cb812f0f1605dc3f188cc825f065c072812f24062992097c0e514c217a40978156832f03940cb868b0a861e8a0cbccb3032717a4530412f943e282452b8681028e12bc8e540e581ca04bc0cb83570d0e17bc11c851d032645ac96489dc8327146428e85ef0d8e064c17690370f72167c33686030b0a10c464e4239832e17bc28183a701ca04bc1ab82d3113e08e4669869b0a0108e6330835705a6125c44f869b0d5214da072c12f032e08e428c851f221e0394533423988ba1e8c097819706ae17bc2818a150cfa318c33286711271065e09782d30bde065c28e851904720ae41d6859f0a720dc46a3866322d9167e3dc82791a8d14e654c90570fda331430343ad8bde40b410092c30a32147418183a7075a10c429c859f22da174c3be88610cc6415c01187ed022e41d485b82cf0bbd167e33085130f8114e64fa892f13ed0ae62f78a1922d6206c82b84990fda1f1415c859f0b02181a15cc3a71a2108e649f8712832f065c31985ef11b5065e29c85ef19664b2428183b515b104be2f782b904721a0c31786bd0a321b7c0cb812f0ba5065e0bb82ed0f7219b46a38585032d1af631782b90c6717bc2ac462f847218bc28c851f221e05dc533462f857211762f792c90a060ed44ec43b18c5e19542b086c702ee09e4208912f1fc908e615c801504721af428e851907621b5c22e8d470cc609e41b8916c88bb1df41b887b8876304bc19f42398bde0ec496486bd2586147c3cf878b1442214442a86630eb60cd4038823921561dc433a818908b90ec62f787851966290a15cc0150df228545a386eb0dfe0ae48b5817710350ae62f7866902ae318c1d882b906de18ca37fc7a302ae0ed450546eb8bde14e446d812f1035064e33081928dbf198419f88ad032712643a881928daf0e9c84e916d0ba61edc37546bd8bde4b242818147074e045c66985ef0a060ed46598ad88c67199450945598a0615bc0a345398bde1e8c659884b0a071954319862d0c56367a0b0cb8d16d9052e0a5909c81cf06fc073816088f317c42f78aee87231db40a3c1470c5618d485b431d8b32254a184c5d30dbd07be0f78832854b00b43a242918d0a408492a80a70d0611bc384868f0d261a54343829b249e0db438f8017251a068a13ac67d0d79095e24b86fe807f17fc01f423f8cc2095a116c6d705ed070600b822c802b00540e081fb9886368407a82748383005437c823f0382155c58e82a503f606cc3c982912586140c555429185222ada0fdcb1d0aae4b248b58b4703f60a4457b42a58aae369c493832b15ea346459a80970a7211e418e8cab02f21a8439941fb83f61d8211fc0150df2070411f855713be45c458e82a50ab21954631868d0c62199439591bb16650a9640c8665171d08fe6d3892706562bd468c8b3509aa0c7433081291c2e340a0e0cb890029065e3f687eb074e1c2a00ac015032e0e4453289e70bde4b220cbc015126905b628f8196802b00541c8823f0df2086462182350f5e1f340b681c1161620b42f7881713ad070644182a482db415c3fa87230fda1d9c8b881c1161632cc540816d144e29dc27283090fd11f361218341166a320480a87cc905b32cc49e81b2854b0a9440bd2cb143d1ebe11f84df85f20e12230c2f906821d4a21bd0f91519065e2f79164802b0e4411f8219188621740cb8461086e005441689d6802b198c4ab87af09be046c00a8c9703fa2b023d7cbb125962b3221bc461047e0e4410c8c43032e1ebc2fd90570fde0cbc32a85ef11062484585882d2292205c21b841113b5220e2f78543a5921c4c6594461847e0e4410c8c4310ba065c37c81c1105a277a0e0ce170dd6289a0cbc24306822cd46408cff032e07042008019160611840bc87c10a86190c284485d98861ebc0df87e102b5212e1da8b7c87230e4450c482d865e17ec1608219188624846c387af10ba106a1c8c23f105a0e448b5884a87230cbc2fd82c10432310c3d78883124244a420d8391074a089c4e748838f46212e4258a08905b1be4508423f8df2220c416891d047e4b0c9648ab08ec312cc3b08c62923b2864416c8830df220b40dd894915422c7448e4949837627342f781bb123920b6441882d12be415c3f687c50cf6273c6ee83a71291257e57785ef123a2a72416c8830df220b249ccb6f076a2de2416c82d127206ec48e85ef13e124e649f90570fda19ec15f89e891071be454886f913f2415c3f686cf0cf619544418b1d1272277c50881f9039a0b924acd2c3143120b6389882c92a70ed41d888029293343c40d82be92870ed42d348838f06220c659493f93421e8a49eccb325922daa49cd1710db924d637c8a90923b4b244f4491599662a421e0c65f0d0a)) (q (ReplayFast.packedGroup 6 0x244192400d8bf2149c342800d0d560c5c6c2400d8c86149c284843b08ee121c212800d0c79027e12285f90a4e0cb434282db0d560f7c41d850f013e090c35f409f80221914196883b0bf209ec11d809f08ee17d216dc527065a1b4436282db0d2e09146258405013e143c41f843722ea129a21bc527048a2b7216dc2450a4e1b143688c4b0d2e1014196850f013e090c56e80de848b20fc19685f90a4e1a14283842105b6091435542db865a19147b184370e050916210883f012609142aa840a848b0b6c211883f0a0e024c19685f9048a40943be81bd04860c962aa86be848b0cb413f86990142091401842db907e108c2108507065a00ac00c82db064a3d8c21bd019090e1052202c527065a143c2fc86850c4a1e1435f41ad835a48ea073c2f901cd09d613a8a1488070d5c169819887cf1ce4362845d206d0ee68be904b0bb10ec632685a909890ebe19a877083df0b042fd832f069a15c46d387391902066c0f7858486f325f44c681f912e106a629580e480e7151403982a9104901d61bc807509720bca03ac3791eee0bbc1fa808f0122020c04680931d4e39cc7c38fa31e62038c14580752432188c77f8fab031604240d440758f9201d21bcc3f506f216dc1f683af011e024c7d18f9f1e620f9c3c390130f023bfa1d7c65f06f2163437c81e105de059c908842922f90de637c8d6b019e07841dc90230df2416c9294367812202344a288f71b2a247c55385db08221b9c7c5435d8066235a115c025005608aa177c4052046100c736429d81920a7441042cf88e61aec91742af89060392137c47301bd09766cb83b08467341468186aa845f07e491342298aa6353a0ecc73901bd072e1028207095101ae7228685221e144c0358cfd134e072c28081d90de60de411941d9839614047228685221e144c0358cfd134e415c33187eb1faa0764297903d045e342c369874f07be08a2117ce450d0a443c289806b19fa269c0e58501045e08ce13792c30e9d08be0ec82d31c8a1a14887851300d633f44d3866320ae1fac7ea852f207a0ccc1918aa51822211435987b283b3391428982708397443c72281cb04de1a14289806b19fa269c0ec874e83973914342910f11d6197c422822f0f6645f42c6831922b20f440e584ac845f3914342910f0a2601ac67e89a706f21bcc82b87ed20ea0f7c369868b0b1218143b885e10666347c6854229837609ba0ecc9a10ed501ae3a7822900d61ecc117876b03f20abc887848106ba076439f87ed0466449c03789a70a7a0bf421b41d980d61ecc3b5822f221e12040fc82af085e3914289868b0e8e1b3c83a825d23760b9416781d91026211466f849f075e1bca0ecc2af0e6a1c9c4df8367046605240c390c90a360762117c06b08820cbc195874f13661dac16585010f6646ec39587f7224e08ba035c06b08820cbc195874f05de155c37942ef9366140417d89a7241607e43b5422f85f6269a035c06b045300cc280406b8ed609441af83310f2609bc105843f0a361d3c34592c9134e07e41578c490e7e1de4119822f06c601ac10a833305de0bf40948e01045110fe128835f087e0cc23c9c25106be0cc416986a31c8a1634689443f85a61d3c351869d1c8a1a2c689858d04de4b248198a7086770cec03642299d96390c1148ecc856f191c6ff85ff0b5a0f0c2248695087e01f466480c9056e09ea21fc43f0bb3176405344c78a52131a3c5d0070d551e16121827a83df1b4c6c381ef05ed12d632f853f0d22194a143c11b050e12d23a5c035007a390a2cdc4650b3519d695486751722466457d467595ca2e4459b441783421052147c65f0e9503fe346914d18c503b62f6841680e30cd44cf80710eb64b0c3b890ab0cea03b40c4828f01fd1e0e84e87bc8efb081c1028030845b193c11643298662079419447518bee43da3a2cc81065e03c2399cc1d184a181461044fb89f62b2c5a981f9161d1c7e3318c6284eb146413a471383e61d7233bc65b217902062fd808087b700641ed40818cee03e4040470b849205e48c946e790f625121e5ccbd21d209ea1dcc3cb07721b9c21447078bfe38f2190cd7924620c82375c65f0c9a191c2c786ea8dff4564018820708691bae22f8c6c8dcf177c01d822481e303c437b46dfa0160fac67141bf878e3442073c1bf01cd1b5e29481208d9b2f8488b46a78bee49d466a92590dcd16ee24c86850cc240d48db421b8b5a16bc02c821a85c70ef41e8845e82970b8c2d340e78296039a081c6570d4d02ce36680d1019e0334049808f206616ec347869b0d3a02cc57a81028d8f19ec3408b088d7b02545ec463383fa403a280c50113ed18be24b8d0d024114de29b896903fa25da2efc2d705e50fee1fd849a8ba73ba421545a384f609fc0f188648b3f1f9c1ec84c28ab317c42ac4585880209ea2acc1ff10ed028e02880a28a8735cc3d345398146216a29bc1ff12d5140e493834d20760bd492d915f099d140628d89f289df13bc83044fb8b322022257c091011a09ea07bc0f702bd11761ad86be886f21e44ae44318ca2086a213c87316c10ec627d802f805e399a00ac20b00290eb61d385a28723136c2708a68857316642c54239a31e27720cbc9f50a2a27da0cac3b305a1064e66c87ce82af03940f9813481cb1be40728a5d01ca1be40ab8195032608e48b88cb31522) (q (ReplayFast.packedGroup 6 0xe40a4814301da04a475c4035952e29f42088a628007051403180a9090600e42fb85610df2068c04e8251040e03541808e731ea23ea40c4805d220e00d476a8129024e2484085826b04ca000a01acea7006a3d440a4872c80bb120c37c809d028a17dc01c806303460354180848921ee017414b826b0c46248440f92071f4d017624186f900c6068c04e910708fa17dc02e820709121b44314922f22fa00cc24185f70cbe248413d828911a103561978c810582441c2d1405d813a45640318483028a02a401c85f70da215848ff847d0e0a43d46d386ad0bee0c0439c90e51ce63d447d48f771f4606740f8805d031203a422a808b1e623e1c27a828b0565027624186f903e602a4368809d23fe43942da80b1091e224444481a50cca213c631409d8912018c0d184830df205142fb865f013a16348be81752422049c0db409d891205dc2fb86d109061be40b78d19028a02a401c80d5043e1be40f98247171605cc332866b0fda1b3c04e8199102a2c6c08d8af8813b02741728a18848f05cc4a6895b12ce258c2f684ec843f051437c86cd1b8105de37c81450d9a120c37c848902ee45f40dbcdc1209905de24486d1028a120c2fb80390152244406ac57f0a5203541cb8ff3099505d664285ae828b120c24485f70da202a401c857f0a52018c0a285ad052a056a0a2c4890152163c2c688c92181018e24480a9090600e42fb865f0da2018c2d791a30c8e193c02688d101db14a42bf40a98a92091c0ba81b70a5e087c05482bd0a8e09240bb922f1c6e122437c85f70cbe15cc706824d028a28bc5ab8a9904b6307c2c4825b16ca27540768b1884b7136c47a8a72836f076c2a4824701520af432f85f70906477c0ba82490ae638342a3821f0da22a4c59e8a170c52107454b8589036e17843ea9031046e221c7c542378ce607cc37c41b7945a08dc4ff40a989120d542478483048e05d42a484890152152c8ef82490a8e17dc32f86d10b5e0f942ec857504b618a469a81b684b717dc2d7922f036d09262a3854b0bee1b442c682ad0c2a0a743144175891e151c2a5840b090617dc32f86d10ae605d2123c48323be17dc32f8017011a030c244807d047600cc2ec85748477005c01382090df1087e10f86030906477c2fb86d10c52033c0468017004e197c11d8b71077215cc88c86250066446a11dc4890186005c03e80cf0052009c29785f70cbe1b44112833b0df2446491c80331fed087e10f823b048e197c23e848f0ae618941fb82491322102c6eb42498ae6197c3128c7d04d64b1c5b8864d0459091e15e821e8477120c8ef83f7014d087e30181768333415c3f686cf05ca206c57c8cb282ef17dc1bf417580661e2c20a86f681ab14a42898783244a25e201cc5770bee120c244857b21ee03540ba8199007205dc12d41a5922e22ec47888cf0a321d720bbc65f0d2a17dc1b5833303b606944278033111221fc424817706c900e62fb857b0cbe120c87b81750d2a06641b58039091e1b44314826b1a6905d62fb865f0da215f40ba86b724aa18a20ccc19924b907964438bd2836f05bc3b983288333076c1ba830106ea00e42fb84830d521b4424480d5036e00cc0a3927d200a4adc0b78c5f033103568bb80d483a323247f9839f0a7d035687b80d4831f2dcc5cc8275170900e65b885f70aee16bc01c91a282eb197c2fb86790da2120c23e857b0f1505ce5148a1324162a52063c5f30db1028e1a28fea813f07cc07240039f3a3cc47c38f9100063a9a006c0a30036003434e809f05a6092429386d10d8a312c06384770d7e17d43c49174818f032406386be814705cc04f800d014619020b9c527001a1b443628c4b02e60f3c1dd809f0d3a0744018845722ee3d8c7198487094e091c8ba417382ea063c0b9801b003a0e1c00686d10a4e1b14625869d0d2e143c31086bf22ea47cc1f0829f063e173c2cb8d1283a300ac3c6418f813e003436885270d8a312c34e83c3077a0f4422b818f09561e3c21a418f8a4e003436886c518960f441de809f0d3a44b42428477043d028e00686d10d8a1a7434b809f014505d682581748147453c2938c4b014505d604f800d0d8a1b4c365869d107e14bc0b9801b003a0f4402c83c500a60b4c0c78321245605d47bd8e811eda3aac180867509f6054c071813b21560cdc0e8418f9c66155400686d10a4e1b1462584870d7e088c2fa82f682eb48ac7cf417385a6003434b86850732149c00686d10d8a312c04f869d107e1a5c0518527001a1b443628c4b093e2e840ba80310d2e1a14689859109021fe2051c49f0846339c22b8d70801b149c138800d013e149c2fc817301460164104820b0cbe127c34281e682e7149c342800d013e17e410583df0cbe3834827809319ce0e2410581e502de0ca460882cf02e505be0f18d8e8147028c227400d801a05bc00685f90f4216c43268387174105be0ba808f0869054e0c78ae7167207e45c9400d801a054c8a7842319ce10840b79161043f121c2fa417387ee18a20a9c00d02de149c0a9848701b205cc11d859b0a1905be2fc852702dd054e29386bf043e0b6c6c283150626054a16dc00d22e9087e34285270bf2361410f8645062a1aaa122c53706f1087e2fc848708ee1afc2fa82f7043e1c120b7c0171b5a05ba11dc17316b210ea006c09f001a17e48a78d8f048e) (ReplayFast.packedGroup 6 0xe0436f82b283133354400818900b2060c6838591092e30442ff807f006609f4387812f0dbe3f1c1a08300831301640c184971822198463640c38186034424841838d26191c15b868500b2125c37784bf235e029c26784cd052202ce3f090a880fb059c6be807c80ff0bec02c84970cc2062403f903301660bf4179868f03d6048203fc189199a125c959807f023b0174093411b8b2e228c07cc01b0a85033e562846d01f1016632780592522033a087cbdd17d22fac2d99076819f016416b82d505a6192c01984970cc241cc66984bf04ba1a94097405980b20b5416b80cf011a00c43258395005e0eec169803310160292067c05905ae0b543258033021e370409386d70186033c0738dcb08322482087c2d70c96043c1ca8061019a36b4479410f85aa0b4c0198d29041e016616a82d30066016408d40f985aa0b5c2c9803080f71c0407c807a80770edc669402d805a0094015849700761bec0ee81af208603b201dc10f007601fe0c4889e807700640158025005a043c486807f213a071c47d82d70cc203b4180811d00760bc4741818301ca03d47a841838342060a087c02d0032125c02e859e82030a04760405d8df60172076c2d7005603b422c40f58356259202ec10109460b5c00c80250056441408782a525c2017414880f480bb04041528025003200ac087910508de4b840c5805d11f62f842d58033173e168a0c5c4a305ae00b491b80f598224a8202ec0f502024414152801925c204a4251818b0e02047401288fb00ba0c020c5c10101ea04a40c58019005a441415282d708d20f6440689bb0bb1062e00c802b079a083a080c0f5005a0064012802b00fe040442b9295220a043c237818b0d0e1a4434a8291246e33c45a481bd0425062e00c807f0cc2441429688e7023a0094015810f09460b5c2e182f70342060c1a98349028e25bc1804183804a1afa08ec4a305ae177c0b385c28203197c07a801900fe0b5c012802b02520f34882810f06aa11a425d92c70522084a07ac02d004a00ac67186fb204e0f6c07a8019004a00ac07482b717c103d6016801903da0a92074c65f05c61c4204cc18b141d018604c803d00c203a436285f703b2040407a811d0df21a0c02c904f17c20e541eb411d8d06197c019835d1962081495d85a904360b4c16e40e980c2129439c80e9044a35ac37440e9823a0bdc03080e9094a060c1678794830701840ec81010bee05a63628628823b193c81140e980c2129497186c5007a04741f9858f2045026639d806185061ce401e808f004e024400b80250052023404980c3034a10bc47482bd058e094403e81c9025a0c146d98ec71d16390c76d8ebf1da203a462781830e96177403086111dbd01860b482251d9a3b64030845305160262182c025002e0694474812d05060af406181c9007a01f40ad42c7857a030c00b80270bee1ce401e807d1b520b1c844822511490b6e0468091011e0c1c6f188a0857b36842ab834d004e17dc39c82251b5247b42d741a581864b8c248803d8d861d2416d8333069a17dc24083050df207cc18981a5111200cc6e582ab007a0af466a811710920d8c3bc877b0d9e1fbc172866d0cca22ea15ec2bd0bd6241a189c58d1a950c1612b8aa7012622fc46c894511ee0d9c2f5871285b71d243388fdd0bee12040d288890066188c25742bd925a23da0d2c7490d86365455388c7057a095c04981a5117e1c4c1b341a584ae231c37c81f318c619940d242bd84ae2a9c46788d911aa2314332830a8567163410383010dd506de32f83ed036e37b42c691b50456096c03a842905d20bac0668d1309a219c4556426f833609ba158c47106450ab6687806a850f42ec512424187660a1a0d3c68d0f7e1cac182418b8ce62892071d08d142900f678680911f1e023c79e8fa70f02042438b90ad007a3b7407182eb100e3eca071c08f1e7a1e0438e907d0e2e1bf4870818b0212024c7e2808d1d6602447c780c30106009c7c1828b0d5e22643b187d704a23a240d380e3083e10343ab403d811e3cf43c0871d20fa1c5c08480931f8a023475980911f1e3e9c01e832716ae0bac7c1824110520e341c585b71f7e3fcc7dc429f8b06156214ec51f0db90766971828303b10a562ea87ac8513003429683fb20ca0f343d8427596920bda138c65b10621d7434682ab03e61cc4921827684d717a438f4245848a19ca054c0a921cd08ae00c822a81670bf405941db8a32076a132c10d1045096e2ca856a84af20740354249878e1dd2123c6570561087e250886683e3427412b41db8bd610f20dbc6b90acd0666343858d0cbe17fc8ac817505a60d820c4c69b206503fe32a80fe82ef000c52641718032119c160832f190205c43728530810326ec0404173942a19f486c416f8aba378484c414986321bfa0a2c09f2059046e0298d2882170cbc16084b680e715146a7854f1b7201cc1f1852319bd03b6180885281ab3d747ac83f91cb502a60069146813b19fc8e540638d923fc202ec6610b1a40cc814868f07a60efc25640398a5632ba001c4830cbe17dc001867912ea00cc23e91e0806b2d2437b400383b6000c24180350bee120c87b8003028a018c05480390da201740768129050238fa02ec5f7090643dc0018145015200e4368805d01da04a41408ec280bb1b4424180a9028a000c2fb90f712ca))))) (q (q (q (ReplayFast.packedGroup 6 0x4ce07c866d0cca21b4341808701160214044850b019e34ec7478f2504e6413c21640cf811602241cd910500a340847c5404581f219b4332886d0d360114851819d0d4203e4336866510da1a0c0418087011602140448e8f1e4a014422280cf0ba503be07c866d0cca21b404180731116153c0e1920303ae15340bd81a9214e03ba054c15101f205f405488470212415c099894682fb02a442380f920ae05440be81331181054607c80a920ae0544423893b0267155c099417d83e607f40ff80f90152415c423889d03f622120a8c0a901f2020c0a880a901f2000c893886d02fa24c47e881b711c50626001806082fb415c07c416785d247620a8c4a50267449c43640a9908e1fb4054907510d2327c43a40f3916e328c465406580ca0392054c13301e5016e02d80a882670d0468c82d302421e2203dc3411a320cac14b8ca106fa0be403d41218cbe2cd41a085f706561a1c640846111dd03ce42087ed0ece03ca08dca151946234a084d08d1a12327a07cd04310f903ce651883881df0d6c04180df010e022448d8f21080203bc07982eb1b01035e0d084a6817f02fc06b40d58606158404e89fb147a07bc54a409d81aa02744ac40d5a0ae1fb43e281bb04a2166406a40eb8aca158c83040d58b16038a04ed2c301d603542f8809d01f2472c33e8a1481f30944289806b22d6198400683310f8502768c8809d141903ae03f868304a2166426b84e109ca02544a78a0b0cc2200424b819301c9035603f92c3124e180c50a80b50cde1fb483a914b0aba08d468c8a02816b13944a780b385f2140a03fd2c3141d01ee1a181c51fd501b61a4853a80b30a1c507405387264612027c0330cb10136330852d0f8500ee898827e8063097c5a487bb049d00be2fd82c10e8900b624b8059030600b4018802f0c8e1dbc260402f805a198402c81830062003c017849705cd00be44f8cd30d26341c1b78bcc801f00c4330849700b2060c016800f005e26ec0d1402f805e228a007c031005a060c03f80590066125c330800f1a0e079c01d804d00321b8481a881100a21a9402788e102fa0b042d181bd19020714394404f860249ca026c4970cc2003c0c187e5005900ee24b8183005a003c02c86611a0e00ec35285b9016a088c0f3820f002e345c9258529006201fc180852500b2469c30b859b05e100ee0078661005a125c0f381831022083a007d00b001e1a4c3428683006200b424b83e107de0fc4810923700764274262870915d6035c4dd9069071e13c40b3845106f60bac22a81090bfa0e940368267042e39946b2841a8077125c01686931022060c1ec92370d0a408401889bb02ce0bac22485fc806300b40c18059092e402c95b846f006200ec1f7804d0d061a143498291246e1c2425f90a908921672026d00b07de125c33081e71b2e23ec1d0890c80774adc805846f0cc204541f98693073900c695b900b08de00b40c18059092e198440081af07d6228c3238291246e02cc260402da01600b41ff8030805b00ec01680590066125c3308cd3097e0494352869304fa1e9c10f8d7319c500c601d802d256e402c237818300b200cc24b87db252a03ac1c9812119c600c491586a5047e014c02682f704fe104c0ad403b892e200430090730fce0f3c0c4402d805a00ec24b804f097e4acc08e404f805a00ec400818300b200cc24b86610d4a1a4c2928d0701f205441b7821f0b2d00ee400818300b200cc24b8661199a00ec66986ef0d4a1a4c1e486fb04fa156c08d402d80b2125c330804f00f600b406a84c50d2634340c588e110b10356016807b00b2125c33080d5044204cc0c5c5b9249504ce343885881ab01ec0168183009e125c94080d505fe112430940d587b2014c621402d8bf601fc0278dc1005a431406a402d809e370403f802d0a5a03560e380e501ea0c047a8402d806609f403d8059030601fc24b866101aa09fc380805302661a3c01684328267268c35540d58066060c33080d50e02110c09986ab02ce01b417580a6826701ec0c1805300b2125c330868f1a4211241ec40d580f6198406a80330c4903562ed86472252448a03dc04f0306016424b866100f61804862849b01aa341c2cb8d730892176a06ac04f026501ee0198059009e37040c1807f092e19842fd819b098a008c07286930316341c358811b003a0e7c41590810f3201ec3d3817909b22cd407a80d4831702540c58a4c8337013c0c18059026619844498d068317008c0728535184222343998b24826700cc24b86910d26068c262804d00f5013e2fd804e816b0e740f585c30b2d013e0c1807f00b200cc24b8661016a006c00e804f0bb638f40e791890b2e04cc2e1927305ee21941804133816a006c019804f1c7a09fc2ed824304fa469c04b8132816b060c02c84970cc2062c683819b016a07ac2cb85c3099d02d60cd80590316341c0c1807f092e1984939900b016a165c2e0924b060102d602c818b1a0e066c2ca80b4833701640c58661043d062e0c484970d2612fa0c4c03304fa060c02c8497099e13341c9846f24560f640c486830d0a0a4491b827705421c240d084628313125c330805d096104be02b811c81f303e40974183831201640c183551a0d062602c81831a0e164424b8c1100fe00cc3308cd5078e3444223803d0f361a6c0c491e703e21334066819b045a) (ReplayFast.packedGroup 6 0x42c36985ff0cbe0cbc34286ab005e112c0228b0b024202b2017c6d3065e1a1432f8045000600bc415802f0da60cbc342865f008a32040018da1210203a2017c6d3065e1a1432f8045005e32046d0848d0ea2492c151826104de13da056cb49214623e2010c2b70041020e33f862680ff07fc0564077a23618a2032c94f048a2542029c00d0105014600387ed0caa1b74659815c802b200400a4007800e120c032805300a2415c00380030cde150403b915500fe2fd46118247100501fe26d8c2b18ba0c7407e4077800600b484e87dd01c9014e0288007000619bc82b8a4d09b6315c6e0909d2016120c02940658912001a028c007003f49a48ff8489111d001e337866d0cca001c00f855700c22a0c27280b5016619b433286310cde19a412a89c5138600b468d897e803f001c3379057003e01dc016805100ca03bc273895509ca304a028c077003e19bc336866520ae0fd41b7807e800f19bc336862b20ae1954028801f005a01dc39e86f903e603542708a0f166230d48b68007018d03560288077003e19b4332866f20ae035403fcc7909ca01fa06ac051003e01dc37c81f30e7a00b4336862b20ae19540db83c117ea2d948c68007018e2c6203fc9c9183e25043534077803e00b4337866d0cca415c03b84e100fe0dbc59d809d18fd01fe526809d163101de63b809d1661019649984e111c9007e337866d0cca415c3348b63084e1e440db83ed035e096c268801f0c86192424f84c9155a218c06681d300ee056c203848107b90146337866d0cca1ce4030828300a201fc53484db012a019449485c880ff0a0c03087390cde19b4332905709ae1384401806512061722032c6111a9e0fb426484ce80a30184341866f092e00b406e805109c2035404a4051805a0184341866d092e037402886650c62283c0328b2d18ea19c4199829315c501963628683013a2cbc338835706620192028c0610d0619bc82b8051092e00b406e80f917ca01fc58640f989c21af406ac80101c90146030866f0cda199482b866903be027409f8051006620ec1d18b9d01aa2f9a079c483002903be17c84e90df103a623f924a81bb19840f391f5041a130a067d0350de9001e81887ef000d01c607f862b0c6a43ba000c00100e102fe00090a08027000400940bb8dc2047205cce4b044902de24f8c10815b17c436d40a9935e353a04fc4dd0481021653f80850111022e87880628113410c53e40878d8a186415d8628810b0214043808916be02545d38bed0df2000c0f98c050a3a1d742f58c088113022404588b516d22e040b584a500062e0c5b586650619022e044808b178a2ecc0018313176a2f1c33280b106162f22045c489013e19cc39587f7011609e4336408b8ce61cac3fb8089059619b4824866509ae00f4622836f18d102260448b4102ae2eca044c6810112243c0a2408996d217bc04482ed1036318a044cb690bde22d404e8b6b15e6318c1d1811e810b0214043c4811491021602881890107082c0724051865a46cc55382d306ae0e8c3e940458a4e0cf2015c465033d002e1808129038e03d40804009838a0382003d13305bd000643a8007000203e404f8108800f000407c80870116001c64f87d50fb21fbc3a6872120ae19b466583a720e60024077890b191235dc1764009811602240358d7a800f000407c8009013a22ac00380f90002002404e88ab1256002c33787ed0f561d9c043808b19122464006811a801703e426b8006801303e400487ed20ae03bc4a340098f561d9c295800101f2021c0458a1502364b0c00688ab12321f0464486611209001e0168904800321d400080f9000e1f543f790570cda19bc49d866510da002c07c90530e7a238c26d890a800f03e40548001000e21b433e8655010e022c0448009001624ec47690570bd61fb42f187670f56160431b8cdd0916232c48982d30c0e0a7447f400b81160214044865f0b1a2dc4082802b0d0e0b4c00585d31f163abc1338ca08057022c04490a30ea23e2a005c6850bee16340ba917d16e2197c041808b01120b4c1cc81d521ce078c7c5400981f20004003886d010e022c04480090b0218b431b86390cda1fb436787670f56002c64c800316e201ac0f984ff06220b7c459800d1161002e05480870116022449d920f119600344898c89231223fa004c0f90002001c436808b0112178c2f285ed0c06002449d88a71c0a02fc2fc80a9010e022c04487670f563374465832d001a244c64484fd11fe248449240098bf2020c2c68b7122fa02fc0ba806701d1001e04580891c9a2202000c189000e21b400087ed20ea1d9c0458089126e03cc2c483570d6a1792003d20500021fb43b380f301061292000c0f90cda19944368c51240a03e4054835f0cda199433480ad001602ec05b80b9010e0224000800700123c84791830107d23b8409d90908013033c34b8150800f022c04480508003361c000800701b20d643aa40079b0e093c6aa802b18e60bda000cd87008a03e4336866510da001c1258c830002408483785d08003094400480010172021c045823d1e2a3c6c131821d1e521cdc1138202800f03e4336866510da021c04580dd0c3a05ec78d80071dc9011607c866d0cca21b4022813303c6361c12690a31f922d2413380d901ba1d5411e817ba042423c2e841338d8a04ca0a8c22b02fd)) (q (ReplayFast.packedGroup 6 0x26e506809b03e602b204dc09b015b19cc39587f7000e29f204dc6f9031900e60088038812b29dc964823880af2c4461d908d188100ae00880610d8a0d5c73082d31fba19c404b802b01ca015c4029189005a18fc2014057802214948d2856880570d5c7308097154e1d0a008d1411bd2004435086a30d2e1a7c1194011802219840aa8128802300ac02b809b00221a8434b869f0c521194244848d016900ae32282f700221a7c34b862900ae1224246809b08ca1a8432282a7016a025404881e90056171204ac09b0c0614bc00886a30d3e025413b8d910cbe1974330867500c202b205ac6bb0552035a056ce3702a5015e7148643196e015c267409b8c86133204ac0110cbe1a8c34f81e10169015e35086a30d2e1a7c0328095015a015c04d8232816b06f410540ad8cbe19841ff87b4812b0ff47034011812a0044322912505e5025610a801106be0aac32e8de906da0ddc17c8df91aea34b40c3809512ca252c09b8007219e1fcc3978741030208c204ac6a10d461a5c34f8143027a32dc417823280231914008829b0c110046008911a80cb410c5298065012a05dc32a80c5000e1fb417086dc812b281c52980ad012a2932056c00300cb02d4035802d015a293405a806b14a6001c3f686cf140e14d44f79065022e019417240b594a602d432a80c5000e1fb436e8a510bda27ba05aca53015a293432a80c5008a001c3f686cf0dba29442f580b50df22e8c09c8b5a816b008439e8a0714a6018400387ed0d9e295450e867303e62dc4518803b149d02b65298655018a001c3f780ad05c21b62056c0ad14a500063318000815b281c04ac9a113a9022e6ea806080cb07e44ea406180ca022c03580610cfa02148d48a1480c301940458599000e1fb4367806100d6195436e85e90efe28544f181fd20560b7c51582c906ae0cb445c408b8312001c3f587ed00c20194035865514d62a34545867d0b12199436e917918a2284453b84950ff6289c196866680c3022c0328060811701940358655000e1fb40458a8d10d619f436e90f90c220f9a045c0070fda0194035865502e6022c032806b14de18cc4ec408b800e1fb43ce87c5011602540ca8d3d045229ea045c48101ca07cc032808b014b001c3f6806b0127195404286dc81172c746cb83a2810b1a2433e807114290196241806480e7145c0b586dc80cb01cc042851701ca07cc03280070fda480c57c8086810b480c07281f300e6022c042872b0fee001a045c0e503e601940018b1d00e1021e32a86dd00e205aa042cb670ce60cfa032c0090006019441d8aa7028d019639c92690a9e22a200ac5ed23762852004c18900ca00b400a800880cb019405e831b0d5a00241fa80850cfe1954035800703de1fb403cc77f0db901d6134809880cb1224004c009065e17ec41d82c12496021c233806300ca32041a8834f0d7e123c0728d312211019600485fb010e0cbc41d86c9022603a2031c6c9068e11d4031808b093900260038da70fda1b3c5c480750126029403c8009065603ec10580650b16225a052cda7069a1b2426a80090701024e1628075924e0d342ab8027002e2a9c108862305b60be40e0406d945617b44f5405f942a17b44f4404b80d604ac41e910a807f1b3c34086730dc500d6001866900c200c400180450caa00b401a4031830a01140168a17145a011444a800300d600842ff803100c22a6a01ac06b22ba001c37c87ed03e61b3c36e89090ce628ac2f58a1e80632904014c335006609c2012d1590bfe00c401280cd01b2036c0d0855520fe029c32f821b05ee16341124025831200c400180250b1a47242af8685016d009637c8189006600c40229159004217fc1038035004a00a404680b907960bda01ac0450062456401a8d8704e900d61038033006245642ff80350e0a089414c868f01920a3c37b8481054900d60018021031200cc01880450bfe197c17b8901172a43a438486f703960c6424088c9045500c601981890bfe193c0ba92910b5e194401080030062023c0148093019a03442af802d17420f5c5948265208601d4177815b060100c62ff864f0b5e07cc0ba9291059214bc02280210006410c01a84b9005a117c17182e91c5e1f7c8388d311e6a00fc37b82ab0576012c205861f0c3600c2025ce2f0a5e1544239803180622a4c08786f11efe063c2b681e4806b01b42ff864f02ea4a442d7864b008a4564010800300be0b5c0a48395025a34c402582f5034243a401a404b8096056406584f901e1017e02f82ef021a057a036c02120860c0403a802100060c04016826d1f4d0116022832d15ea0cb48ac81991af245d41124045808a1a1c8ac85ff0cbe2b54169809705ee086c1a985c906a9011634391590bfe197c56a82d3200a086a01fc2c3173e09ea01dc605075d00c60358051007600c201acb95006900ee00387ed0ece1b3c16f8a1500762d5430285d7241e2d1201dce37141e14cc5a783af168100c600387ed0d9e28643398a2e805f1bdc7e4801b014a00ea010c02f0da60cbc6d085ff0cbe456492584670042017c246848100da0112010c3850242492c17c915905821b4c1978003004200c401f40218bfe0cbc160827b0da6000c32f8021021501160b8878a805f1b4c1978da10bfe197c34286ab005e112c022834b0b91011636985ff0cbe0cbc34280450006) (ReplayFast.packedGroup 6 0x1aa43854023800e1fb400480370002195401c80230df207cc6d48be1014a00fc02688ad06121a1c1ca8d0e809b001c04987ec8047002400387ed0caa008c02886dd001a4572011c001006e001c3f686cf0fde19540359065015a045c02c80830046010201cc0070fda1954022803522ba1b7439e806a806f000c000402b93fa285490f8a2a80474604000c00100460024548877f196600ac01b876d09061c9201bc0010ad203940068a271422162c905402b801200040158915001200ac01b800105b100de0358001122900ae011800113f217b454640238012008c0008a908047008c0008a8c804700cc2fd802b01b600dc15781f30012120c82b87ed0f8a00043b68023010d00de01586d10bf6415c3f78001065a034401c80db0a2606a402081f3016a43e4038402b80022a0482b87eb1faa1fbc000802b21f200dc513832d05a600340208295257d00de87c90570fd63f543f68767000200dc51d83af066a41842eb8e75061e14bc0b18040806f415c3f687670d9e0004508920b217607cc10c82350fd20ccc3a982f9005a385a015c00120ae1fac7ea802b144e32cc000899d0e4a03ac5858a3a805700046599171001a1c92011c00102c2015c9058837179d00260c480610d06002424180e5009e082a004c1890056002400387ed0d9e018401680748013018401680070fde19540118041010606240308009163a14b407c402380c2002429285bb01ca062402980ee8027008c0c489e70046004c0228036802700dc02680e9009a004c039807909c2019440089d880f3173400940738026198c33d89e30b8e2732026c0130ac206cc4e689d70be632ca01bc00113be00dc4e789d10cde1fb43678236806f004c27084e500ca252c01b88010d4e00d411d40378026135c4ec40138026008e00089de8027000c4ee4001809a008c00387ed0f8a004c0f9908d0002309c25980070fda000432a85ef026a03fa011c013000e1fb43e281f301fa42340008a6080270394000c0010caa001c3f6879d090201940098687065a008c0268061019600341c88041032a03046fb92010db9008e000802d0002004c28980d100d5004e000802d0026022c00387ed0f8a12040328d3d1441004e04580070fda01e43458001006e40b43e28ccb074e12040328d3d03ee08041d580730d0a13ac3b386cf085e42ec08b802300c201ac0638a3510a2004c85d8107249a29ca009c06b0ac21484009407980f2022e01b80070fda1b3c51591a90ce501e600382590fd901ce02680070fda1b3c01b80730ce607f43ce848100ca01040ca806115b2001c3f6803700e61b3c03c867303fa02c413589e280f300dc00387ed0d9e01cc33981fd009a2132039c001005a001c3f6879d090201940208195016201845df8bc10bd2265438f404d805a000201bc079006e0134030403780e6001c3f687c5142a17a466583a7006e003415680e2806f001c3f78037008101ce03c8a150bd20004300852b01b60344039407980660002039c0070fda19540168072806f19540418a0e800300042cc803701e6027201bc9fd000e1fb43e282b9211900060458561013a27a40458037000e1fb407d86810206041403c83310a5a035c2b0809d13da20d40008a0081f701e40458561013a27aa01bc08b0ac2027403c89eb0116158404e80611402022c2b0809d00f2001c3f6865500c21b1c03586dd0bd227a400387ed0d9e022c2b0809d059619cc965803713d9038e32a86dd19664922045c0fb011616643bf408b820201e419880070fd63f543f680e3021607fc04581090caa1b1c36e8767008227ac16589ed140213bc91e410b800e1fb43e2810b19962852085c10100f20cc400387ed0caa0e9c084909d00e5042634280ca81c7001c3f686cf0f8a038a080c0070fda1b3c3e287ef01ca07cc25981050bde16842d38639076a0b7c08087a3057e2bc2080c5ef0caa0402082c0e503e612cc00387ed0d9e1f1403c8599020a168431c82df15de0afc40d85690f4504162f8928508f104061d382b5125e010203cc0070fda1b3c3e2859900f2039458e81f301c72c7c07140798202120c020867f000e1fb42cc8655013a065c03c41018b32014a07fc7a30db903f62f7894281f702744fb40f9805603be19880d681d3003402040c78c0214ac06340a1803602843834011802218ba06ec0110435036e008867881b3004436a40d780221f0a06ac01106c1034600887c08197004449140c980224a9a063c0110f49031600881e6817b004435540bb8022194a05cca2f0d6628a205bc0110c9a10c205ac65516da058415a409b877e0f4c22f408989c60192020c041011102561d980648083026c00387ed016a02540308a7f0cf6010453b8a6702da120c52c40b5808202d404a851700c2010402885ef09062da204ac041012a001c3f680b701ca07cc05c881b16d217bc3b040b98d9e1f1483c82df022e18e41d684c6806f1fdc39a87ed0ece48a480e8037241d02de2418040812b025402040b580062e0204dc003008102560018a7680b7370405d909c8083410c53e809b1a02001c3f680950bee288c022805b03122e2c02086dd14f617b44fa40ad808a016c2fb8289079a41940928538808301ac18483cd20ca14e402a8040812b026c5118a0d005602b43458094815b2e2c00387ed1a021b7453b85e914f5))) (q (q (ReplayFast.packedGroup 6 0x25ea00cc00d0046002c049801880b312240e6805905f6000c00780af0416120c1ea809905f23da202cc1cd05f6021201fc46b007d015e33b802280a7195c0d34047800207f4011404387f20192020c4eb0abd00fe2758ac4807713ac21540318a4a0102017c685008100ae10380a0804f192405b40219b0a157a008c0110229007e01880a480331694000400d801a120c00c800d06e2027200cc08b0906003600f807900ea01ac004849919ae045c00c868b001a326401b863b0162102488f87d5206242ec011401f80ea01e40068001006e0144011845b001100660058034802b19cc01b400b8d8a40cc62880410cfe0084005801f016206240008015004e0064512803f0a2a0a7a00cc6c5001206240008015004e00642f4800b01620534015402798a2010400f8a0f0a2a005401080ad0d8a06240138009000217a4859800b016216243f88d7b0c0610441f38042802b00bc01d8283031200040048c5100821ce400f86bf0b9201940168014807700cc6e5402f83121b14819803b005d010e02c80430032015a01dc2c3006620ec0ec402f8002314400f8009015e01e4807402780120004023803b003201c2010c00b0d8a1a0c7e9873903120d5c16990e50af2025c0108505019100860bc8511022240bc05d401983fe19cc3af87590e2a1d94165816e802b026400c400b8ce20d34362861100422ad400585fb0c51002e0058027002e084404680910042094c82180468017002c29e80af04163daa005c021001619c430885cb208602bc004830100ce0bac9408d690029008682182ab001619c4199801f0042095c03880730012196c33e85eb069a3f9c03040218ce20fdc6a7400b8ce2008414d85f90152007c3628683208600bc00780330322002c1b4883b0d7d00be338834d0d8a17e433880210536184403b40218bf218440b440158002013c2c38012801f17ec197801501b20104007802f0042368416086d32496120c884847d091e02641ea82a301be06e41c080a300d2105c837828c8033332c3e587190e36076c02f91eb00a5005626f800f005e01940108001065e1b4c2fd80b904da020421c80bd010a04a4720806f0032005404f83b303e63b5c621844d07a9003e007802f8902492c05f832f1b420b042fd847b091a1ddc64080f1005e090c031841c817f1b4c2fd848d249618546d0847b01be0b04240832f005e11c4051826101c221bc158400180022a3a005c001001500c60008030817300044b240b5800203d2058c001152502be0008674815b000420740a580021b0204ec0011135026600080d2812700040d8408b80020592043c001029d02160008280810700048ea407b80022cf203cc001232d01d6000917280e7000447b4071800222fa036c00110fd018600088de80bf0004614405980022c8202bc00116e5014e0008c3280a300044f2404f8002298a026c001150d012e00089fe808f0004457404380022eea01fc001160d00ee00088d8807300045204037800228b201ac001153500ae0008aae8047000450b401980022ae200ac00115ad004e0008a708013000454b40078d0e0b4c05d40018002006400386f903062f846d4917d2096068c1ca4007803200040c1800700021be400c8dad0d0a00045f0904f019d001e02080070fd63f5401b80090026008c01f8015000e1fb436787ef0caa00ac2f68083013207e450740158c1e0052011c0150042000200cc0150002001c3f686cf006e01ac0048013003200e490f81f9010a0b9401080070fda01ac011848100ca0e4401a804b1a320d0417c860a8073006400080150042001c3f58fd50fe61c343f686cf006e01ac004802313fa19f401c80350ce60b2c0f98b71140227ec33185890d66181480085bd0a5e124c1f084d280730004004801500421b4c00387eb1faa00dc03d800d16e200fc02040358caa01b436e40238da6008400387ed0d9e195437c81f300f619cc8ae87a90db9006600a80010042001c3f6803700d6002432a8b9700be1b7200ac009002a006450c8a03000200dc0118015006a001c3fb87350032283c02f873d004a28543f687671416281426b83af203a011c30185d7055601042e590f319b900660008023002a00d439e8009000200dc0118015006a004c01c82b722b2009400387eb1faa00ec5128a2f108628ac0a4801905ae010c2c680d4808702e42998042807700042fb80090026008c00a80350072001c3f686cf0ce607cc2d883a716f60194012879d007629cc168804391ba010201dc037001200040118015006a001c3f686cf0ce607cc5bd80650722004c01c87a10c9e16045b881f504a21fcc38687eb0cd2198c3fd803b147e28f473f8c610b7d00ee00387ed0d9e42ec5958b510ed20ebc3ad84f306e602bc3764039800e1fb4367806d243e19cc4fe81f316e227b4500803b13f500d600387ed0d9e00d43d4823715f100560118037000200240098045007200543ff85ed0be6298200ac0450d16001c3fb87350fea1c8c3f58fd50fda1e743678481001a019402084db05a236d41d38043075245f402f8119007e17b400a8a3f10e22a6454282cd035a26fc5c38337067202fa01fc9fd140227dc8ce89fa807300040228023007202b44f985ed14dd00e61698001008a1a1c01180070fda1b3c37c8af9163607cc17281171a0e2f842c883b10b76) (ReplayFast.packedGroup 4 0x5e00c802d002e0f1c1e683bf24ce016c6f780c3003600bc01d85d88037006424b809b1822092200bc0190bee125c0168019002e006c29f858d19a6005c00c81270f2e0a9200dcbe10412049c06286930989005e00c801700320f4c016801b0ec6334a00bc3d32345001e00c80070036005c00e83d30dc2243401e804900aa00fc00c8007007a01543cb403f816a071c1e985f722fa0c047a58e5703a2010c7a6403d800e00641e98cd2800f006400390651b8200fc05c803d005a003405a800b0096013c02680350be602243e88140800f00640168497000e043402e80530b1a2f8425a4053800e03b401fc03f0246001a01fc03d00320d5466986ef00da026a003c00b092e00f400c8355000e402c95b846f005a1cf405580530d2600bc148803f097e029c1c18b95198d014e01e801906aa125c05d82c90106045c006873d005a014c1ca885f03e601ec02b405391124034038403d8032125c0df8cd5088e00f4349803100a64adc805812308de0fac02080cd0de9014e24b8019037e06dc66a80ed024d006600c869b20660064296802d010e0004011804b03fe00c433f85130cee15bc0294019999a006444f91db025d004644f900b072604c403e80108033017c01684970032012a02fc023005a125c0038581199a045c02580010be2)) (q (ReplayFast.packedGroup 3 0x4ac4387845f1d061f1c48082f68037004402280370022003c005804522b20c64019802b056e00d401c833500da117c0138c111abe02c200cc037045e014200bc0450106003400080090bd2008c62d8050800f0b4c3068006802300242f6804a800f008c006804b001600d433d800700fe0002003c2d30046012c01c8051001600d4003833305ee0bc434385f702ce15e434e808f050a1c142c680dc800f19ec32d800d22d217b40044005a086005c95b900b08de001c17c80e70166001444f86a9006206d40204005802e001c059801901ce4adc805846f11fa001417c873d078e0f4c1df80f723a212f400880cd0041) (q (ReplayFast.packedGroup 2 0x8c00480030002002c02c8489001a02540a5400b80720044011804b001600d400380188023002c00b8093004617ec0068009006e00a401a40098022007c00a80010bd2002200ac011002a31c40129004802b00240089159063200cc011800b008a00ac00785e7004a006c40786cf002a07cc13e8b71086a) (ReplayFast.packedGroup 1 0x821800500460144005800f000207e402540018002002c007800700d600243ae80368003014400180470026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30283 : (runProg 6 (evenMask 217) (s30283,get4 s30283 0) p30283).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3958 := (m.poolC true [52] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h52 h64 h75 h78 h84 h90 h91 h104 h107 h108 h116 h117 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s30283 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z884,(R (R Z4936 u14 14) u78 78),Z884,Z884⟩,⟨Z1848,Z5670,Z1848,Z1848⟩,⟨(R u126 Z2818 126),(R Z6614 u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4119 u14 14) u78 78),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1129,(R (R Z5036 u14 14) u78 78),Z1129,Z1129⟩,⟨(R u120 (R u104 Z2068 104) 120),(R Z5858 u117 117),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z6867 u52 52) u116 116),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4570,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5224,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2325,(R Z6154 u108 108),Z2325,Z2325⟩,⟨Z3376,(R (R Z7261 u75 75) u108 108),Z3376,Z3376⟩⟩,⟨⟨Z705,(R Z4785 u90 90),Z705,Z705⟩,⟨Z1656,(R Z5391 u90 90),Z1656,Z1656⟩,⟨Z2507,(R Z6362 u28 28),Z2507,Z2507⟩,⟨Z3620,(R Z7627 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3986 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z958 91),(R (R Z4969 u14 14) u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1899,(R Z5703 u117 117),Z1899,Z1899⟩,⟨(R u120 (R u104 Z2912 104) 120),(R (R Z6666 u52 52) u116 116),(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩⟩,⟨⟨Z292,Z4200,Z292,Z292⟩,⟨(R u71 Z1169 71),(R Z5062 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5984,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3205 126),(R Z6988 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z462 u14 14),Z4646,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1495,Z5266,Z1495,Z1495⟩,⟨(R Z2370 u14 14),(R Z6208 u75 75),(R Z2370 u14 14),(R Z2370 u14 14)⟩,⟨Z3441,(R Z7333 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z751 71),(R Z4845 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1703 65),Z5520,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2582 u52 52),Z6424,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3712,(R (R Z7755 u28 28) u108 108),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4067 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1049,(R (R Z4989 u14 14) u78 78),Z1049,Z1049⟩,⟨(R u104 Z1954 104),(R Z5749 u117 117),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2951 121),(R Z6744 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4311 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u120 Z1223 120),(R Z5104 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2185 u108 108),Z6042,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3260 u123 123),(R Z7072 u28 28),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z550,Z4708,Z550,Z550⟩,⟨(R u91 Z1580 91),(R Z5332 u90 90),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u107 Z2428 107),(R Z6254 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3512,(R Z7407 u108 108),Z3512,Z3512⟩⟩,⟨⟨Z804,Z4888,Z804,Z804⟩,⟨Z1749,Z5550,Z1749,Z1749⟩,⟨Z2651,(R Z6480 u108 108),Z2651,Z2651⟩,⟨Z3763,(R (R Z7830 u52 52) u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4093 u14 14) u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1104,(R (R (R Z5008 u14 14) u78 78) u117 117),Z1104,Z1104⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5817,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6811,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z334,Z4476,Z334,Z334⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5171 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2259,(R (R Z6096 u52 52) u116 116),Z2259,Z2259⟩,⟨Z3322,(R Z7176 u75 75),Z3322,Z3322⟩⟩,⟨⟨(R (R Z597 u75 75) u108 108),(R (R Z4746 u14 14) u78 78),(R (R Z597 u75 75) u108 108),(R (R Z597 u75 75) u108 108)⟩,⟨Z1614,(R Z5356 u90 90),Z1614,Z1614⟩,⟨Z2454,(R Z6310 u28 28),Z2454,Z2454⟩,⟨Z3569,(R (R (R Z7484 u52 52) u108 108) u116 116),Z3569,Z3569⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4916 u14 14) u78 78) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,(R Z5628 u117 117),Z1765,Z1765⟩,⟨Z2741,(R Z6544 u28 28),Z2741,Z2741⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3879,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4941 u14 14) u78 78) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1871,(R Z5683 u117 117),Z1871,Z1871⟩,⟨Z2839,Z6626,Z2839,Z2839⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4126 u84 84) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5041 u14 14) u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u120 (R u104 Z2073 104) 120),(R Z5886 u75 75),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u62 Z3181 62),(R (R (R Z6879 u52 52) u108 108) u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4582,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1464,Z5234,Z1464,Z1464⟩,⟨Z2342,(R Z6172 u75 75),Z2342,Z2342⟩,⟨Z3385,(R (R Z7279 u75 75) u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z714 7),(R Z4791 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1663 1),(R Z5397 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2518 57),Z6376,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3649,(R Z7674 u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4042,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z973,(R (R Z4974 u14 14) u78 78),Z973,Z973⟩,⟨(R Z1921 u117 117),Z5715,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u120 (R Z2926 u116 116) 120),(R (R (R Z6694 u52 52) u108 108) u116 116),(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩⟩,⟨⟨(R Z297 u78 78),Z4234,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u71 Z1175 71),(R Z5067 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2136,Z5996,Z2136,Z2136⟩,⟨(R u126 Z3209 126),(R Z7005 u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4656,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1499,(R Z5288 u117 117),Z1499,Z1499⟩,⟨(R u126 Z2386 126),(R Z6222 u75 75),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3447,Z7347,Z3447,Z3447⟩⟩,⟨⟨Z775,Z4853,Z775,Z775⟩,⟨Z1714,Z5525,Z1714,Z1714⟩,⟨Z2596,Z6440,Z2596,Z2596⟩,⟨Z3733,(R (R (R Z7766 u28 28) u52 52) u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4072 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1072 u117 117),(R (R Z4994 u14 14) u78 78),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u104 Z1963 104),Z5767,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2959 121),(R (R Z6754 u28 28) u75 75),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4397,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1235,(R Z5114 u84 84),Z1235,Z1235⟩,⟨(R u107 Z2226 107),Z6052,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3294 126),(R Z7091 u108 108),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z557,Z4732,Z557,Z557⟩,⟨(R u91 Z1584 91),(R Z5338 u90 90),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u107 Z2433 107),Z6268,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3521,(R Z7440 u108 108),Z3521,Z3521⟩⟩,⟨⟨(R Z808 u78 78),Z4897,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1753,(R Z5562 u117 117),Z1753,Z1753⟩,⟨(R (R Z2660 u116 116) u123 123),Z6492,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,⟨Z3780,(R (R Z7842 u52 52) u116 116),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4099 u14 14) u78 78),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1110,(R (R Z5014 u14 14) u78 78),Z1110,Z1110⟩,⟨(R u71 Z2016 71),Z5823,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3071,(R Z6825 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z339 7),Z4524,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u91 Z1369 91),(R (R Z5183 u84 84) u117 117),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2264 u43 43),(R Z6104 u75 75),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3327,(R Z7185 u75 75),Z3327,Z3327⟩⟩,⟨⟨(R Z620 u14 14),(R Z4751 u84 84),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1634,(R Z5365 u90 90),Z1634,Z1634⟩,⟨Z2467,Z6324,Z2467,Z2467⟩,⟨Z3593,(R Z7523 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4921 u14 14) u78 78) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1791 u43 43),(R Z5648 u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u62 Z2777 62),(R (R (R Z6562 u28 28) u52 52) u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3883,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z915 u90 90),(R (R (R Z4946 u14 14) u78 78) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1879,Z5691,Z1879,Z1879⟩,⟨(R u120 Z2856 120),Z6644,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4150 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5046 u14 14) u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 Z2078 104),Z5960,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u126 Z3197 126),Z6926,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4626,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1472 u30 30),Z5245,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2347,(R Z6184 u75 75),Z2347,Z2347⟩,⟨Z3413,(R Z7297 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4795 u90 90) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1678 1),(R Z5406 u90 90),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2542 121),(R (R Z6394 u52 52) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3665,(R (R (R Z7695 u28 28) u52 52) u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4050 u14 14) u78 78) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z4979 u14 14) u78 78),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1929,Z5731,Z1929,Z1929⟩,⟨(R u57 Z2941 57),(R (R Z6704 u52 52) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4259 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1203,(R Z5072 u84 84),Z1203,Z1203⟩,⟨Z2157,(R Z6014 u108 108),Z2157,Z2157⟩,⟨Z3231,(R Z7031 u108 108),Z3231,Z3231⟩⟩,⟨⟨(R Z514 u27 27),Z4671,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R (R Z1547 u78 78) u90 90),Z5297,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2403,(R Z6230 u75 75),Z2403,Z2403⟩,⟨Z3489,(R (R (R Z7360 u28 28) u52 52) u116 116),Z3489,Z3489⟩⟩,⟨⟨(R Z780 u14 14),Z4863,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1724,Z5532,Z1724,Z1724⟩,⟨(R Z2610 u116 116),Z6452,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3749,(R Z7791 u108 108),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4081 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,(R (R (R Z4998 u14 14) u78 78) u117 117),Z1076,Z1076⟩,⟨Z1977,Z5772,Z1977,Z1977⟩,⟨(R u121 Z2963 121),Z6767,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4405 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1253 57),(R (R Z5144 u84 84) u117 117),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123),(R Z6064 u28 28),(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R (R Z7116 u52 52) u116 116),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z583,(R (R Z4737 u14 14) u78 78),Z583,Z583⟩,⟨Z1589,(R Z5345 u90 90),Z1589,Z1589⟩,⟨(R u107 Z2438 107),(R (R Z6286 u52 52) u116 116),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3545,(R (R (R Z7451 u28 28) u52 52) u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4907 u14 14) u78 78) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1757,Z5576,Z1757,Z1757⟩,⟨(R Z2665 u123 123),Z6512,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3801⟩⟩,⟨⟨⟨Z162,(R (R (R Z4105 u14 14) u78 78) u117 117),Z162,Z162⟩,⟨Z1119,(R (R Z5019 u14 14) u78 78),Z1119,Z1119⟩,⟨(R u71 Z2022 71),(R Z5834 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u123 123),(R (R Z6844 u28 28) u108 108),(R (R (R Z3118 u108 108) u116 116) u123 123),(R (R (R Z3118 u108 108) u116 116) u123 123)⟩⟩,⟨⟨(R u71 Z362 71),Z4536,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R u91 (R Z1390 u75 75) 91) u123 123),(R Z5198 u90 90),(R (R u91 (R Z1390 u75 75) 91) u123 123),(R (R u91 (R Z1390 u75 75) 91) u123 123)⟩,⟨Z2304,Z6112,Z2304,Z2304⟩,⟨Z3351,(R Z7204 u75 75),Z3351,Z3351⟩⟩,⟨⟨Z637,(R Z4762 u84 84),Z637,Z637⟩,⟨Z1640,(R (R Z5369 u90 90) u117 117),Z1640,Z1640⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z6336 u108 108),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3609,(R Z7561 u108 108),Z3609,Z3609⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4926 u14 14) u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u107 Z1808 107),(R Z5659 u117 117),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u62 Z2790 62),Z6580,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3958 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z940,(R (R (R Z4951 u14 14) u78 78) u90 90),Z940,Z940⟩,⟨Z1893,Z5696,Z1893,Z1893⟩,⟨(R u120 Z2860 120),(R Z6658 u108 108),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨Z270,(R (R Z4174 u84 84) u117 117),Z270,Z270⟩,⟨(R u71 Z1161 71),(R (R (R Z5053 u14 14) u78 78) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2115 121),Z5970,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3201 126),(R (R Z6957 u52 52) u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z450,(R Z4635 u117 117),Z450,Z450⟩,⟨Z1484,Z5257,Z1484,Z1484⟩,⟨(R u62 Z2356 62),(R (R Z6196 u28 28) u75 75),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3425,Z7320,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z739 71),(R Z4822 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1695 65),(R Z5417 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2560,Z6408,Z2560,Z2560⟩,⟨Z3680,(R Z7727 u108 108),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4059 u14 14) u78 78) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1038,(R (R Z4984 u14 14) u78 78),Z1038,Z1038⟩,⟨Z1934,Z5741,Z1934,Z1934⟩,⟨(R u57 Z2946 57),Z6724,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4294 u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1210,(R (R Z5086 u84 84) u90 90),Z1210,Z1210⟩,⟨Z2162,(R (R Z6024 u52 52) u116 116),Z2162,Z2162⟩,⟨(R Z3235 u64 64),(R Z7047 u75 75),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z4690,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨Z1563,Z5302,Z1563,Z1563⟩,⟨Z2417,Z6244,Z2417,Z2417⟩,⟨Z3501,(R Z7384 u108 108),Z3501,Z3501⟩⟩,⟨⟨Z794,(R Z4879 u117 117),Z794,Z794⟩,⟨Z1741,(R Z5538 u117 117),Z1741,Z1741⟩,⟨Z2632,Z6464,Z2632,Z2632⟩,⟨Z3757,(R (R (R Z7813 u52 52) u108 108) u116 116),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4089 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1082,(R (R Z5004 u14 14) u78 78),Z1082,Z1082⟩,⟨(R u7 Z1995 7),Z5782,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6789 u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),Z4416,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1279 121),(R Z5156 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2255,(R Z6086 u108 108),Z2255,Z2255⟩,⟨Z3318,(R (R Z7156 u52 52) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R Z593 u75 75),(R (R Z4741 u14 14) u78 78),(R Z593 u75 75),(R Z593 u75 75)⟩,⟨(R u91 Z1597 91),(R Z5351 u90 90),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2443,Z6296,Z2443,Z2443⟩,⟨Z3563,(R (R Z7466 u52 52) u116 116),Z3563,Z3563⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4911 u14 14) u78 78) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1761,Z5597,Z1761,Z1761⟩,⟨Z2726,(R (R Z6528 u52 52) u116 116),Z2726,Z2726⟩,Z3808⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4113 u14 14) u78 78),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1125,(R (R Z5031 u14 14) u78 78),Z1125,Z1125⟩,⟨(R u104 Z2061 104),Z5846,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3124,(R (R Z6854 u52 52) u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u71 Z366 71),Z4560,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u91 Z1426 91),(R (R Z5204 u90 90) u117 117),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2316,Z6122,Z2316,Z2316⟩,⟨Z3357,(R (R Z7244 u75 75) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R Z647 u78 78),Z4772,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1651,(R Z5377 u90 90),Z1651,Z1651⟩,⟨Z2490,Z6348,Z2490,Z2490⟩,⟨Z3615,(R (R Z7603 u52 52) u116 116),Z3615,Z3615⟩⟩,⟨⟨Z875,(R (R Z4931 u14 14) u78 78),Z875,Z875⟩,⟨Z1822,Z5665,Z1822,Z1822⟩,⟨(R u126 (R u120 Z2812 120) 126),(R (R Z6594 u52 52) u116 116),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3876,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z887,(R (R (R Z4938 u14 14) u78 78) u90 90),Z887,Z887⟩,⟨(R u104 Z1851 104),Z5671,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2825,Z6618,Z2825,Z2825⟩⟩,⟨⟨Z194,(R (R Z4120 u14 14) u78 78),Z194,Z194⟩,⟨(R u7 Z1132 7),(R (R Z5037 u14 14) u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u120 (R u104 Z2070 104) 120),(R Z5859 u117 117),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6868,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z387,Z4572,Z387,Z387⟩,⟨Z1447,Z5227,Z1447,Z1447⟩,⟨Z2332,(R (R Z6162 u52 52) u116 116),Z2332,Z2332⟩,⟨Z3378,(R Z7262 u75 75),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z707 7),(R Z4787 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1657,(R Z5392 u90 90),Z1657,Z1657⟩,⟨(R u57 Z2509 57),(R Z6364 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3644,(R (R (R Z7628 u52 52) u108 108) u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4010,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z961 91),(R (R Z4971 u14 14) u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1902,(R Z5704 u117 117),Z1902,Z1902⟩,⟨(R u120 (R u104 Z2914 104) 120),(R (R Z6668 u52 52) u116 116),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨(R Z294 u78 78),Z4212,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u71 Z1171 71),(R Z5063 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5988,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3206 126),(R (R Z6990 u52 52) u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z470,Z4648,Z470,Z470⟩,⟨Z1496,Z5267,Z1496,Z1496⟩,⟨(R u126 Z2377 126),(R Z6212 u75 75),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3443,Z7336,Z3443,Z3443⟩⟩,⟨⟨(R Z754 u75 75),Z4847,(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R u65 Z1704 65),Z5521,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2584 u52 52),Z6428,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3713,(R (R (R Z7757 u28 28) u52 52) u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4068 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1051,(R (R Z4990 u14 14) u78 78),Z1051,Z1051⟩,⟨Z1957,Z5752,Z1957,Z1957⟩,⟨(R u121 Z2952 121),(R (R Z6746 u52 52) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4378,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u120 Z1224 120),(R Z5107 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2186 u108 108),Z6044,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z3291 126),Z7076,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z551,(R Z4714 u117 117),Z551,Z551⟩,⟨Z1581,(R Z5333 u90 90),Z1581,Z1581⟩,⟨Z2429,(R Z6256 u28 28),Z2429,Z2429⟩,⟨Z3515,(R (R Z7409 u52 52) u116 116),Z3515,Z3515⟩⟩,⟨⟨(R Z805 u78 78),Z4889,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1750,Z5559,Z1750,Z1750⟩,⟨Z2652,Z6484,Z2652,Z2652⟩,⟨Z3775,(R Z7837 u108 108),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4094 u14 14) u78 78),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1105,(R (R Z5010 u14 14) u78 78),Z1105,Z1105⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5818,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u57 Z3019 57),(R (R Z6816 u52 52) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4511,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1312 u28 28),(R Z5172 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2260,Z6098,Z2260,Z2260⟩,⟨Z3323,(R Z7179 u75 75),Z3323,Z3323⟩⟩,⟨⟨Z599,(R (R (R Z4747 u14 14) u78 78) u117 117),Z599,Z599⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5361 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2455,(R Z6312 u28 28),Z2455,Z2455⟩,⟨Z3570,(R (R Z7499 u52 52) u116 116),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z4917 u14 14) u78 78) u84 84) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1766,Z5630,Z1766,Z1766⟩,⟨Z2744,(R Z6548 u28 28),Z2744,Z2744⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3880,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z4942 u14 14) u78 78) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1873,Z5685,Z1873,Z1873⟩,⟨Z2842,Z6628,Z2842,Z2842⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4133 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5042 u14 14) u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 Z2074 104),Z5954,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u62 Z3191 62),(R (R Z6899 u52 52) u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4587,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1469 u30 30),Z5237,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2344,(R Z6176 u75 75),Z2344,Z2344⟩,⟨Z3386,(R (R Z7287 u75 75) u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z716 7),(R Z4792 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),(R Z5401 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2522 57),Z6380,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3651,(R (R Z7676 u52 52) u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4044,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z976,(R (R (R Z4975 u14 14) u78 78) u117 117),Z976,Z976⟩,⟨(R Z1922 u117 117),Z5716,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2938 57),(R (R (R Z6696 u52 52) u108 108) u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4239 u117 117),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1182,(R Z5068 u84 84),Z1182,Z1182⟩,⟨Z2140,Z6002,Z2140,Z2140⟩,⟨(R u126 Z3210 126),(R (R Z7020 u52 52) u116 116),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4659 u117 117),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u126 Z1530 126),Z5291,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2388 126),(R Z6224 u75 75),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3469,(R Z7349 u108 108),Z3469,Z3469⟩⟩,⟨⟨Z777,Z4857,Z777,Z777⟩,⟨Z1715,Z5526,Z1715,Z1715⟩,⟨Z2605,(R (R Z6442 u52 52) u116 116),Z2605,Z2605⟩,⟨Z3735,(R (R (R Z7768 u28 28) u52 52) u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4074 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1073 u117 117),(R (R Z4995 u14 14) u78 78),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u104 Z1965 104),Z5768,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u121 Z2960 121),(R Z6756 u75 75),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4399,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1242 57),(R Z5121 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z6056,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R (R Z7093 u52 52) u116 116),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z559,(R (R (R Z4733 u14 14) u78 78) u84 84),Z559,Z559⟩,⟨(R u91 Z1585 91),(R Z5339 u90 90),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u107 Z2434 107),Z6272,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3522,(R Z7445 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z809,(R Z4900 u117 117),Z809,Z809⟩,⟨Z1754,Z5564,Z1754,Z1754⟩,⟨(R (R Z2661 u116 116) u123 123),(R Z6496 u28 28),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,⟨Z3782,(R (R (R Z7849 u52 52) u108 108) u116 116),Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4100 u14 14) u78 78),Z141,Z141⟩,⟨Z1113,(R (R Z5015 u14 14) u78 78),Z1113,Z1113⟩,⟨(R u71 Z2018 71),(R Z5824 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6835 u108 108),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),Z4528,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u91 Z1372 91),(R (R Z5189 u84 84) u117 117),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2295,Z6106,Z2295,Z2295⟩,⟨Z3333,(R (R Z7192 u28 28) u75 75),Z3333,Z3333⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4752 u84 84) u90 90),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1635,(R Z5366 u90 90),Z1635,Z1635⟩,⟨(R (R Z2475 u40 40) u64 64),Z6328,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3595,(R (R (R Z7529 u28 28) u52 52) u116 116),Z3595,Z3595⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4923 u14 14) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u107 Z1793 107),Z5652,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u62 Z2780 62),(R (R (R Z6564 u28 28) u52 52) u116 116),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3886,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z4947 u14 14) u78 78) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1882,Z5692,Z1882,Z1882⟩,⟨(R u120 Z2857 120),(R (R Z6646 u52 52) u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4166 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5049 u14 14) u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,(R Z5962 u75 75),Z2083,Z2083⟩,⟨(R u126 Z3198 126),(R Z6928 u108 108),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4627,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1476,Z5247,Z1476,Z1476⟩,⟨Z2348,(R Z6188 u75 75),Z2348,Z2348⟩,⟨Z3415,(R Z7303 u108 108),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z723 7),(R Z4797 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1689 65),(R Z5407 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2547 121),(R (R Z6396 u52 52) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3668,(R (R Z7703 u52 52) u116 116),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4052 u14 14) u78 78) u84 84),Z35,Z35⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z4980 u14 14) u78 78),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1930,Z5736,Z1930,Z1930⟩,⟨(R u57 Z2942 57),Z6708,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4283 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1205 u56 56),(R (R Z5075 u84 84) u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2159,(R Z6016 u108 108),Z2159,Z2159⟩,⟨(R Z3232 u64 64),(R (R (R Z7032 u52 52) u108 108) u116 116),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z515 u43 43),Z4672,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1553,Z5298,Z1553,Z1553⟩,⟨Z2404,(R Z6232 u75 75),Z2404,Z2404⟩,⟨Z3491,(R Z7366 u108 108),Z3491,Z3491⟩⟩,⟨⟨Z783,(R Z4864 u117 117),Z783,Z783⟩,⟨Z1726,Z5534,Z1726,Z1726⟩,⟨Z2611,(R Z6456 u28 28),Z2611,Z2611⟩,⟨Z3753,(R (R (R Z7792 u52 52) u108 108) u116 116),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4082 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1077,(R (R Z5000 u14 14) u78 78),Z1077,Z1077⟩,⟨(R u7 Z1990 7),Z5773,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u121 Z2964 121) u123 123),Z6772,(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4407 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5150 u84 84),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R u107 (R Z2241 u75 75) 107) u123 123),Z6068,(R (R u107 (R Z2241 u75 75) 107) u123 123),(R (R u107 (R Z2241 u75 75) 107) u123 123)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7124 u108 108),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z584,(R (R Z4738 u14 14) u78 78),Z584,Z584⟩,⟨(R u91 Z1590 91),(R Z5346 u90 90),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u107 Z2439 107),(R (R Z6288 u52 52) u116 116),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3546,(R Z7457 u108 108),Z3546,Z3546⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4908 u14 14) u78 78) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1758,(R Z5582 u117 117),Z1758,Z1758⟩,⟨Z2720,(R Z6520 u108 108),Z2720,Z2720⟩,Z3803⟩⟩,⟨⟨⟨Z163,(R (R (R Z4106 u14 14) u78 78) u117 117),Z163,Z163⟩,⟨Z1121,(R (R Z5020 u14 14) u78 78),Z1121,Z1121⟩,⟨(R u71 Z2023 71),Z5837,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3119 u116 116) u123 123),(R (R (R Z6846 u28 28) u52 52) u116 116),(R (R Z3119 u116 116) u123 123),(R (R Z3119 u116 116) u123 123)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4540 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R u91 (R Z1391 u75 75) 91) u123 123),(R Z5200 u90 90),(R (R u91 (R Z1391 u75 75) 91) u123 123),(R (R u91 (R Z1391 u75 75) 91) u123 123)⟩,⟨Z2308,Z6114,Z2308,Z2308⟩,⟨Z3352,(R (R Z7211 u75 75) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z641,(R (R Z4764 u84 84) u117 117),Z641,Z641⟩,⟨Z1642,(R Z5371 u90 90),Z1642,Z1642⟩,⟨(R u104 Z2482 104),Z6340,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3610,(R (R (R Z7562 u52 52) u108 108) u116 116),Z3610,Z3610⟩⟩,⟨⟨Z864,(R (R Z4927 u14 14) u78 78),Z864,Z864⟩,⟨Z1814,Z5661,Z1814,Z1814⟩,⟨(R u62 Z2792 62),(R Z6586 u108 108),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3974 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z941 u27 27),(R (R Z4966 u14 14) u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1894,(R Z5698 u117 117),Z1894,Z1894⟩,⟨Z2868,(R Z6660 u108 108),Z2868,Z2868⟩⟩,⟨⟨(R Z271 u14 14),(R Z4182 u84 84),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u71 Z1163 71),(R (R Z5056 u14 14) u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2117 121),Z5972,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3202 126),(R Z6967 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z456,(R Z4636 u117 117),Z456,Z456⟩,⟨Z1485,Z5258,Z1485,Z1485⟩,⟨(R u62 Z2360 62),(R Z6198 u75 75),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3427,Z7326,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z740 71),(R Z4834 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1698 65),Z5513,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2567,(R Z6412 u28 28),Z2567,Z2567⟩,⟨Z3707,(R (R (R Z7728 u52 52) u108 108) u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4060 u14 14) u78 78) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1044,(R (R Z4985 u14 14) u78 78),Z1044,Z1044⟩,⟨Z1943,Z5742,Z1943,Z1943⟩,⟨(R u57 Z2947 57),(R Z6727 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4296 u90 90),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u120 Z1212 120),(R (R Z5087 u84 84) u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2171,Z6028,Z2171,Z2171⟩,⟨Z3257,(R (R Z7049 u75 75) u108 108),Z3257,Z3257⟩⟩,⟨⟨Z546,Z4691,Z546,Z546⟩,⟨(R Z1574 u27 27),Z5306,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R Z2423 u43 43),Z6246,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3503,(R Z7392 u108 108),Z3503,Z3503⟩⟩,⟨⟨Z801,Z4884,Z801,Z801⟩,⟨Z1743,Z5540,Z1743,Z1743⟩,⟨Z2633,Z6468,Z2633,Z2633⟩,⟨Z3759,(R (R Z7815 u52 52) u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4090 u14 14) u78 78),Z88,Z88⟩,⟨Z1088,(R (R Z5005 u14 14) u78 78),Z1088,Z1088⟩,⟨(R u7 Z1996 7),(R Z5784 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z6791 u52 52) u116 116),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),Z4422,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1280 121),(R Z5165 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2256,Z6090,Z2256,Z2256⟩,⟨Z3319,(R (R Z7161 u52 52) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R (R Z594 u75 75) u108 108),(R (R Z4743 u14 14) u78 78),(R (R Z594 u75 75) u108 108),(R (R Z594 u75 75) u108 108)⟩,⟨(R u91 Z1598 91),(R Z5352 u90 90),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u107 Z2444 107),Z6300,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3564,(R Z7470 u108 108),Z3564,Z3564⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4913 u14 14) u78 78) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1762,(R Z5604 u117 117),Z1762,Z1762⟩,⟨Z2729,Z6532,Z2729,Z2729⟩,Z3813⟩⟩,⟨⟨⟨Z189,(R (R Z4114 u14 14) u78 78),Z189,Z189⟩,⟨Z1126,(R (R (R Z5032 u14 14) u78 78) u117 117),Z1126,Z1126⟩,⟨(R u120 (R u104 Z2062 104) 120),(R Z5848 u117 117),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6856,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4562,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u91 Z1427 91),(R Z5206 u90 90),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2318,(R Z6130 u28 28),Z2318,Z2318⟩,⟨Z3372,(R (R (R Z7246 u52 52) u75 75) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R Z649 u78 78),Z4774,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1653,(R Z5380 u90 90),Z1653,Z1653⟩,⟨(R u104 Z2495 104),Z6352,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3616,(R (R Z7616 u52 52) u116 116),Z3616,Z3616⟩⟩,⟨⟨Z877,(R (R Z4932 u14 14) u78 78),Z877,Z877⟩,⟨Z1827,Z5666,Z1827,Z1827⟩,⟨(R u126 (R u120 Z2813 120) 126),(R (R Z6596 u52 52) u116 116),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3877,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z897,(R (R (R Z4939 u14 14) u78 78) u90 90),Z897,Z897⟩,⟨(R u104 Z1857 104),Z5680,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2836,Z6620,Z2836,Z2836⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4123 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5038 u14 14) u78 78) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z2071 104),(R Z5871 u117 117),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6870 u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4575 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1459,(R Z5231 u117 117),Z1459,Z1459⟩,⟨Z2334,(R (R Z6164 u52 52) u116 116),Z2334,Z2334⟩,⟨Z3382,(R (R (R Z7263 u52 52) u75 75) u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z710 7),(R Z4788 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1658,(R Z5395 u90 90),Z1658,Z1658⟩,⟨(R u57 Z2512 57),Z6368,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3645,(R (R Z7641 u52 52) u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4018,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z966 u84 84),(R (R Z4972 u14 14) u78 78),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1919,Z5707,Z1919,Z1919⟩,⟨(R u120 (R u104 Z2920 104) 120),Z6670,(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩⟩,⟨⟨(R Z295 u78 78),Z4230,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u71 Z1172 71),(R Z5065 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2126 121),(R Z5990 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3207 126),(R (R Z6997 u28 28) u108 108),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z481,Z4651,Z481,Z481⟩,⟨Z1497,Z5271,Z1497,Z1497⟩,⟨(R u126 Z2380 126),(R (R Z6218 u75 75) u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3445,Z7337,Z3445,Z3445⟩⟩,⟨⟨Z758,Z4848,Z758,Z758⟩,⟨Z1706,Z5522,Z1706,Z1706⟩,⟨Z2585,(R Z6434 u108 108),Z2585,Z2585⟩,⟨Z3715,(R (R Z7763 u28 28) u108 108),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4070 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1054,(R (R Z4991 u14 14) u78 78),Z1054,Z1054⟩,⟨Z1959,Z5762,Z1959,Z1959⟩,⟨(R u121 Z2953 121),(R Z6749 u75 75),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4380,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u120 Z1228 120),(R Z5110 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2187,Z6046,Z2187,Z2187⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z7078 u108 108),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨Z553,(R Z4716 u117 117),Z553,Z553⟩,⟨Z1582,(R Z5335 u90 90),Z1582,Z1582⟩,⟨Z2430,Z6260,Z2430,Z2430⟩,⟨Z3517,(R Z7419 u108 108),Z3517,Z3517⟩⟩,⟨⟨(R Z806 u78 78),(R Z4894 u117 117),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1751,Z5560,Z1751,Z1751⟩,⟨Z2655,(R (R Z6486 u52 52) u116 116),Z2655,Z2655⟩,⟨Z3776,(R (R (R Z7838 u52 52) u108 108) u116 116),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4096 u14 14) u78 78),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1107,(R (R Z5011 u14 14) u78 78),Z1107,Z1107⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5821,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u57 Z3020 57),Z6818,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4512,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5181 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2261,Z6100,Z2261,Z2261⟩,⟨Z3325,(R Z7182 u75 75),Z3325,Z3325⟩⟩,⟨⟨Z615,(R (R Z4749 u14 14) u78 78),Z615,Z615⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5362 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2458,Z6316,Z2458,Z2458⟩,⟨Z3589,(R (R Z7510 u52 52) u116 116),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4919 u14 14) u78 78) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1787 u43 43),Z5632,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2745,(R (R Z6554 u28 28) u108 108),Z2745,Z2745⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3881,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z913 u84 84),(R (R (R Z4944 u14 14) u78 78) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1874,Z5686,Z1874,Z1874⟩,⟨(R Z2849 u56 56),Z6632,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4134 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z5043 u14 14) u78 78) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 (R u104 Z2075 104) 120),Z5956,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z6913 u75 75) u108 108),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4588,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1470 u30 30),Z5240,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2345,(R Z6178 u75 75),Z2345,Z2345⟩,⟨Z3388,(R (R (R (R Z7288 u52 52) u75 75) u108 108) u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z719 7),(R Z4793 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),(R Z5402 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2535 121),(R Z6386 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3661,(R Z7682 u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4046,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z982,(R (R Z4977 u14 14) u78 78),Z982,Z982⟩,⟨(R Z1923 u117 117),Z5725,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2939 57),(R Z6698 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4240 u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1187,(R (R Z5069 u84 84) u117 117),Z1187,Z1187⟩,⟨Z2149,Z6004,Z2149,Z2149⟩,⟨Z3211,(R Z7023 u108 108),Z3211,Z3211⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4660 u117 117),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u126 Z1535 126),Z5292,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2391 126),(R (R (R Z6226 u52 52) u75 75) u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3470,(R (R Z7351 u52 52) u116 116),Z3470,Z3470⟩⟩,⟨⟨Z778,Z4858,Z778,Z778⟩,⟨Z1718,(R Z5528 u117 117),Z1718,Z1718⟩,⟨(R Z2607 u116 116),(R (R Z6444 u52 52) u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3737,(R (R Z7780 u52 52) u116 116),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4076 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1074 u117 117),(R (R Z4996 u14 14) u78 78),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1968,Z5769,Z1968,Z1968⟩,⟨(R u121 Z2961 121),(R Z6757 u75 75),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4402,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1244 57),(R Z5138 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123),Z6060,(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123)⟩,⟨(R u126 Z3302 126),(R (R Z7105 u52 52) u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z561,(R (R Z4734 u14 14) u78 78),Z561,Z561⟩,⟨(R u91 Z1586 91),(R Z5342 u90 90),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2435,(R Z6278 u108 108),Z2435,Z2435⟩,⟨Z3524,(R Z7446 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R Z810 u78 78),(R (R (R Z4904 u14 14) u78 78) u84 84),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1755,Z5565,Z1755,Z1755⟩,⟨(R (R Z2663 u116 116) u123 123),Z6500,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,⟨Z3783,(R Z7850 u108 108),Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4103 u14 14) u78 78),Z160,Z160⟩,⟨Z1114,(R (R Z5016 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u71 Z2019 71),Z5827,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z6837 u52 52) u116 116),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),Z4531,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u91 Z1378 91),(R Z5195 u90 90),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2297,Z6108,Z2297,Z2297⟩,⟨Z3337,(R (R Z7198 u75 75) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R Z623 u14 14),(R Z4757 u84 84),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1637,(R Z5367 u90 90),Z1637,Z1637⟩,⟨(R Z2477 u64 64),(R Z6333 u108 108),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3596,(R (R Z7550 u52 52) u116 116),Z3596,Z3596⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4924 u14 14) u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u107 Z1799 107),Z5655,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u62 Z2781 62),Z6572,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3895,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z917,(R (R (R (R Z4948 u14 14) u78 78) u90 90) u117 117),Z917,Z917⟩,⟨Z1885,Z5693,Z1885,Z1885⟩,⟨(R u120 Z2858 120),(R (R Z6648 u52 52) u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4170 u84 84),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u7 Z1149 7),(R (R Z5050 u14 14) u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2089 57),(R Z5964 u75 75),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3199 126),(R Z6942 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z436 u75 75),Z4630,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1479,Z5248,Z1479,Z1479⟩,⟨(R u62 Z2351 62),(R Z6192 u75 75),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3422,Z7314,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z725 7),(R Z4798 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),(R (R Z5413 u90 90) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2548 121),Z6400,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3675,(R (R Z7716 u52 52) u116 116),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4053 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,(R (R Z4981 u14 14) u78 78),Z1023,Z1023⟩,⟨Z1931,Z5737,Z1931,Z1931⟩,⟨(R u57 Z2944 57),(R (R Z6710 u52 52) u116 116),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4284 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1206 u56 56),(R (R Z5081 u84 84) u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2160,Z6020,Z2160,Z2160⟩,⟨(R Z3233 u64 64),(R Z7033 u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z517 u27 27) u43 43),Z4674,(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨Z1557,(R Z5299 u117 117),Z1557,Z1557⟩,⟨Z2409,Z6236,Z2409,Z2409⟩,⟨Z3498,Z7367,Z3498,Z3498⟩⟩,⟨⟨Z790,Z4866,Z790,Z790⟩,⟨Z1729,Z5535,Z1729,Z1729⟩,⟨(R Z2612 u116 116),Z6460,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3754,(R (R Z7801 u52 52) u116 116),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4083 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1079,(R (R Z5001 u14 14) u78 78),Z1079,Z1079⟩,⟨(R u7 Z1992 7),Z5777,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6775 u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4408 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5151 u84 84),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2253,Z6076,Z2253,Z2253⟩,⟨(R u126 Z3306 126),(R (R (R Z7135 u28 28) u52 52) u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z586,(R (R Z4739 u14 14) u78 78),Z586,Z586⟩,⟨(R u91 Z1591 91),(R Z5347 u90 90),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u107 Z2440 107),Z6292,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3547,(R (R Z7459 u52 52) u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u1 Z821 1),(R (R (R Z4909 u14 14) u78 78) u84 84),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1759,(R Z5583 u117 117),Z1759,Z1759⟩,⟨Z2722,Z6524,Z2722,Z2722⟩,Z3805⟩⟩,⟨⟨⟨Z164,(R (R (R Z4107 u14 14) u78 78) u117 117),Z164,Z164⟩,⟨Z1123,(R (R Z5029 u14 14) u78 78),Z1123,Z1123⟩,⟨(R u104 Z2058 104),Z5838,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R (R Z3120 u108 108) u123 123),Z6849,(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4546,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R u91 (R Z1392 u75 75) 91) u123 123),(R Z5201 u90 90),(R (R u91 (R Z1392 u75 75) 91) u123 123),(R (R u91 (R Z1392 u75 75) 91) u123 123)⟩,⟨Z2310,Z6116,Z2310,Z2310⟩,⟨Z3353,(R (R (R Z7213 u52 52) u75 75) u116 116),Z3353,Z3353⟩⟩,⟨⟨Z644,(R Z4767 u84 84),Z644,Z644⟩,⟨Z1644,(R Z5374 u90 90),Z1644,Z1644⟩,⟨(R u104 Z2488 104),(R (R Z6342 u52 52) u116 116),(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3611,(R (R Z7586 u52 52) u116 116),Z3611,Z3611⟩⟩,⟨⟨Z866,(R (R Z4929 u14 14) u78 78),Z866,Z866⟩,⟨Z1818,Z5662,Z1818,Z1818⟩,⟨(R Z2795 u56 56),(R Z6588 u108 108),(R Z2795 u56 56),(R Z2795 u56 56)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3976 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z943 u27 27),(R (R Z4967 u14 14) u78 78),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1895,Z5700,Z1895,Z1895⟩,⟨Z2869,Z6662,Z2869,Z2869⟩⟩,⟨⟨(R Z272 u14 14),(R Z4187 u84 84),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u71 Z1165 71),(R (R Z5057 u84 84) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2119 121),Z5976,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3203 126),(R Z6978 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z460,Z4642,Z460,Z460⟩,⟨Z1487,Z5262,Z1487,Z1487⟩,⟨(R u62 Z2362 62),(R Z6200 u75 75),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3428,(R Z7328 u108 108),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z745 71),Z4839,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1700 65),Z5516,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2579,Z6416,Z2579,Z2579⟩,⟨Z3708,(R (R (R Z7739 u28 28) u52 52) u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4065 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1046,(R (R Z4986 u14 14) u78 78),Z1046,Z1046⟩,⟨(R Z1945 u40 40),(R Z5743 u117 117),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u57 Z2948 57),(R Z6738 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4306 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u120 Z1217 120),(R Z5102 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2180,(R Z6036 u75 75),Z2180,Z2180⟩,⟨(R Z3258 u123 123),(R Z7064 u108 108),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z547,Z4702,Z547,Z547⟩,⟨(R Z1578 u27 27),(R Z5308 u117 117),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2425,Z6248,Z2425,Z2425⟩,⟨Z3505,(R (R (R Z7393 u52 52) u108 108) u116 116),Z3505,Z3505⟩⟩,⟨⟨Z802,(R Z4885 u117 117),Z802,Z802⟩,⟨Z1744,Z5544,Z1744,Z1744⟩,⟨(R Z2634 u52 52),Z6472,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3760,(R (R Z7821 u52 52) u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4091 u14 14) u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1102 u30 30),(R (R Z5006 u14 14) u78 78),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1997 7),(R Z5785 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6802 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4442,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1296,(R Z5167 u84 84),Z1296,Z1296⟩,⟨Z2257,Z6092,Z2257,Z2257⟩,⟨Z3320,(R (R (R Z7168 u52 52) u108 108) u116 116),Z3320,Z3320⟩⟩,⟨⟨(R (R Z595 u75 75) u108 108),(R (R Z4744 u14 14) u78 78),(R (R Z595 u75 75) u108 108),(R (R Z595 u75 75) u108 108)⟩,⟨Z1603,(R Z5353 u90 90),Z1603,Z1603⟩,⟨(R u107 Z2446 107),Z6304,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3566,(R (R Z7472 u52 52) u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z4914 u14 14) u78 78) u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1763,Z5606,Z1763,Z1763⟩,⟨Z2735,(R Z6536 u28 28),Z2735,Z2735⟩,Z3818⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4115 u14 14) u78 78),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1127,(R (R Z5034 u14 14) u78 78),Z1127,Z1127⟩,⟨(R u120 (R u104 Z2064 104) 120),Z5852,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6859 u108 108),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z368 71),Z4566,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u91 Z1430 91),(R Z5207 u90 90),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2319,(R Z6132 u28 28),Z2319,Z2319⟩,⟨Z3373,(R (R (R Z7253 u28 28) u75 75) u108 108),Z3373,Z3373⟩⟩,⟨⟨(R Z650 u78 78),Z4778,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1654,(R Z5381 u90 90),Z1654,Z1654⟩,⟨(R u104 Z2500 104),Z6356,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3618,(R Z7619 u108 108),Z3618,Z3618⟩⟩,⟨⟨Z879,(R (R (R Z4933 u14 14) u78 78) u117 117),Z879,Z879⟩,⟨Z1833,Z5667,Z1833,Z1833⟩,⟨(R u126 Z2815 126),Z6600,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3878,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z909,(R (R (R Z4940 u14 14) u78 78) u90 90),Z909,Z909⟩,⟨(R (R Z1868 u108 108) u116 116),Z5681,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2837,(R (R Z6622 u52 52) u116 116),Z2837,Z2837⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4124 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5040 u14 14) u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u120 (R u104 Z2072 104) 120),Z5878,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6878 u108 108),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4576 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1461,Z5233,Z1461,Z1461⟩,⟨Z2336,Z6168,Z2336,Z2336⟩,⟨Z3384,(R (R (R Z7276 u52 52) u75 75) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z713 7),(R Z4789 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1659,(R Z5396 u90 90),Z1659,Z1659⟩,⟨(R u57 Z2515 57),Z6374,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3647,(R (R (R Z7650 u28 28) u52 52) u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4022,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z971,(R (R Z4973 u14 14) u78 78),Z971,Z971⟩,⟨(R Z1920 u117 117),(R Z5713 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u120 (R u104 Z2924 104) 120),Z6672,(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩⟩,⟨⟨Z296,Z4231,Z296,Z296⟩,⟨(R u71 Z1174 71),(R Z5066 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),(R Z5992 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3208 126),(R (R (R Z6999 u28 28) u52 52) u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4654,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1498,(R Z5273 u117 117),Z1498,Z1498⟩,⟨(R u126 Z2382 126),(R (R Z6220 u75 75) u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3446,(R Z7339 u108 108),Z3446,Z3446⟩⟩,⟨⟨Z768,Z4849,Z768,Z768⟩,⟨Z1712,Z5524,Z1712,Z1712⟩,⟨(R Z2586 u52 52),(R Z6436 u108 108),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3725,(R (R (R (R Z7764 u28 28) u52 52) u108 108) u116 116),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4071 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1060,(R (R Z4992 u14 14) u78 78),Z1060,Z1060⟩,⟨(R u104 Z1961 104),Z5766,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u121 Z2958 121),(R Z6753 u75 75),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4392,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1229 u84 84),(R (R Z5111 u84 84) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2188 u108 108),Z6048,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 Z3293 126),(R (R Z7080 u52 52) u116 116),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z555,(R Z4719 u117 117),Z555,Z555⟩,⟨Z1583,(R (R Z5336 u90 90) u117 117),Z1583,Z1583⟩,⟨(R u107 Z2432 107),Z6264,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3519,(R Z7430 u108 108),Z3519,Z3519⟩⟩,⟨⟨(R Z807 u78 78),Z4896,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1752,Z5561,Z1752,Z1752⟩,⟨Z2658,(R (R Z6488 u52 52) u116 116),Z2658,Z2658⟩,⟨Z3778,(R Z7839 u108 108),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4097 u14 14) u78 78),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1108,(R (R Z5013 u14 14) u78 78),Z1108,Z1108⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5822,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u57 Z3029 57),Z6822,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4516,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u91 Z1368 91),(R Z5182 u84 84),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2262,(R Z6102 u75 75),Z2262,Z2262⟩,⟨Z3326,(R (R Z7184 u75 75) u108 108),Z3326,Z3326⟩⟩,⟨⟨Z618,(R (R Z4750 u14 14) u78 78),Z618,Z618⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5363 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2461,Z6320,Z2461,Z2461⟩,⟨Z3591,(R (R Z7520 u52 52) u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4920 u14 14) u78 78) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1788,Z5633,Z1788,Z1788⟩,⟨Z2772,(R Z6560 u28 28),Z2772,Z2772⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3882,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z4945 u14 14) u78 78) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1876,(R Z5689 u117 117),Z1876,Z1876⟩,⟨(R Z2850 u56 56),(R Z6640 u108 108),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4146 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5045 u14 14) u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z5958,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u126 Z3195 126),Z6920,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4624,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1471 u30 30),Z5241,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2346,(R Z6180 u75 75),Z2346,Z2346⟩,⟨Z3412,Z7295,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z720 7),(R Z4794 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1677 1),(R Z5403 u90 90),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2541 121),Z6392,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3663,(R (R (R Z7683 u52 52) u108 108) u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4048,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z4978 u14 14) u78 78),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1924,(R Z5728 u117 117),Z1924,Z1924⟩,⟨(R u57 Z2940 57),(R Z6700 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z303 7),Z4248,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1193,(R Z5071 u84 84),Z1193,Z1193⟩,⟨Z2151,Z6008,Z2151,Z2151⟩,⟨Z3229,(R (R Z7025 u52 52) u116 116),Z3229,Z3229⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4666,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R u126 Z1541 126),Z5293,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2401,(R (R (R Z6228 u52 52) u75 75) u116 116),Z2401,Z2401⟩,⟨Z3471,(R (R Z7358 u28 28) u108 108),Z3471,Z3471⟩⟩,⟨⟨(R Z779 u14 14),Z4861,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1723,Z5530,Z1723,Z1723⟩,⟨(R Z2608 u116 116),Z6448,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3739,(R Z7783 u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4080 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1075 u117 117),(R (R Z4997 u14 14) u78 78),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1975,(R Z5770 u117 117),Z1975,Z1975⟩,⟨(R u121 Z2962 121),(R (R Z6760 u75 75) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4404,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1245 57),(R Z5142 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123),(R Z6062 u28 28),(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123)⟩,⟨(R u126 Z3303 126),(R Z7114 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z564,(R (R (R Z4735 u14 14) u78 78) u90 90),Z564,Z564⟩,⟨Z1588,(R Z5344 u90 90),Z1588,Z1588⟩,⟨Z2437,Z6284,Z2437,Z2437⟩,⟨Z3528,(R (R Z7449 u28 28) u108 108),Z3528,Z3528⟩⟩,⟨⟨Z811,(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),Z811,Z811⟩,⟨Z1756,(R Z5573 u117 117),Z1756,Z1756⟩,⟨(R (R Z2664 u116 116) u123 123),Z6508,(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩,⟨Z3789,(R (R (R Z7851 u52 52) u108 108) u116 116),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4104 u14 14) u78 78),Z161,Z161⟩,⟨Z1116,(R (R (R Z5017 u14 14) u78 78) u117 117),Z1116,Z1116⟩,⟨(R u71 Z2021 71),Z5831,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6841 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4534,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5197 u90 90),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2299,Z6110,Z2299,Z2299⟩,⟨Z3341,(R Z7203 u75 75),Z3341,Z3341⟩⟩,⟨⟨Z625,(R Z4758 u84 84),Z625,Z625⟩,⟨Z1638,(R Z5368 u90 90),Z1638,Z1638⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z6334 u108 108),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3608,(R Z7553 u108 108),Z3608,Z3608⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4925 u14 14) u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u107 Z1805 107),Z5657,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u62 Z2789 62),Z6576,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3947,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z938 u27 27),(R (R (R Z4950 u14 14) u78 78) u90 90),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1888,(R Z5694 u117 117),Z1888,Z1888⟩,⟨(R u120 Z2859 120),Z6652,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4171 u84 84),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u71 Z1158 71),(R (R (R Z5052 u14 14) u78 78) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5968,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3200 126),(R Z6955 u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z440,Z4632,Z440,Z440⟩,⟨Z1481,Z5252,Z1481,Z1481⟩,⟨(R u62 Z2354 62),(R (R Z6194 u28 28) u75 75),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3424,(R Z7316 u108 108),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z733 71),Z4815,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1694 65),(R (R Z5414 u90 90) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2556 u117 117),Z6404,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3677,(R Z7719 u108 108),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4058 u14 14) u78 78) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1032,(R (R Z4983 u14 14) u78 78),Z1032,Z1032⟩,⟨Z1933,(R Z5739 u117 117),Z1933,Z1933⟩,⟨(R u57 Z2945 57),(R (R Z6712 u52 52) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4291 u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1207 u56 56),(R (R Z5083 u84 84) u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2161,(R (R Z6022 u52 52) u116 116),Z2161,Z2161⟩,⟨(R Z3234 u64 64),(R (R Z7043 u28 28) u75 75),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R Z4679 u117 117),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨Z1562,Z5301,Z1562,Z1562⟩,⟨Z2415,Z6240,Z2415,Z2415⟩,⟨Z3500,(R (R Z7375 u52 52) u116 116),Z3500,Z3500⟩⟩,⟨⟨Z791,Z4867,Z791,Z791⟩,⟨Z1740,Z5536,Z1740,Z1740⟩,⟨Z2613,Z6462,Z2613,Z2613⟩,⟨Z3756,(R (R Z7806 u52 52) u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4084 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1080,(R (R Z5002 u14 14) u78 78),Z1080,Z1080⟩,⟨(R u7 Z1993 7),Z5778,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6783 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z329 71),Z4414,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5155 u84 84),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2254,Z6080,Z2254,Z2254⟩,⟨Z3317,(R Z7148 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z589,(R (R Z4740 u14 14) u78 78),Z589,Z589⟩,⟨(R u91 Z1592 91),(R (R Z5348 u90 90) u117 117),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2441,Z6294,Z2441,Z2441⟩,⟨Z3550,(R Z7464 u108 108),Z3550,Z3550⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4910 u14 14) u78 78) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1760,Z5586,Z1760,Z1760⟩,⟨Z2723,(R (R Z6526 u52 52) u116 116),Z2723,Z2723⟩,Z3806⟩⟩,⟨⟨⟨Z182,(R (R (R Z4108 u14 14) u78 78) u117 117),Z182,Z182⟩,⟨Z1124,(R (R Z5030 u14 14) u78 78),Z1124,Z1124⟩,⟨(R u120 (R u104 Z2059 104) 120),Z5842,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R (R (R Z3121 u108 108) u116 116) u123 123),(R Z6852 u108 108),(R (R (R Z3121 u108 108) u116 116) u123 123),(R (R (R Z3121 u108 108) u116 116) u123 123)⟩⟩,⟨⟨(R u71 Z365 71),Z4548,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R u91 (R Z1393 u75 75) 91) u123 123),(R Z5203 u90 90),(R (R u91 (R Z1393 u75 75) 91) u123 123),(R (R u91 (R Z1393 u75 75) 91) u123 123)⟩,⟨Z2313,Z6120,Z2313,Z2313⟩,⟨Z3355,(R (R Z7234 u75 75) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R Z646 u78 78),(R Z4768 u90 90),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1649,(R Z5375 u90 90),Z1649,Z1649⟩,⟨(R u104 Z2489 104),(R (R Z6344 u52 52) u116 116),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3613,(R (R (R Z7595 u28 28) u52 52) u116 116),Z3613,Z3613⟩⟩,⟨⟨Z873,(R (R Z4930 u14 14) u78 78),Z873,Z873⟩,⟨Z1820,Z5664,Z1820,Z1820⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6592,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3979 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z954 91),(R (R Z4968 u14 14) u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1897,Z5701,Z1897,Z1897⟩,⟨(R Z2877 u117 117),Z6664,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨Z289,Z4197,Z289,Z289⟩,⟨(R u71 Z1167 71),(R Z5060 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5980,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3204 126),(R (R Z6980 u52 52) u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z461 u14 14),Z4644,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1490,(R Z5264 u117 117),Z1490,Z1490⟩,⟨(R u62 Z2365 62),(R Z6204 u75 75),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3430,Z7332,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z746 71),Z4842,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1701 65),(R Z5517 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2581 u52 52),Z6420,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3710,(R (R (R Z7752 u28 28) u52 52) u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4066 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1047,(R (R (R Z4987 u14 14) u78 78) u117 117),Z1047,Z1047⟩,⟨(R u104 Z1951 104),(R Z5748 u117 117),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2950 121),Z6742,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4308 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1222,(R Z5103 u84 84),Z1222,Z1222⟩,⟨(R Z2183 u108 108),Z6040,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3259 u123 123),(R (R Z7066 u52 52) u116 116),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨Z548,Z4706,Z548,Z548⟩,⟨(R Z1579 u27 27),(R Z5328 u90 90),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R Z2427 u43 43),Z6252,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3509,(R Z7394 u108 108),Z3509,Z3509⟩⟩,⟨⟨Z803,Z4887,Z803,Z803⟩,⟨Z1746,(R Z5547 u117 117),Z1746,Z1746⟩,⟨(R Z2635 u52 52),(R Z6478 u108 108),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3762,(R (R (R Z7828 u52 52) u108 108) u116 116),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4092 u14 14) u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1103,(R (R Z5007 u14 14) u78 78),Z1103,Z1103⟩,⟨(R Z1998 u40 40),Z5788,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6804 u52 52) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4464,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5168 u84 84) u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2258,(R (R Z6094 u52 52) u116 116),Z2258,Z2258⟩,⟨Z3321,(R (R Z7172 u52 52) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R (R Z596 u75 75) u108 108),(R (R Z4745 u14 14) u78 78),(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨Z1606,(R Z5355 u90 90),Z1606,Z1606⟩,⟨Z2451,Z6308,Z2451,Z2451⟩,⟨Z3568,(R Z7475 u108 108),Z3568,Z3568⟩⟩,⟨⟨(R u1 Z830 1),(R (R (R Z4915 u14 14) u78 78) u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1764,Z5611,Z1764,Z1764⟩,⟨Z2740,(R Z6538 u28 28),Z2740,Z2740⟩,Z3823⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z4116 u14 14) u78 78),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1128,(R (R Z5035 u14 14) u78 78),Z1128,Z1128⟩,⟨(R u104 Z2067 104),Z5856,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6865 u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4567,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1439,Z5222,Z1439,Z1439⟩,⟨Z2320,Z6134,Z2320,Z2320⟩,⟨Z3375,(R (R (R (R Z7255 u28 28) u52 52) u75 75) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z651,Z4779,Z651,Z651⟩,⟨Z1655,(R Z5390 u90 90),Z1655,Z1655⟩,⟨(R Z2503 u108 108),Z6360,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3619,(R (R Z7621 u52 52) u116 116),Z3619,Z3619⟩⟩,⟨⟨Z882,(R (R Z4935 u14 14) u78 78),Z882,Z882⟩,⟨(R u104 Z1845 104),(R Z5668 u117 117),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u126 Z2816 126),Z6604,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3874⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30283 ok30283)
