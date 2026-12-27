import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s19673 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8412634126500250615852) (lf 155653) (lf 155653)) (node (lf 100067571941522) (lf 138001058578458) (lf 100067571941522) (lf 100067571941522)) (lf 69825498701911) (lf 3457381)) (node (node (lf 10403094675) (lf 1035953265466703924) (lf 10403094675) (lf 10403094675)) (node (lf 106115624272032) (lf 1130522266879852612) (lf 106115624272032) (lf 106115624272032)) (lf 8121098343) (lf 119852807700504)) (node (node (lf 88521223397517) (lf 1035951066443415610) (lf 88521223397517) (lf 88521223397517)) (node (lf 58829979639883) (lf 118759604551688) (lf 58829979639883) (lf 58829979639883)) (lf 2056371) (lf 954848888547131420)) (node (node (lf 127005875298467) (lf 9372026979807314968678) (lf 127005875298467) (lf 127005875298467)) (node (lf 9003002017000365523092) (lf 720660608143589402) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3260687) (lf 123151745237032))) (node (node (node (lf 2483101701) (lf 100059450884148) (lf 2483101701) (lf 2483101701)) (node (lf 9076626847213796245654) (lf 1130525562998865952) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1585320401457315920) (lf 3408255)) (node (node (lf 85771907383428) (lf 100062672142390) (lf 85771907383428) (lf 85771907383428)) (node (lf 5704884293) (lf 666609712007053320) (lf 5704884293) (lf 5704884293)) (lf 61030076604459) (lf 1080976068271767576)) (node (node (lf 6375596055) (lf 8412724209487914467392) (lf 6375596055) (lf 6375596055)) (node (lf 990904631520952460) (lf 122052099571720) (lf 990904631520952460) (lf 990904631520952460)) (lf 16712130791) (lf 9150566931048665137180)) (node (node (lf 10994520700901422022666) (lf 138001863180296) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1777753) (lf 8191102056431446442020) (lf 1777753) (lf 1777753)) (lf 3162407) (lf 1026940568519524392))) (node (node (node (lf 79790579942186610048679940) (lf 963875879145439284) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 483357) (lf 137999850012710) (lf 483357) (lf 483357)) (lf 15369789603) (lf 85765799510040)) (node (node (lf 117659959222418) (lf 9371981917422762115126) (lf 117659959222418) (lf 117659959222418)) (node (lf 1630279) (lf 882787994900283400) (lf 1630279) (lf 1630279)) (lf 69826438324303) (lf 1117015860944044056)) (node (node (lf 123158188531868) (lf 8265105231896812109908) (lf 123158188531868) (lf 123158188531868)) (node (lf 6510223437) (lf 675621313334919188) (lf 6510223437) (lf 6510223437)) (lf 2089211) (lf 954857684640038952)) (node (node (lf 130303739076749) (lf 1130485979774369812) (lf 130303739076749) (lf 130303739076749)) (node (lf 8120901657) (lf 972886383511928902) (lf 8120901657) (lf 8120901657)) (lf 3424567) (lf 1144040757645852712))) (node (node (node (lf 253969) (lf 1117009263874179124) (lf 253969) (lf 253969)) (node (lf 11732696719070832541726) (lf 1130514568956166192) (lf 11732696719070832541726) (lf 11732696719070832541726)) (lf 61029808136231) (lf 954857684640038936)) (node (node (lf 85231410240267290920763402) (lf 1008922871206674490) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 729159) (lf 882795691481792520) (lf 729159) (lf 729159)) (lf 16175169712) (lf 774704901707366428)) (node (node (lf 55528894308389) (lf 8855446081551400173658) (lf 55528894308389) (lf 55528894308389)) (node (lf 14698569875) (lf 891794095449096212) (lf 14698569875) (lf 14698569875)) (lf 3187075) (lf 119852807651368)) (node (node (lf 1071961176731369638) (lf 1130494776001740822) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 9224371956933029609626) (lf 972886377069412422) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3359063) (lf 819749694074175532)))) (node (node (node (node (lf 548899) (lf 8043744281021662281772) (lf 548899) (lf 548899)) (node (lf 11437512784544503578662) (lf 1130514567479771162) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 105785658228184424395685918) (lf 3309935)) (node (node (lf 12013723795) (lf 1144039658134208564) (lf 12013723795) (lf 12013723795)) (node (lf 5033746499) (lf 138001997496390) (lf 5033746499) (lf 5033746499)) (lf 8121016361) (lf 7114014744)) (node (node (lf 720662262378037388) (lf 1117018059967332410) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13691871426) (lf 891817184522125320) (lf 13691871426) (lf 13691871426)) (lf 9224480056518695862450) (lf 1116978477548388380)) (node (node (lf 22542605918217) (lf 9372063014101892137072) (lf 22542605918217) (lf 22542605918217)) (node (lf 103367511432038939215151126) (lf 6125057710773940551712) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3211543) (lf 131948912001064))) (node (node (node (lf 10000375941) (lf 1080963973643681844) (lf 10000375941) (lf 10000375941)) (node (lf 12886417590) (lf 1130500274499485732) (lf 12886417590) (lf 12886417590)) (lf 123710025179297) (lf 2684551179)) (node (node (lf 30238650343447) (lf 8486367065097252634678) (lf 30238650343447) (lf 30238650343447)) (node (lf 117111747289283) (lf 792710503452475400) (lf 117111747289283) (lf 117111747289283)) (lf 16175177901) (lf 1035944469373550616)) (node (node (lf 53328528777241) (lf 1144019866924957760) (lf 53328528777241) (lf 53328528777241)) (node (lf 1062970472097415308) (lf 6493929530858903093260) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 17114783959) (lf 8486529180390187106332)) (node (node (lf 11544125602) (lf 138003205521416) (lf 11544125602) (lf 11544125602)) (node (lf 6510288983) (lf 101166210482214) (lf 6510288983) (lf 6510288983)) (lf 3162411) (lf 1144034160575987752))) (node (node (node (lf 1155085) (lf 105560230330420) (lf 1155085) (lf 1155085)) (node (lf 434221) (lf 1130500274902138922) (lf 434221) (lf 434221)) (lf 1603336999258325028) (lf 1080949679992307736)) (node (node (lf 18143619768329) (lf 954868679756480570) (lf 18143619768329) (lf 18143619768329)) (node (lf 14362927298) (lf 882790193923571720) (lf 14362927298) (lf 14362927298)) (lf 16175194343) (lf 136347495776280)) (node (node (lf 2886000675) (lf 8855419056655101018196) (lf 2886000675) (lf 2886000675)) (node (lf 101553901350691461298487312) (lf 720657309608706068) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 2007277) (lf 1026915279751708712)) (node (node (lf 1062944631225090188) (lf 1130494775867523092) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 136904298930389) (lf 122058139484240) (lf 136904298930389) (lf 136904298930389)) (lf 3547567) (lf 94561892728876))) (node (node (node (lf 1140957193) (lf 117654858416180) (lf 1140957193) (lf 1140957193)) (node (lf 17114325175) (lf 1130534360165761072) (lf 17114325175) (lf 17114325175)) (lf 135805726941383) (lf 1116987273641295896)) (node (node (lf 120407060603027) (lf 981902372551442490) (lf 120407060603027) (lf 120407060603027)) (node (lf 663621) (lf 792724797103849480) (lf 663621) (lf 663621)) (lf 1666396739890462770) (lf 8412490002516081475612)) (node (node (lf 94569074278532) (lf 9371981937213971415130) (lf 94569074278532) (lf 94569074278532)) (node (lf 1531272257522515988) (lf 720658409120333846) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3285391) (lf 7113965608)) (node (node (lf 11216124826914660876304) (lf 1130507970141470742) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 14832853205) (lf 3391835) (lf 864785690750566444)))) (node (node (node (node (lf 1597573) (lf 8412697176895033917484) (lf 1597573) (lf 1597573)) (node (lf 101717107957911) (lf 1130534358689366042) (lf 101717107957911) (lf 101717107957911)) (lf 140202699612375) (lf 3252619)) (node (node (lf 1220629) (lf 136347495776308) (lf 1220629) (lf 1220629)) (node (lf 15235326147) (lf 1130522267282505802) (lf 15235326147) (lf 15235326147)) (lf 7584129065) (lf 1026926274868150296)) (node (node (lf 990879889489035404) (lf 1144040757645852730) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1679437) (lf 107757508788232) (lf 1679437) (lf 1679437)) (lf 8121147479) (lf 9150449837458353291292)) (node (node (lf 2751782921) (lf 137999044263944) (lf 2751782921) (lf 2751782921)) (node (lf 122610110881991) (lf 972878685319921696) (lf 122610110881991) (lf 122610110881991)) (lf 3408153) (lf 954875276826345512))) (node (node (node (lf 13221666949) (lf 119852807700532) (lf 13221666949) (lf 13221666949)) (node (lf 136352328261814) (lf 1130534359360454692) (lf 136352328261814) (lf 136352328261814)) (lf 123709958095008) (lf 126450682626059)) (node (node (lf 84023517546404981246148614) (lf 8412634131997808754742) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 117111747289221) (lf 792714901499052040) (lf 117111747289221) (lf 117111747289221)) (lf 1080994217999302828) (lf 1008923970718318616)) (node (node (lf 87046200935750735069642768) (lf 8043744298613848326220) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 7449747535) (lf 7305649320498383061004) (lf 7449747535) (lf 7449747535)) (lf 16577650871) (lf 1116978477548781596)) (node (node (lf 26941055131661) (lf 1130485979237498892) (lf 26941055131661) (lf 26941055131661)) (node (lf 5973401625) (lf 1071957878195994672) (lf 5973401625) (lf 5973401625)) (lf 3211569) (lf 1035953265466703912))) (node (node (node (lf 95118293049477) (lf 981896874993221684) (lf 95118293049477) (lf 95118293049477)) (node (lf 35738356244535) (lf 138000118448170) (lf 35738356244535) (lf 35738356244535)) (lf 130307497435301) (lf 3892641816)) (node (node (lf 48929945329673) (lf 1026926274868150330) (lf 48929945329673) (lf 48929945329673)) (node (lf 126458200121538) (lf 101165807435784) (lf 126458200121538) (lf 126458200121538)) (lf 1974385) (lf 85765396955164)) (node (node (lf 15235063971) (lf 8855473099850629562452) (lf 15235063971) (lf 15235063971)) (node (lf 14430150867) (lf 7231862348601457147924) (lf 14430150867) (lf 14430150867)) (lf 69826438225983) (lf 1116987273641295912)) (node (node (lf 1564849) (lf 1130512368053829652) (lf 1564849) (lf 1564849)) (node (lf 136354476007636) (lf 891817185193279550) (lf 136354476007636) (lf 136354476007636)) (lf 3457357) (lf 963864884029063212))) (node (node (node (lf 5435957257) (lf 1026940568519524404) (lf 5435957257) (lf 5435957257)) (node (lf 4362592289) (lf 1130512370872401982) (lf 4362592289) (lf 4362592289)) (lf 1071983720075411622) (lf 126450682724376)) (node (node (lf 119857237680274) (lf 1008926169741606970) (lf 119857237680274) (lf 119857237680274)) (node (lf 565257) (lf 999890383049900040) (lf 565257) (lf 565257)) (lf 2007251) (lf 954848888547082268)) (node (node (lf 1026915284114751620) (lf 8855464099248444571744) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119311307530389) (lf 7305658333195195957270) (lf 119311307530389) (lf 119311307530389)) (lf 3211529) (lf 100059450884136)) (node (node (lf 16174686381) (lf 1130522263792844822) (lf 16174686381) (lf 16174686381)) (lf 15101305037) (lf 3318163) (lf 981879282807029804)))) (node (node (node (node (lf 106663500726404) (lf 9150611975841031946284) (lf 106663500726404) (lf 106663500726404)) (node (lf 135802102669463) (lf 1130507970812559392) (lf 135802102669463) (lf 135802102669463)) (lf 139653010940118) (lf 3219847)) (node (node (lf 46732801187861) (lf 1144050653250650164) (lf 46732801187861) (lf 46732801187861)) (node (lf 14161633475) (lf 138003608223824) (lf 14161633475) (lf 14161633475)) (lf 991345) (lf 954875276826345496)) (node (node (lf 2080595991) (lf 1117024657037197370) (lf 2080595991) (lf 2080595991)) (node (lf 130305886871749) (lf 972886377069330440) (lf 130305886871749) (lf 130305886871749)) (lf 7986798679) (lf 8855392004271011168284)) (node (node (lf 3288670217) (lf 138000118136840) (lf 3288670217) (lf 3288670217)) (node (lf 122609976533143) (lf 6494001601647080685604) (lf 122609976533143) (lf 122609976533143)) (lf 3326235) (lf 1026937269984591912))) (node (node (node (lf 188423) (lf 7114014772) (lf 188423) (lf 188423)) (node (lf 34638576050203) (lf 1130507971215212582) (lf 34638576050203) (lf 34638576050203)) (lf 7181475939) (lf 1144034160575987719)) (node (node (lf 12215050386) (lf 8855419040162426601526) (lf 12215050386) (lf 12215050386)) (node (lf 954875284410613892) (lf 81369229328392) (lf 954875284410613892) (lf 954875284410613892)) (lf 62129856929871) (lf 1080983764853276696)) (node (node (lf 12886220956) (lf 8486484170782192386124) (lf 12886220956) (lf 12886220956)) (node (lf 6375989319) (lf 1071957875780075532) (lf 6375989319) (lf 6375989319)) (lf 136905708437720) (lf 9372062967922403770396)) (node (node (lf 95119232770189) (lf 1130500272888872972) (lf 95119232770189) (lf 95119232770189)) (node (lf 8120901717) (lf 909834889216999492) (lf 8120901717) (lf 8120901717)) (lf 3506485) (lf 1144039658134208552))) (node (node (node (lf 94568470126724) (lf 1008922871206674484) (lf 94568470126724) (lf 94568470126724)) (node (lf 69823216705567) (lf 138001058758704) (lf 69823216705567) (lf 69823216705567)) (lf 9003074083391570215076) (lf 7113867288)) (node (node (lf 1269787) (lf 1116998268757737530) (lf 1269787) (lf 1269787)) (node (lf 4765294601) (lf 747687700647411720) (lf 4765294601) (lf 4765294601)) (lf 16175186156) (lf 85769020833820)) (node (node (lf 15235113123) (lf 9150593984532266614870) (lf 15235113123) (lf 15235113123)) (node (lf 14698602707) (lf 891813891221798932) (lf 14698602707) (lf 14698602707)) (lf 1148555360443678942) (lf 105557411659816)) (node (node (lf 1958059) (lf 1130534358286712852) (lf 1958059) (lf 1958059)) (node (lf 1558297154224275482) (lf 8191246189211708604484) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3424597) (lf 1035922479140732972))) (node (node (node (lf 1543675923) (lf 1144034160575987764) (lf 1543675923) (lf 1543675923)) (node (lf 106115691323553) (lf 1130525565012131902) (lf 106115691323553) (lf 106115691323553)) (lf 7584145509) (lf 105557411708952)) (node (node (lf 18143888236557) (lf 1080983764853276730) (lf 18143888236557) (lf 18143888236557)) (node (lf 729097) (lf 107764488110088) (lf 729097) (lf 729097)) (lf 2023635) (lf 1035913683047710748)) (node (node (lf 10846928731713944436742) (lf 9150621013826612281444) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 119311307415701) (lf 972878684648833046) (lf 119311307415701) (lf 119311307415701)) (lf 3244301) (lf 105557411708968)) (node (node (lf 3691421747) (lf 1130493676758532122) (lf 3691421747) (lf 3691421747)) (lf 14832738461) (lf 3440993) (lf 1080958476085575724))))) (node (node (node (node (node (lf 286725) (lf 8855355984270085161004) (lf 286725) (lf 286725)) (node (lf 1387137825643986964) (lf 1130507970409906202) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 69825364451415) (lf 3506533)) (node (node (lf 12013707411) (lf 125351439925300) (lf 12013707411) (lf 12013707411)) (node (lf 106115624206496) (lf 1130525565414785092) (lf 106115624206496) (lf 106115624206496)) (lf 925799) (lf 123151745237016)) (node (node (lf 86322065875085) (lf 123152416636986) (lf 86322065875085) (lf 86322065875085)) (node (lf 58829979607107) (lf 122058139484168) (lf 58829979607107) (lf 58829979607107)) (lf 1859795) (lf 981870486714007580)) (node (node (lf 15503646887) (lf 9372063008604333998182) (lf 15503646887) (lf 15503646887)) (node (lf 1761367) (lf 882806692369694746) (lf 1761367) (lf 1761367)) (lf 3293455) (lf 125351036928040))) (node (node (node (lf 4630585349) (lf 981884780365135924) (lf 4630585349) (lf 4630585349)) (node (lf 9076653869361651826838) (lf 1130534359092019232) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1585320401457315872) (lf 3441023)) (node (node (lf 116558702747794) (lf 1080963973643714614) (lf 116558702747794) (lf 116558702747794)) (node (lf 6778626117) (lf 738667307118723080) (lf 6778626117) (lf 6778626117)) (lf 1630363545429098570) (lf 1117004865827602456)) (node (node (lf 6375858207) (lf 8855446067257749012544) (lf 6375858207) (lf 6375858207)) (node (lf 1062962225558880396) (lf 666609716033650700) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16712130775) (lf 8412724189696705167388)) (node (node (lf 10994736873683535806474) (lf 138001997414408) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 53332287348821) (lf 7305676355290286866468) (lf 53332287348821) (lf 53332287348821)) (lf 3227943) (lf 1035947767908483112))) (node (node (node (lf 221195) (lf 981890277923356724) (lf 221195) (lf 221195)) (node (lf 532533) (lf 1130522264866586662) (lf 532533) (lf 532533)) (lf 15504007363) (lf 864776894657298456)) (node (node (lf 18143619768341) (lf 1144014369366818870) (lf 18143619768341) (lf 18143619768341)) (node (lf 6912925767) (lf 891795194289242120) (lf 6912925767) (lf 6912925767)) (lf 69826438291535) (lf 1144039658134208536)) (node (node (lf 1335331) (lf 9150548947436481200212) (lf 1335331) (lf 1335331)) (node (lf 7583965261) (lf 693635711844433940) (lf 7583965261) (lf 7583965261)) (lf 2056411) (lf 963864884028997672)) (node (node (lf 792728653582860428) (lf 1130488178797658132) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123709622509781) (lf 1071965575314260038) (lf 123709622509781) (lf 123709622509781)) (lf 3522871) (lf 139646433312808))) (node (node (node (lf 253963) (lf 981902372551442484) (lf 253963) (lf 253963)) (node (lf 12953575607) (lf 138000521101360) (lf 12953575607) (lf 12953575607)) (lf 65427854647335) (lf 981879282806915096)) (node (node (lf 85232590831888008332066826) (lf 116555346772026) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5973270537) (lf 891802890870751240) (lf 5973270537) (lf 5973270537)) (lf 811091) (lf 7822194192156302082076)) (node (node (lf 55528894341157) (lf 8855464095949909688410) (lf 55528894341157) (lf 55528894341157)) (node (lf 8043744303020015894674) (lf 972858889278717972) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3195139) (lf 123151745187880)) (node (node (lf 1450033) (lf 1130496975025029142) (lf 1450033) (lf 1450033)) (node (lf 9224362949183415074970) (lf 999907975236288582) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3408215) (lf 8043600165833586163756)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8412679162496524402732) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11437512784544503578646) (lf 137999044706330) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 105785658223678075989245982) (lf 3482023)) (node (node (lf 14161207443) (lf 1080990361923141684) (lf 14161207443) (lf 14161207443)) (node (lf 13356277955) (lf 1130525565549002822) (lf 13356277955) (lf 13356277955)) (lf 843817) (lf 131948912001048)) (node (node (lf 990879889489084564) (lf 126450951569466) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14631403723) (lf 104458973855752) (lf 14631403723) (lf 14631403723)) (lf 2040053) (lf 7822284264148849655836)) (node (node (lf 2751782949) (lf 137998104625160) (lf 2751782949) (lf 2751782949)) (node (lf 103367511405016791359471638) (lf 7231862355198526914592) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3227927) (lf 136347495383080))) (node (node (node (lf 11074117765) (lf 1116992771199516724) (lf 11074117765) (lf 11074117765)) (node (lf 136352328261814) (lf 134702523777060) (lf 136352328261814) (lf 136352328261814)) (lf 123709890961569) (lf 85769020735495)) (node (node (lf 47832447000599) (lf 864791191127326774) (lf 47832447000599) (lf 47832447000599)) (node (lf 125907840311491) (lf 675621309442588680) (lf 125907840311491) (lf 125907840311491)) (lf 15906676941) (lf 1080980466318344216)) (node (node (lf 53330676293661) (lf 9372062987713613070400) (lf 53330676293661) (lf 53330676293661)) (node (lf 5436465227) (lf 693631313797922828) (lf 5436465227) (lf 5436465227)) (lf 17114783927) (lf 8855464061865049227292)) (node (node (lf 1417261) (lf 138003608223752) (lf 1417261) (lf 1417261)) (node (lf 66526963769431) (lf 882796791798988838) (lf 66526963769431) (lf 66526963769431)) (lf 3195179) (lf 1026943867054456872))) (node (node (node (lf 80999653353768227677749252) (lf 1080969471201902644) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 434205) (lf 1130507971483648042) (lf 434205) (lf 434205)) (lf 130307497681093) (lf 1116978477548142616)) (node (node (lf 48929945346057) (lf 963875879145439290) (lf 48929945346057) (lf 48929945346057)) (node (lf 15436669122) (lf 84667764260872) (lf 15436669122) (lf 15436669122)) (lf 17114734831) (lf 139646433312792)) (node (node (lf 11208532131) (lf 9150593983432754987092) (lf 11208532131) (lf 11208532131)) (node (lf 5839167571) (lf 6125057704176870785044) (lf 5839167571) (lf 5839167571)) (lf 1941725) (lf 1035922479140667432)) (node (node (lf 1062946280693858444) (lf 1130496974890811412) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 123159866687700) (lf 999917876880851032) (lf 123159866687700) (lf 123159866687700)) (lf 3227975) (lf 864785690750517292))) (node (node (node (lf 3288473613) (lf 1080981565829988404) (lf 3288473613) (lf 3288473613)) (node (lf 139650863194294) (lf 138001461477438) (lf 139650863194294) (lf 139650863194294)) (lf 135805189808295) (lf 3892740120)) (node (node (lf 10470252690) (lf 1035945568885194810) (lf 10470252690) (lf 10470252690)) (node (lf 5436383241) (lf 101166210138120) (lf 5436383241) (lf 5436383241)) (lf 2023669) (lf 8855211860285916020764)) (node (node (lf 125355869642914) (lf 1080983764853407834) (lf 125355869642914) (lf 125355869642914)) (node (lf 1531270608053633044) (lf 6272631657866327261206) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3318163) (lf 131948911951912)) (node (node (lf 11216124835161333661712) (lf 1130512368188047382) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 14832853197) (lf 3440987) (lf 918828887084318764)))) (node (node (node (node (lf 1335443) (lf 8855419034664868462636) (lf 1335443) (lf 1335443)) (node (lf 105015777091751) (lf 1130494776672829472) (lf 105015777091751) (lf 105015777091751)) (lf 123160269373654) (lf 3424633)) (node (node (lf 29139004497941) (lf 139646433312820) (lf 29139004497941) (lf 29139004497941)) (node (lf 13624729795) (lf 1130525565817438282) (lf 13624729795) (lf 13624729795)) (lf 991333) (lf 105560230330392)) (node (node (lf 2214846491) (lf 131948912394298) (lf 2214846491) (lf 2214846491)) (node (lf 44535388921869) (lf 972885277557686280) (lf 44535388921869) (lf 44535388921869)) (lf 8523800679) (lf 9150503880653881835548)) (node (node (lf 26940786647049) (lf 137999446966280) (lf 26940786647049) (lf 26940786647049)) (node (lf 122610110881943) (lf 1071957877122252832) (lf 122610110881943) (lf 122610110881943)) (lf 3424537) (lf 981896874993221672))) (node (node (node (lf 13221798021) (lf 123151745237044) (lf 13221798021) (lf 13221798021)) (node (lf 16644571321) (lf 1130496976098770982) (lf 16644571321) (lf 16644571321)) (lf 123709958062240) (lf 126450682724363)) (node (node (lf 84023517546408279848181766) (lf 8265123229802647207990) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 125907840311429) (lf 101165002031112) (lf 125907840311429) (lf 125907840311429)) (lf 1957999) (lf 1117010363385823256)) (node (node (lf 87046201075363972919820304) (lf 8412679180088710447180) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5302214727) (lf 7305676342096147333132) (lf 5302214727) (lf 5302214727)) (lf 2039929) (lf 1144000075715657756)) (node (node (lf 24741897609229) (lf 1130493675819008012) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526426882073) (lf 882802289357127728) (lf 66526426882073) (lf 66526426882073)) (lf 3260721) (lf 125351439925288))) (node (node (node (lf 112710479093893) (lf 1026932871938015284) (lf 112710479093893) (lf 112710479093893)) (node (lf 69823350956091) (lf 1130522265135022122) (lf 69823350956091) (lf 69823350956091)) (lf 1099008066820260036) (lf 116553870016536)) (node (node (lf 10330573015638421454868) (lf 1035933474257109050) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 5436399685) (lf 882793492458504200) (lf 5436399685) (lf 5436399685)) (lf 7584210993) (lf 85765799608348)) (node (node (lf 12013854883) (lf 8265123247394833252438) (lf 12013854883) (lf 12013854883)) (node (lf 14698586323) (lf 6494001592850987663380) (lf 14698586323) (lf 14698586323)) (lf 1720444884563640414) (lf 1144008871808172072)) (node (node (lf 1958065) (lf 1130514567077117972) (lf 1958065) (lf 1958065)) (node (lf 1794139) (lf 972881979022901310) (lf 1794139) (lf 1794139)) (lf 3178833) (lf 981879282806980652))) (node (node (node (lf 3288604689) (lf 119853881704500) (lf 3288604689) (lf 3288604689)) (node (lf 35738356162593) (lf 1130514569895690302) (lf 35738356162593) (lf 35738356162593)) (lf 1108012517094375590) (lf 7113965592)) (node (node (lf 14631002258) (lf 1026940568519524410) (lf 14631002258) (lf 14631002258)) (node (lf 729169) (lf 792726996127137800) (lf 729169) (lf 729169)) (lf 2007219) (lf 963856087936040988)) (node (node (lf 125355869642884) (lf 9371981940512506298464) (lf 125355869642884) (lf 125355869642884)) (node (lf 117112149942421) (lf 6494019608349008805910) (lf 117112149942421) (lf 117112149942421)) (lf 3293449) (lf 981884780365135912)) (node (node (lf 16174817457) (lf 1130525562327777302) (lf 16174817457) (lf 16174817457)) (lf 15101304989) (lf 3342687) (lf 1008900880973905964)))) (node (node (node (node (lf 1089541) (lf 9150620983040286703660) (lf 1089541) (lf 1089541)) (node (lf 7010591510958326464662) (lf 1130512368859136032) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 139652943790294) (lf 3416479)) (node (node (lf 83417800140907063963435012) (lf 981884780365168694) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15235375299) (lf 138004682096720) (lf 15235375299) (lf 15235375299)) (lf 8121098281) (lf 981896874993221656)) (node (node (lf 4228112411) (lf 1144046255204073530) (lf 4228112411) (lf 4228112411)) (node (lf 112713566560397) (lf 999907975236206600) (lf 112713566560397) (lf 112713566560397)) (lf 7986798647) (lf 9150548916650155622428)) (node (node (lf 1400875) (lf 138000520839176) (lf 1400875) (lf 1400875)) (node (lf 9076798002144061571222) (lf 828753601907441700) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3178785) (lf 981902372551442472))) (node (node (node (lf 319495) (lf 131948912001076) (lf 319495) (lf 319495)) (node (lf 532539) (lf 1130511269750145062) (lf 532539) (lf 532539)) (lf 7181492323) (lf 85764591550488)) (node (node (lf 14362534034) (lf 9371927874227233570870) (lf 14362534034) (lf 14362534034)) (node (lf 1026932878448541828) (lf 738672804676943880) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 69826572574823) (lf 1117012562409111576)) (node (node (lf 15033704604) (lf 9150593979034708475980) (lf 15033704604) (lf 15033704604)) (node (lf 7449731143) (lf 6051207677487115059220) (lf 7449731143) (lf 7449731143)) (lf 136905708437688) (lf 94561490010152)) (node (node (lf 97318390243469) (lf 1130507969470382092) (lf 97318390243469) (lf 97318390243469)) (node (lf 5973385241) (lf 107764488208452) (lf 5973385241) (lf 5973385241)) (lf 3522869) (lf 126450951569448))) (node (node (node (lf 112160656171140) (lf 1026937269984591924) (lf 112160656171140) (lf 112160656171140)) (node (lf 11732417495893935570974) (lf 1130507971886301232) (lf 11732417495893935570974) (lf 11732417495893935570974)) (lf 1099008066820014244) (lf 139646432772120)) (node (node (lf 32437673631771) (lf 981896874993221690) (lf 32437673631771) (lf 32437673631771)) (node (lf 5973352519) (lf 765702099425329160) (lf 5973352519) (lf 5973352519)) (lf 132507124990128) (lf 1116978477548240924)) (node (node (lf 1351717) (lf 8855464093750886432854) (lf 1351717) (lf 1351717)) (node (lf 14430134467) (lf 101165002522644) (lf 14430134467) (lf 14430134467)) (lf 1148555360443678910) (lf 112155286732840)) (node (node (lf 1564839) (lf 1130488178931875862) (lf 1564839) (lf 1564839)) (node (lf 122610245066907) (lf 909834882237677636) (lf 122610245066907) (lf 122610245066907)) (lf 3473749) (lf 94565113954348))) (node (node (node (lf 1812111379) (lf 1026943867054456884) (lf 1812111379) (lf 1812111379)) (node (lf 106115288670369) (lf 1130534361105285182) (lf 106115288670369) (lf 106115288670369)) (lf 8121016421) (lf 112155286781976)) (node (node (lf 15944730714125) (lf 1117012562409111610) (lf 15944730714125) (lf 15944730714125)) (node (lf 12101460473105837752328) (lf 108863999754248) (lf 12101460473105837752328) (lf 12101460473105837752328)) (lf 2023603) (lf 85769020932124)) (node (node (lf 10847144904496058220550) (lf 9150666049822886068324) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 9003002018649834406084) (lf 1071957876451164182) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3162383) (lf 112155286781992)) (node (node (lf 3959873587) (lf 1130494776270176282) (lf 3959873587) (lf 3959873587)) (lf 1826911) (lf 3490145) (lf 1116987273641410604))))) (node (node (node (node (node (lf 286739) (lf 8412670155297269645356) (lf 286739) (lf 286739)) (node (lf 1499191) (lf 1130511268944838682) (lf 1499191) (lf 1499191)) (lf 69825364451359) (lf 3391851)) (node (node (lf 14161191059) (lf 1080989262411497524) (lf 14161191059) (lf 14161191059)) (node (lf 106115221553312) (lf 1130534361507938372) (lf 106115221553312) (lf 106115221553312)) (lf 7584145449) (lf 125351036928024)) (node (node (lf 88521223348365) (lf 1080987063388209210) (lf 88521223348365) (lf 88521223348365)) (node (lf 120410282221763) (lf 130854232637448) (lf 120410282221763) (lf 120410282221763)) (lf 1859763) (lf 85769020981276)) (node (node (lf 126456052375714) (lf 1117024657037197418) (lf 126456052375714) (lf 126456052375714)) (node (lf 52232641372183) (lf 101165405175834) (lf 52232641372183) (lf 52232641372183)) (lf 3227925) (lf 126450682773544))) (node (node (node (lf 1409392645) (lf 1026920777309929524) (lf 1409392645) (lf 1409392645)) (node (lf 9076653868811560468630) (lf 1130494776941264932) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1585320401054597152) (lf 3506559)) (node (node (lf 116558232961156) (lf 1116992771199549494) (lf 116558232961156) (lf 116558232961156)) (node (lf 6778691653) (lf 747674506507681800) (lf 6778691653) (lf 6778691653)) (lf 16175177957) (lf 981901273039798296)) (node (node (lf 1318945) (lf 9150593972437638709312) (lf 1318945) (lf 1318945)) (node (lf 1062970472097464460) (lf 6051207673089068548108) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 16712130743) (lf 8855446047466539712540)) (node (node (lf 10994736881380184383498) (lf 138002265882632) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 5973401685) (lf 7305703376888051138596) (lf 5973401685) (lf 5973401685)) (lf 3260711) (lf 119853881704488))) (node (node (node (lf 352267) (lf 1008911876090232884) (lf 352267) (lf 352267)) (node (lf 532525) (lf 1130525563401519142) (lf 532525) (lf 532525)) (lf 15504007331) (lf 1026906483658555416)) (node (node (lf 13745439023113) (lf 9372026953419035902006) (lf 13745439023113) (lf 13745439023113)) (node (lf 98531217821735768159698950) (lf 82468740972552) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 13503584177088541573198) (lf 126450951569432)) (node (node (lf 2617548835) (lf 8412697198885266473044) (lf 2617548835) (lf 2617548835)) (node (lf 62128917192781) (lf 828750302298767380) (lf 62128917192781) (lf 62128917192781)) (lf 2056429) (lf 981879282806915112)) (node (node (lf 1062946280693907620) (lf 1130491477332590612) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 136903762043093) (lf 111063023091786) (lf 136903762043093) (lf 136903762043093)) (lf 3277119) (lf 1117024657037197352))) (node (node (node (lf 253959) (lf 1026938369496236084) (lf 253959) (lf 253959)) (node (lf 140200686117047) (lf 1130522265537675312) (lf 140200686117047) (lf 140200686117047)) (lf 131407143526599) (lf 1026915279751708696)) (node (node (lf 85232590957989897477251082) (lf 1080980466318344250) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 581641) (lf 90165322481672) (lf 581641) (lf 581641)) (lf 811059) (lf 7895981168451274506268)) (node (node (lf 125905692565667) (lf 1035947768177016922) (lf 125905692565667) (lf 125905692565667)) (node (lf 1744981) (lf 828750302432985110) (lf 1744981) (lf 1744981)) (lf 3219847) (lf 125351036878888)) (node (node (lf 62126769446953) (lf 1130500273559961622) (lf 62126769446953) (lf 62126769446953)) (lf 9224371956382669815962) (lf 3424599) (lf 8412535047308448284716)))) (node (node (node (node (lf 1204357) (lf 9150548925446248644652) (lf 1204357) (lf 1204357)) (node (lf 105015777091763) (lf 1130522264061280282) (lf 105015777091763) (lf 105015777091763)) (lf 140202833862875) (lf 3359091)) (node (node (lf 12013756563) (lf 1117019159478976564) (lf 12013756563) (lf 12013756563)) (node (lf 13624713411) (lf 1130534361642156102) (lf 13624713411) (lf 13624713411)) (lf 8121098341) (lf 136347495383064)) (node (node (lf 990879889489084556) (lf 1080990361923141690) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 119860459299010) (lf 891820483057057800) (lf 119860459299010) (lf 119860459299010)) (lf 2007269) (lf 8412580074508629049372)) (node (node (lf 26940786663433) (lf 137998641561608) (lf 26940786663433) (lf 26940786663433)) (node (lf 119311441748167) (lf 882806692772347936) (lf 119311441748167) (lf 119311441748167)) (lf 3277079) (lf 139646432919592))) (node (node (node (lf 13221601413) (lf 105557411708980) (lf 13221601413) (lf 13221601413)) (node (lf 136352328261814) (lf 138001058660388) (lf 136352328261814) (lf 136352328261814)) (lf 123709958095064) (lf 94560953106439)) (node (node (lf 84022336846697872777953286) (lf 9150449851752004452406) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 125908377182403) (lf 738671705165299720) (lf 125908377182403) (lf 125908377182403)) (lf 15906676909) (lf 1117009263874179096)) (node (node (lf 53330676293657) (lf 8043735291414593568844) (lf 53330676293657) (lf 53330676293657)) (node (lf 5436465223) (lf 720652911562194956) (lf 5436465223) (lf 5436465223)) (lf 16577781975) (lf 8855473069064303984668)) (node (node (lf 26941055131685) (lf 138004682096648) (lf 26941055131685) (lf 26941055131685)) (node (lf 53332287348761) (lf 7305703380186586021930) (lf 53332287348761) (lf 53332287348761)) (lf 3260715) (lf 1035951066443415592))) (node (node (node (lf 81000833945388945089052676) (lf 1116998268757737524) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 368669) (lf 1130512369530224682) (lf 368669) (lf 368669)) (lf 130307497681061) (lf 94560953106456)) (node (node (lf 18143619751945) (lf 981890277923356730) (lf 18143619751945) (lf 18143619751945)) (node (lf 126458200121538) (lf 738678302235164680) (lf 126458200121538) (lf 126458200121538)) (lf 17114718439) (lf 1117024657037197336)) (node (node (lf 11476967587) (lf 8855464092651374805076) (lf 11476967587) (lf 11476967587)) (node (lf 6107603027) (lf 6272631656766815633428) (lf 6107603027) (lf 6107603027)) (lf 137455329968348) (lf 94565113888808)) (node (node (lf 1450155) (lf 1130500273425743892) (lf 1450155) (lf 1450155)) (node (lf 1117015867454570708) (lf 1071978769453793374) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3293511) (lf 918828887084269612))) (node (node (node (lf 2214731785) (lf 1117010363385823284) (lf 2214731785) (lf 2214731785)) (node (lf 1581121) (lf 138004682702958) (lf 1581121) (lf 1581121)) (lf 1108016365720846534) (lf 105557411659800)) (node (node (lf 119857237680274) (lf 117654858416186) (lf 119857237680274) (lf 119857237680274)) (node (lf 729157) (lf 891803990382395400) (lf 729157) (lf 729157)) (lf 2056437) (lf 9150359765465805717532)) (node (node (lf 1026915284114751620) (lf 1144034160576118874) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1531272257522401300) (lf 6493992586751244533782) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3449251) (lf 136347495333928)) (node (node (lf 11216124835161333628944) (lf 1130514567211335702) (lf 11216124835161333628944) (lf 11216124835161333628944)) (lf 14832853149) (lf 3473755) (lf 954857684640153644)))) (node (node (node (node (lf 1597587) (lf 8412724198492798189612) (lf 1597587) (lf 1597587)) (node (lf 105015777091735) (lf 1130496975696117792) (lf 105015777091735) (lf 105015777091735)) (lf 1144037465621479638) (lf 3449251)) (node (node (lf 46731190542357) (lf 1117024657037197364) (lf 46731190542357) (lf 46731190542357)) (node (lf 14161600707) (lf 1130534361910591562) (lf 14161600707) (lf 14161600707)) (lf 8120999977) (lf 1080969471201902616)) (node (node (lf 2214846487) (lf 136347495776314) (lf 2214846487) (lf 2214846487)) (node (lf 1495239061920104516) (lf 999906875724562440) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 8523800663) (lf 8412670146501176623132)) (node (node (lf 3288670245) (lf 137999715434504) (lf 3288670245) (lf 3288670245)) (node (lf 135804250415303) (lf 882793493264105504) (lf 135804250415303) (lf 135804250415303)) (lf 3522841) (lf 1026932871938015272))) (node (node (node (lf 882795696851353733) (lf 125351036928052) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 4228341803) (lf 1130500274633703462) (lf 4228341803) (lf 4228341803)) (lf 123709823844512) (lf 126450682773515)) (node (node (lf 84023517546408279781031942) (lf 8412697182392592056374) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 125908377182341) (lf 882786895388639240) (lf 125908377182341) (lf 125908377182341)) (lf 62129856929895) (lf 1026940568519524376)) (node (node (lf 87046201075363972919787536) (lf 8265123241897275113548) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 6375989323) (lf 7305703363693911605260) (lf 6375989323) (lf 6375989323)) (lf 206716307161176) (lf 9150666010240467468316)) (node (node (lf 26941055082509) (lf 1130494775330652172) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510288981) (lf 972881985465417790) (lf 6510288981) (lf 6510288981)) (lf 3309873) (lf 1080989262411497512))) (node (node (node (lf 112711552835717) (lf 1080976068271767604) (lf 112711552835717) (lf 112711552835717)) (node (lf 69823350956087) (lf 1130525563669954602) (lf 69823350956087) (lf 69823350956087)) (lf 1099008066820260004) (lf 119852807553048)) (node (node (lf 10330573011789929414664) (lf 105560230330426) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 5973270597) (lf 891800691847462920) (lf 5973270597) (lf 5973270597)) (lf 62129856716849) (lf 954848888546983964)) (node (node (lf 15235080355) (lf 8412697199984778100822) (lf 15235080355) (lf 15235080355)) (node (lf 14295916739) (lf 6494019607249497178132) (lf 14295916739) (lf 14295916739)) (lf 1720444884563509310) (lf 100059182432296)) (node (node (lf 1400999) (lf 137998642053140) (lf 1400999) (lf 1400999)) (node (lf 52232909840411) (lf 891820483728162884) (lf 52232909840411) (lf 52232909840411)) (lf 3375445) (lf 1008900880973856812))) (node (node (node (lf 5436219409) (lf 1080983764853276724) (lf 5436219409) (lf 5436219409)) (node (lf 106115691389105) (lf 138001460625470) (lf 106115691389105) (lf 106115691389105)) (lf 1108016365720617126) (lf 131948911951896)) (node (node (lf 1286173) (lf 1035947767908483130) (lf 1286173) (lf 1286173)) (node (lf 5973352457) (lf 101166881308680) (lf 5973352457) (lf 5973352457)) (lf 2056439) (lf 981870486713958428)) (node (node (lf 1368103) (lf 9150666047623862812768) (lf 1368103) (lf 1368103)) (node (lf 121510599237829) (lf 882806692101259286) (lf 121510599237829) (lf 121510599237829)) (lf 3178765) (lf 1026920777309929512)) (node (node (lf 132504104607917) (lf 1130534358420930582) (lf 132504104607917) (lf 132504104607917)) (lf 14832804045) (lf 3375457) (lf 1026915279751823404)))) (node (node (node (node (lf 872488965) (lf 1080958476085968940) (lf 872488965) (lf 872488965)) (node (lf 9076653869361651925158) (lf 1130514567882424352) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1843297) (lf 3359103)) (node (node (lf 117108525670547) (lf 1008906378532044854) (lf 117108525670547) (lf 117108525670547)) (node (lf 8338874188302428700867) (lf 1130534362850115672) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 925737) (lf 1008918473160097816)) (node (node (lf 6375596059) (lf 1144050653250650170) (lf 6375596059) (lf 6375596059)) (node (lf 130305886822541) (lf 111056043720712) (lf 130305886822541) (lf 130305886822541)) (lf 7986667575) (lf 981870487788011548)) (node (node (lf 58827831877675) (lf 16845832200) (lf 58827831877675) (lf 58827831877675)) (node (lf 9076770979996205891734) (lf 7305658340891777351716) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3244321) (lf 1026938369496236072))) (node (node (node (lf 22541666230281) (lf 136347495383092) (lf 22541666230281) (lf 22541666230281)) (node (lf 483381) (lf 1130512369261789222) (lf 483381) (lf 483381)) (lf 15504023779) (lf 774704900767711256)) (node (node (lf 117659959222418) (lf 8486529194683838267446) (lf 117659959222418) (lf 117659959222418)) (node (lf 1026937276495052932) (lf 747680004065902600) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 69826438324327) (lf 1026943867054456856)) (node (node (lf 123158188531868) (lf 9150611993433217990732) (lf 123158188531868) (lf 123158188531868)) (node (lf 7449862223) (lf 828744804740546580) (lf 7449862223) (lf 7449862223)) (lf 1121531563521802424) (lf 819749693805658152)) (node (node (lf 130304007577765) (lf 137998105182220) (lf 130304007577765) (lf 130304007577765)) (node (lf 8120967257) (lf 999906881764573252) (lf 8120967257) (lf 8120967257)) (lf 3359031) (lf 1080990361923141672))) (node (node (node (lf 112161729912964) (lf 1035944469373550644) (lf 112161729912964) (lf 112161729912964)) (node (lf 11732696719620923932702) (lf 1130511270421233712) (lf 11732696719620923932702) (lf 11732696719620923932702)) (lf 1892455) (lf 94561490010136)) (node (node (lf 50031738724379) (lf 1080976068271767610) (lf 50031738724379) (lf 50031738724379)) (node (lf 663623) (lf 792723697592205320) (lf 663623) (lf 663623)) (lf 132507124990128) (lf 1144000075715117084)) (node (node (lf 29140078370853) (lf 9371981935014948159574) (lf 29140078370853) (lf 29140078370853)) (node (lf 14430134419) (lf 972878684514615316) (lf 14430134419) (lf 14430134419)) (lf 1148555360443547838) (lf 116553870114856)) (node (node (lf 1958055) (lf 1130491477466808342) (lf 1958055) (lf 1958055)) (node (lf 9224371956933029675210) (lf 972885277557784644) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3490133) (lf 1080958476085526572))) (node (node (node (lf 1812127763) (lf 123152416636980) (lf 1812127763) (lf 1812127763)) (node (lf 869299194036617376) (lf 1130512371275055172) (lf 869299194036617376) (lf 869299194036617376)) (lf 843877) (lf 116553870163992)) (node (node (lf 18143888187405) (lf 1144034160575987770) (lf 18143888187405) (lf 18143888187405)) (node (lf 1663051) (lf 111063023042568) (lf 1663051) (lf 1663051)) (lf 2056419) (lf 1080949679992504348)) (node (node (lf 10847144912192706764806) (lf 1117019159479009382) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 9003002018649834406036) (lf 882787995705966614) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3211535) (lf 116553870164008)) (node (node (lf 12282388643) (lf 1130496975293464602) (lf 12282388643) (lf 12282388643)) (lf 53332690034775) (lf 3514795) (lf 9150449846254446313516))))) (node (node (node (node (node (lf 548883) (lf 8855392013067104190508) (lf 548883) (lf 548883)) (node (lf 34638307581975) (lf 1130512368456482842) (lf 34638307581975) (lf 34638307581975)) (lf 105785658228184424664121374) (lf 3285391)) (node (node (lf 10403111059) (lf 1117018059967332404) (lf 10403111059) (lf 10403111059)) (node (lf 1597507) (lf 1130514570432561222) (lf 1597507) (lf 1597507)) (lf 991335) (lf 126450682773528)) (node (node (lf 121506840682637) (lf 1117015860944044090) (lf 121506840682637) (lf 121506840682637)) (node (lf 119860459299010) (lf 882809985133166600) (lf 119860459299010) (lf 119860459299010)) (lf 1728691) (lf 1080949679992553500)) (node (node (lf 26940786663461) (lf 1144050653250650218) (lf 26940786663461) (lf 26940786663461)) (node (lf 103367511432038939215151174) (lf 882790194729222170) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3162391) (lf 7114014760))) (node (node (node (lf 4630814725) (lf 100062672109620) (lf 4630814725) (lf 4630814725)) (node (lf 136902151184567) (lf 1130496975964553252) (lf 136902151184567) (lf 136902151184567)) (lf 123710025212121) (lf 3539327)) (node (node (lf 116558702747780) (lf 1144014369366425654) (lf 116558702747780) (lf 116558702747780)) (node (lf 55531042086981) (lf 765688905285599240) (lf 55531042086981) (lf 55531042086981)) (lf 16175177933) (lf 1026937269984591896)) (node (node (lf 35736342732825) (lf 9371981922920320254016) (lf 35736342732825) (lf 35736342732825)) (node (lf 8707854107422429315212) (lf 6272568601973985820684) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 17114783975) (lf 9150593952646429409308)) (node (node (lf 10994736881380117200906) (lf 16844980232) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 48934106603545) (lf 828759099599880230) (lf 48934106603545) (lf 48934106603545)) (lf 3309863) (lf 1080983764853276712))) (node (node (node (lf 614411) (lf 1026926274868150324) (lf 614411) (lf 614411)) (node (lf 532509) (lf 1130534359494672422) (lf 532509) (lf 532509)) (lf 1035953273856082082) (lf 1035913683047514136)) (node (node (lf 48929945346069) (lf 9372062982216054931510) (lf 48929945346069) (lf 48929945346069)) (node (lf 127008023044291) (lf 101165404733448) (lf 127008023044291) (lf 127008023044291)) (lf 140203907735783) (lf 1080990361923141656)) (node (node (lf 2885984291) (lf 8486484175180238897236) (lf 2885984291) (lf 2885984291)) (node (lf 7584096337) (lf 7231844334202947633172) (lf 7584096337) (lf 7584096337)) (lf 2056413) (lf 1008900880973791272)) (node (node (lf 1062946280693907596) (lf 1130493676355878932) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 136904298930391) (lf 118759604551760) (lf 136904298930391) (lf 136904298930391)) (lf 3350935) (lf 819749693805723692))) (node (node (node (lf 9961593097067841011718) (lf 1035945568885194804) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 17114341567) (lf 1130525564072607792) (lf 17114341567) (lf 17114341567)) (lf 127008828350631) (lf 1080958476085461016)) (node (node (lf 85232590957989897410068490) (lf 1117009263874179130) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5973352517) (lf 999889283538255880) (lf 5973352517) (lf 5973352517)) (lf 679987) (lf 8043555121041219354652)) (node (node (lf 125905692565637) (lf 8855473103149164445786) (lf 125905692565637) (lf 125905692565637)) (node (lf 1531272257522516036) (lf 7231844335302459260950) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3252619) (lf 126450682724392)) (node (node (lf 11215908654132547092496) (lf 138001058545686) (lf 11215908654132547092496) (lf 11215908654132547092496)) (lf 15101305051) (lf 3490135) (lf 9371765739143089799212)))) (node (node (node (node (lf 1335429) (lf 8265123224305089069100) (lf 1335429) (lf 1335429)) (node (lf 101717107957927) (lf 1130525562596212762) (lf 101717107957927) (lf 101717107957927)) (lf 140202833862871) (lf 3506547)) (node (node (lf 14161240211) (lf 131948912394292) (lf 14161240211) (lf 14161240211)) (node (lf 14161584323) (lf 138002265931850) (lf 14161584323) (lf 14161584323)) (lf 925797) (lf 139646432919576)) (node (node (lf 990878240020267148) (lf 1117019159478976570) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14631395522) (lf 909834881834975240) (lf 14631395522) (lf 14631395522)) (lf 2007253) (lf 8855301932278463594524)) (node (node (lf 3288670247) (lf 137998775795720) (lf 3288670247) (lf 3288670247)) (node (lf 119311441748119) (lf 101165807829024) (lf 119311441748119) (lf 119311441748119)) (lf 3293463) (lf 1026926274868150312))) (node (node (node (lf 11074183301) (lf 116553870164020) (lf 11074183301) (lf 11074183301)) (node (lf 16644513974) (lf 1130507971080994852) (lf 16644513974) (lf 16644513974)) (lf 1013431976714764448) (lf 94560953106443)) (node (node (lf 84023517438318590189256710) (lf 8043699250522946633782) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 125908377247941) (lf 747678904554258440) (lf 125908377247941) (lf 125908377247941)) (lf 15906480301) (lf 981902372551442456)) (node (node (lf 87045020344130017658339344) (lf 9150539935839179931724) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 6376005711) (lf 6125057699778824273932) (lf 6376005711) (lf 6376005711)) (lf 16577781943) (lf 9371981903129110954012)) (node (node (lf 3288703019) (lf 1130484879725854732) (lf 3288703019) (lf 3288703019)) (node (lf 8120901719) (lf 1071957877793341482) (lf 8120901719) (lf 8120901719)) (lf 3178801) (lf 1144037459110920232))) (node (node (node (lf 81000834017446539126980612) (lf 954875276826345524) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1564735) (lf 1130514568553513002) (lf 1564735) (lf 1564735)) (lf 125909316706469) (lf 3489988632)) (node (node (lf 48930482233365) (lf 1008911876090232890) (lf 48930482233365) (lf 48930482233365)) (node (lf 15436792007) (lf 747685501624123400) (lf 15436792007) (lf 15436792007)) (lf 139654084813030) (lf 774704900767809564)) (node (node (lf 12013838499) (lf 9150611997831264501844) (lf 12013838499) (lf 12013838499)) (node (lf 6107619411) (lf 6493992585651732906004) (lf 6107619411) (lf 6107619411)) (lf 2089087) (lf 1080958476085461032)) (node (node (lf 1450151) (lf 1130507970007253012) (lf 1450151) (lf 1450151)) (node (lf 136354476007638) (lf 882809985938522174) (lf 136354476007638) (lf 136354476007638)) (lf 3424585) (lf 954857684640104492))) (node (node (node (lf 3288473609) (lf 1144031961552699444) (lf 3288473609) (lf 3288473609)) (node (lf 4362592305) (lf 1130511271360757822) (lf 4362592305) (lf 4362592305)) (lf 1108016365720846502) (lf 125351036878872)) (node (node (lf 14631010459) (lf 1117010363385823290) (lf 14631010459) (lf 14631010459)) (node (lf 5973254153) (lf 91264834125832) (lf 5973254153) (lf 5973254153)) (lf 2007267) (lf 85765799706652)) (node (node (lf 125355399856260) (lf 9372026973210245202010) (lf 125355399856260) (lf 125355399856260)) (node (lf 119311307530437) (lf 7231862349700968775702) (lf 119311307530437) (lf 119311307530437)) (lf 3178761) (lf 139646432870440)) (node (node (lf 12953460909) (lf 137998776270870) (lf 12953460909) (lf 12953460909)) (lf 15101305045) (lf 3277151) (lf 963864884029112364)))) (node (node (node (node (lf 1597603) (lf 8855464070661142249516) (lf 1597603) (lf 1597603)) (node (lf 101717107859607) (lf 1130500274231050272) (lf 101717107859607) (lf 101717107859607)) (lf 139653010940122) (lf 3187075)) (node (node (lf 46732801155093) (lf 1144046255204073524) (lf 46732801155093) (lf 46732801155093)) (node (lf 15235342531) (lf 138003205521488) (lf 15235342531) (lf 15235342531)) (lf 827433) (lf 1116998268757737496)) (node (node (lf 4228128799) (lf 139646433312826) (lf 4228128799) (lf 4228128799)) (node (lf 1495239061920055308) (lf 108857020432392) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 8523800631) (lf 8486457122796149047324)) (node (node (lf 2751766537) (lf 137999849668616) (lf 2751766537) (lf 2751766537)) (node (lf 119311441649815) (lf 891800692518862880) (lf 119311441649815) (lf 119311441649815)) (lf 3195163) (lf 981901273039798312))) (node (node (node (lf 73735) (lf 126450682773556) (lf 73735) (lf 73735)) (node (lf 4228341787) (lf 138001058676774) (lf 4228341787) (lf 4228341787)) (lf 1859683) (lf 1035945568885194763)) (node (node (lf 118209782145171) (lf 981884781439172662) (lf 118209782145171) (lf 118209782145171)) (node (lf 1026937276964839618) (lf 891794094777597960) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 69826572574827) (lf 119853881704472)) (node (node (lf 123708011454621) (lf 8412697194487219961932) (lf 123708011454621) (lf 123708011454621)) (node (lf 7449731147) (lf 101164465651724) (lf 7449731147) (lf 7449731147)) (lf 136905775325369) (lf 9372026939125384740892)) (node (node (lf 97318390292645) (lf 1130496974353940492) (lf 97318390292645) (lf 97318390292645)) (node (lf 53332287332377) (lf 891820490707484740) (lf 53332287332377) (lf 53332287332377)) (lf 3473717) (lf 1117018059967332392))) (node (node (node (lf 112711552966797) (lf 1117004865827602484) (lf 112711552966797) (lf 112711552966797)) (node (lf 69823216705591) (lf 1130534359763107882) (lf 69823216705591) (lf 69823216705591)) (lf 1099004218327990436) (lf 125351036780568)) (node (node (lf 10330573015638421438472) (lf 1080969471201902650) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 581701) (lf 87966299193352) (lf 581701) (lf 581701)) (lf 7583965233) (lf 1026906483658653724)) (node (node (lf 12013887651) (lf 8855419057754612645974) (lf 12013887651) (lf 12013887651)) (node (lf 14295916691) (lf 882806691967041556) (lf 14295916691) (lf 14295916691)) (lf 1720444884026638398) (lf 3892740136)) (node (node (lf 1564843) (lf 1130525562193559572) (lf 1564843) (lf 1564843)) (node (lf 1558297154224275530) (lf 7969885260326791331908) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3391829) (lf 1026915279751774252))) (node (node (node (lf 1204243) (lf 1117012562409111604) (lf 1204243) (lf 1204243)) (node (lf 106115691389089) (lf 1130522266477199422) (lf 106115691389089) (lf 106115691389089)) (lf 9076870067985174806694) (lf 981884780365135896)) (node (node (lf 18143888236565) (lf 119853881704506) (lf 18143888236565) (lf 18143888236565)) (node (lf 663561) (lf 104465953177608) (lf 663561) (lf 663561)) (lf 2023651) (lf 1026906483658752028)) (node (node (lf 56628540153895) (lf 8855473108646722584676) (lf 56628540153895) (lf 56628540153895)) (node (lf 121510599237781) (lf 101165136740374) (lf 121510599237781) (lf 121510599237781)) (lf 3195149) (lf 1035927976698888232)) (node (node (lf 1466419) (lf 1130491477735243802) (lf 1466419) (lf 1466419)) (lf 14832803997) (lf 3408225) (lf 94565114003500)))) (node (node (node (node (lf 1409359877) (lf 1144008871808679980) (lf 1409359877) (lf 1409359877)) (node (lf 9076653869361651925142) (lf 137999447359520) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 53332689952801) (lf 3383707)) (node (node (lf 117108525670533) (lf 1035927976698921014) (lf 117108525670533) (lf 117108525670533)) (node (lf 1613893) (lf 1130534363252768862) (lf 1613893) (lf 1613893)) (lf 991273) (lf 1026932871938015256)) (node (node (lf 4228112407) (lf 9371927879724791709760) (lf 4228112407) (lf 4228112407)) (node (lf 1062970472097464516) (lf 118753162035208) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 17114800375) (lf 8855419025868775440412)) (node (node (lf 58827831861283) (lf 138001460477960) (lf 58827831861283) (lf 58827831861283)) (node (lf 9076798001593970114710) (lf 747687703466000420) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3277089) (lf 1035945568885194792))) (node (node (node (lf 2751668233) (lf 954868679756480564) (lf 2751668233) (lf 2751668233)) (node (lf 483373) (lf 1130514568285077542) (lf 483373) (lf 483373)) (lf 15369789635) (lf 85765396856856)) (node (node (lf 14362787991) (lf 8855464076158700388406) (lf 14362787991) (lf 14362787991)) (node (lf 1026937276964839556) (lf 101165136265224) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 61030076833871) (lf 1080987063388209176)) (node (node (lf 15033958561) (lf 9150666036628746534988) (lf 15033958561) (lf 15033958561)) (node (lf 7583965263) (lf 7231799298206673846292) (lf 7583965263) (lf 7583965263)) (lf 136905573990584) (lf 94561892663336)) (node (node (lf 130304007577741) (lf 1130534357749841932) (lf 130304007577741) (lf 130304007577741)) (node (lf 6510288921) (lf 108863999836230) (lf 6510288921) (lf 6510288921)) (lf 3408183) (lf 1117019159478976552))) (node (node (node (lf 918828892453707908) (lf 1080980466318344244) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11732696719620923899934) (lf 1130512369932877872) (lf 11732696719620923899934) (lf 11732696719620923899934)) (lf 7449927719) (lf 94561892663320)) (node (node (lf 50031738740763) (lf 1117004865827602490) (lf 50031738740763) (lf 50031738740763)) (node (lf 5436399625) (lf 101166075904008) (lf 5436399625) (lf 5436399625)) (lf 16175186096) (lf 774704901304713244)) (node (node (lf 55528357437477) (lf 8412724223781565628506) (lf 55528357437477) (lf 55528357437477)) (node (lf 14698569923) (lf 882786896194338836) (lf 14698569923) (lf 14698569923)) (lf 1148555359906676926) (lf 117653515960360)) (node (node (lf 1958079) (lf 1130493676490096662) (lf 1958079) (lf 1958079)) (node (lf 9224371956933029675162) (lf 999906875724660804) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3539285) (lf 1116987273641361452))) (node (node (node (lf 10134659219) (lf 1080987063388209204) (lf 10134659219) (lf 10134659219)) (node (lf 106115624272048) (lf 138001863278660) (lf 106115624272048) (lf 106115624272048)) (lf 6913040425) (lf 117653516009496)) (node (node (lf 88521223397525) (lf 1026943867054456890) (lf 88521223397525) (lf 88521223397525)) (node (lf 58829979623499) (lf 12348686344) (lf 58829979623499) (lf 58829979623499)) (lf 2056403) (lf 1116978477548339228)) (node (node (lf 10847144912192639614982) (lf 9150666050922397696102) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 9002984002601856041108) (lf 999881586957221910) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3244303) (lf 119852807700520)) (node (node (lf 12282388627) (lf 1130500273828397082) (lf 12282388627) (lf 12282388627)) (lf 69825498701915) (lf 3375461) (lf 8043699245025388494892))))))
set_option maxRecDepth 524288 in
private def p19673 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe0c135826d026a107420a8a45070a0ff42008a3d12da2fec637c4a1147d31b60eb8a3298d703244cb4c69947e2fec51e4c6786622902632c03900ce30c405a4c6380de265a62ec07700fa3172630c5430a820e0c1c2841b1489317e03a806698bb307c4fd4c5b8a862fec544481f808e150c2a0878513fa019c2be857f0aca159c2cb858b01c602d41ea8383083629522d8c1d7183e02044e58a3101ea00ec2a082770e9e09ac4db8205004a012c2ba85770ac215942d085b102fa07a425a84bb103d316608a811913ed26ce0d689b298af007c0204c55947e11845434c29985207a2629c397085931465448c3d1531313e25d84b512d9313601580588b6b16d42d14c4b826e0a12624c4b712d12fe651f89a5188201bc5fc4c478a82244425b890a988b0cdc19d8a869887159c2bf8066988305240bd4c3f88c20a241624c3d8a86150461e4a178e9e285a61ec399083530ee5308bfb14bd30e65fd8a8a986f01dc03e8c1f13f930d65038bfb141100060208001015907ae0f58c338662269a618c58b0b6b18442bf41eb94da269c03384d50b0607ac2b585b4984b3094507812113b5309608c811d13e5308e021804513f929b603a806f134d1e164fe811913c51b9e0828c248b5301cc03a8a1e8b0b15040ce878d097a1e120cfc5410e9a1d4c25e874a80cb01940e88a6880cb067c032854503c6155e0eb81c4867f00ec2a08067185615fc136856704d6168c1028178833f076c0cf80f514da0cfc511827702710cfe6188065037629a44d681b914ae291c01d833f008a06ac2a086e70b5209ac1368584867f30c403281bb14d2076c611419f833e08146188065037629a44d6806f006e0cfc51181b914ae155c09c81db020a291c4ec818d01b6007c2d085610ade010453680c5042a27d22abc33f0aad1d3e0808a30833f0cfc5118541033e09aa19fc9ad186201940dc8a5703b6291c0dd8a69008a15042d4826b04da0cfa2d4cc3100ca06ec534818d0372295c0a482050e9e16a2618c065185f0744616c5451837075c0e34c178c3215f2032c06514d928c62a180ee8c5f150413581d1050916ce2b0856f0081019603281d714ae01142a081db03a2291c53481ad036228c44df802b00b203d4317826b04da09dc51189ad067f0cfc06680c913b227d42b4c07f01710cfe0c680730dce00ec097859b0b3e15842b4857b0b66019c0f6833f153518be0eb8a5700ca074453481ad146206c44df802b00b2076c5238149040a085431789f48e9f00ec0bc85a10ac215bc03786e70e9e032400080408c5f00ac0b48013183e284408c807d0c5e041451189ad0e9f00ec064818d015a05e42c686070b4918be508807d023200ec4ec89ad018a007c0c6806f0c5b02b402085870c2e15ba032c0650e9e076c0e88a4714d2061c0b58a308aaf288c0cfc27714d901963a6873f03ae295c0cf874f182e10e4316862f0a861d142a0875300ca093c60d826b040a076c0e88a4714d205e42d185670afe155c033806f1359155e60e83010aae128c613c6210c36181260dca6d04da18b4317806504ea29a42c2cc27153515e610a80b882e7169c033856b0b0505b62a18c2c80cb1b9c5118065142204644fa809b14d905ae0b5800f02e5026e2a0821504ee09aa032c6e71446018c030874f182e150c07780f301fe03d4080800d002601dc04389d9137e27d4012804b0af2159c2c2806502da28c40b0809b018a26b2373c5430226045461740db829205e2032c0650a8615040ed81d103ae30c45238a6914ae2a7c0a4841b082e0e0c06d826b040a05e42d285690b1a1b9c50880f300ee021c04089f513b204540588a23018e10a454e46e7823216a660d89f481b7018c030854304da30cc0f38a110b5e044c2b08a230b5204dc0d080df01b61b9a619c54301de03cc09b8087144604544fa4c318a86048408e8c2f93ea2844616c08701e530ae0f38c2980ce16bc30b857a984f150c03a81e70b5e15842bd806706560cb440d4c258052016260ec54306720cd440dca8d17f62a523a7c81b0a8a13f427a81db03a2291c5348c1d0ea2136c237874f09021d2a611ca47183b06344d6481b8a82206c135854509fa13d4276845508a614ec019827502d229a426d814b148e063c3a784d71535206e4d6881b1846151427e84f509da1154229853b0066085410989f5148e05a40c880130c9a03144ec83790149206e40d85450932127c26c874e903713f427a87510916206c60e846e98472a741798a9a9843004400b8168983f150c0794c1d842629b260dc21514d93066263855a82ab143c1e2853c82a7054c0aa8508982f1fd411e87d68a73142c29c45bd8c3e16f260ac4211827175c30d85f698230d341b44c0f8156082a2ecc6150bb130362a0851f0ab5302e28585210a76302613a84de8b8304dc21a456d8ada17041054c078baa178630f85e0980b14741d68c0381560e22600c4fd09de2fa25ffc00d002a0ae25fec08301412fee149830e85c30b8458f82dd16310b8617982e1162d2fe60f485a10c2e16ba5fbc5410a9905460a781510a112fd625384af102d2fce26c81d309c12fc61f8832486930cac1a44bef87e20ca229fc50b0a7d2fb62a0891697d726941ea89aa97d30fe42a644f189fe13c42578be787e2153230ec61f0c392f961aa8357003124ee1a183471275) (ReplayFast.packedGroup 6 0x296c14181e30e9e28bc0e5815d0fed02a63a681db03a202a43178a3714b2061c51640a98a82033c450883904d61d3431386c501521a22362c5471402270c13b810b0e0a024c34446278b0a28042c285c313fe076c31389fa8b87150413a826a819f033c217c23d104d033e11d842f019e170c535862f8c5e28040e88c1f0e9e004c0068c2d02d1170e3a684fd09ea170c13a81db03be04cc0bb86fb0b0a02a423786c48df727fc313c18d132117a606489908b87033c3a68a0303c6296c13d85178a8603cc077854700260034040851702d1078e2a1854503c60a0c079874f002600340b481c7133e06340ea8a388a2f06ec0884133826628d2067c23b019e10be11e88488413186c2f440cf847a25b406788910a2e07ec3a6842f0412063c0c58a2d145e09d4514442f8a8621cc28b85470b861724313855504820fec20183ff0df621a443e8137078e10ba067c74d047a13b427e8545092a115444140a982da151c2a1827704ea03bc08881df0092244c0548567019e266a489c9dd122603344c7496d8a82224e11e88928c2718543094929940605b44f44913922605b410a80b900fe270a489c9db0b0a270246ac9e702da2802461c5e70bfa18922ebc61b0bad1d363c3823d0ed11c76136874d0e3a2fb2455ca1113fe151450584dd103f1354489481d87860df23c2c74d11a91d4e13a8a008e9b15043a6825104ae24a23a6c5411186094c455471d84aa2282370c13705051b6628a84010aa9196e539833714f519660d4863b8026307a078c54301e118c62a1801d003e26ec4e780f18102040c0784567819203144e2874f135d018603085668c5727f42508a0880c3076c0308a37031a26722d8cbeb1321101606f8405141d018603085b08c530ce419a8c688c13100c4f945b183c6077c0994193832628922c2c081183d159e39f823d0e75067e11e86e080c3077c0304175943a04544f6409b8fee08f43ed406180c2063c3a640618aca01940ba803b03ae150c27e84f50a82018403184a10136067c60f8013001a05a42b58584833f31644ed811313b9026e03281d70aca018403184a102ea150c27e84f50a8205b40cf811d022628844c9841b0732063404d419f82ea150c27e84f5132228240c68bfb013711dc0cf4063942a044c08a89fd02da278a030c56500c6018403281d70136159c3c28999031a16c22b3c1750076150c27e84f50a8212842b3818d0b0b067c3a9845d08ee12dc5fd8bf88acf150c4c789a502320c3c4c88015183d15960f180ce8347068c0338c170b55130e26189b3136d15865fd8a8e819f15940328133019e158461980650266033c2b2856100e6075c4cc8045031e0cfa2b0c1d7031a15042b3856106620cdc19d8c5b13da032432d84c10cb1160e2a18a4f17f629322b3c0450c5203244f14561831a01cc01d854100ce15ec2bf85610ace15bc2d1833f13c60324020865b0cb2000c25e817a867f00ec033857f0ace168c2bd85610b5e15040a48c4101b60cfc22e82050b0a09ac3e1826d097607b22b2c133007601940ed85430a8213f427a85650b52264c0c68583143a2fec23b8a1b0676118431887bb0f82075c25b8a150b0a30a22c1c03b008e0cdc033857b0afe15842b385af0b46160c0eb8a148b0700ec2a084a101b631043e18205097609ac13681ec8acb09dc09c856506620cdc19d8c5b151d15962a0827704d608140eb803b0a86159417e8bfb061e29b400a8c1f1846019c2bf85670b46160c0c68999098a0524230817e8b0700ec06d817d08c229322b2c54104ee09ac10281d7007615944d28a4f00de063402280670b6a036a2b2c0f50a8209dc135820503ae033c02386090e9e29b42c1818d131e264403e803b0a861504033858318ca15f40c683830aca264420d859717d6038a304c04701ea00ec03580670afa15fc2b285670b56162c2d1862b13c630dc40f80ff0c1118ae023803b0292036c250818d034606c44c5460993c6272c4cc85a1818a02b2035c06f00d6262a2c1cc230076019c2bf85670b46036c4f18c37103e293a2b5c187031a2652261c1b50362289a067c541042a026c135826d03ae16a40b68c230a8e033c4fe8a15017201fc4e5810b133203dc0c680cd0c75033e0b680cf13ee05b42a180b9002a01fc18789c3132228240c680cd09421962067c16d0a8e150c05c80bf002a01fc187810b098615842b7859b0b42033c4c6858313a5033e067856a8b43150c4c98a1d0b07063425087870f4a037436c40cf8a8603dc06680cf134a26a4250839317d61c722b5c135132603dc09744c3807615042bd85a100ce0cdc19d84c5031a310425f84c30f8513162a189a517f6268a09ac03b031a315a099c06503b6150463184c5026a085404d826b04da075c51980b902da27ec509811318ce151c2a18541002a01fc18789c9021628fc07b84a10c561c7403383d50af629142b084170b361074099413583b6131463180650a8a150c4f08135022a046450989fb183e1d3c0eb8015185a26d426e8a4114660c3c0d884d5147e128440e44c5808a31b209ac1db13c2317401c806518ce15142a1854100ce15ec2bf85830ac2159c2b5859b0b1618240eb8a33026a284c13b826b040a31941c18c61083628f45228bfb147e128426e8a4109aa1314201896a826b31ac62e80390a86150405680af040a)) (q (ReplayFast.packedGroup 6 0x15ec30b85af04de07b20f2c72f065e09c413081e503b6284a0f2c11d008608e40e78917039e0cf401b806711c616042a886070b8a097419c85410a8a13740f28a62867315042a18bfb0a8a137448d84d505be297a0f2c91b03ca1e32130c72f04e20cbc1308a25065e09c439782610e66150c187828d17f60cf408e804311da074450e833908c204ca476c8ed120509862a1830f051a13d45fd84fd08ee0cf408e8043006e150411c826100ce01c462d8a9b0aa21fdc488426189ea13f423b811d0a82160430385c5107215441308911145a1e340bb8a40944b01bc0388a7503a2298a099c133146d28763998a71147a26bc52f48e38a862fec546873785be2a6a397c72f04e2150c39b81d7061e238c48148ed85b229ba399c06514f51cbe399872e8e6f22ac476472f84e2150c18780170e6e073439781a8922f01bc0388a628e5f0cbc27a854304e22fec27e8477061e0a3418588390aa2151c2a085450652137402b872f01ba245c48884b512351cbe2a0872e907320e45464737865e287452b473383aa2354476472f8e6e1ccc25a872e943b154419784f50a8609c45fd84fd08ee15044768a3308c208dc4884a1b870602fa138c32f07aa2a5419e811d008600dc547807100ce160430385c51436293c1388a7303b6074451f8a61135f063419f427187aa2a3c54a85410a8a08e42a88271039e26ba138c3d5152a154411c84fd09ea1504138847718aa244250dca8f152a15042a281d7039a29cc26e8a610aa2135411b891a935f137453084d5123509c611c811d0aa20984102825d04da0f542a38a3f04e2081c50e89af017e314c09f432f8a860cbc50d871d97f61c7250dc32f1526010c01b8541153201c419581d303ba077c0ec8a67148a29e452a818d0292046c51241af899e13440d78c28867300dc19c8c43143526e603780691371286e01b85a305b228ec52e8149031a05ea197c1dd03a60f5408e80430a86286c1978a2997f60c3c1468a29145b0b7c1758a7c945328845444a27831a05ca197c0370a822a3c5308a3f00e20cbc0a4818d144b019c0b9857b08ba185c26785af09a206bc0f44a1b83b20f5450d4a2185b229fa50dc9f70b05284e53a82df120528060d6806093ef0b7c4f3c1d914a1271e16f8a8e938b2a7c1c289f4938727d453d807d0472039a4d9c33118b51c162a88704834b08e4250824d034926be4f983d513d925b64fa833713d9244e1958a9a9037150c40d49038a8629c453c8bfb07aa29ca476c58307aa2952471c2d9051a29ba46ac1d511570b7c5284893818a02ba448c09b0c5718ac508488386760cb454d43038942069c0d28005049a0382003c239000e00240738303034d21f65fd8a9290e731145468333152921a62a18335067230d2424c19102e520e616c8a84904f30e4549481d85b228123fbc461148109c62a8823904e209720b9c17302f51b2e2a185410d96094412a88fc804300dc0c480210081096e11c825a8f0b29c416f8a748ea70644316474d85be290238ec30f15160a3416c8a828e0b1284549401d803a007c4da80f1139118a62a186288df709cc0f6462d806e00042f885a702f20014001862c800300dc2b9858f00010cf619e8c1c8b6b16d40be46cb8a86150445d82531135166e52d820713c904c608a8a310a8603cc03b80f50292011405685870b1a185c303859b0b021694098806702fe10742a18541097e105c0e98c1d153d06de0a681b68d8b0e4c05d469382de19ce0a681c68c4f00ac0dc814d02d106de0db81a887b30d3c1fe83d88acf0d341b3409b8152061c04d856702da140427a85450e9e30bc11281d5039e071a04dc09b0acd033e60f80810221026e0c3816d0136189c4ef854301de03fc4e380c5019d189e0c386270c7605a2317c0d101962702313c543001a03ca04dc09b0acd15a62b4883881371d3404d815d0c1308fc41c409b830e056c3a7809b0a8a17a60e581cd039115a611d88488acf061c0b685470a86161407781110092033c2b389c1019a277210fc16d0a86087c06680c903c6270210fc16d0a86277406289c503c7020407941879322061c4ff81990e99061e4c881870ea6061c054850109ea078c4ed821f04f627dc06480ce83c71d340f180a9042e28020c3c74d007e07445018541030d13b60dd8c4c885f07444ff41e3832227ea0c3c6cb0d12094c34940cf8d1208f433940a9819e10bc06780a90a82095c44940cf819e061c4ed8569019e061c4ed80a90e3a1e142a384ed0a86150427f89c303c6283c2f48903082a0e4c1be8a0d11c60edc34445e98c12238c2f480be8c13151c313810b0c11189e09b86098c121a220f1c1871386150c47b8bed01521c743c283fb08060ffc476890303c61a242f4813711c6182604a87048bd3151c27684ff1039078e2a38430830f1614067816d0a8e13b427f818706fa078c11788d483c7150c47b8bed0a820f141e488ed082a18220c3c8e302da033c4e08839012e1a22067c8a10d1202a4103871d0f0a033c50089fb030e09ec0ee88aa830f17a44fb40cf8b0a033c3448187138a03244c641878a8623dc5f6854101de04dc48183ff082e275a067c83911421a2405588ed0a8e13b427f8091018a025c471837d078a08bc4ce40a98e9a033c0548929140629ac2c289cf0d1208a4061818704f628620c3c8390a8a) (ReplayFast.packedGroup 6 0x150c28084f50a8203940cd81d304ba2a245fd8c3d044a25b454d8c67040e22ec26088b684bb0cec54d419b8a86074c19e8a9f06760cdc43e833081cb046c17b8043006e03940e980670afe18442e5858b1536097413780e505ee046c021803703a6019c2bf86110b962a6c12e85430a82106c1c183fb03ca0ce2072c2f71482046c021803705ee074c03380050a8615040728bfb153609c411c88f70e0a23f2072c0050a8613f427a854108ee0cc4072846111ea25a411c8551039a2952072c57d0c3216ac2cb811b000a010c19782390292066c07243318a8615045458a8d0aa223f411c81cd1499001e2a8840a800b001c512800503b6118a002c2f7066200141fd85ad080a174c02185431482298c5448339031a2fec08c8a8f066e0cfc302c1d714a1174e0e884058b5a12cc19880070a8629c42028bfb0cb516b6003873303be118e00382f714e9101619880050a86150420d8383000e010c01b8a71187a0e444f48a7700fa0464065834980ce30c40574331800e0b7c19881db14e90cc616f8331000e0014021803706921ccc19d825d0b9618442bf806701be13d416084fd08ee151452084dd08c200221a4c2df000e077c53a4331800e0b7c0e88a7484bb09741438289138e0c0e2a1830e84bb0cec2a1854108360e0c01b87f705890026623890c800f0014003806f00e2298c13882390012073c62d825c8603081c25088a084bb093c1fd850109ea2a3c62883391482089410381d31142128454d4009800a001c036806900e226f40378a6304e208e42a18541082e073c12e830b143e0c6c214800884bb074c5478a9b09420972138c1cd14a1097616084fd09ea097452041a78662077440d40b38a860c3c1468a2080130b8c16c8a80800f150c51480090472046c0028043006e150c2a0800708360e0c13880b3150e30f41c889ed152201f406580af0b1a181c2d681a703ba2a541988a8e834f27b4127850109ea150451f82250292081c0d388a70c5a13040c68a9503a62982059c0050012001c138823906560c042a1854108360fec54483910d120ce40658a96800f002408d8005008600dc2a1854100ce15f42bf86190c22165c2d5858b000e0c0c0598a87187a27b420d807d07060e4405780cb15210c0e0038043023600dc033857f0c22162c00285430a82106c1c1830303ba09bc1a481e5150e30f44f643038a86150420d8383006e2a34181839100fa02bc0658a9c8693150c0028541082e107420d83830012010c08d803700ce15fc308858b0afa18642d5857b0c2e174c11c83fb04de05240d382ff03ca0c0c0f084cf09a20d2419ccc5113dd078601b81e086072a3461e89f483cb046c02181e483c31174424419b849a0682003c0070012010c08d803700ce15f430c85ab0b2e271c059c2390236010c1814007800e077439b400781660024021811b006e019c2bf86110b4615f430c85ab047200141fd8541000e28fc5308149031a069c620843b0946118c302861b0c42154c3c640078012010c08d803700ce15fc30885cb0afa18642d585970af6185c2d7819b049e00142a18541000e0b7c20d841703c20e0c16282e308ba133c2688a4114c62a5c0c684290df6287a059c2df03a62a6a004c11b000a010c00482fd01660ce40ec88831366206a19cc2fd0b060cb61968a508167150c2a0841b07060c3c146828717f600dc05981d503b20734033857f0c22172c41c83390e5e28f219cc037058a0b642308a3a81670bf44558582801310140048331066e2a3a004c11b000a010c01b85430a82019c2bf86110b1600240ea88d5149a30f44f1841b00fa0e0c1c880af0196294a004c405000a0ce40e68009000a046c021803700ce15fc308858b016609be01b85430a8228f461e89e1083601f41c18391015e032c52140b3806e019c2bf86110b1615ec30b85af049e150c2a0841b07061cbc61e8391016606343c381a9035609bc0f347878afe18442d18037002e050c0bd874d88ba0b2a059c0370b3629944f280cb01651cbe2bf86110b4615ec30b85af006e297c0c6872f035606a4009814302f2081410380b913d51cbe0f484d515110026021811b006e019c2bf86110b46172c160872f147e3154530818d02f605f40048205040e0b1450d89ec8e5f010c3a6871d851200dc033857f0c22172c2a1854108c20b141c1841a8673010c08d85430a8228cc4558a4d187a0ce44f14405800a098454a891314ae0754523811b0086150c2a08737151a30f44fa8339883601f4103838318c90cbe0e68a5684c307742a185410836046c0e98261065e30f41c881d91466294c52489e301960634103862c865f09c4543832b151109c6199832d151d09864fb82610a86150420d83830236010c61e81d9146607944f1426183b229320f2c07d040e3192002c1e5000a150c38e400583ca00140388a9884bb11dc0d2c4611215001619781e5153e2a4c19b800514f2075c52a84a1034a076c52241a5865e079454f81d714aa010c06c854103a2299c0c687c3067e10143c34005865e079454f8337008600dc08d80670afa18642cb85ab04ba075452a84a1047206940d3800501c1097619781e5153e0cdc021811b006e019c2be86190b56291412e8a55094208e40a481a684bb0794522832f153e0cdc021811b006e0734533818d04ba135454c425d80ce))) (q (q (ReplayFast.packedGroup 6 0x1c426e8a0b0012135412c898080e31184023800513fe063403785410e3a283c2a887c08003077409880ad000a150c2a081af02da000408f8123016606dc20d839113e20bd419c4001815a04c40d7816d00da150c079808103b201dc01b85410002106c1c180e5146627844e48a3f008a031405785870b1a185c303856f0b0201c403340e58a8602b409881af02da01b40798081002a03940f0818d05960a220f0c2cb14bd03962a185410002106c1c180ad026206bc0b6806d01e602040ec8077006e1174072818d058a310402281490b4e07842f885730b1e01c44f68207016901c6056832b00e10396056859b13ca27340628752800302b409881af02da01b42a180f30102076401b8001146a28cc00e89e11392291402280c50c52019c2bd81990b6500060568131035e05b4036854301e602040ec8077002a03940c682c505120b2c00089ed04ba274a144c9eb04ba2742000c149008a00dc22e81e118820cd42d389f313ae17c410380c5000103960568a6114be166c4f280e5008e3194144838305a10b164e5825d13c50a2652480e5029207820d7c0050a8615044ff8a09140e27ec037818d035e106c1cc839113b6283408f8207019618b20d7c00503b227f40a4804713fe063403780370a8202cc507886903c206ba098c1dd058204c40b681b7015a01b42a180f30102076406d8a6104c328fc4f689d3031a097610380c50c5906de002854309ea150427f811f022e02cc4ee841b082e10a41ce406d80da01bc50b89b881b70a2419980470a8603cc040807702da00dc033857b0afa15fc30b86190c2215bc2b1858b0b4602c406d817b93c22724630889281b7150c079808100ee05b401b81490016007c4e689c1031a081c06d40b18a8603cc040816d1492272c4f180b1146504c600282df141501c60388a4113de275453180b1818a04d2056c0050136150c0e980ad0e6602c42508a7317f61e12058c0ad039a292a056c1cf000a150c09880ad17f60c3c503801501e502b609881d3000a026c01b85430a0213d42a0817b02da03cc112801500ee02040e680ad08360e0c0f3825d094228fc54389ed13a6052410380c5036e02c212ec16d149e278c08f806883cf00dc4fa8a57148e2a3408f820702920cc40dbc58d0c0e16943a6817e815b07342a180f3010201dc0b68005013600dc2a080b3031201a42c181e7147e27b44e981490aa2081c06288a7015a06742c687e70c0e07c42d288c5096a05fa034c54301e6020403b816d000a026c01b8047066e128451989cb13c6031410380ad0b1a181c2c0806700da01a450a874f136d062600280b30a8603cc040807702da00dc52b8a9f0662011419e858d0c0e1604130806682f7073419f4131800a150c23185430a82097420d8383082e0b040e98005013613d427f817b02da0e740e6842900e204c416f89c709422942098c21f02da001404d803713ea295c5238a23040e04c20bdc2c110e6001401b8a1113f6282419f8461051206dc16289f90b9a05140c485f10b4e05ea231c30f002a0a3460f881c8817150c079807702da001405989f5138a291c1038c6504c301b40348260867f0014448425d89ea074c27e82c108ee0bdc002854109fe2a6c5058a41153211840b6855113de0e7c1c2895c826713d427e82c108ee295412e8132866300dc4fa89d904de291a196c11f13ea27b4138c4a113c509be10385a084c3288c3a789be84bb295c2308a328267150452b8a3313c6154410388c081cf0e144494071800a01b40348071143e26f43a78a0a8167047c09189f302da283a002c0b300de01c453181d1000900f651c87330a8613f427a847714e211844b24005816601c403780050a86298c53a827104721dfc05980050a8600f434040b3816604ca072ca61066a299a059c1df0266039c07282f7000a150c28084f514ea077411c8a4101662a245fd8a8f066a0ce46288207044a226a059c0e505ee0ccc0598a8e81cf039c09941e78a86209a099c0e505ee150c54d833b066e158454440e781ca0764525832d0b060bf419a826114a9039607280050816039c0f3806503b6097409980370a8613f427a85410efe1ea43d284bd033a128425b87a317f22fec23b425d81ce0bdc30241e783be039e17b8a7501ce079c17b80e5000a08e42a0854311fa23dc2a284dd06622a6a073c0e703aa0bdc52841e783ba039e17b84630816010c01b825d00ce15ec2be857f0c2e186430885af0b2e168c19f81e714ea001417b8543047223dc62d80e718de291a073c2f708c6010c002823901ce01dc2a1854111fa00dc0c680db1882081413780b91385079e17b8a7505ee290417b8463008600dc12e840b01ca00140c681e684df150c25e84bb11ee094c0f641e78a8615042a28a5109ba2a6c0f3845d189e09ba0f3c0670af6185c2d7819b02e608140a186cb035206ac0f3433f85ee09740728005067d16b60d481ab18510cfe27a84fd058211dc2a185410a8a290426e8a9b08c20cfc4b34463823629d212ec46308160bdc00285431482097453a446385ee279a205c2f701ca298a12ec18d04b910162a18c3a82670634099433f98922592198c4b711f10cbe533838513c909be2a1854112de25ac25e896684bb08e43bf40e5839e039208ec11b023a29e2072c1d101c9066e2da806681cb0bdc53a82f7000a) (ReplayFast.packedGroup 6 0x41420e898d080e01ec2f980e30b8e166200dc5430a8218e40358067027e160420e86070bde101a003c001134a007402680010036265c031804104da00ec00380010b6226ac2a885430a821ea4313856a800f0cdc020811b008600042d889ab00d6154403385810c0e17142f7825f000e08141c180bf0041006e026850109ea006c11280208037013400d8002809f00044d2801d009a0104027806500d300044c940658002265c031811b008601cc01d833700ce15fc30885cb0002150c2a0841b070607944c78c3d187e268a031c0011359013e00e8283009a00042a18541135a264c2d889ab04e6154448f404d83b2000401b89a4808300044cd4037803a00da01ec32b18bd00de08d80430002265c4d38999133600ec03a832b04720524033857d0b02186430385970b5617140d081ab036206b44c58995005600dc373898d00b201ec07a80e0806f08e408d80010a8e150c2a08993006e09cc20b841b04b610d41038393131d008600085430a82265c4c789ad0b6226ac1038020806f151c21880010a8616c44d589a71326107c47840238002264200fc001133d00760e684fd09ea007c0e9801d0236046408e8a731472292c39989e9187a128423b8a71007a118406f890a803f000400f81d3003a000c4cf850109ea08942a185410472008c51f89ed152a00ec0a4807d040e229c4508551097a2a4c0bf841b0b4e0e0c2f8858f0169008e11c850109ea08940008997131e0c044d640218aa222ea00fc00303a6006c00ec62b030d006e000854309fa13d44cb899f134a26b411c84a111ee16c461e8477034a268a002c0011349000e4cc80018a8628a400081d70a860074079800d002605b400d8001000a026c010806500e2000c3a78c2d00c205a426140038006001404d8063094205d2001c0030002076c000801f00460744036402380de0004002842e803f00040eb801f00360004002809b006e1504010806500e20cec19b8c67097e12e42608583031a1e340ce8bf88043077c000401f8002075c00f8045008e293a00fc0050136006c000801d03ae077c0388065006e019c2bd86170ade02c425089af147d007600081d703be0cfa00dc1d1000300142a18001140603cc00a801b061e29ca00dc0050002026c00d8a3903aa292c25081dd0e65006e0238005000224a4501854301e602044e780c5146203d4056806d0c62296c09a85710c3215dc00d8115143229d43a789bb0626013200dc0ad0002296c00289291406150c0798081139e031403681350ade185c2c3857b008e01dc01b854100ce02bc19a8383083629e2000c0030001002600a830e8007150c5144001800a026c000800303aa0cfc0b6832d0002000c0ea833f0a8603cc0408077002a02b4036816d001200dc00d8a8713da274c52780c5008a007403381a7151d007601b857f0c22162c00f401b8002000c0ea833f0a8603cc0408077002a02b4036816d000a026c0388009006e011c00d801d00cd006e002809b03aa039401b857f0c22162c00d84a1149a272c062801f815e0e0c164401b8af6185c2b7803713b2007c06281990081000e0048001015a00142a385430a82151400d816d01e60204001811f022e02cc4f289f513d627b44ee841b0e9e0e4426e89ef064a26c44f884d5062618bc3504003815a0004004801b0a8603cc040806d02da000c1308404800700040568009003605b428084f5044a0084001801d866e244a001c6590356011c2a180f3010201dc51880f500da05b401b80670af615fc30b86110aea15bc2c583310046000c00e89e11392012c06289b5008206e40c94003808e00dc033857f0c22168c2bd86170b5e15d40d58005013606340f48c2b096a1b2c0b9817d05fe000c0a28207009e277c0dc89b0804700dc4f289cd04de28d2010c54301e6020403b801502da01a40f3401b800a284419f89ff1412281c4fd8047066e006c08f80b3187a276a00dc18d00de001404d803700ce15ec2bf85810c2e1844303856f0b5e168c2f7801b13b6081c0cd8179096a050c2d6401b831a01bc0028c3d141e154400d8013035206ac0f484d51415006e002803701b6008402089f90036008c0a680190516281206dc005187a283c05d8383072e10241df8a0c801300040568005013600240ea833f02da01b4196833f058221cc06d89c70a8603cc03b816d0582001404d803709ea150427f804701ca019c2bf86110b16106c20b8383073a10a410f80ae81b70cfc2a180f3010201dc0b682c110e6001404d803701b6011c033857f0c22162c07280e70942271444989d881cf00dc4e580e714a9039613889f481b700dc52789ed13a62a4c02280c5070a0d22038ca6114921284534400985820004056800902da06dc0568001001201b4160887300e20b7c4e38a9b1482011c38e4071800202b4004816d00da150c079807701020b0443980370246019c2bf86110b1605ec00080ad001205b4091854301e601dc28084f5044a01b4160887300e2036c32c81ab01c9048e27f84f505820e7c27e8477008e2a544f68a9318aa0e1431b40e5831a0b0427a84fd08ee00dc2058c2b1852118462382510335036e530859b13ca0cbc0238c6480e300240b6806d058221cc01b80db026606245308045029231545134009858213d427e847710e600142a08545142227fc50489fb08c2)) (q (ReplayFast.packedGroup 6 0xe9c1d683b3129518061fa80b08bfb0b4c59045fb87e22fda2f9c11101d917c61b185088bcb0bc42f2422387e2088a2f7c3f506a202c22f6c2d315a9164e2c98b0d05d22c5a2f3c12507f610c22c9c2dd0b25179617b8bd48bbb12942e9c43d01c517162e28b608a6b00dc2a645118a2214d22e8c2f5177d173e254854c8b9b280400145cb85be2f722e4cb1917ae0bac5f045c785ee0be45f045c585ee2ada2ddc43d026111d628184f7073911c623a84f708e116d65ba80c9171916ce16c8bba8b630bdc57d437d87ea0df22d7c3e90a9916b62d38afa8b57129407145a785be0bac5db45a5895a2fda2d1c525044e02ba2d0c4ad0a99167e04b836c8b3b148c29c459b8a3e14e22ccc0c3157d165e2cb80c9019a2cf22cbcb45018a2d922cacac501862ae22c9c2d716210dde1bb854c834315540d086248afb15f4602458f819203345a0458d87da15322c5cab103222d4a2c3cb9f03222b922c1c51f015d160621e84728aff10842bec5e10be915ee05280a10aef0fdc05943db8a56048a08cc3db01e502d608c807d016915d614d85088ae700c415d40a78206029a2b8c2431075078e08681e3058915be20783c3085915b62b6856f0c8a025c38a456f81260264353456d8cde1bdc04a885a8ad7149c08f456386a214c42844561854a0db42ed85df02ea062422484e50405157e1f984308abb14ac132811c87af0ffc1eb455b895e015c0e34559805a017a2a8c09506d1050e29381428a7b148405740ad878e02b20b9c17302f60d9a29dc3f9064913a61f783c306f5135617f83d6898b0edc60844c38a3a303a1b4c34b074e0da2260c1890bbd12fe2a5810c897315b431140ad8a4602b2234c0fd01ee2caa232c02d00b905663cc82a30f21055e0ab81590a11118e214841888bb0fc418c854c88b710e42244459805e029222bc4430a5e1422060c087018111561c882ce88a706fc02e442f885e114c3b68491110d114e24d848d0ec910be44a876b092a2212205c3a30802175430e8552865b093c19644098e02091c46443a386960e8c1b4440782fe1892202c3ef01650f961ac8116814f020407540a3814e003405143e386a602ca1f0c29305950afe25284e0856f0adc00882be87bf13f42a643dd805a0c6c14682b887330ffc21143818a1a15321bfc35301610df615780b081b30d4406c428f8a0604c40718033051e0ae21bdc35102350d2609b8280867f17dc210433d813e02c219dc441087e006219cc35301c90cce0fa8282866318cc11e8634865f05e42f6432d824a0a02195c00d02d10c9e14582c886270c2c187828d17dd0c06017816e858b0fcc0884289810e03aa139c4af064d09c6294812284df020407f80ea84db1194234850884c3111c284425f87ea143c2a6425d87ee153212dc40f0859096614b82950a1108e61a683d6846b14a4207811c8447129c2a6421f81760054164421b8576005c0b741ed82a205ba0f5c28b057107a600b82ba83cf142c2a641e5820a04e20f0c1c10a9906de0ef811e835f0a2c15e4107820e15320d3c291051e14220d2c529081e047a0d0c17f0841067610d84fb0445000600085b0816b00e405a419b8c2a17920c9c6150b9d063630a8592831317242dd41878b9216520bfc5fd0bf505f62fe85e682f717f42ee41798c1617420bac60b0c01055630f81548017186400541738c1e13a20aac60d09d1002e2b1800a829b148c0aa41438a82306209ac4ab17e904ce0178bfc8263143422a412f8a82157a091c5410ab5047e2a08558823b15042ae411b8a1e0df208bc54307bd03d62a183e081cf150c1f140e58a860f72071c50d08a50386286845a81bf143422b40db8a1a116206cc50f06fd02ce287837a8163143c1c040af8a1614ea056c50b0a7902a62a183e481370bf400d407b8002131203bc5210a7101d614982c880e700044d54071800226a2037c001134d01b600089a280d700044d040678002265a032c0011329013e000898e809b00044c6404b8002262a01ec4af063d0096214813a80370744003c0370036001c000804d134a267c0238a3101fe03d43a7816d0002266c4c7806b1316263401c811f004a013c02585770c3215f401e89a6809f00040d581b10cb22662026c001133e00044d2801b009a0754141800702da00044cd85a9131e264c08f8273009e263403c80c3000205b44c78039008e150c2a08a3101ea04bc2ce859f0c22181c2c58581015e019c1c18335083626aa027c0011332266c2a280f11316071c0d882350fd10136003816d0a0213d4112801b050608a200dc1cf003500de000899c8037001c0b6850109ea089406c80a9000226940e989ad094207344cc40078046007c01b800703aa0774000899b134a15144d684dd003500de0e7800680430754001401d8002269c16e89a2800f008c00f8001134a00044cb804302360074026804f000e151426e802100c60cdc01b804100ca1504000850109ea269c26a806d044a263c10388a304a62312036c001134e30f44d1813f08520b6c4d440218236010c1368063066e008402080658002265c53689a70076019c26a81eb0af606ac30b81a90b5e05342b581ec8043018c2a284dd0082006e0008999134e08e4250881e800f00044d28007009e013400e800100c601044d5833702360f542a880430002006c09c813f01ea) (q (ReplayFast.packedGroup 6 0x3b24e4ca310045271e00689c68ff308f43fc4171806600641568170938f005415d496d802e00544b649c5895a038a396c48f0e59021e04380ba85a30a4c16849c3832e2aba4e0c3e7081a045a4dfc07f01790da62eb836887cb0fa41f2442387fa108a0b8c03302e126f629183c50a7106060c08168937702541b649b98a860fb40f346d986ba0e720c2c153030918561f486148973145425c86d8936b0d2c1c342218a0a13dc11046298a4626d2139c05704e5079613b81e4888312b422043e387d20f8a2b7c3ef0add0c8e290862886430c8c2a58320935f0f9c4d7444388860b224dbc51f023e077c31b49b5878e14e2266c527099a048a4d9c0310571173e2a085ce9363099c09181d30dc126be2068430935b2d7458080c516f126ae1f0831e932702dc4c949a9816e08824d3c43f055a038a4c0c98101c10b1609b82c4934b0d4c1ab80f293470c34003444188820594098492b8992137a463c28b05c11766088810d010211622ccc8c712550a761ad829c87af17641eb459784761f22030c59715a21664559404b8082018402549a18eba0a843ad45cd8082001c2e68064919708f4465406183ae01840d88002933f1734020499d819e1532466c505029e2332195c0130655033e067810c93370a3400c4999861a10fc14680da8fe709243f948fb90ee08f447d499783ea072a4cac1f5038a075c14145cd83ae17324c9c2cb073926460fa84e0931f0c0c003498d8a1a1632463c91d04a2231a2c6c5430b19238618480e6915b12945f948a58a5e262c28443c1914a22b21dec3bd0781216642c823d11c1022e04585088b630b742d8498b83fa262a3f9c23d0fe5262e0ff801891b3077c0034535846614d2456c8d904ae22b24c0c2b9087e04c24b7cbc717820b7c580477987ee2f9400c809d02351d663ac823b04861d5a3acc7790eb11e363c6886092db08040d3484d806202923c3c787048608ec41e47878f0e21324b5c0570a75229612a8253114925a61f981e68107020c0428508843b07fc10e492992522e9c0c88af484e70fe4139495d846608724a5c23d11b9250e11e8918928308f43c54779847a1de2494c18f03322baa48fc34110a909f6117827c92370fcc2a6491785160b32485c4031215244e124876092170d3c601436782c60d9a2b0c0970ac11e9e24b87a692070fdc08d48fd8a5a1424308c4430c21230e15480b08713230c1c448f7894e0ca247ac35b0886210a26cc4c709b1104e209863682e70a940b948f18452160a422c161108923b61e2837a91c70fe443948d782be193a1b1c01706c51ffe12487fe862b0bfc18a48d58216043401480a4919b038c01981688c5310f431445eb811602f22bec57d084114fe057853f0a460f2a2ecc5eb0bb2159a464c553118b00b4087481f812e1312358c43d01bd1ab625285ba8cb30cbc18a455380ba043a1dcc553103d0ece1fc84ab00a619621d7c3af076a0ef435683b312850ebe1d783b90d610ebe4a083af12951ac61d28958867f0f641fe833e87830f041d786b091770abc45bc28d061122ae25281e6914f10f416548a1859211ca449c15102d122462558be891070a34186487d97be2f8c16c8b2090e7129c0f347a987fe1ea23a3c16302c21d1a40fc81f109921a629784450a111f660b181610ea115d62ba87d8909314b41e7484582c61d12421c52d0a1120fe0ae87aa90730fa41a98827806600bc05847fd894a136221dc43b184e144a374c24b0dd1154e12187fc8a2712f42898552901f092440747fd84921ff240fc2450fbd20760ae87988de31f3c12686f08e8310042a94575849a1be228dc24d0ded05560fc851b02a90d9e0b0874082ff05fc0be817b0a2a0d2c2008366886f10dc0ad81308947147c08f4299853215d221dc43b097a128a40dc2490dc51ba612486e88fef00ac02d47e78536111a3e1c29306111c2e2a085290a11121e24f84870f611af609581270d791c1638587048c7318e438647a98802255219ec3f505620cf23d2c23d11ad078e09b81e2867f082419f4791906608ec422478d847a239a3c3c23d11b11e16121823d11991d4e11e88fc8e9f20c411d88428e9b03cc087473783f2080a399c35b00311cbe00a801101491c7631285528deb090437a460382f6180a38ac29b051a038a385c24b04861c42382c6ff048e2132380c43d0dcd1bee28984bb0aa51b9e290846c87af0d341eb436786ce0e1c16984208c87026404b86428d9700440b74691847a2452336c66d047a090c464466d905e08ec41f465b82ce036a32cc2b3065118e609486908c6f147c08e4635847a1902319c83504821bda0f1c3f303c5102e28a840a8ac7143c2b14331810e02e2021c0430a86011c5048bfb140e01144fe81d513f6076450884fd09ea0cc2318c30b06120d4c14680b08663118423b83308c5f0e44193462d868a1082315c1370abd18a60ed846e86d3025c1b443db84ca0f6a313c013001a05ba09ec27b027918860a581848c3f141423943e588220f9230dc23d047619b2204c409047609043854619849609343ef45c7891e185a170c2e105ca171a30bc49d09321eda08cc08f023118561a981168c23111400c460f910e08f4484460d8c1a183c36f81610dd1183e0ae815f0ded183636786d702c61b42305c3f30b9d181e03f82110171181601680588767) (ReplayFast.packedGroup 6 0x279613b84cc93c309dc2c1426192da080413049df92da0aea4e8c9d10d51276e206862a93ab12bc5fb442d87ce10b24e7c4af03cd265e0ec81d70245096e1e3825a932b12bc02b81c88ad7149c2b5855983be04721b1c01306c5017e02f8559005202c24c4c3e9079210b6206842c823f103408f498780fe02ea045c08b01751306260873686ff0fa41bf430787a60c1a4bcc4ad04b925a602b89f491bb12b44b448c586f22132374c0311189146e374851b0fad1bae375824b0fb91efe3df848b092e25e23dfc7b708fa1efa27dc50509f611cc0ee89da902b0d041a388dc8fdb132c138c26704e11d1e3a3881481f71fb407d80f916911fb623f80f716591f1611e87ec8c2f1f142498617093e1ed23e2c5c7139e1f1215cc2bd057212ac2dd49858a8614241b0835f0031260e091841a92ff00ac0b746ff848208f437f464986f2028a0cfc24b0492067a04cc6590c92026433a46e584961b9230cc6190e1208fc37644bb93be11fa25ac4bb096909a613484cc8f1f10f44f946cd893e124c3c74475859611d2202c3510809034606886cc8d2b08441ce43e58d7e1a540958648873f0834135428986b210441f2852906720a243e1839e89ab03ac07343a587fa0d0426a417f874a05fa4bec48313c11d0628a874089df143c4f242cd89de0b321cac1ab0729230e1fa88c2809730b4025490b8952265a19cc3e9067123660828738910f0d4444348a78a8213d427e84cf08e6150c5fd88d8911f307c00a81d1131d21a625489948f4f123c3d345c98a2a242a243c43f114d0c6e0fe886885eb124c24342ef85160a5405842e780ea0c9216cc02d051a0c6c15d42d585ce0b6417182db05aa2c42173c5c905ea0bbc1738b1685eb2f5417a8b0c8b5b16b45df42cd89ee141427e82cc8fb7027c04e86108ed30f1405c814c834310040d0471d895209720fdc0ab03f518262a0825c8ad312a40fa89fb132d095e290870103ba16020fdc25703f612e21c3c3870ad22644304446d887a16040ee846c898707ec26145c187e617021c3c88f093a1da20bec51506960e1c0be871c8c1318243ed44bd975e2ce40d88bb0897712ec4bf84bd130912ee25b84bb12f912d64c18989096a261a42ecb9316f60324582484387ea02ca0d1c37910b9011602281a28e6700c44ea46078e6627c45934291887a210a052c03106f22ffc05240b986a20dec059803105760054148828d05160e742bc80b90c0e001c2b147fb847a1fea288c18904050eae1d5851093f705ac0b784a90ce527e61c980868f1308f43c4494392862252401c249100519c61c980be82b319c40ac879490bb00c439782bc8e6701244f88b6b036a2dca354c2590591056615081588ce30a940ac46478c8e1aa404a80990ce11aa6354809310b906de0db811c810b021439949f78952155239cc02900b50b3612c82cc8dbb1ce424f86dc93d7120c24787b093c311f424587b48b0f0fd4439441f93c227ac4fb841f0b0d27de5d0819115cd27864f0819703162bc420f8aee932312a44c84601856218024fac4af039526b6146830e8e6b0fbc21a4719802a004405046598cb2025404b86fc8cb31c64049885e81a31cd4049889481972ddc5ad80c515fd031e4d680c7167a034455f40c78196031c55944d585fe196426a49f3895a036a4b5c23f10650aa600c8be505521252488c4af12d523060518060913f0c6c441482d86361192047c08d011e11aa2e5c30f06120fac08b446b88ce11ac284459987de02c2045c089011511fe59182f715410b6616c85cb16250b6616982d9163d0e5633c823f048a20b2128c47f12220944460425588fe0954129889e871b0e541c6850887830f042cc49f193e206cc0d68b2893e32c940d88b6c8fd314c41cd46e38fd227c437180970dbd27c604980950f9d1fa6330863d0132197233cc243049208f43f4461b8c3619e4121866a8b6b16d457c42478f1e091c36b47178e2e06440c58ade8e2f2e6c0cb8aea8c8f191c38b80970df12336466816a93db27844f5cb8903222b324f0c19703162b3a2c5c9e10b1527a604680ea93c327840c78aae832b06544ec89e9032a276456e4195832a065c0c58ae893d3063c56c49e7869e0e1a4f2c3511085278e17b82f116bd27860c8819916a5277e0d981b1169d27762578be893b713ec282846c8bcb0b942f249d9832206640cb8b9893af0b7455c49d393a6275c55181ad1551275e0d881b315b9187e27d861e93ab0de415e49d3954e2b6c0da8af293a3005c00a820090f712ac071483f8952079a1c0c4ad0701196e25682b50cb520563b1887b02be1f523a3c747107e20524bdc2430d2d06be286850f035d0976287825c924f0e4403a41e9801e07a2469c4ad039522a6256813086470c8c60647fd898e1ff2083c50d020e0c7425684648b5f15140e285cc8297052c18045558a1e150c2d743898a2a0e242aa40ed87ce0fcc076488789d20fbc1e187e5806202ca26ac34f09a91d460408085022d12561fb80b088ff249c4698257115111ee1e4853888f311ec23f87b70f8a11e43df44898f6e1db40b18750890305740af888688f7122423d87b509021ec2246c48d104a05743f2448d82c2057c3e3447b88f612343de44898912125424d897688ff11fc4bd848512f111fe23f849112fd273e24b897a939b054418049cb87a6))))) (q (q (q (ReplayFast.packedGroup 6 0x12ac5f347f383a230322aac1db03ba303225dcb4915ae03145b44035813e00d20cec52b04ca0672234c25d0aaa12ea07dc0fb170203ec2348b428f5f12b42f442df85be21f22fec3fd0f5d09e613c87f685bf17f416f82eb17b11f4e1ff8c1518210e661cc8c1318211bee29887f28cbf142c2a089dc87c7301c608431b8a860f8c18d865e8ddb0d4c2a1850f1072224a0d9c1b31759101e1ff84068843100420342cd859a245c07144078842101c37d46db8c76235232ec3f909562672326c99f00c90c964cd832484831b6c120878a89771054039415f940a21140af87d288ff11fc25d81b516a90f661ec864d02c21972334c6ed012619a23fdc0dd10ed1fce0ff89a885330a6418646e987ee027c374849487770eec2cf47d193fa0adc2c947098dfe20f412587088e7310e43ef823f107910e612487fa856324ec21c8974806b0ac401a43d982c6235a07bc0f707b1124e217824909251c1e2538c008d97005c36546f383c21762353c23d0e0d18fe39c85e886d70a9c1b546358c6a18fa34fc69f05421a9a126c7d1049a1bca36fc7f30dbd0a361f4828c8e4b0fa43924849802a284a28ac54317f6006a0d0c51503411d2611e88da8c6b092c31a449b84ea070a249c4930e92126c40b4847854a213a41ac22f04fd20be0ed827e8a93077c141431b8a1a150c1a983e306361522410c54112f11fc625681308fab12b4070470f8a061c3c24a465f86a20ab44c9833b856a0ab419d43df87ee003404f874c86f7092432f41318a1a0f7c098421d86a20dec3f2821c8f8f2664003421d8e3228320cec21d017606723bcc65b0ef11c9e11e87f08e231f4c11f88308dbf25ac3ea466b895a16ea31fc66b048218fa0cfc19f0dbd1bc63e386f08d7714c4284839d042a001a08bc3e7022d09b62a0826d0b251a8e35d82ff0d4510ce0158432899b099c26646998f16246424889088b2b099c141458f8b1e1652091c1db0245021646c843480ff0064042807f07351a5e0618ac08c97032459d45f189762d32096c1a70be1049e093864b025a1c9a325c697024e1c420eac1d50d31181e30380c513a504ae095864a90370bc417b8bce8d831b044a782a1054a24f2360c2a3054a24ba093c129024e2492095c6c102561a5a3fac52110911f8612c839c8faf1a6c01f87928d3b04dc03481130dc205b6020811583be1592089c113022a008c0b6804e86730e443e1833885db1a7417c82ed05e62c4235fc277000d0af600a82bc8d3b1f5c17482f1163d0b6e16d896e877b0ef435f83430d391a8601982ba877b0d041a386a085c70ef417145fd962a17f458d47d797ba0bdc58946b3839e076c14145d180620af22d9c15f15c116b6037806b05a601b22d3c7d705ee0ba457c43bf8b5a169c2d98afe85c70b8c1df83a90d650b8e36083b112b10b6e1718aff05b62bea171c2e30ba10e161c28bc288730d0449f4173887205ca2d3c5a705a62be23ebcaff05e22eea3e7c28503a20a0219dc33b1316158a146c3530e4a0a3407347cb88ae184445241cd92d207344ca412383ba048a271c4e306d51f26256898c8e4b0d4c470471d807e2aca321c1270c89102632184088e1f027c04e833a8d57092c30640998132196435546bd8a821c72322c70f025a1c9231cc6450d7a18e449047bf887a282217ac2f50f7d033e2a380ce8ed310fc50b472386aa230a386c5230ed119163868645025a1c8a3e2c075063d0ca602a803106511a660ec847086e70a94151869880a714240d38373136500d602980348f4b150c1ac88fc8ddf26b400345718ae21f3c11f882e8ae309243e2423b84761e94425423b847615c2366c6cd11a208f44234317896e1d02024c049062d15ae206856a886706ec02e440f881e08d413b84328dbf1f2436f823f0ddd1f1e125881a84ab04a4212425184aa0942367ca030d9e0924368473b8da2093439d46798cf208fc11e87c68cf31f8412488208b2f1fd441a823f0fad0e5633c83950b2e1f2a3e4c24d04821f223fbc7f70389097e257825e8ff31fe42f2483b847a228a3eec43d142117963ee823f1075164e2f285928b6316c457f82e5177d1bae3758a0f049a1bf226ac3e709a91fd611e82490fe91b5e3b2824b0dad1de61568778942f0aac43d4a0b83aa282a50ac02b005e04422c0c43d0b020a2c4504a1386ba264a2a4c2ad0a912846157887a941f092437547f984921fe2264c49f09911e2612488068ccf092433340df88b2213406f477d847a1df2264c4c909321daa236c5bb0a961ac421a846d08611dae3c4876a88db18bc2364549887a0ad42a44a0d932602824ebc2e513ad012e02580069417073c0e248cb80360afa420c8cb1081264e29889928fef1fdc0e3411b8a620d4408d497387fa25ca504c43f08e9132645684c88d9b08ec12188348993132417a453380de0ba403544c98a661b3426481f309bd281e3ab823d04921cfa3abc757047e1cea502c8450ec1280e120824d0e7d046e28785090a8e046a500c50f0a860d4c284404b8036012a2a4c50f17ca2292270c54909c11b3650086cc888711c4221846e92ff07144bf81c6940308ec1218a008fcb1f9408d4a01892620d2299c5330c2d27fe02882ba93fb129c2704405878610124fdc05707f2043225cc0ab097106a60ab81a893eb2f9408d49f38a96072a4f8c02d08a5) (ReplayFast.packedGroup 6 0x22428443138146116419583130c4d080e15083ba82f705840ae880082eb058415382030b6e16e40ba817a887705842b044238b3a108a216c23d11d5108e29c852105d910360b0840c88430674207c23d05190bb6170891705d90e16313845882ff05fc3dc434f869e0e12001c003131d093612682490dc910360ae880a87bb10ac1c043d783a61fca1dcc58f05ee0ba434b8ab4875b02ac56040c596ce2b4c0628b46874b0adc32281590b690e161d6857c81ef03dc211428d851a1a1c2458644851b0ee4342828d06f614843ee847b0cf6045c1c2868b0ffa1a3c34483a50c690a360ce837b070a1a2c1dc8685094a1914245868703d6092c14686408773125c322437b8d1a0dec24c868a86f70dec4c8861a874b0e941dc8680874b132434683ff05fe10ec34380770bba0e8414f83d70cfa26f41d2867e8773129426489b90d190e1624e8644812b11dc04a80970da10b461f98380859b148429b82cd0b610ace1a38420815b0b440564211812a0aca044c08904210d86264889486bf1a74625435b86b61f8219bc52508f50c662a1800313450b461e3840e857306043b48c21095a269c0f5428d91c61c1c2d5846907ba232a121c227029908d60db822d847a045a0dbc6df0f2206944c8887e834b12743b14139845214f2097c50d0b49045e1168117034a06dc2d1812f027108b6483849f0f0106de3c0849d1209069647f84970f0104e6480848b0f0104be35685dd04ae056c1458181137a2274341859d0742216425285d3053e20cc08fc0970982167a08bc8330486233a07ac1cf105d039e1a983e901ce0c6414640c18ad603044d740eb81d61cb439440eb88fa120c39540c1818203ac07f89c109f20ae2075c3e7081a03043a881b7085a13e408b40c1818214ac15c40c1881a0f9c07a812f0182262412d8637059e07443e840c181d604bc26480f5081a0f9c2a182e7046a04e40d2811f018213e427580e505a2076c11684810446118445b86310d822eda09cc1df0469030607584c9081a0f9c2a181a5023e13e427580e513820b4406081d703a208b409c83370c160e1425e880c825f04bc11ac235081a047427c83e701ca0b4431b80eb045a16c2097c1df01ea04bc075840d07ce047c27c80e51382075c09c833706be156c0e186cb06110d7e20680eb09461222097c1d1081a074c0974337820204e207ac3e70a860e0420689b7077203ae07589af026e067a075c9db01d60f9c19b89d481d70f9c20680f506be0394184801501d50d7e1b080ea81eb10341f389c101ea0d7c278830886f70dec0ce4323847a06760ce8675093a193a0cec4a1115a19ba0b3c1dd033904b628f847b0b0618a42858541087a0c8c2f881670bea1ac42c08bff041e04b22facc2103ba22822f8c3230a3e18a425685d303ba16022ddc691070d084610880bc8b5f2b542acc0c3158514ee16785928a5f1cc439082ff0e25124e35186c8891b0fcc1c08168887f062c55243b989920ee221ac3ef078610d206dc43f01b50a46286829082c712343aa873d02c61dd21ecc3d90925144e50882af0e1d13b61748ab489c7238c45582b689b721f45e882e51615135e21e80e3064e095a250c4970c9d07ae2e985bb04ae00cc0f544938cca19bc0ae86568913124c1dc42b9881a0ae2240cba905ee2baa23fc50d112111de36a875d0126194a1f2c64307c90bce0eb81d913050afe02c807189fa0eac5188543095a22a4071846909da227c15f804100de135c16e82f300da01c431780010e3e092c43a446980960bf403d82dd00dd0ede089806887571434189c0570cba015c256853b075612b4286858d06250eae09f83ab03de156a1d5c7690a1a075c4c7889085cf0b9c48742b382520aca0bdc44902f6138a18bc13707e6242c50a856885cf08f4446417f8dae1ed43d5879d02fe17d430e831682ff1ed43d5879d02fe0b9c18bc3170f650b9e3db879d0f56188c30983aa82ff1ed43d5879d080205fc3ca862d075a195a0bfc7ab0f3a0fe4257865f00ae1ee420082e702fe1e6432f84af08d105fe32f87b9080205fc3d98625062e1d0428987b509661ec447184fd0dcd0e165e6838516f50e663138a1507321b6c0b743998de605aa19bc40d09d60ae62ac811e8357181c23f85f0831f063c17282dd15ad063e5cb82f715a905261e98414807700ec2444045942a05a201dc03b09021f643ef403b8f6e120440c4003800600ec003801b03be151426d403b8a86004400a80170571000e01b8399114e004400a80170006006c04d899b00f60b5c03540038732019c031803b0a8201040c78007000a09ac0eb8277066e000c2d780690b5205242508c21022606ac022418f80c6019c2a184fd09ea2fec23b818e873300442a18015002e076c00382b997f6266c2d642b3876e0e620c0c43d0a4222840ee82c90e01059e297843d0ed21f7443d82b31142060415c416582ce059400c46458ca208f432744d392821db20c7c4d308be063c3de46438c8a04a43218922900b201440e885a918700cc01685e8914b1f6c24a48a395fa2c0c1ea8ac6907301d448b831e8643274416440598a1a20e201ec321007a042c02c436386c6054240dc81b16160ba45834117885203ac08b487d85ee0b745844877827e044215ec00d0579213e422849d12fa212e24b8976908b25f44f587bc9073)) (q (ReplayFast.packedGroup 6 0x9e01183f711da0eac013802983ea185a013c351067a015c1d584af0d2625a2011c00507ee23b4264823109d20cc443b810100c211da00dc25f07021c32007c9bd0992003c35e83f7025e185a007c00506a214a42a0870504be0a24185801b001e003410080f30a1e265c2b78029045e009c1588b85178a2d6c2978023092500a63858011001e00c401780290f5e111c13682708037001411785410e0a097c2b78529132e0a24077830b004e04ec158805b170a2f1400d80f9166d009e25481f50fed008e04987fb1079006e1588b8e801719cc0e54005800a009c00580b900aa14c41a88023003600cc01788270056036424a854b0236169c2c98397044a09d460d401b86a2143c00d80050a6207b4005402386a20154287801b08ae002c002802307ea1a841a88531000a006c02a850f0ac600e42c940238036143c298800b06a205440028021904e05ba00dc00b00360014010854309fa14c401b847304261bba010c54709fa14c41a880b1029611ca00dc5470a861504102835107060b041638bfb131e008420280b10166105c2c2839700863094027807b006e01cc011833500fa012c00d81e5008216a4632402186a2002c2a38827000a0aec4c7854317f60b042a082050706008420b806703460e5c027807b009a01cc03c804702420cd400d804114da3192033c3510a620e6c05b80a080430d440058547104e13a409981d103ae156a005c00b000a02e44c886168017001405c81830172002c1a88021001613a405c806707ee0dd40a084c900ee08cc5c882f915a1019e05c850f0a69014e4ff8494804f02e417a4021892a046a005c00b0b260de4170400b8a1e0d442988055000a002c2a28563007202e4257854b04b215cc0598397004e008422980530fb60654264824080a712a423c403984b2054c235844680430d442988055017200140058545095e158c2a5850f04b215cc0598397004e08841128021088a0b2a010c0210032027408d40278a1e0964007809f0052111c264846b04420894382802183ae126a005c0850042026c02980270016006404e80810c7e0d441fa8843063e0e442e5400b8136015400585630042143c222837708e9009e04d853100160d4428783770739008602a800b013614c4287837706b5002e04d8053000a02e4102838300ca01ac02780270072029c14385e901e2010c01180b500fa16240058145028e008403340a78a860c3c00381df0036137430b405380aa14c41a88379073a0a2c16580530a2a155c4c7405386a2143c2b187cb0fb6014a04dc00500aa14c41a8850f016e026c01880a1034e0aec00c8157132a04ca050c543135a053204dc0a7016e18fc04d80a0814f02dc1a885770726029c09f825d029b00dc2bc8006827f0d442bb839700aa14c428785e900ae16b414c40a7813e0fdc05b800500aa14c41a8850f0a8628043d280e50c2a1f9c05381570391046e264870481370fd41944085805217a2002c005010a12b404d80b70676038204dc055000a158c3df809b06ea0e0204dc7d5010b01540028563089e121c2c94005806e02141e180b90706026c0038071000a012c00d88d9022b01041db8114813701c42a184ad0e2a0c32002c037000e001404d8041042a013c02385430a8208140268079046609dc1db85a918ca0cd420b8072810b151c27e80710a86150402a83510a1e046c0598883000e00dc35d82150fd2145420b8085185904ce02980a081730f14298853880ab141409f89c50172015409f81ff06a20f14099857b01b1015609f81ff03fa01540a640b9827e02e42d3820d04660ccc30b41838952185a07cc0f90a5d015602a85ef003202841498272829b04fc05c81ff03fa141402a85ef0032028414e89fb060a06ba09fc0b903fe07f4280813f00320cec0a682430d9621a430b414d827e07f40ff80190516053409f81fd03fe0064145847a827f02e402a8031005a230c099854b078a044409540b9827e02e444384a9060504fe05c8055027e04cc1e285050cb611e202ac351095e0154300802f0bd104fe05c8133027e00b410e83df0672060c30f421d817204cc1e2812a827f02e44438133078a0d4409f821d016104fe1fb813a82670d443f2854b07ee230c06c81330c7d02e60ff81fd0a0214c412f8019027e0f0c20283ef06760a2c05c82da827f04fc28082790952091c12186168607140413cc25d0275091e25681ff03fa269c00c421d813e04aa0d7c1ff01e505362988351078a1a540a6412b89921c22093c74910a101fe191837a80ef049c09540538c92014c4248531002a0034009807f016e1b640d7821d014601dc0eb82650c4e0cac22882af063609e421a8416843b0d740ff80150a62263c14889cc80ef02dc29886d9109200340d7848900ee08ca029c0b7002a004c29880530ba2271c39986d9043a151428a898f0606075c4bf85cc843b143c05b85310db20fd410e848906ba07fc235822507ca098c1198587066e091a1f2c27704660cdc0a0424787ca1dac247824687cb27b431c849107c912261ae81ff0df600dc23540538a1a02dc0ff85310146192415786d90f7e1f0c02988a90a2a173223dc2330b6111de4bd819c88d319a43ef44618e8e0f64094860c847f0a3411f863c887f10fc5518191165d10fe0cb843e88b3062c4e143bb955e062c55640898bd6) (ReplayFast.packedGroup 6 0x1adc0b986b5070203e41af404f829a108c1e4804f0f2e127424b8949115a2512027c0030542013c11e877f00060a84027814d012e108c1d0859f0bbe08f40c38167007e035403280ab113501960a68423078e23a2027c14d02360fcc0b38423078e02fc1e488230ec2218c01f80ab009e2b04271801f893a21d2001c14d08460e840b3801f078e0f2400188af10a224b4498869b012e02ac1b485910fae0352001c14d08460f24001814d023601f42a78423078e106c315401f8076046c032801f024e0fe403b847f075612ac1d984fd006e038c0988313065605a43a6863b105a1afc46a40778f4e052a00fc065000601dc496400380760534456811b02ce0fe447180370006093c2e18277003e0e643264077829a22b449b885108460e8434d843b0f2501960c1811b029a144c03b88e3094e13fc032833d00ae15a203bc14d0236144c21183c500ee197c02a87a712be059c47988b50d6a07ec4aa406582d6046c0a683f708460f140f3860900ca015420a815f0e8e1ea40394183829a108c1e2811b02ce22bc42888db126a1a6c49881fb00aa018c3048937095a1ffa0b3c14d0b46019a0b2c2ad056a262a0abc7e30cc602ac404414d899223ea0a5c8f3047a21c200fc03b094e0fe42a6805703ea30b400f41478076088a0a2c8b5115a22e20a1c8f3115a23e20a0c8ad0f4104fe4aa88ad12ad046e08d823d0de9046e381824b106100ee08d803b09c104ce0ae88168243247448c84b7122900ee01d81f3023500ee090803b03e2046a01dc50b045614340b5803b1455048627584f30a1607440e7895c8237142c28686168077132401d406580ca0972059c0b3047a041e05381b6813b0afc3e482d10dc210cc04e40f193ae1712073c4c90a3e03c4083836101ce147c39c41078a3e149c17380f1090a1db2078c0f10a3e250428f8527090a0b9a078c0f10a3e250a078c51f01ce10e202dc05b0b05022e1c9808a80b7016c4568423023610a4266854104ee09ec1138c0d0aaa19c40ec813b026602940838121032a03c4322876b0356120c3a541218a3e142c2a08451089e048414781c7119a1422099c4230236133422a85928243147c1e288210dda104a02dc11b099a108c22a85930a3e108c285854103d20adc4e383c506de016c130411b93c218da081c1d30a91040611e82490fd503e601b85c3063103d605b864481e312b407083ab12f2230c4c040e79322011a06cc3a90341033e1e58422817310b443340b78086063c17b82dd0ab22ada05ac541112502ce40a8116815b018403f40a7868e247a050c2a702c205d427284e70892180c1b5409f8c42282a04ec4ad00e21f1a04ac2a3108d0216055886280c702541ca80630109026e489874480c7153c3d3814300c614f204ac7a709521364042c49708fa1e8a031c7a7132201543d38275044e27f4127815f010a018c04a84c71815025623e8095054624e2031c5ff0b7a018c0ce88631046130c418409588b611f44b2408580aa1fb43d3407d80d601f424e876080fb01ac03e849d0ca901f621183c900aa02b403580550846133403e805b010312743b9407d80aa0b3c1d08205017e155403e849d0f3501f628e80ab00fa025c1a583690b22178c06a838b007e0b0c3d1407d8f2e251c0bb82c316e101e61e4842280ef018c388406b90ea08f447c40678f0a1d3a031c2490e4d016e1ed822702cd01563a9887880a706c40da8ba28033014c142853d0b46073c05784f50a46108c4c880bf00aa0f2400c805b0e2e06f4166884e80b719141d288dd118101562d180af0a4602fc0298281049e0a1421183a10a7a160c4c8805500b6018c322405b815e014c14281cf09ea108c2858717037a016c2a64055839e120422f80550322133c58240558c8a077c42e405388460e8405784f50a46168c29e8583132203d402a892904fe1dac12780530c8a120c031c7770f821e7c3d680ab09721004273838880ab108c05784f50a1601540de854d0856016e29f83750b4d015629e80f5015e13dc4c8871711522112029c42307ba27aa025c4c90e7100e63a182490ebd00c602b82c4805f150427a84fd114e132423784b500c5009e18e84bf022202044624023812e216200dc4ad0ba500661f889ce801f02543224005937a001411783f70a1e00bc1fb800f06a2006c087805700a60bbc2d8400f804626f40078005003208c4264826b07822bdc17c8bb480330d440118577118e0d4400d86e9013a008c00c8577004e1c94073805703de002a013c35100361ba404e8023003215dc1878911088207a2011c379137a00e200dc3f70046040c07f8027019e006a013c0230206027404f800506a2143c01380310a5a184401b84ef0402053c0ab81cd039212b44ef85a6808f13243c34031806200e601385a68063008c04f837900620b841f0828b12220aea018c02306f2001419887bf08821de2013c005045d008e0118015004e27dc079402786a2125401182ad0e46004400a890309d2001428780270fea307c4ef402780460fdc1a88495055a23b423c402380460d4424a890307ee23b4002850f004e00c401c82bb008e0594227808d045e00dc1c685b0808f12b446981c50202075c13e40438b1e12ea01cc005004600c41a883f711da014441381c303ae20d2018c3f711da001428781f50c2e08bc017c0370b41))) (q (q (ReplayFast.packedGroup 6 0x65e1dd81970c95069e100844700cd06960b589ed08c206865568191169506160be84cb181a074426f402180d600820c1c411000505f602381739322012a0b7cba3166206c45d240e981d2000a0b6c4c90f1905a6264860e82cf13244a0412189920482032c4c900c9057e264846882bb13244a141598992134a0abc4c905cd054e264869882a313241584145899218620a0c4c90dfd034626480d082731324477412d899221b2093c4c910ad046e2648712822b1324415411389922182086c4c91239042626488de81e3132448c40ef8992239a072c4c91131038e264878a81b713243b640c1899216ea05bc4ab0556036a059c35300050276008811681170dfc001406f914a019a034c14100050106072800280531854001401f80b6118a005c03304350026004854503de07144b48041006e002c1db828303b21592005c54304ee0c2c0034009806e150c00f8029000e2fec00482d90b59002603480070a8e150c2a2800b00120c043a640698a8e09ec0dd8517021900a613b82750229007e4c883ab002202cc037401187e604dc00883810f92078c04e80690226007c0dd816d1895007e1f987f1002300a42118137003e01e415b80108053022c05b822f0052098c37040b787e6312c01b81bf009d022e18b808b00f2185a045c01f026e0adc04580110845022e18b86168103129c027407d895e0fc4027403d977a2ee41ea8b8280230044218854b0abe0f242c9803d052e038c078403d8b260f1c16440178a6e169a008c3c70b4e164c29b8011002b14cc0a14011878e00f42d383c90b260b2439780b70022005c14b892708aa0b0429b83fb0742006c2d18645051a005403e881b000e052c10784430966020404584970d85022e246846c8103094c420817d0cd901f61cf811b083500562c982c9002a0a5426a841a807b1b1400a808a803701f42c983d700fa00f421189b708520f1c1e4801b08aa0b2410f801700221cbc04040b780860ee417b82e915a502060b486b10aaa065432281590772031203ec01b007a1194040803d084602941e48bff136e10a403e810881030f5c01e801b084626dc1e383c917fe02ec31784290b2a02da01ec423136e10a41e383c900360f5c093803d0c5e18140408bf10956165415e80bb016d020601e8541010100f60938423079226dc2138429078e0304077812d014600f4008808a824f108c4db8427024e0542096c0750b25049e21189b7084e10a4013812681e3028c0a980ed8ada125c00740b7814603c405b86e3033a0914204407d818203b42f9402d95920f54587401b8b360f1c03e82cf064e006c01683c700fa1b2c164407d825a1504016842b00fa03041e3851f079205141c0815e825b0f240168541025a0fcc03e85d8825b00b42a0812d038201f40dd81b907e21fda096c02d0a8203041e3851f079205140ab859302ba1334096813882af00b42a080c1078e147c1e4814502ae057e2c9815d856e00cc15e83f1095e0c920abc3c9014622b407880990906191a016c3d70a3e00b40e189f304b626dc06082f2805b166c0168427136d054e4f184ed1571022e1648592805b150401684af009d00b62cd83c904b6022c01682b7095a26020a8c25b0117147c2a0853b04d213341148143077d00ee01d808a816b00ec05a414d8076277a044c03b0111052e01d86a8828b00ec1b1414380760c820a0c03b0b1904fe01d88f4826300ec0d44127807617ea08fc03b13a9046e01d8984811f00ec04740f9807625b206cc03b13b9035601d8184810700ec041409b8076246a042c03b02a5020601d845c80fb00ec0f0406b80760542033c03b0a11019643680930e35018e4c380bb06ae02c202bc367100901561248660809f00ec2a6404987d6000a018c03b123604dc013401f80760fcc09b84af0062277402b89fb065218ec0b785e88007019c02487a70006026c024801f00060124124849d1025000e024814d084601541e280030622013c25681eb00c61dac24187a280c7000c188814d084601541e281eb009212742458966809f01244b1849d0f410126001804f068205342118055078a01941d0816709a222b40318945028a21c4150811f0b3e09240ad85db1022242c0bc804880c7264424b809a809f013c11a405580ca013c0a6805500c60364035807d034a03544af407d800601940b3834101f201f4042882280fb000c1a080f9029a015403280d900d6018c0b3807d0156020207cc14d00aa01940018311009e016c0b38423079602fc562804305e20de45be40d980760534031811b02ce108c02783cb07ee02fc26888ad0282173c0a2813f10e200fc408816b00ef02ac0ae8aba80ab059c032804f00aa01dc41181b710c607ec4184077809e01dc11640d5809e254c0328167116602ac08d814d08460f2c1fb80bf000622b44b0834313de0e04407407780ca000c1a0807700fa000c02a840106820364127831102ce0c6411e824901aa13440a140d582360534211804f079610540b380bf16fe2c840ab803f12f205fa03ec11b029a108c02783cb07ee2554124806f0702202203bc4970f36125c02a804f082a059c200877300060d040b38065017e02ac5bf40658c8a0194456849d0d71019624b86b4809f000c188814d08460e8408d816707e60f1c1e4804f0cee067435286af03f214741a582490cc6) (ReplayFast.packedGroup 6 0xbc17b82e9162900d600282cf006a00e6015802100f201fc04540358056009c13b85a3006a0c6403c80050042052416f80bb04f606c40158079000a0fdc456883f09be05ac0ee81950072100c2fe4035805601e4002802107ee052416f80bb006a02c427f88e3036100d61fb810511ee06c2013c7cf00560fdc01080af09f202c42c1842300f20014013402f97be0bc4590402780fe052400283bf00ea03fc01e802e804300ac1fb802103ce0014193801c804300ac211837906de0fdc00285450b46030c29b8027004212b421e847f0b02095c4648067010a023c10040218056009c065842307ee030c29b854506f20dbc010805101b20c7401a8131021e02a40468067140e0654233849d00a6125c09a40a98e4600141548611010a2282028c02b084602a41fb836f0a8a030c29b8021004e032c00285a30962053402881c3064e0752054c027019624aa013c02b0846030c29b8005015200ac01380c50846030c29b836f0a8a168c06a80cb07ee00844ec884510e6031a065c02b0186108c1bc83f704f6024a063c02b084607a44e380c30a6e168c2a2836f01f2069a013c02b0846030c29b836f0a8a168c06a8005122e0fdc05f837904ea09dc01380f5032a114400540c58056108c061853706de15142d18005122e02fc06380d50189031e0158005015322b422580a8818b03140d982dd15de2c2c1038ac4818b2b0c5768b09040e06ca061c02b0167001429e89170b61024e088802713e1012e015851d015607e421183a1012e0da42c885bf01a60cb410540478092079a020c347080d00ae023804b0056010203fc00501fe106401440418082024c256804a808302cc0b9804102a2001403f83cf05c62c7c01f81588167010400283f501260abc3e28041055e00141e782d4812705cc30b405d8586279a020c0db025601042a0809301b2012a020c041047a0174077404182ce057426880470096004411e816d022e043402081390242102a020c04b02ba134411e810d02da01040a980470022045c004815d0756042406180b3090a055a059c3b505421f4c1b680b30bbe07dc2884041809605740238011047a045c0b6815b02c20eac061848502ae1e3c1da8bff0081030e08b8345021103061d383e30b91024e06181410096031406083830196107402380c3030a150403f83af079a08f404980c700c60ff419f834f046e04541328bd2818f061406340c181860334061823d0182011c0738267023903060658113030a031420e8093024e0fec0c1803b0181033611e812c8197030c0a086090186061411e804b018f12b421740c5808e012c062802b036d031611e80c3830a03c424e80e280830d9403f884d07a2025c5b1402f86e203fc0178040807b00f417588a2817702e42018972816f1274247817e816706a4148403b85fe00ea002c9bd025626f4002804a815b2c741ea8b20812706dc0b7836081232e2c57080c916dd01f661080b680cb0ea419f4063835e013a02ec09700fd00ee1508239065e0c52017c165178900ae008812a804b0dcc34f4013895a135a006c013001a003c4568013001a03b2007c099093a003a009c3f3026e10c40488013005e04dc3e783f30b8204dc08589f9078e077c00882c504ea14dc1af809b004a076c221819508aa03d2012c16b005612ac02e40138122004c2e0813707e6042c0088349050627e444781cf03a6026c012802f044e14dc1e3844301e6115408c80e901ea00ec031818b036212743634063889a05aa01dc091026e019c100814f03161082017c0110095009607389b0802704dc0f982850dc2077c604400d87de003409b843100f2024403f800d026e13a41f7810b010e010c08c80b1064e06e2006c00d00f226440a2400d80f201fc048802f0186034427483ef001a018c00980250686032a009c079012200bc061800d0b3213fc03e815f0492036a006c079001a01fc048802f0186034427480130aba02fc063836f01960d0c012837d0c2d004e006807900fe024401780c309d201941d880d1012602b401d8029010e032c1a18013004b009409340ad96060bdc5e4409381660dbc01d8bca804b024c08d401386fa171a006c091005e030c03c807f001a02b401280c6801b00bc04884e907de02ec009800d13ea10a43e740c380f213a41f781370216021c056402f805e01e409b812a805f0fbc01784308077019420180e4805f024403c873509d2030c05f8217043200bc01d81b10c2e10f40ab40c3812201e403f84e90376166427c84ff0a0e052c02180c3018a0bac2f640c3819a030c56082d3158506ee04884e9064e01e403f804303730bdc16e85ae81cb039404986dc82cb2f241ea8b848153245c176836f003a019c0d8891702ca02a4478826b04a2136a054c2ed0a0205941b780d506f20fdc48b82af056a02bc12e83810112154c228808d015222ec020801f01ea04442298194836b123c0b4c4970ed5014e4e982e500a501060d6804082c305a40b080da836706cc23e848b0ee906ce3bb8497117906c6241848b0ed503ce1e9841a81530f4c07940038152000a0d7c3ed000506b61f4800283570f9c00141a986b2000a0bec543000505760be815c832f095460989ba81b705f41b0849d01b505be1a2812680a705bc0298b33035a2cd2029c0530365062e4f68197019a030c55d818b1579)) (q (ReplayFast.packedGroup 6 0x2c00180130a3601f40c04013800e002c0018633002600aa003c02b0006108c1d08021005a008c019800700e20afc4e781b7009200bc4378041017100be015834708460e8401780650df2037441b4007805600cc01180210016000c21183a110ca220444482b3000e06da019c021006600e4003c3f1000d00e60158003000a033a019c02b004600b4010800308460e844568071057e21ac37e888b112e273c0db85190802012402e85e30336175c10485f901ee0e8a011c02b000600140118422805f0d1c1fe8519058615fc4da402d8056008400580030846001442d82bf0795008600280210de1008e00d83ca80431b3c001824d033a00fc2ba802b0006001421183cb07e20034051819d00160b0c01085510dee12ac41c8ab6804300ac1618519001a108c1d085d50bbe17840c389b50bce035a005c02b036a000c00284230796002c0a34007805600140518007139d000e0158423078e06dc00183470042008c25384ab005305a444240238056008421183c7036e000c1a08005033a041c45684a9056e214c3ad816b0f9a025401f85b2804300ac01088ad08460f1c0db80030682008c42984970eb5008e0158021004600044714023804200a40118497005600840c28423078e06dc0ce80050eba1dbc10886d0805300ac0028021115a06140ce8423078e06dc42d88890dee0844011c17d00920202010c02b08460f1c0db8003068e067400280a70ed6217c01f8029110a008c010829f05a600b432c84c502fa011a016c5d308fe0fe44d5806c804700ac21183c7036e000c1a380a70bbe061c011847f00121792011c02b08460f1c0db8003068e06741d08005004500a60158423078e06dc001834702d1008e32c86fd0252035a010c02b08460e84002836d0ace01a404c40038056108c0108397071e0f1c0db819d0742001400085a3066200a401f84970916127401688ad110213ec09f8003004615b4094802f04a9000e0158185115a2224002885b08460e4c1c783c7036e238c15b885306120a8400183ff162900b600e888509f60a42014c02b0002108c0108397071e00a400e876b09f60a4400f4029805600143ae80210b460cc4000842307260e5c1c783c7036e06741d08185115a1dbc3b282a508fa065c3b3802309f604fc471838706121d6c00183ff0075008601088ad1322281c24b8596804300040108005005a00a424b849d110a217c23f82a110a900b60158423078e06dc01681250742008400e84250bf2064c2fb85d7033a00cc01f8497093a0bec44282c104ad00ce0158001084600141d0875d0ed6159c00f81af07021d5a017c02b0bf206342fb85d7033a001421183a101ae00fc178836d0eb900b60158523000206740028043005a22b400e843d0106037a016c02b0042067402186b30002108c1e381b7000a068c1c28027007a0e4420f8029800a1d7415282a10eca11fc3ad40218056108c1e3813b0041008e3688497093a1bdc45686fc8043001405180430339007e247849d0ec900760d8888b093a1d9a00bc023036d005622c81a0801f127424b8099115a15b2000c0010039002e00280a3000e0134456800e800f0014076804c800300ac2d184f5015e14cc01582c102fa151c211862f00f601cc17e83d50002001c4e4863b0b8609dc00480450b990016015800b002a008403c800502760c9c08186b308e1002e015801508460dbc00f8537002e002c01682270246001405f891706f2008403c8029005d00b601980b4805300ac1eb8016801700ac2118015003e14dc11380170246001405f891706ea0de408f812f00b6002c07a81ef0329005e0158029000a108c00a8917003e14dc113837506de00744c8825f01aa0e040058017032a211200bc02b0846007c11380050052005448b801d04be0dd41c089c7017a26441bc807904f6005c07a40298056007c1138423000a02fc00a89170a6e0de41b7802100f2007406a8029005a00be0ca813b01e900b6195806b02e100a6015801f044e108c29b801506de001448b80bf0052007406a802106ea017c1bc8079027a013c07a802d115a1144225818b00ce08fc1de89e901f500b601580150846007c0028917044e14dc00e80f906de271c0f481a6805300ac2118021002a0dbc1bc801f044e14dc0028917017e0abc0b5860506ea01e400e80d50276063c07a81a5087e03f443980ea803f00ac0598014802f06c405b884a802b00ac2118017005601e4010813b003e00ac1fa81ad015e001421185a30a66005401380870ce20224016829b060d005601580050b46005200fc02b0846168c0288005004200e4017801f0052022c058835506ae0c1c4e5802c80531c641378029060e00b2028c005137e17ac05840398056008429989cf033d00d604882f105ae2b8a017c5330286009e013803d05e20b5c58b402785ee0ba416e8b0c804300ac0178423004e14dc00285a3017e008401c803d05ee0b7401a8b0c807b2c445be8b95019219140c881991756073c5d940398056108c01080270a6e168c17882d705d22c5c01ac005002900be0138021000a00bc4f2853a805f00ac01384230a6e008401a802f09f60074037850308e60774373402f805601e400280390292008403a802d00420fdc07f89a5016100b6017802d007a0bc40568aca807b2f6c1ea8b86805b0bdc174802c805f) (q (ReplayFast.packedGroup 5 0x2600380110036000c0028788800f00ac00380090002238c00d87f8800f005c0018019012e00a401080a1000e26444568596802f001400389910ae1001e00c802b0036002c11380031076001c2ef81890baa00a4010801b000600140fc802310b2005c0ba801d12e1008e01580210006001c2ef818904921754014801b0016089c002802f003a201c2568023013e00b200ec01b0002000c04b8737047a056c3fc8381095a19ac0d7834d003a2432017c02100520014017803f05420d0415b8b10805f006c002894d092e0082016c02d02ee2542016c021007e0d0457740078052001c00d8003000a080c47240298052000c00d894a8053264408080028043006c3b58991140d006e24e801b000a1df4001401f8006001402b401b8006006c04b80188037000c11e824b0036006400f849d0041008e015800503d5008601180210da600243bd4023813a1b4a010c021095a00041a2802300c61b4a011c4ad0006207c1a685db0baa177c0bc81890e6e00740ad80e10cd60a7c18a87ba804300ac00582270ee1007e001823d093a123c3c1401d80061cdc21b81548037000c124823d093a1cfa005c02b0b46002a00cc40f0005002e01580af0a46000c00c800b047a09243f7400b80560064002857100560064001823d00060a340258678800f08f4001c02b000e000c0028423033a0f2c006800b01460074113801f056e2ffc45680bd003600fc555849d10d602ac414401b80560014003801f056e108c00e8001044e002c00183cb001a006c0ce875f0eba1dbc3aa80c103560e0439d401f8056007411380050016028c0018423079600340ce80210ebe007c3aa80ab017e2cfa010c02b0846001400580a300060f2c006819d007e2ad4015819d007e108c002800b0146000c1e5800d05d22ae200ec02b000a002c051800308460f2c006819d003a2d5c38e801f800e00144d0401d8056001400580a30006108c1e5800d033a2acc29e803f0ece245c3af82c316b1002e015819d0006001421183cb000e04dc1f9800b189600dc0f3801d077e0294049401d800a0b2410f872f00c1002e01580070006001421183cb001a04dc1f982270002079c0058013017e0674011876b003a007c15c8020804700ac0038003000a108c1e5800d026e0fcc113800103ce002c00980bf0022067445687570043001c0018005092e00fc429886510b6209415083ac803f1dac00e84970d622212009c02b000a108c05282b7012622b4359858b0ed5002e01584230a6e000c00283cb026e134400f801d057211b2003c0070016000423f801e80170004015800711c611fc014400980120362003c02b000e) (ReplayFast.packedGroup 4 0xa000424b8002800b22b4002849d0005000600086cc800b000411d40038eb2000600289910006092c00d80010d4e000a002c0010036001445686ea800b05ac0038009000a00040518021001e00540cc81cf169d00260028001014600840078aac800f00043558002800300ac010800b0002089c0018005000e18a40088137017e005c01f800d115a238c15b816b00122b04048816301561032004c02b0016001c008800d115a05ac00088e30042005c01f8009044e18a405f800305420a940bd88b1003224ca006c02b000e008400b803f0012002c1138629017e004400d80010006003402c816b00260a9445f881700ee256a00cc0ab1575004e015800b000e00442118001001a01640b583f30062008400b82270c5202fc09b801b0006024424b8132801b00ac0038021002e00fc004800b07e6089c31480bf026e000404d800d00360014009801905422ad439782c9004d006600380110036200c0014017800e004400d80030cce00ac00381370022003431480210002001445688e3056e05ac1ec802516a22b8439782e503220b243598b9c8013001c0088003000a0154015800700220024456801f001605ac00088e3000a0adc1138629017e04dc0068021007e00d4556872f0591))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19673 : (runProg 6 (evenMask 217) (s19673,get4 s19673 0) p19673).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h36 h52 h64 h68 h76 h84 h87 h90 h93 h100 h104 h116 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s19673 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5262,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z6256 u28 28),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,Z2407,Z3780⟩,⟨⟨(R u65 Z418 65),(R Z5403 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1655 u94 94) u128 128),Z6616,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R u52 Z2671 52),(R (R Z4818 u76 76) u93 93)⟩,⟨⟨Z680,(R Z5567 u93 93),Z680,Z680⟩,⟨Z1885,(R (R Z6844 u28 28) u68 68),Z1885,Z1885⟩,(R u121 Z2960 121),(R Z4969 u93 93)⟩,⟨⟨Z958,Z5867,Z958,Z958⟩,⟨Z2187,(R Z7302 u104 104),Z2187,Z2187⟩,Z3386,(R (R Z5108 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5313 u90 90) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1391,Z6340,Z1391,Z1391⟩,(R (R Z2475 u46 46) u64 64),Z3882⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5427 u93 93) u117 117),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u36 Z1723 36),(R Z6713 u68 68),(R u36 Z1723 36),(R u36 Z1723 36)⟩,Z2735,(R Z4856 u76 76)⟩,⟨⟨(R u7 Z723 7),Z5632,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1972 u104 104),(R (R Z6875 u68 68) u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u121 Z3046 121),Z5034⟩,⟨⟨(R Z1044 u23 23),(R Z6000 u68 68),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2242,Z7498,Z2242,Z2242⟩,Z3498,(R Z5166 u84 84)⟩⟩,⟨⟨⟨Z162,(R Z5343 u90 90),Z162,Z162⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z6432 u104 104),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,(R u121 Z2542 121),(R (R Z4737 u76 76) u93 93)⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z5502,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1765,(R Z6756 u68 68),Z1765,Z1765⟩,Z2839,(R Z4887 u76 76)⟩,⟨⟨(R (R Z810 u72 72) u76 76),Z5754,(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R u36 Z2041 36),(R Z7048 u104 104),(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u126 (R u121 Z3151 121) 126),(R Z5063 u84 84)⟩,⟨⟨Z1121,Z6104,Z1121,Z1121⟩,⟨(R u36 Z2262 36),(R Z7750 u28 28),(R u36 Z2262 36),(R u36 Z2262 36)⟩,Z3575,(R Z5186 u84 84)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z5380 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1579 u23 23),Z6512,(R Z1579 u23 23),(R Z1579 u23 23)⟩,Z2632,(R Z4774 u76 76)⟩,⟨⟨Z620,(R Z5544 u93 93),Z620,Z620⟩,⟨(R u52 (R u36 Z1826 36) 52),(R Z6798 u68 68),(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z4923 u93 93)⟩,⟨⟨Z879,Z5820,Z879,Z879⟩,⟨(R u121 Z2128 121),(R Z7153 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3318,(R (R Z5080 u84 84) u90 90)⟩,⟨⟨(R u87 Z1177 87),Z6184,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2345,(R Z7823 u104 104),Z2345,Z2345⟩,Z3716,(R Z5208 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5277,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1363 u28 28),Z6272,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2426,Z3824⟩,⟨⟨(R u65 Z427 65),(R Z5407 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u1 Z1672 1),(R Z6636 u104 104),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u52 Z2675 52),(R (R (R Z4822 u76 76) u93 93) u117 117)⟩,⟨⟨(R Z699 u94 94),(R Z5575 u93 93),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R Z6849 u68 68),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,(R u121 Z2964 121),(R Z4977 u93 93)⟩,⟨⟨Z973,Z5872,Z973,Z973⟩,⟨Z2212,Z7398,Z2212,Z2212⟩,Z3424,(R (R Z5112 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5324 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6360,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,Z2487,(R (R Z3979 u76 76) u84 84)⟩,⟨⟨Z499,Z5438,Z499,Z499⟩,⟨Z1743,(R Z6720 u68 68),Z1743,Z1743⟩,(R u126 Z2813 126),(R Z4863 u76 76)⟩,⟨⟨Z771,(R Z5649 u117 117),Z771,Z771⟩,⟨(R Z1976 u104 104),Z6906,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u121 Z3056 121),Z5042⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z6016 u68 68),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R u36 Z2247 36),(R (R Z7592 u28 28) u104 104),(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3517,(R Z5171 u84 84)⟩⟩,⟨⟨⟨Z247,(R (R Z5348 u90 90) u117 117),Z247,Z247⟩,⟨(R u62 (R u30 Z1518 30) 62),Z6452,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,(R (R Z2585 u54 54) u58 58),(R Z4748 u76 76)⟩,⟨⟨Z551,(R Z5511 u93 93),Z551,Z551⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),(R Z6771 u68 68),(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,(R u87 Z2858 87),(R (R Z4899 u76 76) u117 117)⟩,⟨⟨(R u1 Z823 1),Z5765,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2054,(R Z7077 u104 104),Z2054,Z2054⟩,(R u126 Z3204 126),(R Z5067 u84 84)⟩,⟨⟨(R Z1127 u94 94),Z6120,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2280,(R (R Z7760 u28 28) u104 104),Z2280,Z2280⟩,Z3620,(R (R Z5194 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z5386 u90 90) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u87 Z1597 87),Z6532,(R u87 Z1597 87),(R u87 Z1597 87)⟩,Z2656,(R Z4782 u76 76)⟩,⟨⟨Z632,(R Z5551 u93 93),Z632,Z632⟩,⟨(R u52 (R u36 Z1830 36) 52),(R Z6807 u68 68),(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4931⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5831,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7197 u104 104),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3324,(R (R (R Z5084 u84 84) u90 90) u117 117)⟩,⟨⟨(R Z1205 u23 23),Z6200,(R Z1205 u23 23),(R Z1205 u23 23)⟩,(R u126 Z2380 126),Z3735,(R Z5222 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5286,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1370,Z6292,Z1370,Z1370⟩,Z2439,Z3854⟩,⟨⟨Z440,(R (R Z5413 u90 90) u117 117),Z440,Z440⟩,⟨(R u65 Z1695 65),Z6660,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u52 Z2679 52),(R Z4832 u76 76)⟩,⟨⟨(R Z704 u94 94),(R Z5580 u93 93),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1924,(R (R Z6858 u68 68) u104 104),Z1924,Z1924⟩,(R u57 Z3021 57),Z4989⟩,⟨⟨(R u52 Z980 52),(R Z5968 u68 68),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z2220,(R Z7449 u28 28),Z2220,Z2220⟩,Z3433,(R Z5138 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5332 u90 90) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1445 u76 76) u84 84),Z6400,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R (R Z2504 u104 104) u128 128),(R Z4171 u84 84)⟩,⟨⟨Z517,Z5458,Z517,Z517⟩,⟨Z1756,(R Z6737 u68 68),Z1756,Z1756⟩,(R Z2821 u117 117),(R Z4869 u76 76)⟩,⟨⟨Z780,Z5717,Z780,Z780⟩,⟨(R u7 Z1987 7),Z6952,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z3060 121),(R Z5052 u117 117)⟩,⟨⟨Z1079,Z6036,Z1079,Z1079⟩,⟨(R u36 Z2251 36),(R Z7696 u28 28),(R u36 Z2251 36),(R u36 Z2251 36)⟩,Z3546,(R Z5178 u84 84)⟩⟩,⟨⟨⟨Z290,(R Z5365 u90 90),Z290,Z290⟩,⟨Z1554,(R Z6476 u104 104),Z1554,Z1554⟩,Z2605,(R (R (R Z4754 u76 76) u84 84) u93 93)⟩,⟨⟨Z561,(R Z5515 u93 93),Z561,Z561⟩,⟨(R (R Z1817 u67 67) u103 103),(R (R Z6783 u28 28) u68 68),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,Z2878,(R (R Z4905 u84 84) u90 90)⟩,⟨⟨(R u65 Z847 65),Z5780,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u121 Z2112 121),Z7087,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3231,(R Z5071 u84 84)⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),Z6144,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z7777 u104 104),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3675,(R Z5199 u90 90)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z5391 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u30 Z1609 30),Z6576,(R u30 Z1609 30),(R u30 Z1609 30)⟩,(R Z2662 u116 116),(R (R Z4794 u76 76) u90 90)⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z5559 u93 93),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R u52 (R u36 Z1834 36) 52),(R Z6815 u68 68),(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,(R u121 Z2952 121),(R Z4942 u90 90)⟩,⟨⟨(R Z915 u90 90),Z5840,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2166,Z7220,Z2166,Z2166⟩,Z3352,(R (R Z5088 u84 84) u93 93)⟩,⟨⟨(R u87 Z1212 87),Z6220,(R u87 Z1212 87),(R u87 Z1212 87)⟩,(R u126 Z2388 126),Z3756,(R Z5227 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5301,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1377,Z6316,Z1377,Z1377⟩,(R (R Z2452 u79 79) u103 103),Z3868⟩,⟨⟨Z459,(R Z5417 u90 90),Z459,Z459⟩,⟨(R u65 Z1703 65),(R Z6680 u104 104),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u52 (R u36 Z2683 36) 52),(R Z4849 u76 76)⟩,⟨⟨(R u7 Z716 7),(R Z5584 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1956,(R Z6865 u68 68),Z1956,Z1956⟩,(R u57 Z3032 57),Z5018⟩,⟨⟨(R u52 Z989 52),(R Z5984 u68 68),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z2233,Z7490,Z2233,Z2233⟩,Z3449,(R Z5151 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1461,Z6416,Z1461,Z1461⟩,(R u57 Z2512 57),Z4645⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),Z5485,(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R Z1760 u100 100),(R (R Z6743 u68 68) u104 104),(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2828,(R Z4880 u76 76)⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),Z5727,(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,⟨(R u7 Z1995 7),(R Z7000 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R Z3118 u116 116) u128 128),Z5056⟩,⟨⟨Z1108,Z6060,Z1108,Z1108⟩,⟨(R u36 Z2256 36),(R Z7742 u28 28),(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3569,(R Z5182 u84 84)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5375 u90 90),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1569,(R Z6496 u28 28),Z1569,Z1569⟩,Z2611,(R (R (R Z4764 u76 76) u84 84) u117 117)⟩,⟨⟨Z599,(R Z5519 u93 93),Z599,Z599⟩,⟨(R u36 Z1822 36),(R Z6793 u68 68),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R Z4917 u84 84) u117 117)⟩,⟨⟨(R u65 Z856 65),Z5800,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u121 Z2121 121),(R Z7130 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R Z3258 u128 128),(R (R Z5075 u84 84) u90 90)⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),Z6168,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7800,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3710,(R Z5203 u90 90)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z5396 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1640,Z6592,Z1640,Z1640⟩,(R u52 Z2667 52),(R (R Z4813 u76 76) u93 93)⟩,⟨⟨Z654,(R Z5563 u93 93),Z654,Z654⟩,⟨(R u52 (R u36 Z1838 36) 52),(R (R Z6840 u28 28) u68 68),(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,(R u121 Z2956 121),(R Z4947 u90 90)⟩,⟨⟨(R Z938 u23 23),Z5855,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z2177,(R Z7253 u28 28),Z2177,Z2177⟩,Z3375,(R (R Z5102 u84 84) u93 93)⟩,⟨⟨(R u57 Z1239 57),Z6240,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u126 Z2394 126),Z3760,(R Z5232 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5265,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1312 u28 28) u58 58),Z6260,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,Z2413,Z3782⟩,⟨⟨(R u65 Z421 65),(R (R Z5404 u90 90) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6620,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R u52 (R u36 Z2672 36) 52),(R (R Z4819 u76 76) u93 93)⟩,⟨⟨Z683,(R (R Z5568 u93 93) u117 117),Z683,Z683⟩,⟨Z1888,(R (R Z6845 u28 28) u68 68),Z1888,Z1888⟩,(R u121 Z2961 121),(R Z4971 u93 93)⟩,⟨⟨(R u87 Z961 87),Z5868,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z2189,(R Z7354 u28 28),Z2189,Z2189⟩,Z3388,(R (R Z5109 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5319 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1392,Z6348,Z1392,Z1392⟩,(R (R Z2477 u46 46) u64 64),Z3883⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5428 u93 93),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u36 Z1724 36),(R Z6717 u68 68),(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R (R Z2740 u54 54) u61 61),(R Z4857 u76 76)⟩,⟨⟨(R u7 Z725 7),Z5635,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1973 u104 104),(R Z6896 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u121 Z3047 121),Z5036⟩,⟨⟨(R Z1046 u23 23),(R Z6004 u68 68),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2243,Z7505,Z2243,Z2243⟩,Z3501,(R Z5167 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5344 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z6436,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,(R u121 Z2547 121),(R Z4738 u76 76)⟩,⟨⟨Z547,(R Z5505 u117 117),Z547,Z547⟩,⟨(R u36 Z1773 36),(R Z6757 u68 68),(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2842,(R Z4893 u76 76)⟩,⟨⟨Z811,Z5759,Z811,Z811⟩,⟨(R u36 Z2042 36),(R Z7063 u104 104),(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u126 (R u121 Z3156 121) 126),(R Z5064 u84 84)⟩,⟨⟨(R Z1123 u94 94),Z6108,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2269,(R Z7753 u28 28),Z2269,Z2269⟩,Z3579,(R (R Z5189 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z5382 u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u87 Z1584 87),(R Z6516 u104 104),(R u87 Z1584 87),(R u87 Z1584 87)⟩,Z2633,(R Z4776 u76 76)⟩,⟨⟨Z621,(R (R Z5547 u93 93) u117 117),Z621,Z621⟩,⟨(R u36 Z1827 36),(R Z6799 u68 68),(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R u57 Z2945 57),Z4927⟩,⟨⟨Z882,Z5825,Z882,Z882⟩,⟨Z2131,(R Z7163 u104 104),Z2131,Z2131⟩,Z3319,(R (R Z5081 u84 84) u90 90)⟩,⟨⟨Z1182,Z6188,Z1182,Z1182⟩,⟨Z2346,(R Z7824 u104 104),Z2346,Z2346⟩,Z3718,Z5214⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5279,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1364 u28 28),(R Z6276 u104 104),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2427,Z3830⟩,⟨⟨(R u65 Z428 65),(R Z5409 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1689 65),Z6644,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u52 (R u36 Z2676 36) 52),(R (R Z4823 u76 76) u93 93)⟩,⟨⟨(R Z701 u94 94),(R (R Z5577 u93 93) u117 117),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R Z6851 u68 68) u104 104),(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,(R u126 (R u121 Z2992 121) 126),Z4981⟩,⟨⟨(R u52 Z974 52),(R Z5956 u68 68),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z2213,Z7403,Z2213,Z2213⟩,Z3425,(R (R Z5113 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5325 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6362 u28 28),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z2493,(R Z4105 u117 117)⟩,⟨⟨Z503,(R Z5439 u117 117),Z503,Z503⟩,⟨Z1744,(R Z6731 u68 68),Z1744,Z1744⟩,(R u126 Z2815 126),(R Z4865 u76 76)⟩,⟨⟨Z774,Z5652,Z774,Z774⟩,⟨(R u7 Z1981 7),(R Z6927 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z3057 121),Z5044⟩,⟨⟨Z1076,(R Z6020 u68 68),Z1076,Z1076⟩,⟨Z2248,(R Z7607 u104 104),Z2248,Z2248⟩,Z3519,(R Z5172 u84 84)⟩⟩,⟨⟨⟨Z268,(R Z5349 u90 90),Z268,Z268⟩,⟨(R u62 (R u30 Z1519 30) 62),Z6460,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,Z2592,(R Z4749 u76 76)⟩,⟨⟨Z555,(R Z5512 u93 93),Z555,Z555⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R Z6774 u68 68) u104 104),(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,(R u87 Z2860 87),(R (R Z4900 u76 76) u117 117)⟩,⟨⟨(R u65 Z840 65),Z5772,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u57 Z2086 57),Z7082,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 Z3207 126),(R Z5068 u84 84)⟩,⟨⟨(R Z1128 u94 94),Z6124,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z7763 u28 28),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3645,(R Z5195 u90 90)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z5387 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1602 u79 79) u93 93),(R Z6536 u28 28),(R (R Z1602 u79 79) u93 93),(R (R Z1602 u79 79) u93 93)⟩,Z2659,(R (R (R Z4785 u76 76) u90 90) u93 93)⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),(R Z5554 u93 93),(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨(R u36 Z1831 36),(R (R Z6808 u28 28) u68 68),(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u121 Z2949 121),Z4934⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5832 u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7203,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3326,(R (R Z5085 u84 84) u90 90)⟩,⟨⟨(R Z1206 u23 23),Z6208,(R Z1206 u23 23),(R Z1206 u23 23)⟩,(R u126 Z2382 126),Z3737,(R Z5224 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5289,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1372,Z6300,Z1372,Z1372⟩,(R (R Z2449 u79 79) u103 103),Z3860⟩,⟨⟨Z452,(R (R Z5414 u90 90) u117 117),Z452,Z452⟩,⟨(R u65 Z1698 65),Z6664,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u52 (R u36 Z2680 36) 52),(R (R Z4834 u76 76) u117 117)⟩,⟨⟨(R u7 Z707 7),(R (R Z5581 u93 93) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1928,(R Z6859 u68 68),Z1928,Z1928⟩,(R u57 Z3029 57),Z5010⟩,⟨⟨Z982,(R Z5972 u68 68),Z982,Z982⟩,⟨Z2222,(R Z7452 u28 28),Z2222,Z2222⟩,Z3434,(R Z5140 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5333 u90 90) u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6404,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R (R Z2505 u104 104) u128 128),(R Z4295 u90 90)⟩,⟨⟨Z518,Z5481,Z518,Z518⟩,⟨Z1757,(R (R Z6738 u28 28) u68 68),Z1757,Z1757⟩,Z2825,(R Z4874 u76 76)⟩,⟨⟨Z782,Z5719,Z782,Z782⟩,⟨(R u7 Z1990 7),Z6975,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3071,(R Z5053 u117 117)⟩,⟨⟨Z1082,Z6048,Z1082,Z1082⟩,⟨Z2252,(R Z7707 u104 104),Z2252,Z2252⟩,Z3548,(R (R Z5179 u84 84) u117 117)⟩⟩,⟨⟨⟨Z291,(R Z5367 u90 90),Z291,Z291⟩,⟨Z1557,Z6480,Z1557,Z1557⟩,(R Z2607 u116 116),(R (R Z4758 u76 76) u84 84)⟩,⟨⟨(R Z569 u28 28),(R Z5516 u93 93),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u36 Z1819 36),(R Z6785 u68 68),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u52 Z2885 52),(R (R Z4907 u84 84) u93 93)⟩,⟨⟨(R u65 Z851 65),Z5789,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u121 Z2115 121),Z7096,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R Z3232 u61 61) u64 64),(R Z5072 u84 84)⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),Z6148,(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2295,(R Z7787 u104 104),Z2295,Z2295⟩,Z3689,(R Z5200 u90 90)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z5393 u90 90) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1614,Z6580,Z1614,Z1614⟩,(R Z2663 u116 116),(R (R (R Z4795 u76 76) u90 90) u117 117)⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),(R Z5560 u93 93),(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨(R u52 (R u36 Z1835 36) 52),(R Z6818 u68 68),(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,(R u121 Z2953 121),(R Z4943 u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5846,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2171,Z7227,Z2171,Z2171⟩,Z3357,(R Z5094 u84 84)⟩,⟨⟨(R u87 Z1217 87),Z6224,(R u87 Z1217 87),(R u87 Z1217 87)⟩,(R u126 Z2390 126),Z3757,(R Z5228 u93 93)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5305,Z35,Z35⟩,⟨Z1388,Z6324,Z1388,Z1388⟩,(R (R Z2453 u79 79) u103 103),Z3875⟩,⟨⟨Z461,(R Z5423 u93 93),Z461,Z461⟩,⟨(R u65 Z1704 65),(R Z6688 u104 104),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u52 Z2684 52),(R Z4851 u76 76)⟩,⟨⟨(R u7 Z719 7),(R Z5585 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1957,(R Z6866 u68 68),Z1957,Z1957⟩,(R u57 Z3033 57),Z5027⟩,⟨⟨Z1023,(R Z5988 u68 68),Z1023,Z1023⟩,⟨Z2238,(R Z7491 u28 28),Z2238,Z2238⟩,Z3469,(R Z5157 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5337 u90 90) u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z6420,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,(R u57 Z2518 57),(R (R Z4733 u76 76) u84 84)⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),Z5487,(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨(R Z1761 u100 100),(R Z6750 u68 68),(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2830,(R Z4881 u76 76)⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),Z5736,(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨(R u7 Z1996 7),Z7039,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z3119 u116 116) u128 128),(R (R Z5057 u84 84) u90 90)⟩,⟨⟨Z1114,Z6068,Z1114,Z1114⟩,⟨(R u36 Z2257 36),(R (R Z7743 u28 28) u104 104),(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3570,(R (R Z5183 u84 84) u117 117)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5376 u90 90),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R Z1574 u23 23),Z6500,(R Z1574 u23 23),(R Z1574 u23 23)⟩,(R Z2612 u116 116),(R (R Z4767 u76 76) u84 84)⟩,⟨⟨Z602,(R Z5534 u93 93),Z602,Z602⟩,⟨(R u36 Z1823 36),(R Z6794 u68 68),(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R (R Z2926 u116 116) u128 128),(R Z4919 u84 84)⟩,⟨⟨Z864,Z5804,Z864,Z864⟩,⟨(R u121 Z2123 121),(R (R Z7132 u28 28) u104 104),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z3259 u128 128),(R (R Z5077 u84 84) u90 90)⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),Z6172,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2334,(R Z7803 u104 104),Z2334,Z2334⟩,Z3712,(R (R Z5204 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z5397 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1649,Z6600,Z1649,Z1649⟩,(R u52 Z2668 52),(R (R Z4815 u76 76) u93 93)⟩,⟨⟨Z657,(R Z5564 u93 93),Z657,Z657⟩,⟨(R u36 Z1840 36),(R (R Z6841 u28 28) u68 68),(R u36 Z1840 36),(R u36 Z1840 36)⟩,(R u121 Z2957 121),(R (R Z4948 u90 90) u117 117)⟩,⟨⟨(R Z940 u23 23),Z5860,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z2183,(R Z7256 u28 28),Z2183,Z2183⟩,Z3382,(R (R Z5104 u84 84) u93 93)⟩,⟨⟨(R u57 Z1248 57),Z6244,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2401,Z3762,(R Z5233 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5271,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1341,Z6264,Z1341,Z1341⟩,Z2417,Z3803⟩,⟨⟨(R u65 Z422 65),(R Z5405 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1658 u94 94) u128 128),Z6628,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,(R u52 Z2673 52),(R (R Z4820 u76 76) u93 93)⟩,⟨⟨Z689,(R Z5569 u93 93),Z689,Z689⟩,⟨Z1902,(R (R Z6847 u28 28) u68 68),Z1902,Z1902⟩,(R u121 Z2962 121),(R (R Z4975 u93 93) u117 117)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5869 u117 117),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2207,(R (R Z7357 u28 28) u104 104),Z2207,Z2207⟩,Z3415,(R (R Z5110 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5321 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1393,Z6352,Z1393,Z1393⟩,(R (R Z2480 u46 46) u64 64),Z3885⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5429 u93 93),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u36 Z1726 36),(R Z6718 u68 68),(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R u126 Z2809 126),(R Z4860 u76 76)⟩,⟨⟨Z758,Z5636,Z758,Z758⟩,⟨(R Z1974 u104 104),Z6903,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u121 Z3048 121),Z5039⟩,⟨⟨(R Z1047 u23 23),(R Z6008 u68 68),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R u36 Z2244 36),Z7515,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3503,(R (R Z5168 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5345 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z6440,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,(R u121 Z2548 121),(R Z4745 u76 76)⟩,⟨⟨Z548,Z5507,Z548,Z548⟩,⟨Z1791,(R (R Z6759 u68 68) u104 104),Z1791,Z1791⟩,(R Z2849 u23 23),(R (R Z4894 u76 76) u117 117)⟩,⟨⟨(R u1 Z814 1),Z5762,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2044,(R Z7072 u28 28),Z2044,Z2044⟩,(R u126 Z3197 126),(R Z5065 u84 84)⟩,⟨⟨(R Z1124 u94 94),Z6112,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2271,(R (R Z7754 u28 28) u104 104),Z2271,Z2271⟩,Z3610,(R Z5190 u84 84)⟩⟩,⟨⟨⟨(R u7 Z311 7),(R Z5384 u90 90),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1586,Z6520,Z1586,Z1586⟩,Z2651,(R Z4778 u76 76)⟩,⟨⟨Z623,(R Z5548 u93 93),Z623,Z623⟩,⟨(R u52 (R u36 Z1828 36) 52),(R (R Z6801 u68 68) u104 104),(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,(R u57 Z2946 57),Z4928⟩,⟨⟨Z897,(R Z5828 u117 117),Z897,Z897⟩,⟨Z2136,(R Z7192 u28 28),Z2136,Z2136⟩,Z3320,(R (R Z5082 u84 84) u90 90)⟩,⟨⟨Z1200,Z6192,Z1200,Z1200⟩,Z2347,Z3719,Z5216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5283,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1368,Z6280,Z1368,Z1368⟩,Z2430,Z3833⟩,⟨⟨(R u65 Z430 65),(R Z5410 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1692 65),Z6652,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u52 Z2677 52),(R (R Z4824 u76 76) u93 93)⟩,⟨⟨(R Z702 u94 94),(R Z5578 u93 93),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6856 u68 68),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R u126 (R u121 Z2996 121) 126),Z4985⟩,⟨⟨Z976,(R Z5960 u68 68),Z976,Z976⟩,⟨Z2217,(R Z7445 u28 28),Z2217,Z2217⟩,Z3427,(R (R Z5114 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5327 u90 90) u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z6364 u28 28),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,(R (R Z2501 u104 104) u128 128),(R Z4121 u84 84)⟩,⟨⟨Z514,Z5441,Z514,Z514⟩,⟨Z1746,(R Z6734 u68 68),Z1746,Z1746⟩,(R u126 Z2816 126),(R Z4866 u76 76)⟩,⟨⟨Z777,Z5709,Z777,Z777⟩,⟨(R u7 Z1984 7),(R Z6941 u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z3058 121),Z5048⟩,⟨⟨Z1077,(R Z6028 u68 68),Z1077,Z1077⟩,⟨Z2249,Z7636,Z2249,Z2249⟩,Z3522,(R Z5173 u84 84)⟩⟩,⟨⟨⟨Z269,(R Z5350 u90 90),Z269,Z269⟩,⟨(R u62 (R u30 Z1520 30) 62),Z6468,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,Z2593,(R (R Z4751 u76 76) u84 84)⟩,⟨⟨Z557,(R Z5513 u93 93),Z557,Z557⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z6779 u68 68),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,(R u87 Z2869 87),(R Z4901 u76 76)⟩,⟨⟨(R u65 Z843 65),Z5776,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u57 Z2089 57),Z7083,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R Z5069 u84 84) u117 117)⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),Z6128,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R Z2291 u76 76),(R Z7767 u28 28),(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3649,(R Z5197 u90 90)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z5388 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1606,(R Z6568 u28 28),Z1606,Z1606⟩,(R Z2660 u116 116),(R (R Z4786 u76 76) u90 90)⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z5555 u93 93) u117 117),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u52 (R u36 Z1832 36) 52),(R Z6811 u68 68),(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,(R u121 Z2950 121),Z4935⟩,⟨⟨(R Z913 u84 84),(R Z5834 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7204,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3333,(R (R Z5086 u84 84) u90 90)⟩,⟨⟨(R Z1207 u23 23),Z6212,(R Z1207 u23 23),(R Z1207 u23 23)⟩,(R u126 Z2384 126),Z3738,(R Z5225 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5292,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1373,Z6304,Z1373,Z1373⟩,(R Z2450 u79 79),Z3861⟩,⟨⟨Z453,(R Z5415 u90 90),Z453,Z453⟩,⟨(R u65 Z1700 65),Z6672,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u52 Z2681 52),(R Z4835 u76 76)⟩,⟨⟨(R u7 Z710 7),(R (R Z5582 u93 93) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6860 u68 68),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u57 Z3030 57),Z5015⟩,⟨⟨(R u52 Z983 52),(R Z5976 u68 68),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z2223,(R Z7463 u104 104),Z2223,Z2223⟩,Z3439,(R Z5142 u84 84)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z5334 u90 90) u93 93),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u30 Z1449 30),Z6408,(R u30 Z1449 30),(R u30 Z1449 30)⟩,(R (R Z2506 u104 104) u128 128),(R Z4403 u93 93)⟩,⟨⟨Z519,Z5482,Z519,Z519⟩,⟨Z1758,(R Z6740 u68 68),Z1758,Z1758⟩,Z2826,(R Z4877 u76 76)⟩,⟨⟨Z783,Z5725,Z783,Z783⟩,⟨(R u7 Z1992 7),Z6985,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),Z5054⟩,⟨⟨Z1088,Z6052,Z1088,Z1088⟩,⟨(R u36 Z2253 36),(R Z7737 u28 28),(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3550,(R Z5180 u84 84)⟩⟩,⟨⟨⟨Z292,(R Z5370 u90 90),Z292,Z292⟩,⟨Z1560,Z6484,Z1560,Z1560⟩,(R Z2608 u116 116),(R (R Z4760 u76 76) u84 84)⟩,⟨⟨(R Z570 u28 28),(R (R Z5517 u93 93) u117 117),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u36 Z1820 36),(R Z6786 u68 68),(R u36 Z1820 36),(R u36 Z1820 36)⟩,Z2888,(R Z4911 u84 84)⟩,⟨⟨(R u65 Z853 65),Z5790,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u121 Z2117 121),Z7107,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R Z3234 u61 61) u64 64),(R (R Z5073 u84 84) u90 90)⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),(R Z6152 u104 104),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2310,(R Z7798 u104 104),Z2310,Z2310⟩,Z3707,(R Z5201 u90 90)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z5394 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1637,(R Z6584 u104 104),Z1637,Z1637⟩,(R Z2664 u116 116),(R (R Z4796 u76 76) u90 90)⟩,⟨⟨Z652,(R Z5561 u93 93),Z652,Z652⟩,⟨(R u36 Z1836 36),(R (R Z6829 u28 28) u68 68),(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R u121 Z2954 121),(R Z4944 u90 90)⟩,⟨⟨Z917,Z5850,Z917,Z917⟩,⟨Z2173,(R Z7249 u28 28),Z2173,Z2173⟩,Z3372,(R Z5096 u84 84)⟩,⟨⟨Z1223,Z6232,Z1223,Z1223⟩,(R u126 Z2391 126),Z3758,(R Z5229 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5307 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1389,Z6328,Z1389,Z1389⟩,Z2454,Z3880⟩,⟨⟨Z473,(R Z5424 u93 93),Z473,Z473⟩,⟨Z1706,Z6700,Z1706,Z1706⟩,(R u52 (R u36 Z2685 36) 52),(R Z4852 u76 76)⟩,⟨⟨(R u7 Z720 7),(R Z5586 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1969,(R (R Z6869 u68 68) u104 104),Z1969,Z1969⟩,(R u57 Z3034 57),(R Z5032 u117 117)⟩,⟨⟨Z1032,(R (R Z5992 u28 28) u68 68),Z1032,Z1032⟩,⟨Z2239,Z7494,Z2239,Z2239⟩,Z3471,(R Z5159 u84 84)⟩⟩,⟨⟨⟨Z158,(R (R Z5338 u90 90) u93 93),Z158,Z158⟩,⟨(R u62 (R u30 Z1507 30) 62),Z6424,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,(R u121 Z2535 121),(R Z4734 u76 76)⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z5494,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R Z1762 u100 100),(R Z6751 u68 68),(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2836,(R Z4883 u76 76)⟩,⟨⟨(R (R Z808 u72 72) u79 79),Z5741,(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨(R u7 Z1997 7),(R Z7043 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z3120 u128 128),(R Z5058 u84 84)⟩,⟨⟨Z1115,(R Z6084 u104 104),Z1115,Z1115⟩,⟨(R u36 Z2259 36),(R Z7745 u28 28),(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3572,(R Z5184 u84 84)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5377 u90 90),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R Z1577 u23 23),Z6504,(R Z1577 u23 23),(R Z1577 u23 23)⟩,Z2613,(R (R Z4768 u76 76) u90 90)⟩,⟨⟨Z609,(R Z5539 u93 93),Z609,Z609⟩,⟨(R u52 (R u36 Z1824 36) 52),(R Z6795 u68 68),(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,(R (R Z2928 u104 104) u128 128),(R Z4920 u84 84)⟩,⟨⟨Z875,Z5810,Z875,Z875⟩,⟨(R u121 Z2125 121),(R Z7133 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z3260 u128 128),(R (R Z5078 u84 84) u90 90)⟩,⟨⟨(R u87 (R u71 Z1174 71) 87),Z6176,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2342,(R Z7808 u104 104),Z2342,Z2342⟩,Z3713,(R Z5205 u90 90)⟩⟩,⟨⟨⟨(R u1 Z398 1),(R (R Z5399 u90 90) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1653 u94 94),Z6604,(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R u52 (R u36 Z2669 36) 52),(R (R Z4816 u76 76) u93 93)⟩,⟨⟨Z663,(R Z5565 u93 93),Z663,Z663⟩,⟨Z1871,(R (R Z6842 u28 28) u68 68),Z1871,Z1871⟩,(R u121 Z2958 121),(R Z4949 u90 90)⟩,⟨⟨(R Z942 u23 23),(R Z5864 u117 117),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z2185,(R Z7267 u104 104),Z2185,Z2185⟩,Z3384,(R (R Z5105 u84 84) u93 93)⟩,⟨⟨(R u121 Z1276 121),Z6248,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2402,Z3763,Z5245⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z5274,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1358,Z6268,Z1358,Z1358⟩,Z2425,Z3823⟩,⟨⟨(R u65 Z424 65),(R Z5406 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1659,Z6632,Z1659,Z1659⟩,(R u52 (R u36 Z2674 36) 52),(R (R Z4821 u76 76) u93 93)⟩,⟨⟨Z693,(R Z5570 u93 93),Z693,Z693⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z6848 u68 68),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,(R u121 Z2963 121),(R Z4976 u93 93)⟩,⟨⟨Z971,(R Z5871 u117 117),Z971,Z971⟩,⟨Z2210,(R Z7372 u104 104),Z2210,Z2210⟩,Z3422,(R (R (R Z5111 u84 84) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5323 u90 90) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1427,Z6356,Z1427,Z1427⟩,Z2481,Z3886⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5430 u93 93),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1729,(R Z6719 u68 68),Z1729,Z1729⟩,(R u126 Z2812 126),(R Z4862 u76 76)⟩,⟨⟨Z770,Z5646,Z770,Z770⟩,⟨Z1975,Z6905,Z1975,Z1975⟩,(R u121 Z3055 121),Z5040⟩,⟨⟨(R Z1049 u23 23),(R (R Z6012 u68 68) u104 104),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2246,(R Z7578 u28 28),Z2246,Z2246⟩,Z3505,(R Z5169 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5346 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z6448,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,(R Z2556 u117 117),(R Z4746 u76 76)⟩,⟨⟨Z550,Z5508,Z550,Z550⟩,⟨Z1805,(R (R Z6769 u28 28) u68 68),Z1805,Z1805⟩,Z2856,(R Z4895 u76 76)⟩,⟨⟨(R u1 Z817 1),Z5763,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z2047 36),Z7074,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u126 Z3198 126),(R Z5066 u84 84)⟩,⟨⟨(R Z1126 u94 94),Z6116,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2274,(R (R Z7759 u28 28) u104 104),Z2274,Z2274⟩,Z3613,(R Z5193 u90 90)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u23 23),(R Z5385 u90 90),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u87 Z1588 87),Z6524,(R u87 Z1588 87),(R u87 Z1588 87)⟩,Z2655,(R Z4781 u76 76)⟩,⟨⟨Z625,(R Z5549 u93 93),Z625,Z625⟩,⟨(R u36 Z1829 36),(R Z6803 u68 68),(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R u57 Z2947 57),Z4929⟩,⟨⟨Z909,Z5829,Z909,Z909⟩,⟨(R (R Z2157 u46 46) u58 58),Z7194,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3322,(R (R Z5083 u84 84) u90 90)⟩,⟨⟨(R Z1203 u23 23),(R Z6196 u28 28),(R Z1203 u23 23),(R Z1203 u23 23)⟩,(R u126 Z2377 126),Z3722,Z5221⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5285,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1369,Z6284,Z1369,Z1369⟩,Z2433,Z3840⟩,⟨⟨(R u65 Z431 65),(R (R Z5412 u90 90) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1694 65),(R Z6656 u104 104),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u52 (R u36 Z2678 36) 52),(R (R Z4825 u76 76) u93 93)⟩,⟨⟨(R Z703 u94 94),(R Z5579 u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z6857 u68 68),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,(R u126 (R u121 Z2997 121) 126),Z4988⟩,⟨⟨(R u52 Z977 52),(R Z5964 u68 68),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z2219,(R (R Z7448 u28 28) u104 104),Z2219,Z2219⟩,Z3428,(R Z5121 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5330 u90 90) u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6368,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,(R Z2503 u128 128),(R Z4123 u84 84)⟩,⟨⟨Z515,Z5456,Z515,Z515⟩,⟨Z1755,(R Z6735 u68 68),Z1755,Z1755⟩,(R u126 Z2818 126),(R Z4868 u76 76)⟩,⟨⟨Z779,Z5715,Z779,Z779⟩,⟨(R u7 Z1986 7),Z6946,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z3059 121),Z5050⟩,⟨⟨(R u30 Z1078 30),Z6032,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u36 Z2250 36),(R Z7651 u28 28),(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3545,(R Z5177 u84 84)⟩⟩,⟨⟨⟨Z270,(R Z5363 u90 90),Z270,Z270⟩,⟨Z1553,Z6472,Z1553,Z1553⟩,Z2596,(R (R (R Z4752 u76 76) u84 84) u90 90)⟩,⟨⟨Z559,(R Z5514 u93 93),Z559,Z559⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),(R Z6780 u68 68),(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,(R (R Z2872 u103 103) u117 117),(R Z4904 u84 84)⟩,⟨⟨(R u65 Z845 65),Z5777,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u57 Z2095 57),Z7084,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3211,(R Z5070 u84 84)⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),Z6136,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z7771 u104 104),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3654,(R Z5198 u90 90)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z5389 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u30 Z1608 30),Z6572,(R u30 Z1608 30),(R u30 Z1608 30)⟩,(R Z2661 u116 116),(R (R Z4793 u76 76) u90 90)⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),(R Z5557 u93 93),(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨(R u36 Z1833 36),(R (R Z6813 u68 68) u104 104),(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R u121 Z2951 121),(R (R Z4938 u90 90) u93 93)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5836,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2164,Z7207,Z2164,Z2164⟩,Z3351,(R (R Z5087 u84 84) u90 90)⟩,⟨⟨(R u87 Z1210 87),(R Z6216 u104 104),(R u87 Z1210 87),(R u87 Z1210 87)⟩,(R u126 Z2386 126),Z3754,(R Z5226 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5300,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1375,Z6308,Z1375,Z1375⟩,(R (R Z2451 u79 79) u103 103),Z3866⟩,⟨⟨Z456,(R Z5416 u90 90),Z456,Z456⟩,⟨(R u65 Z1701 65),(R Z6676 u104 104),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u52 (R u36 Z2682 36) 52),(R Z4836 u76 76)⟩,⟨⟨(R u7 Z713 7),(R (R Z5583 u93 93) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z6864 u68 68) u104 104),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u57 Z3031 57),Z5016⟩,⟨⟨(R u52 Z986 52),(R Z5980 u68 68),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z2224,(R Z7469 u104 104),Z2224,Z2224⟩,Z3443,(R Z5149 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5335 u90 90) u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u30 Z1450 30),(R Z6412 u28 28),(R u30 Z1450 30),(R u30 Z1450 30)⟩,Z2507,Z4603⟩,⟨⟨Z535,(R Z5484 u117 117),Z535,Z535⟩,⟨(R Z1759 u100 100),(R Z6741 u68 68),(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2827,(R (R Z4879 u76 76) u117 117)⟩,⟨⟨Z800,Z5726,Z800,Z800⟩,⟨(R u7 Z1993 7),(R (R Z6996 u28 28) u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3107,Z5055⟩,⟨⟨Z1103,Z6056,Z1103,Z1103⟩,⟨Z2255,(R Z7741 u28 28),Z2255,Z2255⟩,Z3568,(R Z5181 u84 84)⟩⟩,⟨⟨⟨Z293,(R Z5371 u90 90),Z293,Z293⟩,⟨Z1566,Z6492,Z1566,Z1566⟩,(R Z2610 u116 116),(R (R Z4762 u76 76) u84 84)⟩,⟨⟨(R Z572 u28 28),(R Z5518 u93 93),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u52 (R u36 Z1821 36) 52),(R (R Z6788 u68 68) u104 104),(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,(R u52 Z2897 52),(R Z4915 u84 84)⟩,⟨⟨(R u65 Z854 65),Z5793,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u121 Z2119 121),(R Z7129 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z3235 u61 61) u64 64),(R (R (R Z5074 u84 84) u90 90) u93 93)⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),Z6160,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7799,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3708,(R Z5202 u90 90)⟩⟩,⟨⟨⟨Z387,(R Z5395 u90 90),Z387,Z387⟩,⟨Z1638,Z6588,Z1638,Z1638⟩,Z2665,(R Z4805 u76 76)⟩,⟨⟨Z653,(R (R Z5562 u93 93) u117 117),Z653,Z653⟩,⟨(R u52 (R u36 Z1837 36) 52),(R (R Z6839 u28 28) u68 68),(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,(R u121 Z2955 121),(R Z4946 u90 90)⟩,⟨⟨Z926,Z5854,Z926,Z926⟩,⟨Z2175,(R (R Z7252 u28 28) u104 104),Z2175,Z2175⟩,Z3373,(R Z5097 u84 84)⟩,⟨⟨Z1235,Z6236,Z1235,Z1235⟩,(R u126 Z2393 126),Z3759,(R (R Z5231 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5309 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1390,(R Z6332 u104 104),Z1390,Z1390⟩,Z2463,Z3881⟩,⟨⟨Z484,(R Z5426 u93 93),Z484,Z484⟩,⟨Z1712,Z6708,Z1712,Z1712⟩,(R u52 (R u36 Z2686 36) 52),(R Z4853 u76 76)⟩,⟨⟨(R u7 Z722 7),Z5631,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1971 u104 104),(R (R Z6874 u68 68) u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u121 Z3045 121),Z5033⟩,⟨⟨Z1041,(R Z5996 u68 68),Z1041,Z1041⟩,⟨Z2241,(R Z7496 u104 104),Z2241,Z2241⟩,Z3472,(R Z5160 u84 84)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z5342 u90 90),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z6428,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,(R u121 Z2541 121),(R (R Z4735 u76 76) u90 90)⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),Z5496,(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨(R Z1764 u100 100),(R (R Z6754 u28 28) u68 68),(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z2837,(R Z4886 u76 76)⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),Z5750,(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,⟨(R u36 Z2036 36),Z7045,(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R (R Z3123 u116 116) u128 128),(R (R Z5059 u84 84) u93 93)⟩,⟨⟨Z1118,Z6100,Z1118,Z1118⟩,⟨(R u36 Z2260 36),(R (R Z7749 u28 28) u104 104),(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3574,(R Z5185 u84 84)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z5379 u90 90),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1578 u23 23),Z6508,(R Z1578 u23 23),(R Z1578 u23 23)⟩,(R u52 Z2620 52),(R (R Z4770 u76 76) u93 93)⟩,⟨⟨Z615,(R Z5540 u93 93),Z615,Z615⟩,⟨(R u36 Z1825 36),(R (R Z6796 u28 28) u68 68),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z4921 u90 90)⟩,⟨⟨Z877,Z5817,Z877,Z877⟩,⟨(R u121 Z2126 121),(R Z7147 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3261 u128 128),(R (R Z5079 u84 84) u90 90)⟩,⟨⟨(R u87 (R u71 Z1175 71) 87),Z6180,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2344,(R Z7809 u104 104),Z2344,Z2344⟩,Z3715,(R Z5206 u90 90)⟩⟩,⟨⟨⟨(R u65 Z415 65),(R Z5400 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z6612 u104 104),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R u52 Z2670 52),(R (R Z4817 u76 76) u93 93)⟩,⟨⟨Z679,(R Z5566 u93 93),Z679,Z679⟩,⟨Z1879,(R (R (R Z6843 u28 28) u68 68) u104 104),Z1879,Z1879⟩,(R u121 Z2959 121),(R Z4950 u90 90)⟩,⟨⟨(R Z943 u23 23),Z5866,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z2186,(R Z7284 u104 104),Z2186,Z2186⟩,Z3385,(R (R Z5107 u84 84) u93 93)⟩,⟨⟨(R u121 Z1277 121),Z6252,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2404,Z3775,Z5260⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19673 ok19673)
