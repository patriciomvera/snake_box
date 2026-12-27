import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s38059 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 15435874315) (lf 90117) (lf 90117)) (node (lf 8338730055520019054755) (lf 116554273030184) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1974479) (lf 1026943868799320160) (lf 1974479) (lf 1974479)) (node (lf 2056371) (lf 138003206307928) (lf 2056371) (lf 2056371))) (node (node (lf 9731907717) (lf 10469310488) (lf 9731907717) (lf 9731907717)) (node (lf 4228243499) (lf 1080980470345105492) (lf 4228243499) (lf 4228243499)) (node (lf 9076770979996205891734) (lf 1130491476795719692) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293453) (lf 7969669054559328321544) (lf 3293453) (lf 3293453))) (node (node (lf 11879587985) (lf 117654858416152) (lf 11879587985) (lf 11879587985)) (node (lf 1432213954964602910) (lf 131956428636256) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 1585320401457315872) (lf 1130514567211335702) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3342663) (lf 738672809240461334) (lf 3342663) (lf 3342663))) (node (node (lf 121506840682651) (lf 116558702395476) (lf 121506840682651) (lf 121506840682651)) (node (lf 1630405) (lf 963886874530332756) (lf 1630405) (lf 1630405)) (node (lf 13282196222757368004648) (lf 1130514568150859812) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3408255) (lf 972878685991010346) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1335431) (lf 125357211574372) (lf 1335431) (lf 1335431)) (node (lf 10846892702916925472774) (lf 126450683035688) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5704933395) (lf 1080990361923174502) (lf 5704933395) (lf 5704933395)) (node (lf 16712130775) (lf 134702925938750) (lf 16712130775) (lf 16712130775))) (node (node (lf 95118293082253) (lf 6040125464) (lf 95118293082253) (lf 95118293082253)) (node (lf 1450033) (lf 125355869323364) (lf 1450033) (lf 1450033)) (node (lf 12691900407449987498008) (lf 1103492968776024076) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3326231) (lf 7969741112153366380552) (lf 3326231) (lf 3326231))) (node (node (lf 14161240211) (lf 125352782102552) (lf 14161240211) (lf 14161240211)) (node (lf 4765294659) (lf 16107159664) (lf 4765294659) (lf 4765294659)) (node (lf 15369789635) (lf 1103489671180615706) (lf 15369789635) (lf 15369789635)) (node (lf 3178841) (lf 8191093047033168429088) (lf 3178841) (lf 3178841))) (node (node (lf 2080595991) (lf 125354795417700) (lf 2080595991) (lf 2080595991)) (node (lf 58829979639883) (lf 8486529211176512684116) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826572574823) (lf 1130511269750145062) (lf 69826572574823) (lf 69826572574823)) (node (lf 136348502523928) (lf 972888582535184458) (lf 136348502523928) (lf 136348502523928)))) (node (node (node (lf 4630618117) (lf 1117009265149542484) (lf 4630618117) (lf 4630618117)) (node (lf 57727649128485) (lf 1117019159478976552) (lf 57727649128485) (lf 57727649128485)) (node (lf 121510599237843) (lf 1103469878763061256) (lf 121510599237843) (lf 121510599237843)) (node (lf 2056413) (lf 1130525565549002822) (lf 2056413) (lf 2056413))) (node (node (lf 647199) (lf 11543756824) (lf 647199) (lf 647199)) (node (lf 8855301943827497320592) (lf 1572970) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1558295504352788506) (lf 1130496974890811412) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3309863) (lf 972852293282758664) (lf 3309863) (lf 3309863))) (node (node (lf 10256524826167014998022) (lf 131951865233448) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11953868503918561476612) (lf 1026943873228505184) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1099008066820260004) (lf 1103478676466827296) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3457381) (lf 7969786163542802956324) (lf 3457381) (lf 3457381))) (node (node (lf 8191210140627843104918) (lf 11543593000) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14832738507) (lf 1117010363385856086) (lf 14832738507) (lf 14832738507)) (node (lf 131957436039342) (lf 1130511270018580522) (lf 131957436039342) (lf 131957436039342)) (node (lf 327687) (lf 1071978764487688286) (lf 327687) (lf 327687)))) (node (node (node (lf 73735) (lf 9060728922) (lf 73735) (lf 73735)) (node (lf 130303739125901) (lf 16107536496) (lf 130303739125901) (lf 130303739125901)) (node (lf 47834326425623) (lf 1130512367248523272) (lf 47834326425623) (lf 47834326425623)) (node (lf 3318163) (lf 1130534362850115672) (lf 3318163) (lf 3318163))) (node (node (lf 1695919) (lf 125357211287576) (lf 1695919) (lf 1695919)) (node (lf 16577405079) (lf 123159664394326) (lf 16577405079) (lf 16577405079)) (node (lf 69825364451359) (lf 1130488178931875862) (lf 69825364451359) (lf 69825364451359)) (node (lf 3522869) (lf 7969732111551181389844) (lf 3522869) (lf 3522869))) (node (node (lf 48930482233365) (lf 15302099044) (lf 48930482233365) (lf 48930482233365)) (node (lf 125908377182341) (lf 954875277229064268) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108016365720846534) (lf 137999447556128) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3457393) (lf 891813892429758502) (lf 3457393) (lf 3457393))) (node (node (lf 1008911880453079184) (lf 112163071557672) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 7449731143) (lf 1080981566769725526) (lf 7449731143) (lf 7449731143)) (node (lf 974899) (lf 1130514568956166192) (lf 974899) (lf 974899)) (lf 11543592971)))) (node (node (node (node (lf 155659) (lf 16107044875) (lf 155659) (lf 155659)) (node (lf 10773348921001831055364) (lf 116555346772008) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1679505) (lf 9150666047623862812768) (lf 1679505) (lf 1679505)) (node (lf 9224480056518695862450) (lf 16845832296) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 221195) (lf 117658213859352) (lf 221195) (lf 221195)) (node (lf 7449600047) (lf 1026938374328189014) (lf 7449600047) (lf 7449600047)) (node (lf 53332287348821) (lf 1130494775330652172) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244303) (lf 7969714090555602108424) (lf 3244303) (lf 3244303))) (node (node (lf 1543675923) (lf 123151745499160) (lf 1543675923) (lf 1543675923)) (node (lf 12953575583) (lf 15301689444) (lf 12953575583) (lf 12953575583)) (node (lf 15101321433) (lf 134700241584150) (lf 15101321433) (lf 15101321433)) (node (lf 3293515) (lf 999900282413105174) (lf 3293515) (lf 3293515))) (node (node (lf 121506840682637) (lf 117658213892182) (lf 121506840682637) (lf 121506840682637)) (node (lf 1630345) (lf 963886875604074580) (lf 1630345) (lf 1630345)) (node (lf 1630363545429098538) (lf 134701181108260) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 136348502523915) (lf 101166881767472) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 1597579) (lf 12886007934) (lf 1597579) (lf 1597579)) (node (lf 10847144907794593103878) (lf 1026943867054456872) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14295916691) (lf 1080990362862747750) (lf 14295916691) (lf 14295916691)) (node (lf 2023639) (lf 1130514570298343492) (lf 2023639) (lf 2023639))) (node (node (lf 6346382602072256233604) (lf 7113867288) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11216124826914795094032) (lf 131952938975338) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 136903762043093) (lf 134699570495500) (lf 136903762043093) (lf 136903762043093)) (node (lf 3277083) (lf 828759097586614280) (lf 3277083) (lf 3277083))) (node (node (lf 10182981044251920580612) (lf 8456585240) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 13624713411) (lf 112163071803468) (lf 13624713411) (lf 13624713411)) (node (lf 1035953273856082082) (lf 1103500666297057306) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3391835) (lf 972878685319921696) (lf 3391835) (lf 3391835))) (node (node (lf 6375596055) (lf 126454307209318) (lf 6375596055) (lf 6375596055)) (node (lf 99740291233317385788735498) (lf 1035944469642133588) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076833871) (lf 1130514568285077542) (lf 61030076833871) (lf 61030076833871)) (node (lf 11544002699) (lf 1071975470918910040) (lf 11544002699) (lf 11544002699)))) (node (node (node (lf 9463472261) (lf 1035945568885194763) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 8456585256) (lf 1400875) (lf 1400875)) (node (lf 119311307415701) (lf 1103473177297993736) (lf 119311307415701) (lf 119311307415701)) (node (lf 137455329968348) (lf 1130534361642156102) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 1187975) (lf 14362001432) (lf 1187975) (lf 1187975)) (node (lf 1466531) (lf 116561923440716) (lf 1466531) (lf 1466531)) (node (lf 15101304989) (lf 138001058529300) (lf 15101304989) (lf 15101304989)) (node (lf 3244331) (lf 101164465848332) (lf 3244331) (lf 3244331))) (node (node (lf 10256777031044682629126) (lf 112161730035788) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 15369543875) (lf 123158188245088) (lf 15369543875) (lf 15369543875)) (node (lf 1892455) (lf 1103486373048336416) (lf 1892455) (lf 1892455)) (node (lf 3457383) (lf 8191327236412815376420) (lf 3457383) (lf 3457383))) (node (node (lf 10625756950164884619280) (lf 1572904) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 121509793849485) (lf 1008923971389489238) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129856913457) (lf 1130525563669954602) (lf 62129856913457) (lf 62129856913457)) (lf 116557292929064))) (node (node (node (lf 1122439) (lf 1080987064931844192) (lf 1122439) (lf 1122439)) (node (lf 130303739076749) (lf 12886311002) (lf 130303739076749) (lf 130303739076749)) (node (lf 103367511432038939215052822) (lf 1130522262853320712) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3514795) (lf 134706147213416) (lf 3514795) (lf 3514795))) (node (node (lf 2214731789) (lf 112158642372632) (lf 2214731789) (lf 2214731789)) (node (lf 12819161239) (lf 136353804124246) (lf 12819161239) (lf 12819161239)) (node (lf 105785658223678075989245982) (lf 1130493676490096662) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3309887) (lf 7969759133148945661972) (lf 3309887) (lf 3309887))) (node (node (lf 1270031589404983306) (lf 16644276344) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 56630687948871) (lf 8265105227498765598796) (lf 56630687948871) (lf 56630687948871)) (node (lf 1108016365720617126) (lf 1130494776941264932) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3252619) (lf 101166210678822) (lf 3252619) (lf 3252619))) (node (node (lf 2885984291) (lf 123158187999272) (lf 2885984291) (lf 2885984291)) (node (lf 1827023) (lf 1080989262411497562) (lf 1827023) (lf 1827023)) (node (lf 1666396739890462770) (lf 1130525564072607792) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1572875)))) (node (node (node (node (lf 548899) (lf 16644137080) (lf 548899) (lf 548899)) (node (lf 125355869642914) (lf 117653784674344) (lf 125355869642914) (lf 125355869642914)) (node (lf 1974497) (lf 8855473108646722584676) (lf 1974497) (lf 1974497)) (node (lf 2023543) (lf 1130511271360757822) (lf 2023543) (lf 2023543))) (node (node (lf 1269899) (lf 10469851160) (lf 1269899) (lf 1269899)) (node (lf 16040468655) (lf 11543593050) (lf 16040468655) (lf 16040468655)) (node (lf 53332287348761) (lf 1130500272888872972) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195157) (lf 6493992579054663139336) (lf 3195157) (lf 3195157))) (node (node (lf 10134659219) (lf 1035951066443415576) (lf 10134659219) (lf 10134659219)) (node (lf 106115691323553) (lf 15435907174) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101304993) (lf 1130493676758532122) (lf 15101304993) (lf 15101304993)) (node (lf 3375445) (lf 8191327228716233981974) (lf 3375445) (lf 3375445))) (node (node (lf 990879889489084556) (lf 117658214187094) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14564237449) (lf 1008922871206723668) (lf 14564237449) (lf 14564237449)) (node (lf 16175177901) (lf 1103475378334548006) (lf 16175177901) (lf 16175177901)) (node (lf 2684551179) (lf 104465953521726) (lf 2684551179) (lf 2684551179)))) (node (node (node (lf 7158066364012550996100) (lf 963886877550231636) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 123153758814248) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1744981) (lf 1117024657439916144) (lf 1744981) (lf 1744981)) (node (lf 206716307161176) (lf 134703328591940) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 253969) (lf 1409048) (lf 253969) (lf 253969)) (node (lf 132503030849709) (lf 131952939090032) (lf 132503030849709) (lf 132503030849709)) (node (lf 15101272277) (lf 1130485979774369812) (lf 15101272277) (lf 15101272277)) (node (lf 3244321) (lf 891813890416492552) (lf 3244321) (lf 3244321))) (node (node (lf 954848892909928580) (lf 1277992) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 14161600707) (lf 116561118478420) (lf 14161600707) (lf 14161600707)) (node (lf 1603338648727339076) (lf 137999044902938) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3277151) (lf 972865487422292000) (lf 3277151) (lf 3277151))) (node (node (lf 12819112095) (lf 12886310952) (lf 12819112095) (lf 12819112095)) (node (lf 112163810721930) (lf 1080980466318524500) (lf 112163810721930) (lf 112163810721930)) (node (lf 69826438291535) (lf 134701315325990) (lf 69826438291535) (lf 69826438291535)) (node (lf 12886179975) (lf 8781560015069509140550) (lf 12886179975) (lf 12886179975)))) (node (node (node (lf 10000375941) (lf 117656804900950) (lf 10000375941) (lf 10000375941)) (node (lf 10994736874783047434250) (lf 13691617356) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 9002984002601856041108) (lf 1130500272620437512) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1720444884563509310) (lf 134703731245130) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1302667) (lf 15435874328) (lf 1302667) (lf 1302667)) (node (lf 303125) (lf 136353133035596) (lf 303125) (lf 303125)) (node (lf 1826911) (lf 1130512368053829652) (lf 1826911) (lf 1826911)) (node (lf 3178801) (lf 7969669061156398088212) (lf 3178801) (lf 3178801))) (node (node (lf 963857191810515078) (lf 125355869569124) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 14295867589) (lf 125357211500644) (lf 14295867589) (lf 14295867589)) (node (lf 61029808365639) (lf 1103490771094913056) (lf 61029808365639) (lf 61029808365639)) (node (lf 3441003) (lf 828755801064947750) (lf 3441003) (lf 3441003))) (node (node (lf 123705863954589) (lf 737320) (lf 123705863954589) (lf 123705863954589)) (node (lf 14832738445) (lf 8486529212276024311894) (lf 14832738445) (lf 14832738445)) (node (lf 202317723664432) (lf 134702523875376) (lf 202317723664432) (lf 202317723664432)) (lf 126450682626059))) (node (node (node (lf 1122313) (lf 126452897759334) (lf 1122313) (lf 1122313)) (node (lf 1062944631225090188) (lf 12886311018) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311441649815) (lf 137997836943368) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227913) (lf 6124985639985762959368) (lf 3227913) (lf 3227913))) (node (node (lf 3288604689) (lf 1035944469373550616) (lf 3288604689) (lf 3288604689)) (node (lf 1107989974287270038) (lf 15435874394) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1008928926440472734) (lf 1130500273559961622) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3195205) (lf 7969903248337021779988) (lf 3195205) (lf 3195205))) (node (node (lf 87421711769747) (lf 125357211746404) (lf 87421711769747) (lf 87421711769747)) (node (lf 12027736550504854511622) (lf 8486529206778466173004) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 57731273498665) (lf 134702523777060) (lf 57731273498665) (lf 57731273498665)) (node (lf 3449251) (lf 909818391173873702) (lf 3449251) (lf 3449251))) (node (node (lf 11476967587) (lf 136352327729192) (lf 11476967587) (lf 11476967587)) (node (lf 16040714443) (lf 126452293746778) (lf 16040714443) (lf 16040714443)) (node (lf 2007251) (lf 134702926594110) (lf 2007251) (lf 2007251)) (lf 14228217940)))) (node (node (node (node (lf 1204357) (lf 112163072041036) (lf 1204357) (lf 1204357)) (node (lf 125355869642884) (lf 1117010363385823272) (lf 125355869642884) (lf 125355869642884)) (node (lf 1080987069697327248) (lf 125352782151780) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 8523800679) (lf 1103500668712976446) (lf 8523800679) (lf 8523800679))) (node (node (lf 1206973497100812292) (lf 11543052312) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12819226791) (lf 1117015864433901664) (lf 12819226791) (lf 12819226791)) (node (lf 66526426865689) (lf 1130507969470382092) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211543) (lf 738665112659066888) (lf 3211543) (lf 3211543))) (node (node (lf 10403111059) (lf 123153758814232) (lf 10403111059) (lf 10403111059)) (node (lf 106115624272032) (lf 16107044970) (lf 106115624272032) (lf 106115624272032)) (node (lf 6913040483) (lf 1130500273828397082) (lf 6913040483) (lf 6913040483)) (node (lf 3490133) (lf 828753601236353050) (lf 3490133) (lf 3490133))) (node (node (lf 2214846491) (lf 10470015066) (lf 2214846491) (lf 2214846491)) (node (lf 50033081294923) (lf 8486511196778003169364) (lf 50033081294923) (lf 50033081294923)) (node (lf 1957999) (lf 134702523793446) (lf 1957999) (lf 1957999)) (node (lf 12886007832) (lf 972886383511928902) (lf 12886007832) (lf 12886007832)))) (node (node (node (lf 2483101701) (lf 1026937272333533268) (lf 2483101701) (lf 2483101701)) (node (lf 26940786663433) (lf 1117018059967332392) (lf 26940786663433) (lf 26940786663433)) (node (lf 1531272257522515988) (lf 1130484879457419272) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1121531563521802424) (lf 1130514570432561222) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 385035) (lf 123156845821976) (lf 385035) (lf 385035)) (node (lf 132503030833297) (lf 1572954) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232909840411) (lf 1103472078591655956) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162407) (lf 1071957875511640072) (lf 3162407) (lf 3162407))) (node (node (lf 116558702747780) (lf 123155772080168) (lf 116558702747780) (lf 116558702747780)) (node (lf 1613893) (lf 117660629942358) (lf 1613893) (lf 1613893)) (node (lf 130307497681093) (lf 1103473178908606496) (lf 130307497681093) (lf 130307497681093)) (node (lf 3490145) (lf 7969741127546529169444) (lf 3490145) (lf 3490145))) (node (node (lf 14966579355) (lf 11543461928) (lf 14966579355) (lf 14966579355)) (node (lf 182524098199620) (lf 1008923970718351446) (lf 182524098199620) (lf 182524098199620)) (node (lf 132507192058031) (lf 1130500274902138922) (lf 132507192058031) (lf 132507192058031)) (node (lf 126454307315814) (lf 1071965570348154950) (lf 126454307315814) (lf 126454307315814)))) (node (node (node (lf 13221666949) (lf 7114276871) (lf 13221666949) (lf 13221666949)) (node (lf 95668988559498) (lf 15033794656) (lf 95668988559498) (lf 95668988559498)) (node (lf 52232775721031) (lf 1130507969201946632) (lf 52232775721031) (lf 52232775721031)) (node (lf 3252619) (lf 1103503968992739416) (lf 3252619) (lf 3252619))) (node (node (lf 1433735) (lf 1032216) (lf 1433735) (lf 1433735)) (node (lf 12819308711) (lf 131955623329876) (lf 12819308711) (lf 12819308711)) (node (lf 69825498701911) (lf 1130525562193559572) (lf 69825498701911) (lf 69825498701911)) (node (lf 3309873) (lf 828750302298767380) (lf 3309873) (lf 3309873))) (node (node (lf 18143619768329) (lf 13691486284) (lf 18143619768329) (lf 18143619768329)) (node (lf 15369543813) (lf 131954281152618) (lf 15369543813) (lf 15369543813)) (node (lf 131407143526567) (lf 1103500666699710496) (lf 131407143526567) (lf 131407143526567)) (node (lf 3309935) (lf 8191147093527231856678) (lf 3309935) (lf 3309935))) (node (node (lf 123708011454609) (lf 868392) (lf 123708011454609) (lf 123708011454609)) (node (lf 5302214727) (lf 9150621006130030886998) (lf 5302214727) (lf 5302214727)) (node (lf 16175177905) (lf 1103489672657010736) (lf 16175177905) (lf 16175177905)) (lf 1409163))) (node (node (node (lf 9739988966106397196292) (lf 126452293746699) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3288719399) (lf 1117004869317623884) (lf 3288719399) (lf 3288719399)) (node (lf 135804116066455) (lf 1130485979237498892) (lf 135804116066455) (lf 135804116066455)) (node (lf 3178765) (lf 7969660047360073564168) (lf 3178765) (lf 3178765))) (node (node (lf 1187981) (lf 116556688949272) (lf 1187981) (lf 1187981)) (node (lf 16711688377) (lf 1032282) (lf 16711688377) (lf 16711688377)) (node (lf 122609909481630) (lf 1103489670912180246) (lf 122609909481630) (lf 122609909481630)) (node (lf 3211591) (lf 7969714098252183502870) (lf 3211591) (lf 3211591))) (node (node (lf 85772310036618) (lf 112160656048204) (lf 85772310036618) (lf 85772310036618)) (node (lf 15503843527) (lf 9150621000632472748108) (lf 15503843527) (lf 15503843527)) (node (lf 66528037642341) (lf 1103489671851704356) (lf 66528037642341) (lf 66528037642341)) (node (lf 3219847) (lf 8781623047872106397734) (lf 3219847) (lf 3219847))) (node (node (lf 12013854883) (lf 112157300195368) (lf 12013854883) (lf 12013854883)) (node (lf 1695949) (lf 136347898544218) (lf 1695949) (lf 1695949)) (node (lf 2023635) (lf 138001998348358) (lf 2023635) (lf 2023635)) (lf 737291))))) (node (node (node (node (node (lf 155653) (lf 868359) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 1008922871206674472) (lf 1351717) (lf 1351717)) (node (lf 16175079631) (lf 8855473106447699329120) (lf 16175079631) (lf 16175079631)) (node (lf 1859795) (lf 134705074077790) (lf 1859795) (lf 1859795))) (node (node (lf 79174032212100) (lf 11544002584) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449468971) (lf 1117009267364134996) (lf 7449468971) (lf 7449468971)) (node (lf 9076798002144061472918) (lf 1103472078054785036) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326221) (lf 8191029983444245594120) (lf 3326221) (lf 3326221))) (node (node (lf 1319057) (lf 1080981565829988376) (lf 1319057) (lf 1319057)) (node (lf 1432213954964602910) (lf 136354475212896) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 1585320401457315872) (lf 1103500666028621846) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3162443) (lf 828753600967917590) (lf 3162443) (lf 3162443))) (node (node (lf 86322065875085) (lf 1080980469271363668) (lf 86322065875085) (lf 86322065875085)) (node (lf 14564253893) (lf 8265105231896812109908) (lf 14564253893) (lf 14564253893)) (node (lf 61030076801067) (lf 1103500666968145956) (lf 61030076801067) (lf 61030076801067)) (node (lf 3441023) (lf 101166479114282) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1597575) (lf 126456723202150) (lf 1597575) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 7114276904) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107619411) (lf 1117019159479009382) (lf 6107619411) (lf 6107619411)) (node (lf 2040055) (lf 138001460822078) (lf 2040055) (lf 2040055))) (node (node (lf 95118293049477) (lf 123151745089560) (lf 95118293049477) (lf 95118293049477)) (node (lf 62125695688745) (lf 126455380787302) (lf 62125695688745) (lf 62125695688745)) (node (lf 12691900407449987481624) (lf 1130514566540247052) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3162395) (lf 8191102041038283653128) (lf 3162395) (lf 3162395))) (node (node (lf 7748434236364146507923) (lf 1080990361923141656) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 5033730115) (lf 16644030584) (lf 5033730115) (lf 5033730115)) (node (lf 15369789603) (lf 1130511268944838682) (lf 15369789603) (lf 15369789603)) (node (lf 3277145) (lf 738678306798600224) (lf 3277145) (lf 3277145))) (node (node (lf 4228112411) (lf 1080989265364385892) (lf 4228112411) (lf 4228112411)) (node (lf 58829979607107) (lf 8855464092651374805076) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826572574799) (lf 1103490771497566246) (lf 69826572574799) (lf 69826572574799)) (node (lf 136348770959384) (lf 111063023288394) (lf 136348770959384) (lf 136348770959384)))) (node (node (node (lf 2483200005) (lf 117656804606038) (lf 2483200005) (lf 2483200005)) (node (lf 57727112224777) (lf 126452293746728) (lf 57727112224777) (lf 57727112224777)) (node (lf 119311307530389) (lf 1130491476527284232) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007277) (lf 134703462809670) (lf 2007277) (lf 2007277))) (node (node (lf 647215) (lf 1572888) (lf 647215) (lf 647215)) (node (lf 1080969475564880016) (lf 16107700336) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 12765570287405265141786) (lf 1103478675661520916) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3457321) (lf 999873891047030792) (lf 3457321) (lf 3457321))) (node (node (lf 84023517438318590189256710) (lf 10470015016) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11953940561512599404548) (lf 1035951072483262560) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1099004218327990436) (lf 1130500274231050272) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3506533) (lf 792723701350400036) (lf 3506533) (lf 3506533))) (node (node (lf 1318945) (lf 131952938975272) (lf 1318945) (lf 1318945)) (node (lf 15906480331) (lf 117656200626262) (lf 15906480331) (lf 15906480331)) (node (lf 1080995317645164718) (lf 1130512369530224682) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1105960))) (node (node (node (lf 188423) (lf 1026943869403299936) (lf 188423) (lf 188423)) (node (lf 97318390243469) (lf 16644407416) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232641372183) (lf 1103492968507588616) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326211) (lf 134705073422430) (lf 3326211) (lf 3326211))) (node (node (lf 7600842271574581133446) (lf 12885934104) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819259559) (lf 126458199326806) (lf 12819259559) (lf 12819259559)) (node (lf 69825364418639) (lf 1103469879702585366) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211583) (lf 6494001592850987663380) (lf 3211583) (lf 3211583))) (node (node (lf 48929945329673) (lf 15436316774) (lf 48929945329673) (lf 48929945329673)) (node (lf 8412670172895966150788) (lf 8265096220299510841420) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1108016365720846502) (lf 1103512761327796256) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3482023) (lf 909828290939273254) (lf 3482023) (lf 3482023))) (node (node (lf 1008911880453062800) (lf 116561118134312) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 7449862223) (lf 1117010363788755030) (lf 7449862223) (lf 7449862223)) (node (lf 811091) (lf 1103500667773452336) (lf 811091) (lf 811091)) (lf 11543863402)))) (node (node (node (node (lf 286731) (lf 16107266160) (lf 286731) (lf 286731)) (node (lf 125905692565667) (lf 1080980466318344232) (lf 125905692565667) (lf 125905692565667)) (node (lf 16175079629) (lf 1080987064327864416) (lf 16175079629) (lf 16175079629)) (node (lf 2040053) (lf 134706147819630) (lf 2040053) (lf 2040053))) (node (node (lf 352267) (lf 123155772080152) (lf 352267) (lf 352267)) (node (lf 11879702699) (lf 1035945573582946390) (lf 11879702699) (lf 11879702699)) (node (lf 66526426882133) (lf 1103475376589717516) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260687) (lf 8191075019440519381000) (lf 3260687) (lf 3260687))) (node (node (lf 1812111379) (lf 131948912263192) (lf 1812111379) (lf 1812111379)) (node (lf 105565935485086) (lf 131956697071716) (lf 105565935485086) (lf 105565935485086)) (node (lf 123710025179297) (lf 137998776467478) (lf 123710025179297) (lf 123710025179297)) (node (lf 3375437) (lf 101165136936982) (lf 3375437) (lf 3375437))) (node (node (lf 121506572181645) (lf 1008923974744932438) (lf 121506572181645) (lf 121506572181645)) (node (lf 14564253833) (lf 8855401042256591503444) (lf 14564253833) (lf 14564253833)) (node (lf 1630363545428901930) (lf 137999715991588) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 10470088728) (lf 8191327243009885143088) (lf 10470088728) (lf 10470088728)))) (node (node (node (lf 1335443) (lf 12885934091) (lf 1335443) (lf 1335443)) (node (lf 11745419427) (lf 1035951066443415592) (lf 11745419427) (lf 11745419427)) (node (lf 14430134467) (lf 1117019159881777254) (lf 14430134467) (lf 14430134467)) (node (lf 2039929) (lf 1103500669115629636) (lf 2039929) (lf 2039929))) (node (node (lf 7526974222789667537028) (lf 131948911853592) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1369155862660497424) (lf 136350985551978) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 15101272279) (lf 1103512759985618956) (lf 15101272279) (lf 15101272279)) (node (lf 3293467) (lf 7969786148149640167432) (lf 3293467) (lf 3293467))) (node (node (lf 117108525670547) (lf 1117024657037197336) (lf 117108525670547) (lf 117108525670547)) (node (lf 14161584323) (lf 112163071967308) (lf 14161584323) (lf 14161584323)) (node (lf 1876069) (lf 1130522264061280282) (lf 1876069) (lf 1876069)) (node (lf 3440987) (lf 999900283084193824) (lf 3440987) (lf 3440987))) (node (node (lf 6375858207) (lf 131951865233514) (lf 6375858207) (lf 6375858207)) (node (lf 927853687049044106) (lf 8855473099850629562452) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 61030076833839) (lf 1103500667102363686) (lf 61030076833839) (lf 61030076833839)) (node (lf 1278087) (lf 122058139566174) (lf 1278087) (lf 1278087)))) (node (node (node (lf 10000343173) (lf 117654858416139) (lf 10000343173) (lf 10000343173)) (node (lf 1342097980609806346) (lf 1117024657037197352) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 121510330671253) (lf 1130494775062216712) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826438225983) (lf 1103500669518282826) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1302673) (lf 737304) (lf 1302673) (lf 1302673)) (node (lf 1466515) (lf 13690945612) (lf 1466515) (lf 1466515)) (node (lf 14832804045) (lf 1130507970007253012) (lf 14832804045) (lf 14832804045)) (node (lf 3260715) (lf 972854492306014220) (lf 3260715) (lf 3260715))) (node (node (lf 10671546515) (lf 116559776546900) (lf 10671546515) (lf 10671546515)) (node (lf 117111747289283) (lf 1035953271506518116) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029942616135) (lf 1130507970812559392) (lf 61029942616135) (lf 61029942616135)) (node (lf 3309929) (lf 972867686445547556) (lf 3309929) (lf 3309929))) (node (node (lf 1297089471455674384) (lf 13690830888) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 130305886871693) (lf 8855446079352376918102) (lf 130305886871693) (lf 130305886871693)) (node (lf 202317723713640) (lf 134701583761450) (lf 202317723713640) (lf 202317723713640)) (lf 116557561364520))) (node (node (node (lf 1237127) (lf 1117015861950873696) (lf 1237127) (lf 1237127)) (node (lf 792728653582860428) (lf 123158188621920) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311441748119) (lf 1103503963624030216) (lf 119311441748119) (lf 119311441748119)) (node (lf 3383707) (lf 138004682096744) (lf 3383707) (lf 3383707))) (node (node (lf 3288473613) (lf 963886874261880856) (lf 3288473613) (lf 3288473613)) (node (lf 16577454231) (lf 14362329174) (lf 16577454231) (lf 16577454231)) (node (lf 123710025162959) (lf 1130494776001740822) (lf 123710025162959) (lf 123710025162959)) (node (lf 3350935) (lf 792714905257377812) (lf 3350935) (lf 3350935))) (node (node (lf 10404368998033136959498) (lf 1278078) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12027664488512300269574) (lf 9150548943038434689100) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9076870067985174806694) (lf 1103475378200330276) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375481) (lf 1071957877524906022) (lf 3375481) (lf 3375481))) (node (node (lf 2886000675) (lf 125357211287592) (lf 2886000675) (lf 2886000675)) (node (lf 1958095) (lf 1117018059967332442) (lf 1958095) (lf 1958095)) (node (lf 2023669) (lf 134701986414640) (lf 2023669) (lf 2023669)) (lf 1573003)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1106046) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 1008923970718318632) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1843345) (lf 9150621013826612281444) (lf 1843345) (lf 1843345)) (node (lf 8523817079) (lf 1103490773108179006) (lf 8523817079) (lf 8523817079))) (node (node (lf 1400971) (lf 131951865233432) (lf 1400971) (lf 1400971)) (node (lf 11745452199) (lf 136350985551962) (lf 11745452199) (lf 11745452199)) (node (lf 66526426882073) (lf 134702523580428) (lf 66526426882073) (lf 66526426882073)) (node (lf 3227925) (lf 828752500516749320) (lf 3227925) (lf 3227925))) (node (node (lf 10403094675) (lf 123152416636952) (lf 10403094675) (lf 10403094675)) (node (lf 106115288670369) (lf 131956831289446) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101272225) (lf 1130494776270176282) (lf 15101272225) (lf 15101272225)) (node (lf 3391829) (lf 972859989864153110) (lf 3391829) (lf 3391829))) (node (node (lf 990878240020267148) (lf 123155772080218) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1777801) (lf 116555346821204) (lf 1777801) (lf 1777801)) (node (lf 15906676941) (lf 1130496976098770982) (lf 15906676941) (lf 15906676941)) (node (lf 9328459800) (lf 972885284000301124) (lf 9328459800) (lf 9328459800)))) (node (node (node (lf 1089541) (lf 963886877818667092) (lf 1089541) (lf 1089541)) (node (lf 26940786663461) (lf 1035953265466703912) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933972369429) (lf 1103458883646619656) (lf 48933972369429) (lf 48933972369429)) (node (lf 206716307046488) (lf 1103512763743715396) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 385041) (lf 112161729380376) (lf 385041) (lf 385041)) (node (lf 132504104607919) (lf 13691781196) (lf 132504104607919) (lf 132504104607919)) (node (lf 16711885013) (lf 1130488178797658132) (lf 16711885013) (lf 16711885013)) (node (lf 3277089) (lf 972878683709308936) (lf 3277089) (lf 3277089))) (node (node (lf 116558702747794) (lf 116558702215208) (lf 116558702747794) (lf 116558702747794)) (node (lf 14161633475) (lf 117660629811286) (lf 14161633475) (lf 14161633475)) (node (lf 1603338648727339044) (lf 1130534358689366042) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3318163) (lf 999887085186564128) (lf 3318163) (lf 3318163))) (node (node (lf 14966595743) (lf 112161729380392) (lf 14966595743) (lf 14966595743)) (node (lf 113263322349706) (lf 116556689129556) (lf 113263322349706) (lf 113263322349706)) (node (lf 110620845065368920025317422) (lf 137999850209318) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 12886179979) (lf 8781623065464292442182) (lf 12886179979) (lf 12886179979)))) (node (node (node (lf 11074117765) (lf 123154362794074) (lf 11074117765) (lf 11074117765)) (node (lf 783720904639398026) (lf 14228488276) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 9003002017000365523092) (lf 134702523547656) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3187075) (lf 138002266128458) (lf 3187075) (lf 3187075))) (node (node (lf 1433739) (lf 868376) (lf 1433739) (lf 1433739)) (node (lf 169328146415636) (lf 117661971955796) (lf 169328146415636) (lf 169328146415636)) (node (lf 53332690034775) (lf 1130514567077117972) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211569) (lf 8191029990041315360788) (lf 3211569) (lf 3211569))) (node (node (lf 18143619768341) (lf 136350985846904) (lf 18143619768341) (lf 18143619768341)) (node (lf 15369609413) (lf 126456722964582) (lf 15369609413) (lf 15369609413)) (node (lf 61029808136231) (lf 1130512368859136032) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457387) (lf 8781415882289246978086) (lf 3457387) (lf 3457387))) (node (node (lf 106113677893777) (lf 15033172008) (lf 106113677893777) (lf 106113677893777)) (node (lf 15906480269) (lf 8855464093750886432854) (lf 15906480269) (lf 15906480269)) (node (lf 16175194349) (lf 138001058758704) (lf 16175194349) (lf 16175194349)) (lf 126453166161960))) (node (node (node (lf 22541666164741) (lf 126453166194790) (lf 22541666164741) (lf 22541666164741)) (node (lf 1062946280693858444) (lf 136352328155256) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 135804250415255) (lf 1103512759717183496) (lf 135804250415255) (lf 135804250415255)) (node (lf 3260681) (lf 6493920521460625080328) (lf 3260681) (lf 3260681))) (node (node (lf 9731940489) (lf 116555346771992) (lf 9731940489) (lf 9731940489)) (node (lf 1107986675349635222) (lf 868442) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 123160269340830) (lf 134702523662358) (lf 123160269340830) (lf 123160269340830)) (node (lf 3227973) (lf 972858890352525332) (lf 3227973) (lf 3227973))) (node (node (lf 711654513434574986) (lf 126456723374182) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 98531217821735768159698950) (lf 8855464088253328293964) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642343) (lf 138001058660388) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473785) (lf 8781559997477323096102) (lf 3473785) (lf 3473785))) (node (node (lf 12013838499) (lf 12885934120) (lf 12013838499) (lf 12013838499)) (node (lf 14966972615) (lf 131948912394330) (lf 14966972615) (lf 14966972615)) (node (lf 2007219) (lf 138001461477438) (lf 2007219) (lf 2007219)) (lf 14362402902)))) (node (node (node (node (lf 1335429) (lf 116561118552148) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 117656200593448) (lf 1368103) (lf 1368103)) (node (lf 1728595) (lf 9150666049822886068324) (lf 1728595) (lf 1728595)) (node (lf 8523800663) (lf 1130522266477199422) (lf 8523800663) (lf 8523800663))) (node (node (lf 9887797105876965343236) (lf 327704) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16040452263) (lf 1035953270164340836) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769369) (lf 1103489670241091596) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227927) (lf 8781388844198808289288) (lf 3227927) (lf 3227927))) (node (node (lf 12013723795) (lf 1035953265466703896) (lf 12013723795) (lf 12013723795)) (node (lf 106115624206496) (lf 16643981418) (lf 106115624206496) (lf 106115624206496)) (node (lf 7181475939) (lf 134702523695130) (lf 7181475939) (lf 7181475939)) (node (lf 3359063) (lf 972878684917268506) (lf 3359063) (lf 3359063))) (node (node (lf 2214846487) (lf 1026943870812586080) (lf 2214846487) (lf 2214846487)) (node (lf 58829174317131) (lf 8855446078252865290324) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129856929895) (lf 138001058676774) (lf 62129856929895) (lf 62129856929895)) (node (lf 117656804573208) (lf 999907981276201030) (lf 117656804573208) (lf 117656804573208)))) (node (node (node (lf 4630585349) (lf 1026937272601968724) (lf 4630585349) (lf 4630585349)) (node (lf 57727649128487) (lf 125352782102568) (lf 57727649128487) (lf 57727649128487)) (node (lf 12544182333624451366932) (lf 1103464381204840456) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1121531563521802424) (lf 1103500669249847366) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 647179) (lf 125355869110296) (lf 647179) (lf 647179)) (node (lf 132504104607889) (lf 15033958496) (lf 132504104607889) (lf 132504104607889)) (node (lf 1558297154224275530) (lf 1130493676355878932) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211559) (lf 882780300735184904) (lf 3211559) (lf 3211559))) (node (node (lf 1237015) (lf 125354795368488) (lf 1237015) (lf 1237015)) (node (lf 55531042021443) (lf 123158187999322) (lf 55531042021443) (lf 55531042021443)) (node (lf 130307497681061) (lf 1130494776672829472) (lf 130307497681061) (lf 130307497681061)) (node (lf 3514795) (lf 747687705076613156) (lf 3514795) (lf 3514795))) (node (node (lf 12819095703) (lf 123156845821992) (lf 12819095703) (lf 12819095703)) (node (lf 1495237412451287052) (lf 1026938369496268886) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131957436235982) (lf 134702523826218) (lf 131957436235982) (lf 131957436235982)) (node (lf 136349911965816) (lf 1071967769371410506) (lf 136349911965816) (lf 136349911965816)))) (node (node (node (lf 13221798021) (lf 7114276875) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292645) (lf 15302230116) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232775720983) (lf 1103489669972656136) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260675) (lf 1130525566756962392) (lf 3260675) (lf 3260675))) (node (node (lf 1695879) (lf 112163071557656) (lf 1695879) (lf 1695879)) (node (lf 12819308695) (lf 136353669906516) (lf 12819308695) (lf 12819308695)) (node (lf 52232909938767) (lf 134700107366420) (lf 52232909938767) (lf 52232909938767)) (node (lf 3391797) (lf 7969714097152671875092) (lf 3391797) (lf 3391797))) (node (node (lf 48930482233367) (lf 14228357204) (lf 48930482233367) (lf 48930482233367)) (node (lf 125908377247941) (lf 12885934186) (lf 125908377247941) (lf 125908377247941)) (node (lf 127008828350631) (lf 1130522264463933472) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342703) (lf 792724800862027814) (lf 3342703) (lf 3342703))) (node (node (lf 864779649745649808) (lf 16107044904) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 6375989323) (lf 1035945570495938646) (lf 6375989323) (lf 6375989323)) (node (lf 132507124990128) (lf 1103490772168654896) (lf 132507124990128) (lf 132507124990128)) (lf 12886310919))) (node (node (node (lf 9740061023700435124228) (lf 136348770959466) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 4228259887) (lf 963886880033259604) (lf 4228259887) (lf 4228259887)) (node (lf 9076798002144061571270) (lf 1103466580496564236) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3195149) (lf 8191020976244990836744) (lf 3195149) (lf 3195149))) (node (node (lf 10805715081) (lf 117653784674328) (lf 10805715081) (lf 10805715081)) (node (lf 16644571321) (lf 125359358771296) (lf 16644571321) (lf 16644571321)) (node (lf 1843297) (lf 1130511268676403222) (lf 1843297) (lf 1843297)) (node (lf 3227975) (lf 8191075027137100775446) (lf 3227975) (lf 3227975))) (node (node (lf 86871821664394) (lf 963886878959517780) (lf 86871821664394) (lf 86871821664394)) (node (lf 15503909063) (lf 1035940072937799756) (lf 15503909063) (lf 15503909063)) (node (lf 62129454227497) (lf 1103490771363348516) (lf 62129454227497) (lf 62129454227497)) (node (lf 3416479) (lf 999890383721447462) (lf 3416479) (lf 3416479))) (node (node (lf 15235080355) (lf 1080976068271767592) (lf 15235080355) (lf 15235080355)) (node (lf 15101190349) (lf 8486529217773582450784) (lf 15101190349) (lf 15101190349)) (node (lf 2023603) (lf 134703731900490) (lf 2023603) (lf 2023603)) (lf 1138778))))) (node (node (node (node (node (lf 286725) (lf 1106026) (lf 286725) (lf 286725)) (node (lf 2751766563) (lf 1026937269984591912) (lf 2751766563) (lf 2751766563)) (node (lf 1843405) (lf 1035951068054077536) (lf 1843405) (lf 1843405)) (node (lf 1859763) (lf 138003608961118) (lf 1859763) (lf 1859763))) (node (node (lf 1138699) (lf 1277976) (lf 1138699) (lf 1138699)) (node (lf 4228243495) (lf 116559776301140) (lf 4228243495) (lf 4228243495)) (node (lf 9076798001593970114710) (lf 1130493675819008012) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162383) (lf 675614717875765256) (lf 3162383) (lf 3162383))) (node (node (lf 1450129) (lf 1117010363385823256) (lf 1450129) (lf 1450129)) (node (lf 1432213954964602910) (lf 15033417824) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 193520556769312) (lf 1130522263792844822) (lf 193520556769312) (lf 193520556769312)) (node (lf 3195211) (lf 8191102048734865047574) (lf 3195211) (lf 3195211))) (node (node (lf 88521223348365) (lf 1117009266290393172) (lf 88521223348365) (lf 88521223348365)) (node (lf 13356277897) (lf 8412679184486756958292) (lf 13356277897) (lf 13356277897)) (node (lf 61030076604459) (lf 1103503965503078436) (lf 61030076604459) (lf 61030076604459)) (node (lf 3506559) (lf 8191327239711350259754) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1204363) (lf 131954281341040) (lf 1204363) (lf 1204363)) (node (lf 10847144904496058220550) (lf 136347495645224) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14430150867) (lf 126452293779558) (lf 14430150867) (lf 14430150867)) (node (lf 16577781975) (lf 1130534361105285182) (lf 16577781975) (lf 16577781975))) (node (node (lf 112711552835717) (lf 125351036780568) (lf 112711552835717) (lf 112711552835717)) (node (lf 62125695639569) (lf 1080990365949755494) (lf 62125695639569) (lf 62125695639569)) (node (lf 123709622509781) (lf 1103503963892465676) (lf 123709622509781) (lf 123709622509781)) (node (lf 3195163) (lf 747672311913824264) (lf 3195163) (lf 3195163))) (node (node (lf 1220629) (lf 1117019159478976536) (lf 1220629) (lf 1220629)) (node (lf 5033746499) (lf 1008918479602712652) (lf 5033746499) (lf 5033746499)) (node (lf 15504007363) (lf 1130512368456482842) (lf 15504007363) (lf 15504007363)) (node (lf 3342681) (lf 828753601639006240) (lf 3342681) (lf 3342681))) (node (node (lf 6375596059) (lf 126454307045478) (lf 6375596059) (lf 6375596059)) (node (lf 99739700883462732043010058) (lf 9150611997831264501844) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826572574767) (lf 1130512369261789222) (lf 69826572574767) (lf 69826572574767)) (node (lf 9060728856) (lf 999917876880851032) (lf 9060728856) (lf 9060728856)))) (node (node (node (lf 4630683653) (lf 1008923973335646294) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128457) (lf 131948912394280) (lf 57727649128457) (lf 57727649128457)) (node (lf 117112149942421) (lf 1103472077786349576) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007261) (lf 138001997692998) (lf 2007261) (lf 2007261))) (node (node (lf 81605370723245044590002182) (lf 13690830872) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466419) (lf 16644571256) (lf 1466419) (lf 1466419)) (node (lf 15101305045) (lf 1130500273425743892) (lf 15101305045) (lf 15101305045)) (node (lf 3162411) (lf 1071931485487693832) (lf 3162411) (lf 3162411))) (node (node (lf 10256777027746147745798) (lf 1409180) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 11953940565910645915652) (lf 123158188081248) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9003074083391570215076) (lf 134702523744288) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3539301) (lf 101166076461092) (lf 3539301) (lf 3539301))) (node (node (lf 53328528744465) (lf 136350985551912) (lf 53328528744465) (lf 53328528744465)) (node (lf 13758980237) (lf 8412724221582542372950) (lf 13758980237) (lf 13758980237)) (node (lf 131407076245678) (lf 1130514568553513002) (lf 131407076245678) (lf 131407076245678)) (lf 1138728))) (node (node (node (lf 319495) (lf 1035951068658057312) (lf 319495) (lf 319495)) (node (lf 130304007577765) (lf 1409150) (lf 130304007577765) (lf 130304007577765)) (node (lf 103367511432038939215151174) (lf 1130514566271811592) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3350935) (lf 138003608305758) (lf 3350935) (lf 3350935))) (node (node (lf 1187857) (lf 112157300195352) (lf 1187857) (lf 1187857)) (node (lf 12819259543) (lf 14362165334) (lf 12819259543) (lf 12819259543)) (node (lf 105784551419033653416149022) (lf 1130491477466808342) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244351) (lf 828753600833699860) (lf 3244351) (lf 3244351))) (node (node (lf 48930482233353) (lf 1278058) (lf 48930482233353) (lf 48930482233353)) (node (lf 1630279) (lf 9150539935839179931724) (lf 1630279) (lf 1630279)) (node (lf 1071983720075411622) (lf 1130534359092019232) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3359091) (lf 972878685722574886) (lf 3359091) (lf 3359091))) (node (node (lf 1335331) (lf 117660629778472) (lf 1335331) (lf 1335331)) (node (lf 1695947) (lf 1026943867054456922) (lf 1695947) (lf 1695947)) (node (lf 811059) (lf 1130522265537675312) (lf 811059) (lf 811059)) (lf 136350985707640)))) (node (node (node (node (lf 286739) (lf 16644104312) (lf 286739) (lf 286739)) (node (lf 125905692565637) (lf 1117009263874179112) (lf 125905692565637) (lf 125905692565637)) (node (lf 15101173905) (lf 1117015861346893920) (lf 15101173905) (lf 15101173905)) (node (lf 2007269) (lf 138004682702958) (lf 2007269) (lf 2007269))) (node (node (lf 614411) (lf 125354795368472) (lf 614411) (lf 614411)) (node (lf 11879702695) (lf 1080981569856733270) (lf 11879702695) (lf 11879702695)) (node (lf 48934106603545) (lf 1130496974353940492) (lf 48934106603545) (lf 48934106603545)) (node (lf 3293455) (lf 720650714149552136) (lf 3293455) (lf 3293455))) (node (node (lf 1812127763) (lf 8456454168) (lf 1812127763) (lf 1812127763)) (node (lf 106115691389105) (lf 136354743648356) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321377) (lf 1130534358420930582) (lf 15101321377) (lf 15101321377)) (node (lf 3457357) (lf 882787997316579350) (lf 3457357) (lf 3457357))) (node (node (lf 720662262378037388) (lf 1026938373254447190) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1777861) (lf 9150548947436481200212) (lf 1777861) (lf 1777861)) (node (lf 1630361895557480490) (lf 1103512761596231716) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 10470121496) (lf 972874283515314224) (lf 10470121496) (lf 10470121496)))) (node (node (node (lf 1597587) (lf 1008918475777507404) (lf 1597587) (lf 1597587)) (node (lf 15503515811) (lf 1080987063388209192) (lf 15503515811) (lf 15503515811)) (node (lf 14430134419) (lf 1117024657037197418) (lf 14430134419) (lf 14430134419)) (node (lf 1693419988264484952) (lf 1103503967650562116) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 7527046280383705464964) (lf 136347495235608) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11216124826914795094032) (lf 11543756906) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 136904298930391) (lf 1130534357749841932) (lf 136904298930391) (lf 136904298930391)) (node (lf 3178785) (lf 8191147077034557440008) (lf 3178785) (lf 3178785))) (node (node (lf 117108525670533) (lf 131949851967512) (lf 117108525670533) (lf 117108525670533)) (node (lf 15235326147) (lf 116561118314580) (lf 15235326147) (lf 15235326147)) (node (lf 55531981545509) (lf 1130525562596212762) (lf 55531981545509) (lf 55531981545509)) (node (lf 3473755) (lf 882793494874718240) (lf 3473755) (lf 3473755))) (node (node (lf 10805829787) (lf 10470015082) (lf 10805829787) (lf 10805829787)) (node (lf 927853687049044106) (lf 9150621005030519259220) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 69826438324303) (lf 1130522264866586662) (lf 69826438324303) (lf 69826438324303)) (node (lf 1278091) (lf 130854232637544) (lf 1278091) (lf 1278091)))) (node (node (node (lf 11074084997) (lf 1117010364392734806) (lf 11074084997) (lf 11074084997)) (node (lf 10994736874783047434250) (lf 131949851967528) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 9003002018649834406084) (lf 1130496974085505032) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1720444884563640414) (lf 1130522267282505802) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1433745) (lf 15033171992) (lf 1433745) (lf 1433745)) (node (lf 417829) (lf 126457528238156) (lf 417829) (lf 417829)) (node (lf 14832803997) (lf 1103489670777962516) (lf 14832803997) (lf 14832803997)) (node (lf 3309867) (lf 6124994653782087483412) (lf 3309867) (lf 3309867))) (node (node (lf 14429642899) (lf 117659288174678) (lf 14429642899) (lf 14429642899)) (node (lf 125907840311491) (lf 125357211336804) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029942616103) (lf 1103489671583268896) (lf 61029942616103) (lf 61029942616103)) (node (lf 3359083) (lf 8781623046772594769956) (lf 3359083) (lf 3359083))) (node (node (lf 10625756950164884619280) (lf 14227767336) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15906480325) (lf 9150593984532266614870) (lf 15906480325) (lf 15906480325)) (node (lf 1657386792662138928) (lf 138000118644778) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 9328869416))) (node (node (node (lf 1368199) (lf 1117015862219309152) (lf 1368199) (lf 1368199)) (node (lf 1062946280693907620) (lf 125357211877476) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 122610110881991) (lf 1130525561388253192) (lf 122610110881991) (lf 122610110881991)) (node (lf 3178761) (lf 5534689829625983565832) (lf 3178761) (lf 3178761))) (node (node (lf 2214731785) (lf 1008922871206674456) (lf 2214731785) (lf 2214731785)) (node (lf 855785096216887446) (lf 15033172058) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 123710025162911) (lf 1130496975025029142) (lf 123710025162911) (lf 123710025162911)) (node (lf 3547567) (lf 972878684514615316) (lf 3547567) (lf 3547567))) (node (node (lf 1270064574955216906) (lf 12886179930) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 12027736546106338197510) (lf 112157300310092) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129454243941) (lf 1103478676735262756) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408249) (lf 7453376409769309945894) (lf 3408249) (lf 3408249))) (node (node (lf 3422904355) (lf 126456722931752) (lf 3422904355) (lf 3422904355)) (node (lf 13893198023) (lf 126450951569498) (lf 13893198023) (lf 13893198023)) (node (lf 2056437) (lf 138000521297968) (lf 2056437) (lf 2056437)) (lf 13691347020)))) (node (node (node (node (lf 1106053) (lf 1032203) (lf 1106053) (lf 1106053)) (node (lf 125355399856260) (lf 1026938369496236072) (lf 125355399856260) (lf 125355399856260)) (node (lf 1974417) (lf 1035953267077333092) (lf 1974417) (lf 1974417)) (node (lf 8121147495) (lf 1130512370872401982) (lf 8121147495) (lf 8121147495))) (node (node (lf 1663115) (lf 136349911810072) (lf 1663115) (lf 1663115)) (node (lf 12819226795) (lf 11543756890) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769429) (lf 138001058463756) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326229) (lf 7969732104954111623176) (lf 3326229) (lf 3326229))) (node (node (lf 12013707411) (lf 1080987063388209176) (lf 12013707411) (lf 12013707411)) (node (lf 869299194036617376) (lf 136354877866086) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1013431976714764448) (lf 1130496975293464602) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3424597) (lf 999881587628425238) (lf 3424597) (lf 3424597))) (node (node (lf 990879889489035404) (lf 126454307012698) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 118760544960648) (lf 116556688998484) (lf 118760544960648) (lf 118760544960648)) (node (lf 15906676909) (lf 1103478676869480486) (lf 15906676909) (lf 15906676909)) (node (lf 1105944) (lf 999906881764573252) (lf 1105944) (lf 1105944)))) (node (node (node (lf 872488965) (lf 1008922873824018516) (lf 872488965) (lf 872488965)) (node (lf 22542605918217) (lf 125351439925288) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933972254741) (lf 1130480481410842632) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905708437720) (lf 1130534361507938372) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 647185) (lf 116559775957016) (lf 647185) (lf 647185)) (node (lf 106114751766673) (lf 14228652116) (lf 106114751766673) (lf 106114751766673)) (node (lf 16711950553) (lf 1103469879568367636) (lf 16711950553) (lf 16711950553)) (node (lf 3293473) (lf 999900281473581064) (lf 3293473) (lf 3293473))) (node (node (lf 116558232961156) (lf 117658213859368) (lf 116558232961156) (lf 116558232961156)) (node (lf 15235375299) (lf 1008923977160851542) (lf 15235375299) (lf 15235375299)) (node (lf 1603336999258325028) (lf 1103472079396962336) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408225) (lf 6494001601647080685604) (lf 3408225) (lf 3408225))) (node (node (lf 10671579287) (lf 116559775957032) (lf 10671579287) (lf 10671579287)) (node (lf 1679437) (lf 9150666041026793046100) (lf 1679437) (lf 1679437)) (node (lf 110621361574202983892762670) (lf 1103512761730449446) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 116558702665812) (lf 999907975907491910) (lf 116558702665812) (lf 116558702665812)))) (node (node (node (lf 13221601413) (lf 126452897726554) (lf 13221601413) (lf 13221601413)) (node (lf 95669055742090) (lf 14362706006) (lf 95669055742090) (lf 95669055742090)) (node (lf 9003002018649834291348) (lf 138001058430984) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3195139) (lf 1103512764146368586) (lf 3195139) (lf 3195139))) (node (node (lf 1695883) (lf 16107044888) (lf 1695883) (lf 1695883)) (node (lf 12416606375) (lf 123159530176596) (lf 12416606375) (lf 12416606375)) (node (lf 53332690034767) (lf 1103500665894404116) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244337) (lf 675621314945531924) (lf 3244337) (lf 3244337))) (node (node (lf 13745439023113) (lf 11544002686) (lf 13745439023113) (lf 13745439023113)) (node (lf 15369674949) (lf 1080990367291932774) (lf 15369674949) (lf 15369674949)) (node (lf 108203214782563847118798918) (lf 1103492970118201376) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211631) (lf 828759099599880230) (lf 3211631) (lf 3211631))) (node (node (lf 123705863938193) (lf 15301640232) (lf 123705863938193) (lf 123705863938193)) (node (lf 8707854107422429315212) (lf 9150611998930776129622) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192107185) (lf 1103486374122078256) (lf 132507192107185) (lf 132507192107185)) (lf 136348502523944))) (node (node (node (lf 22541666230281) (lf 1117019160485757030) (lf 22541666230281) (lf 22541666230281)) (node (lf 1433647) (lf 12886311038) (lf 1433647) (lf 1433647)) (node (lf 118211661586583) (lf 1130534357481406472) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293449) (lf 828743704423596040) (lf 3293449) (lf 3293449))) (node (node (lf 10805715085) (lf 1080980466318344216) (lf 10805715085) (lf 10805715085)) (node (lf 1107989974287171734) (lf 16107044954) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 123160269275294) (lf 138001058545686) (lf 123160269275294) (lf 123160269275294)) (node (lf 3342661) (lf 8781623037976501747732) (lf 3342661) (lf 3342661))) (node (node (lf 711654513434574986) (lf 12886179946) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 15503777987) (lf 9150611993433217990732) (lf 15503777987) (lf 15503777987)) (node (lf 62129454243881) (lf 1103486373316771876) (lf 62129454243881) (lf 62129454243881)) (node (lf 3506553) (lf 8191327237512327004198) (lf 3506553) (lf 3506553))) (node (node (lf 15235063971) (lf 954875276826345512) (lf 15235063971) (lf 15235063971)) (node (lf 16040714439) (lf 8456585306) (lf 16040714439) (lf 16040714439)) (node (lf 2056439) (lf 134703329247300) (lf 2056439) (lf 2056439)) (lf 14362435670)))) (node (node (node (node (lf 1597573) (lf 117660630179926) (lf 1597573) (lf 1597573)) (node (lf 56627600613411) (lf 123151745499176) (lf 56627600613411) (lf 56627600613411)) (node (lf 5839167571) (lf 1080989263351119972) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 1103503967247908926) (lf 7986798679) (lf 7986798679))) (node (node (lf 9887797105876965343236) (lf 116553870016536) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16040583343) (lf 1080989266438127716) (lf 16040583343) (lf 16040583343)) (node (lf 12691792317210438565912) (lf 1103490769752735756) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3277079) (lf 6494001586253917896712) (lf 3277079) (lf 3277079))) (node (node (lf 14161207443) (lf 1080989262411497496) (lf 14161207443) (lf 14161207443)) (node (lf 106115221553312) (lf 1032298) (lf 106115221553312) (lf 106115221553312)) (node (lf 7181492323) (lf 138001058578458) (lf 7181492323) (lf 7181492323)) (node (lf 3424599) (lf 999900282681540634) (lf 3424599) (lf 3424599))) (node (node (lf 4228128799) (lf 123155772162144) (lf 4228128799) (lf 4228128799)) (node (lf 50032947060803) (lf 9150593983432754987092) (lf 50032947060803) (lf 50032947060803)) (node (lf 69826572574827) (lf 1130507971215212582) (lf 69826572574827) (lf 69826572574827)) (node (lf 123154362794008) (lf 108864000032838) (lf 123154362794008) (lf 123154362794008)))) (node (node (node (lf 1409392645) (lf 116555346771979) (lf 1409392645) (lf 1409392645)) (node (lf 57727112241161) (lf 126450951569448) (lf 57727112241161) (lf 57727112241161)) (node (lf 1531270608053633044) (lf 1130485978969063432) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 136905573990584) (lf 1130522267014070342) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 253959) (lf 131952938975256) (lf 253959) (lf 253959)) (node (lf 864788446912544912) (lf 15302393956) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1558297154224275482) (lf 1103473178103300116) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227943) (lf 8191246156226359771144) (lf 3227943) (lf 3227943))) (node (node (lf 47830433718291) (lf 126454307012648) (lf 47830433718291) (lf 47830433718291)) (node (lf 55531042086981) (lf 12885770330) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307497435301) (lf 1103475377931894816) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375461) (lf 8781397866791225835556) (lf 3375461) (lf 3375461))) (node (node (lf 14966579351) (lf 125355869110312) (lf 14966579351) (lf 14966579351)) (node (lf 182524098150412) (lf 117654858448982) (lf 182524098150412) (lf 182524098150412)) (node (lf 131957436235950) (lf 138001058709546) (lf 131957436235950) (lf 131957436235950)) (node (lf 11543052299) (lf 999917871512141912) (lf 11543052299) (lf 11543052299)))) (node (node (node (lf 7231862348606289805445) (lf 9329000538) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318390292621) (lf 15436447846) (lf 97318390292621) (lf 97318390292621)) (node (lf 48934106488855) (lf 1130511267736879112) (lf 48934106488855) (lf 48934106488855)) (node (lf 3285391) (lf 134704670769240) (lf 3285391) (lf 3285391))) (node (node (lf 1433759) (lf 12885639192) (lf 1433759) (lf 1433759)) (node (lf 12416508055) (lf 14228111444) (lf 12416508055) (lf 12416508055)) (node (lf 69825364451415) (lf 137998642249748) (lf 69825364451415) (lf 69825364451415)) (node (lf 3473717) (lf 8191075026037589147668) (lf 3473717) (lf 3473717))) (node (node (lf 48929945346057) (lf 1278042) (lf 48929945346057) (lf 48929945346057)) (node (lf 117111747289221) (lf 131954281267312) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805726941351) (lf 1130525562998865952) (lf 135805726941351) (lf 135805726941351)) (node (lf 3375473) (lf 855785095410728998) (lf 3375473) (lf 3375473))) (node (node (lf 1008894837821505680) (lf 16643981352) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 7449731147) (lf 1117010363385987158) (lf 7449731147) (lf 7449731147)) (node (lf 974947) (lf 1130512369932877872) (lf 974947) (lf 974947)) (lf 11543863386))) (node (node (node (lf 9740061028098481635332) (lf 8456585227) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7449485359) (lf 1008922876307046484) (lf 7449485359) (lf 7449485359)) (node (lf 8191327264458147414166) (lf 1130488178260787212) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3244301) (lf 666607518621007880) (lf 3244301) (lf 3244301))) (node (node (lf 11879456905) (lf 1008923970718318616) (lf 11879456905) (lf 11879456905)) (node (lf 1564735) (lf 126458870415456) (lf 1564735) (lf 1564735)) (node (lf 53332690018337) (lf 1103490770423824406) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260743) (lf 720658410730946582) (lf 3260743) (lf 3260743))) (node (node (lf 88521223397525) (lf 1026937273742819412) (lf 88521223397525) (lf 88521223397525)) (node (lf 127008023044291) (lf 9150666036628746534988) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500738601) (lf 1130512369127571492) (lf 66527500738601) (lf 66527500738601)) (node (lf 3359103) (lf 8781650069469870669862) (lf 3359103) (lf 3359103))) (node (node (lf 12013887651) (lf 1117004865827602472) (lf 12013887651) (lf 12013887651)) (node (lf 16174932173) (lf 8855464099248444571744) (lf 16174932173) (lf 16174932173)) (node (lf 2056419) (lf 138002266783818) (lf 2056419) (lf 2056419)) (lf 15033524320))))) (node (node (node (node (node (lf 548869) (lf 1138794) (lf 548869) (lf 548869)) (node (lf 6778331173) (lf 1035944469373550632) (lf 6778331173) (lf 6778331173)) (node (lf 1974477) (lf 1080987063388291168) (lf 1974477) (lf 1974477)) (node (lf 1728691) (lf 16443179112) (lf 1728691) (lf 1728691))) (node (node (lf 106507) (lf 116558702215192) (lf 106507) (lf 106507)) (node (lf 7449468967) (lf 117659287634006) (lf 7449468967) (lf 7449468967)) (node (lf 1777753) (lf 1103473177566429196) (lf 1777753) (lf 1777753)) (node (lf 3211535) (lf 828750301493461000) (lf 3211535) (lf 3211535))) (node (node (lf 1204243) (lf 117656200593432) (lf 1204243) (lf 1204243)) (node (lf 12953575599) (lf 126459138850916) (lf 12953575599) (lf 12953575599)) (node (lf 15101321437) (lf 1130525562327777302) (lf 15101321437) (lf 15101321437)) (node (lf 3260747) (lf 972878684648833046) (lf 3260747) (lf 3260747))) (node (node (lf 121506840682645) (lf 116558702559316) (lf 121506840682645) (lf 121506840682645)) (node (lf 1777863) (lf 8486466160781729382484) (lf 1777863) (lf 1777863)) (node (lf 1630363545429098570) (lf 1130525563267301412) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 10470121479) (lf 972878686393663536) (lf 10470121479) (lf 10470121479)))) (node (node (node (lf 1335435) (lf 136352327852152) (lf 1335435) (lf 1335435)) (node (lf 10847144907794660253702) (lf 8456454184) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14295916739) (lf 9150666050922397696102) (lf 14295916739) (lf 14295916739)) (node (lf 2023655) (lf 1103490773510832196) (lf 2023655) (lf 2023655))) (node (node (lf 112711552966797) (lf 126450682626072) (lf 112711552966797) (lf 112711552966797)) (node (lf 1369121227842846736) (lf 126455380951142) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14564384981) (lf 1130525561656688652) (lf 14564384981) (lf 14564384981)) (node (lf 3244315) (lf 8781397851398063046664) (lf 3244315) (lf 3244315))) (node (node (lf 5704458261) (lf 126452293746712) (lf 5704458261) (lf 5704458261)) (node (lf 13356277955) (lf 1035940077366984780) (lf 13356277955) (lf 13356277955)) (node (lf 15504007331) (lf 1130514567479771162) (lf 15504007331) (lf 15504007331)) (node (lf 3359067) (lf 8191102054232423186464) (lf 3359067) (lf 3359067))) (node (node (lf 4228112407) (lf 1080990364876013670) (lf 4228112407) (lf 4228112407)) (node (lf 99740291179273090748661770) (lf 1026937271729553492) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438324327) (lf 1103492970520854566) (lf 69826438324327) (lf 69826438324327)) (node (lf 9329164312) (lf 118759604682840) (lf 9329164312) (lf 9329164312)))) (node (node (node (lf 4630814725) (lf 1008923973604081750) (lf 4630814725) (lf 4630814725)) (node (lf 10920940892388331929608) (lf 136347495776296) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 121510599237781) (lf 1130493675550572552) (lf 121510599237781) (lf 121510599237781)) (node (lf 1941725) (lf 1103512763877933126) (lf 1941725) (lf 1941725))) (node (node (lf 1187979) (lf 14227767320) (lf 1187979) (lf 1187979)) (node (lf 417811) (lf 1572990) (lf 417811) (lf 417811)) (node (lf 15101305037) (lf 134702523645972) (lf 15101305037) (lf 15101305037)) (node (lf 3195179) (lf 828753600296828940) (lf 3195179) (lf 3195179))) (node (node (lf 10256777031044749778950) (lf 12886311068) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 14295802051) (lf 1080987068757049440) (lf 14295802051) (lf 14295802051)) (node (lf 1099008066820014244) (lf 138001058627616) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3408231) (lf 7969849213937586257956) (lf 3408231) (lf 3408231))) (node (node (lf 1297054836638023696) (lf 11543756840) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 112713566560397) (lf 8486511197877514797142) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974385) (lf 1130522265135022122) (lf 1974385) (lf 1974385)) (lf 12886007848))) (node (node (node (lf 581639) (lf 123154362876000) (lf 581639) (lf 581639)) (node (lf 130304007577741) (lf 117660630483030) (lf 130304007577741) (lf 130304007577741)) (node (lf 103367511432038939215151126) (lf 1103500665089097736) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3482023) (lf 1130534363252768862) (lf 3482023) (lf 3482023))) (node (node (lf 1140957193) (lf 1117004865827602456) (lf 1140957193) (lf 1140957193)) (node (lf 12013854871) (lf 131955757547606) (lf 12013854871) (lf 12013854871)) (node (lf 105785658228184424664121374) (lf 1103472078725873686) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277119) (lf 747678908983590932) (lf 3277119) (lf 3277119))) (node (node (lf 1269787) (lf 16107405424) (lf 1269787) (lf 1269787)) (node (lf 56630687883331) (lf 954875279644983372) (lf 56630687883331) (lf 56630687883331)) (node (lf 1108012517094375590) (lf 1103473179177041956) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3391859) (lf 999900283486847014) (lf 3391859) (lf 3391859))) (node (node (lf 2617548835) (lf 12885639208) (lf 2617548835) (lf 2617548835)) (node (lf 1695943) (lf 1080987063388209242) (lf 1695943) (lf 1695943)) (node (lf 679987) (lf 1103503966308384816) (lf 679987) (lf 679987)) (lf 11543863422)))) (node (node (node (node (lf 548883) (lf 16643981323) (lf 548883) (lf 548883)) (node (lf 94569074278532) (lf 116556688949288) (lf 94569074278532) (lf 94569074278532)) (node (lf 16174915729) (lf 1035953265735155812) (lf 16174915729) (lf 16174915729)) (node (lf 2007253) (lf 1103489673596534846) (lf 2007253) (lf 2007253))) (node (node (lf 1155211) (lf 126454307012632) (lf 1155211) (lf 1155211)) (node (lf 12819243183) (lf 117659287928918) (lf 12819243183) (lf 12819243183)) (node (lf 66526963769431) (lf 1103478675124649996) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326223) (lf 6125057697579801018376) (lf 3326223) (lf 3326223))) (node (node (lf 3422773267) (lf 1026943867054456856) (lf 3422773267) (lf 3422773267)) (node (lf 106115691389089) (lf 15301853284) (lf 106115691389089) (lf 106115691389089)) (node (lf 123709890961569) (lf 1130491477735243802) (lf 123709890961569) (lf 123709890961569)) (node (lf 3490125) (lf 8191246163922941165590) (lf 3490125) (lf 3490125))) (node (node (lf 990879889489084564) (lf 1117010365802020950) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1613961) (lf 963886876946251860) (lf 1613961) (lf 1613961)) (node (lf 16175177957) (lf 1130534359360454692) (lf 16175177957) (lf 16175177957)) (node (lf 9060024344) (lf 972881985465417790) (lf 9060024344) (lf 9060024344)))) (node (node (node (lf 1597603) (lf 1117004867103031372) (lf 1597603) (lf 1597603)) (node (lf 15503581351) (lf 1117015860944044072) (lf 15503581351) (lf 15503581351)) (node (lf 963886882651390098) (lf 136347898544234) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 206716307161192) (lf 1130525565414785092) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 7527046286980976582794) (lf 8456044568) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 106114751783085) (lf 1117024660526923888) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711885015) (lf 1103464382010146836) (lf 16711885015) (lf 16711885015)) (node (lf 3211553) (lf 792708308187611144) (lf 3211553) (lf 3211553))) (node (node (lf 85771907383428) (lf 11544002600) (lf 85771907383428) (lf 85771907383428)) (node (lf 13624729795) (lf 1117009268706312276) (lf 13624729795) (lf 13624729795)) (node (lf 57731139018789) (lf 134700510019610) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490139) (lf 8191327234213792120864) (lf 3490139) (lf 3490139))) (node (node (lf 10805829783) (lf 1409064) (lf 10805829783) (lf 10805829783)) (node (lf 113263389532298) (lf 1035944470984310868) (lf 113263389532298) (lf 113263389532298)) (node (lf 69826438324271) (lf 1130525563401519142) (lf 69826438324271) (lf 69826438324271)) (node (lf 12886179847) (lf 909835983359918150) (lf 12886179847) (lf 12886179847)))) (node (node (node (lf 13221568645) (lf 1117010364661170262) (lf 13221568645) (lf 13221568645)) (node (lf 1342130966160039946) (lf 1573036) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 9003002018649834406036) (lf 1103478674856214536) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1720444884563640382) (lf 1130525565817438282) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1695889) (lf 15301640216) (lf 1695889) (lf 1695889)) (node (lf 417813) (lf 13691076684) (lf 417813) (lf 417813)) (node (lf 14832738461) (lf 1103490770289606676) (lf 14832738461) (lf 14832738461)) (node (lf 3326251) (lf 828744804740546580) (lf 3326251) (lf 3326251))) (node (node (lf 14429708439) (lf 11544002650) (lf 14429708439) (lf 14429708439)) (node (lf 125908377182403) (lf 1080989267780304996) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731273252903) (lf 1130511269347491872) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391851) (lf 1071946878650482724) (lf 3391851) (lf 3391851))) (node (node (lf 106113677910173) (lf 14362001448) (lf 106113677910173) (lf 106113677910173)) (node (lf 13758931085) (lf 1008923972731666518) (lf 13758931085) (lf 13758931085)) (node (lf 202317723713584) (lf 1130534359763107882) (lf 202317723713584) (lf 202317723713584)) (lf 123154362794024))) (node (node (node (lf 1630343) (lf 123154363039840) (lf 1630343) (lf 1630343)) (node (lf 1062946280693907596) (lf 126456723505254) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 122610110881943) (lf 134699302060040) (lf 122610110881943) (lf 122610110881943)) (node (lf 3211529) (lf 5903624711100845686792) (lf 3211529) (lf 3211529))) (node (node (lf 3288473609) (lf 1026937269984591896) (lf 3288473609) (lf 3288473609)) (node (lf 1107989974287270054) (lf 15301640282) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 123160269340878) (lf 1103478675795738646) (lf 123160269340878) (lf 123160269340878)) (node (lf 3178821) (lf 101165002719252) (lf 3178821) (lf 3178821))) (node (node (lf 10404368998033136959498) (lf 123158188490848) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12027736550504384708614) (lf 9150593979034708475980) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66527500755045) (lf 1130500274499485732) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424633) (lf 8191246172719034187814) (lf 3424633) (lf 3424633))) (node (node (lf 11208532131) (lf 12885770280) (lf 11208532131) (lf 11208532131)) (node (lf 14966972619) (lf 1080990361923141722) (lf 14966972619) (lf 14966972619)) (node (lf 2007267) (lf 1130534360165761072) (lf 2007267) (lf 2007267)) (lf 14228185172)))) (node (node (node (node (lf 1138821) (lf 1138814) (lf 1138821) (lf 1138821)) (node (lf 1026915284114751620) (lf 1035945568885194792) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16175079569) (lf 1080989262411546724) (lf 16175079569) (lf 16175079569)) (node (lf 8121147479) (lf 1130514569895690302) (lf 8121147479) (lf 8121147479))) (node (node (lf 1155085) (lf 10470015000) (lf 1155085) (lf 1155085)) (node (lf 16040452267) (lf 1026943871886327904) (lf 16040452267) (lf 16040452267)) (node (lf 53332287332377) (lf 1103486371706159116) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162391) (lf 8191093033839028895752) (lf 3162391) (lf 3162391))) (node (node (lf 14161191059) (lf 1117015860944044056) (lf 14161191059) (lf 14161191059)) (node (lf 106115624272048) (lf 15436071014) (lf 106115624272048) (lf 106115624272048)) (node (lf 1859683) (lf 1103478676064174106) (lf 1859683) (lf 1859683)) (node (lf 3473749) (lf 1071939182069088278) (lf 3473749) (lf 3473749))) (node (node (lf 1302559) (lf 10469851226) (lf 1302559) (lf 1302559)) (node (lf 1663051) (lf 8412724220483030745172) (lf 1663051) (lf 1663051)) (node (lf 15906480301) (lf 1130500274633703462) (lf 15906480301) (lf 15906480301)) (node (lf 1138712) (lf 107764488405060) (lf 1138712) (lf 1138712)))) (node (node (node (lf 1409359877) (lf 1008922874092453972) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241189) (lf 1080989262411497512) (lf 57727112241189) (lf 57727112241189)) (node (lf 1531272257522516036) (lf 1103463281693196296) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 136905708437688) (lf 1103492972668338246) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 253963) (lf 117659287601176) (lf 253963) (lf 253963)) (node (lf 132504104607917) (lf 14362869846) (lf 132504104607917) (lf 132504104607917)) (node (lf 1117015867454570708) (lf 1130491477332590612) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3227941) (lf 101164197412872) (lf 3227941) (lf 3227941))) (node (node (lf 954848892909928580) (lf 10469720104) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8338874188302428700867) (lf 1026938375670366294) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1603338648727093284) (lf 1130493677161185312) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3440993) (lf 828753601907441700) (lf 3440993) (lf 3440993))) (node (node (lf 12819095707) (lf 117659287601192) (lf 12819095707) (lf 12819095707)) (node (lf 42336231399437) (lf 1080980467258097748) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192058063) (lf 1130534359494672422) (lf 132507192058063) (lf 132507192058063)) (node (lf 10470121562) (lf 8781650087062056714310) (lf 10470121562) (lf 10470121562)))) (node (node (node (lf 11074183301) (lf 126453166162010) (lf 11074183301) (lf 11074183301)) (node (lf 94569476931722) (lf 1409114) (lf 94569476931722) (lf 94569476931722)) (node (lf 1761367) (lf 1103486371437723656) (lf 1761367) (lf 1761367)) (node (lf 3219847) (lf 1130534361910591562) (lf 3219847) (lf 3219847))) (node (node (lf 1302663) (lf 16643981336) (lf 1302663) (lf 1302663)) (node (lf 12416606359) (lf 14227947604) (lf 12416606359) (lf 12416606359)) (node (lf 69825498701915) (lf 1103503964429336596) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260721) (lf 6125039689778361270292) (lf 3260721) (lf 3260721))) (node (node (lf 48929945346069) (lf 1573020) (lf 48929945346069) (lf 48929945346069)) (node (lf 14295801989) (lf 126456723128422) (lf 14295801989) (lf 14295801989)) (node (lf 108203214782563847118798886) (lf 1130514567882424352) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3285391) (lf 7969786164642314584102) (lf 3285391) (lf 3285391))) (node (node (lf 123708011454621) (lf 15435874344) (lf 123708011454621) (lf 123708011454621)) (node (lf 1695823) (lf 1026938371241181270) (lf 1695823) (lf 1695823)) (node (lf 16175194289) (lf 1130507971886301232) (lf 16175194289) (lf 16175194289)) (lf 1409031))) (node (node (node (lf 79790579942186610048679940) (lf 126452897923174) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3288719403) (lf 1080976072298594380) (lf 3288719403) (lf 3288719403)) (node (lf 122609976533143) (lf 1130484879725854732) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326217) (lf 7305577260705321746440) (lf 3326217) (lf 3326217))) (node (node (lf 11879456909) (lf 1117009263874179096) (lf 11879456909) (lf 11879456909)) (node (lf 1107989973884518550) (lf 16643981402) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1008928926440472734) (lf 1130507970141470742) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3162439) (lf 828750302432985110) (lf 3162439) (lf 3162439))) (node (node (lf 86871888846986) (lf 12886179966) (lf 86871888846986) (lf 86871888846986)) (node (lf 14430101703) (lf 8855473095452583051340) (lf 14430101703) (lf 14430101703)) (node (lf 66527500754985) (lf 1130507971080994852) (lf 66527500754985) (lf 66527500754985)) (node (lf 3187075) (lf 972868785957175334) (lf 3187075) (lf 3187075))) (node (node (lf 11476983971) (lf 1035940071326973992) (lf 11476983971) (lf 11476983971)) (node (lf 16040845519) (lf 131949851967578) (lf 16040845519) (lf 16040845519)) (node (lf 2023651) (lf 134703463465030) (lf 2023651) (lf 2023651)) (lf 1106010)))) (node (node (node (node (lf 1204359) (lf 12886007898) (lf 1204359) (lf 1204359)) (node (lf 56628003282983) (lf 125351037190184) (lf 56628003282983) (lf 56628003282983)) (node (lf 6107603027) (lf 1117018060370149476) (lf 6107603027) (lf 6107603027)) (node (lf 16712130791) (lf 1130525565012131902) (lf 16712130791) (lf 16712130791))) (node (node (lf 95117487743109) (lf 117653515862040) (lf 95117487743109) (lf 95117487743109)) (node (lf 8781505959783715651750) (lf 1117018063457157220) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12691900403601495457816) (lf 1130512367516958732) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3293463) (lf 828753600028393480) (lf 3293463) (lf 3293463))) (node (node (lf 12013756563) (lf 1117018059967332376) (lf 12013756563) (lf 12013756563)) (node (lf 1597507) (lf 136355548954736) (lf 1597507) (lf 1597507)) (node (lf 15504023779) (lf 1130507970409906202) (lf 15504023779) (lf 15504023779)) (node (lf 3490135) (lf 101165405372442) (lf 3490135) (lf 3490135))) (node (node (lf 6375612447) (lf 123155772325984) (lf 6375612447) (lf 6375612447)) (node (lf 58829979623499) (lf 1008922873220038740) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856929871) (lf 1103489671985922086) (lf 62129856929871) (lf 62129856929871)) (node (lf 9329000472) (lf 1071965575314260038) (lf 9329000472) (lf 9329000472)))) (node (node (node (lf 2483134469) (lf 1117009264881107028) (lf 2483134469) (lf 2483134469)) (node (lf 26940786647049) (lf 1080990361923141672) (lf 26940786647049) (lf 26940786647049)) (node (lf 1531272257522401300) (lf 1130488177992351752) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2056429) (lf 1103503967784779846) (lf 2056429) (lf 2056429))) (node (node (lf 385055) (lf 136350985551896) (lf 385055) (lf 385055)) (node (lf 1080961229026328720) (lf 15436611686) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1558297154224209946) (lf 1130494775867523092) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260711) (lf 8191327221019652587528) (lf 3260711) (lf 3260711))) (node (node (lf 47830836387863) (lf 10469851176) (lf 47830836387863) (lf 47830836387863)) (node (lf 55531042021381) (lf 12885934170) (lf 55531042021381) (lf 55531042021381)) (node (lf 1099008066820260036) (lf 1130496975696117792) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3391845) (lf 828759099465662500) (lf 3391845) (lf 3391845))) (node (node (lf 14966841503) (lf 126455380754472) (lf 14966841503) (lf 14966841503)) (node (lf 13758980293) (lf 1080981565830021206) (lf 13758980293) (lf 13758980293)) (node (lf 1080995317645164718) (lf 1130507971483648042) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 11543863336) (lf 1071975465952804952) (lf 11543863336) (lf 11543863336)))) (node (node (node (lf 1105927) (lf 8456454151) (lf 1105927) (lf 1105927)) (node (lf 95119232770189) (lf 1409130) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232641470535) (lf 1103490769484300296) (lf 52232641470535) (lf 52232641470535)) (node (lf 3293443) (lf 1103512765085892696) (lf 3293443) (lf 3293443))) (node (node (lf 1695903) (lf 123158187999256) (lf 1695903) (lf 1695903)) (node (lf 16577405095) (lf 14362034262) (lf 16577405095) (lf 16577405095)) (node (lf 69825364451407) (lf 1130534358286712852) (lf 69825364451407) (lf 69825364451407)) (node (lf 3506485) (lf 720657311219318804) (lf 3506485) (lf 3506485))) (node (node (lf 18143619751945) (lf 15033663584) (lf 18143619751945) (lf 18143619751945)) (node (lf 125907840311429) (lf 7896161338824648720460) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407143297191) (lf 134700912672800) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408241) (lf 882806693175001126) (lf 3408241) (lf 3408241))) (node (node (lf 1008911880453079196) (lf 1032232) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 6375989319) (lf 9150666042126304673878) (lf 6375989319) (lf 6375989319)) (node (lf 974931) (lf 1103492971191943216) (lf 974931) (lf 974931)) (lf 126455381057638))) (node (node (node (lf 9740061028098951421958) (lf 136348502573176) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 3154468903) (lf 116559776137300) (lf 3154468903) (lf 3154468903)) (node (lf 9076798002144061571222) (lf 1103469879031496716) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260685) (lf 828744803935240200) (lf 3260685) (lf 3260685))) (node (node (lf 1187977) (lf 1026938369496236056) (lf 1187977) (lf 1187977)) (node (lf 174826577051678) (lf 15033253984) (lf 174826577051678) (lf 174826577051678)) (node (lf 193520556818520) (lf 1130512368188047382) (lf 193520556818520) (lf 193520556818520)) (node (lf 3293511) (lf 8191093041535610290198) (lf 3293511) (lf 3293511))) (node (node (lf 88521223397517) (lf 1035944472997576788) (lf 88521223397517) (lf 88521223397517)) (node (lf 8486466157489704943750) (lf 1080976069211586636) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642281) (lf 1103492970386636836) (lf 66528037642281) (lf 66528037642281)) (node (lf 3383707) (lf 1071947978162110502) (lf 3383707) (lf 3383707))) (node (node (lf 15235113123) (lf 963886874261880872) (lf 15235113123) (lf 15235113123)) (node (lf 1843407) (lf 9150612004428334268512) (lf 1843407) (lf 1843407)) (node (lf 2056403) (lf 134704671424600) (lf 2056403) (lf 2056403)) (lf 15436144742))))))
set_option maxRecDepth 524288 in
private def p38059 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6c47338d0d1aca415c03180f1208e36dc82d823920e925364a686b8a0ef06840a0507185320bca822d06f0426098c6f7907718ea03bc03090451aca097c6e78277213641c418581db053206146db8cdf0472418c01b86b90ca619b403b8e0d02aa0b6c6865071a08a41c2853c17f210d41de8228d6520de014c7f7507386f21582822d07701b241148538c74a08b41dc14c8db720de084c1318def0472097c6e781eb04ee41cc82250a7a0de014c84d8082a1470a9c8048220a13f1ddc35c5077838641bc10982631bde014c84d830b063a41dc7f68c74a0df427c068906ea13f32b4109909d211a3594043863f213e09c483781bb036e343469990a702b2054c85150a7821a018c8328141214b1a6432b86a502d141be109909d051e41ba851ccdf18ea015c80a506fa0de0c2a849c4b9212542863bc86a4a13f32b4109909d211a35940749065051e021c12d82591b1e00ac017803f20f234cc04c86790ca61a8c84f830b01be06fc0dd83b31cce343472b810d097205aa84fc21320de427631f826f04e6024c14a9096a137084c31f80c70196033418582b501f209bc84cc273212f07c412c50958eee1bda849c16b018a4246352908f8ef21a1a846c1b1051e0c44185508b81c60f5c0e39089818a1c1c3565087812205da842c6010bea01ac03682f2a107032c15e50818ca619b403b507f83620c3c185507d821a031434286870d12194c32b86590d5a1a9434d81c902d6134c0a1507785b60b646868db702b241da83dc0f3010541e60db904aa0ef08e4078906500ca071c35886590ce201fa839c06504421ae4329866d01de41948398159000601da83ac08318e941ce032815904720504110869d0eae1afa547c14100ee29e634b894d8eee19b23eec6af0cbb1de43484213842638341868def135e29e41088d8f04660b646db421384261974185421384262534547465d935e29e414c828f1b6e37bc11982111b1d084e3ee82130bfe17d406581bf037606dc0d88e671a1a34cc086865d1cae403c724848508c62a1a838cd65061e3832547c5ff0bea06fc0dd81b71cce343469984b91cae403c5478e48a0df0c347064a8f890a118c547506181264182836c3c5075d3ff604a8ffc929b19042ff85f501a2037c0df81bb036e06c47338d3309ba12e472b900f075e12144a683c5032141ae0248082a0d31e043a7c77b0e9d419e36080c50cc21a32830c29504a9084e1098d3303424112108c21100360862109d0651aca065c05b80b114f2296c048817702f605f40bf80190056337c656803d013219ec32b86d320c2084c1038d8ea0c341946b28197017e02c4830830b06220a9c6f75065832e06640cd8d331a1a4176048905c817b02fc05e906383d60882830c299051e0a546db8def1b9e07ac8305045a08a3432830c0bf016e02c415386d120bf194c362824aa0bb04640bd505b854e253e06286d10e0f1ddc342465d9a66415c04486410972253c0b58191031e1aa402880ad0cba0ed438383a506460f3c71a505980a202a282bc3df07b64156724900f1cad1d86036829903de08c2333c6670ec1414e06680fd20a30c741854a8b8c7e17f42f6804d009e151253cca790c7e17f42f6838d0a7d29e65458a7895270074017820e94f318fc2fe85f50bda14fc31a835306922aac54987e514f20ec41cf8e5695174114545504d8c8217fc2f6904ca09f03ec041504d86aa1132825c09102f52a2e8238e610c7e17fc2fe85f50bda343429f8e6b0ac62a2c824c38109012a2e545845b08ba399c72481bf07e613e2545ca8b0aee26da7e7c6131f9d411e16c8e0ca08b0b6c70650438c1e0d44265844c83f307e40fd8608a083182c2598634a07f10e438c86310cd319a43ba466b8cd61df281ec6130ca140ee3b686db8ef61b6a335c66b0ed618c281cc6230c160be431c50378c2618c281acfff006140ce280841d0e6e1c5421c5031883e10e2817c6210c1612bc31a47158ee21c52816c103063940ae38887278efe1c9a814c60b0c691c6e3bf871aa04f0c6c15dc2bb0566038a812c02b005a14a2811c5fd0bde3f7a810c29304a51d7632685cb0efa1dfc3ae501f8c5a407627f901b8ede1dc439b50198c1a14fc323844ca02f107421b501580d2404e07e8082a023045409743ab865e0eaa807c09507da0cbc1d94b79822204ba5b8cb7116eb2dd42b6857916f12dd65be856f16ed2dc65ba8b730ae62dc2806c22320170aa4804c6b90eee1b42803c0cf01be0772802c6fd20071d5c34e500181aa036c0184fff83e607d43044ffd87de0eca7fdc62109dd3fe61fb80e2885f045c2174ff787d23fd60d984f08c77187c31d4ff381f63fc60d781dc9fdf03ec7f6c06901053fae7f28fe083c7044409841df83c6032c0ef463d896a18f27f4c60b0c79120e14885c2875702541f683aa88fb120c2fc847c9fcf144432445078a0e19227f0cc65097231b2279c09506523f82277c4f301be13ba7f2c1b30a1a3f8e1f484f49fc30efc1f283aa9fbf133c3244fdd852e09527edc39f0b153f6631785331faf1db439fc77b0e7d131e26386489fab181c2fc81b5036e0bc27e9c39f09813f461ff841301c53f3e3178fcd8c9e1dac7e5c77f0ef93f2630b84930c6105d609081749f8f3f1c5cd848b17953f1e247849517153f16213842900613f0e26984230975) (ReplayFast.packedGroup 6 0x41ec6255155a0a233ac031904522ba09f48aa8d9301260a5412c9139005634ec83c80f10336344c0449160a2ab41446758063208a457413e808b22aa34ec078819b22c3031434286530da20ab42e48db2a2bf05640e3515d87ba0f848adcda9201e36928aac08b20a2451c822827d036241fc06680d901c2454c8aa915b22ae0f8c8ac515b835245667f28daea2af018c06290db0291455622b915109f236946d7900f1b52161451184dd1491454e07780eb189641ac6445147820e04348a3515188ae118c27c8daea29f15342a98e44a29b040c8a5c51303c1452607780eb20da30d28a3d0791a25451604a900f075e0f1464f514381e203bc6214b5396a62d642d08b5aa283023485d8d15018a1a1c34486570cb21a9434d816b029212e422b84f91b9144fe83080e501e203bc0758d3f189a32340d8830f0092023c056840503c12ab683081b72096044c660806504fa429c646803d013219e433d86530cae1ae436982270552166c2d08aaca27b066c0d08d0ea27700dc03b51398c0217d483f82f2a26f36a42a98e38a26b1de433d494f929e0aa2899d06d191144c66898d270aa6403c692512f9fd6310a054c053015144b6046912d00ca06ec8768dc9034a416a896c0ef0712313235dc08b00ca07ac880824d0d7644ae3bc86c6a1b3436435e512983ae0c72876c3f321d9449e6d48c65220203bc8055125954a2a8a554c59d1551448e0cc9121818a026c88fc6850eee19e288ec59d1351446e58b859d1621446632091178092012c0c94aa5954e1674552506d87ca41b288ac3dd07c238e2332c701018a199434746618d721b0432986610cda1bfc86251138cb2444634480c4a21f031434286890ca6196433686fb218b431403d510d818a0db4344910b8ed21bea884c25f04a9441e03280671b4944160f28258a2070b6c702510183d6088a87fcddd21fb154c1928372a0db023c83650fb8c0217d417950f9864a118c1b950f78aa60db287ad04b052a43ce0158258a1e30a5412c50efa14e350a876c47709f143ae1ee83e121d337848078ddc9563161419284b907512aa65528aa90b4e2ac2837d00f1c814146828909d20c20b648378dbca1cf1a6c0a050d587c63f946e450b5820e043483c8d14a0df411416c829900da022c86f906f063a0c2c17480cb032e06fc0db8cf51a8e42d486a81530106012c66450e59a4a403c693506fa1be411482882d9213a0a640d8830b05d241bc64a50e380ee000c0a050cda19a0312837ccf50506022c036906f0342043403180eb0506022c871810301c60f5c06286890cb21a6c0a483e907ce38142318df8a1c702543f185851bf941be0368d1d2096421c00c802b03a6020c1078d7301d600fc83790e181320a9c33d87790da5437e16c8dd2a1af012c04150d1812a41961f280e2a0a30b648328299208a41448688197037e06ec0db81b121ad437686d80c496bb1da434d4b5996ba2d642d38b54a1af023c8238dd321ae014c85e50b584fa33d46a38d1d00c604340788141216a436e34d90d98ed21a2286bd0af19ea435662a806304fa03bc6a38d1d216a056408690d38d16400c0a050cfa19e3152868c29920a241940f7808f00da038c11890738bfa17d483950cf848a3822866c68d0556432e33086d8a193431c69681a919c1431e0d081a51a0d4316003836ca187161468050af8112022c68a509b80a6083a832c299011e411c03690450c7e18042ff826d20ca42bc18582d905d2414418e80e3214e426c82c81231b7a33d46e98d1d0506068404483d7011e17fc2fe806320b603bc62a804907ca0f9c0569001079e0cda860cd19034233c285dcd15034233b282cc08f030a4162856c7770d2d426e16c90ad0092426a857c299011e411c03690450196065c0df81bb036e06c4859808b050642ec85782d920d641ba85dc06d1ade33a46888d371b0e03c41f1907d02a6056465d8c4700a2020a857d0450532023c82390b30506022c0d881bb037e065c06590af1a8633c46f483e32176314485fc049217941f6031907ca17b01b404150bb80c600e4076815900ee42e606287078e0e19b2857d0450532023c82390b303d206c40db81bb037e065c06f863f04da0b6485750b788c6052285accf51c0a018c1f180c4a15f023c67a8063215e41b46fe50b385b236f2832c01b215a4192354c7570d5142be141808b07ba1614548824d0d8e195c34380c501e2343c25c8d5ca15b0a6403682d920a2020c84dcd7320df374c11f8c54a0cb18fc14c808f208e09b4822822d137d414606580f520a126fe4e089c70b4e26fa823c1f704b141168238213a08a363c837909b1b6e084c11a90ac842741146c78db703ce019410980b1017e41946b2908d214637ba855d009054d084e8228d8f1b6e079c032906f011e426c10990ab1bde0a3c12e8dcf011609fc85790b306160c3411086bd0ed2421434480e307ae0312859c21320de09746e7827f011601940df8e6720ae42c606286890cb21af483150afa0de42ac6f7908d1aca426c07690ad98ea01247f650aba08a36dc837808f042618fc150826d052a096401590791a66022485590a901e2359483f8e0ca1570a54837808f04b2008484d83d720ae038c0df8e66a15309e483ac06520b54116837909b0426097c13180531b9e37bc0458277208a035c0cb81bf0376)) (q (ReplayFast.packedGroup 6 0x171c2dd51758c36136432851699c2e0f7471251618122095c12a802b01ba412a8adc03b00f545660d690a6a24f15bc7ec505d836a4172829c09120a541660488035006e326466590538226060c0bc503da11a374a7f0c0f520b129a60ac8155196e429c63b477d8efe1df481e46918d221de433740bd817a26ba4dbcd150b0a349a05ec2a1136e414405e8a6894eb032c07d9052936f02f44db89af14d3366c11982391ae63154454c04d1151299e7f08c3e936f0a74533830b017a421417489b707d617124dbc2a1063a157c7f289b7219e0fac07d80e3002e22a24dbc9b9138e17d42ff8485224e26da533c29d017a0a842fa85ff01be06ec0df81b10b8a0c7487d855f090a29d45348a67224f137470250b787d6038a855c27704f2364a556c0631b92370c85a81a9216d1ef60318c4d02b201fa05ec2a1017a0e2c4d78aad0f7a0b648308c4b20ff09146d95061809622a2805c3df07b6456a3dec29d05b641fc16c8641031e33ac69d87bd197d2ab683c802b00320b644548c4b041e270611f8d68937f044c83c465783de083a05ec0bd137e0a7483f82a10c8222a400c8049009601348b0907905b6064445891591976054c67440bd817a26fc14e907f20c219048a18657003241e485782db155a270411c9167188630f40298057032230e43dec1531105195e16d90610f7a41e485789bf053a41fc8a180bd155a195c4e04aad989a34fc676823902b222624e0c29d04f2019485483d70b8a17042a485c7201644023dec02d004a00ac4df829d20fe450c05e827904360194830820f22ce26e44e087bd20b60f5c1d085c50b820ecc2a485c7224e371205ec9bf053a41fc13c90610c82065c05890bb05b644f4048904b02ee00ac00f801902260654107907b22ce42ac05e49bf8f22065c4df8069155a412c00c904f0f2226fc5568197209600b4048905d14be411483090bb0b0a19648b2cd5703363402556c19722ca4464556830f01f6076a8b2cfef155b0b6c89e49bf937e270432bc2390cad26fe3c88197208a09e410d806520c217f42fa8aad2176161416d913d209600ac00c820f22ce26fa89ed13d19c2066467250bb832e34fc0cc819b1a2a41746764aad8f2202dc058904520c20b6c83f80d301c2459485d8c4d04722ab28b2c279043601942fe85f50b0a459411c89bf937e271c2a4856b0b3a403c8935165832e30f463281a1076630fc016904a8f230a843c8512f828204340848cb2a24b0934062908f0d8d1b163bb86c4915301a48b1479181760e241c590510bea17f42b58069208a18fc07f8083009242742ed914f224919661f283b28ca713e427a8509090116a61f083d7228a0e2488a40bb817641141c582db0b52194c1ee83e122a5194e822838b05b602ec2d480f10ca6313404590a90caf08ec638465381260a5412a8259213a097c015916720f242a40448c3e8b5303c411c85a901260a5412a8259213a0084015802f20f2194c85480890f220564670465387ae0f741f183b31c9e03e40df80e28b5308e407880650cb2195c1eb83dd07c243542d486530cda44bc6808159115e16b4454512fa01e451467f803502b201da86acdc5201e370a32cc08b0f2205646764657847203c485440bb87160194822827d20a217f42fa91650176450c62182390cae355c807856b1aa60f842a987d1147a290c2ce894e8caf02341ee90a88177459416d827d036241fc18780cd01a6038414a81db0176196484e80a7214e0ebc32b90d501de313461f912f0b0a2cf286ad0af22d1195e8578d271a02319408680ef0cad02ee05a80bb07ba0f8c1f090d522a616a43298679227e45ce7f28e4ea27f0ebc8a283b5216300d404d4659a0fe0a5407080d300ca09f48588397201e0ecc8a4802d20f242bc06286890cb21af489f8239189a454c8a0c1eb0aa608a289fc06520c6089c2a98dc2a16341fc14a806504fa44fc6328dc501de08e404590b0a27f41fc14a80e103620b6c032827d011a45cc853913f0b0a45048b4d169047230f461f810d0cad45060778c3f225e2a4232bc065018a45a48ab86870472115c32b8c3f09f21a947f0816aa27f33b485a913f228145ce04681b100ca09f48b580c50d0e1a2432b86590d8e1a6c8b98ced216a45040be916ea2e7023413e917183d61614126516f99da3304626916d82aa05028b5c0ef01d630d28b4d0af00ca031434486590d7a418c67690b5228237128b3c2330472311a8b2c06922ca06c418780fb03b6020c88c801920954596034916122c703fc04151618c820064024804d20f242740c88d3722b308cc49751558d6216c63b486708b53019413e86850d7203141ee83e122a608e488085a90b6229228a9cc65201e318289dc065047244ea1c5c2db071543d627d81ca8717414487a915319d60e2c0cd81a922b234ea87ac0850112022c6898d93036e43d28a9c0e501de312c0349152871745548288ceb228e018c822915d04fa031434286890ca61964356869b0df645846c9838b1a7606c483f830f019a03848ab845709f207846d7845b0a2636b21c5c06322ba458c0ac815302b6312c65f8dad00960e2c1c88fed1b4a368406580cf1b660c848a8854b06e5458e8a380630286115c0e684fb09de36bc23184d309b236945fa900f0b0a36a28b0c093052a095412c909d003600840f88d69047e) (q (ReplayFast.packedGroup 6 0x35cc6e9908d1b36015c0f782f1042a044464ac53f026a112482647ad8c0217d43d682fb207a0bc263bc06101ce47523d6c2fb035e01ac3208d9b1ae6374c14681ef020208c415e82c304c641cc0c987ad01c52a2e31591b300c2190464a8a8b239e063c63b91db00f219c43b486b123ba351c0cc81c6a3bb18ac17d51cf85f604443208d9b1ae6374c0f78057041e098c0c8812e951717b42fe863f05f6366c6b98d4703de057c0b28cc91c0204445454c95a36644f464a912f05f633d48e0c155199144be320818f23b631dc89e8061238201e48e78673200644ba8edc0ed01ce350c69b80a91901473e2f685fd0c7e33ac6748cf103de473c107821100b614fa63bc035006e32ec63b80a91989470689e806119ea351c66491c1225d476603c87570ce5325604480610c0217d417d82f31ae6374c67a8d4703de015c08680ed02b2083c0a082630d2e32543bb803523af19e404c51cf8112018412d8263239e0b646758d3b1912474407680350d3a02643ab867ea39f01848eb8ce51902474407391cea3af022403080ed239e474463c803523ab026403c91d38b6219f28e8c10d0281473e04480610d2e1a743bb87570cda1b2c03c8005006a323464c8281049547363158245239a0bec6e951cda0ba18ac30085f5238e472e17d82f0a393108c26984bca37f04048df51c7836e4716147830aa38746bc13751bf835a412c00f802b20ba024430085f5211a46fc17b51c181da1a5c01b87770cda01e28dec41f086d1ad6045824a89ab002435a91bd2352470426a51a1a34203128e0d05d012218042fa863f035a412c853801f230e0bc417b91af04de040418991bf851a0b0c071823120e716dc83951bd8d6a002404884d5035a412c853802b0d011ad635a84d4a373412c08981948d6b002482e86b5237233a404881ad02ee05f465d815511a546e60049047041e46a682e86010bea00ac0f7907905ed46160b1815d1961411e04886410032015c029817902f606b40ca46b589aa00240488203035a429c825802b14be1a0631f827304e216d6145825889ab0184004905d0122276430085f50b6a461406e80df032e06dc0dc82f7208e234c03a91a917ea21f434081592312341c676828106061ba4399868d0d6a031426a81ca8d0301840488d4b1aba34fc14083030dd21ccc3468681018a0f6c1ef913f1aad46a60db831b0372037c06e91a91a96357432591b1a32a35928d4d05d036e0c6c0dc80dd02b2462468391a90c96175c6865185801229a4469514b80c203b40cd81c702822d743584a69812205dc320904b0226065404b905d14d232c4830c15f19c916d600489d911a601c482e80910bda18042fe85f50c7e467c6ad85b52296057c0ac8cb1230a4184678514ba0ba01c48cf8d5b012217b430085fd0bea18fc6a18ce502aa32dc4df9061a0a6044c17b817b051a032c82382bd04e207bc545c057042a04d4224853e8b6b09146b081591a1500264ec80091a32452c6878a8b187e08e468e8d1305ba16d46704a8b95164184659514b951632cc8a58c3f232301a4025904ea297002468c89d9048a34c2004ca8b1966002459cc0690096404a126c6410bea17fc8c84009987e00248bd824c8c6b1bec1b6424d801218042fa824d19c20bc41898d0f0b6b0564469424d849a2762004c9d9001209368d882dd1a3900264ec86350012234c03a8d1f00c233848be8159051a343c080914b19c2069c2fa85ff01a206cc8238d2d1a2a42bc140824d1a4a12142318b38849b01b48078d2707b6031434386890d1a1de43b487330d8e1c1434d8759049a0794008800d04620ea40a485490abe13742da8d3280130184846828f1a1e0c2c8dc80ed032e06ec0df8ce11a5a056403c866d0eee1a5c38181470282118c004800f1a4a403c69383db0752137449451bb8d9a1ccc34051b9806a00e463e91b79a2246d607b8263057918d62f685f50c6a46ce17d8d1c8153023c07b8263015146368468d1895172a2c68e82fb2366463461f51b393b2234c0aa8ce105ba46c668991ad847a34c28c6c1250c8217b42ff918d130212cc227518d80d219040c9911920f52a2e8d68c3f1a3a04944ec88d3231a34441038a8b1a3246ae1208d30951701a4320831301fa063c0418a8b134146368d68c3f1a3a04948c691aaa35f07dc1498258a35746ac7f79015063546b668e89d911a605540af8ce11a1e0b741898d13047234628d5c1250c8217b42ff805b00a6114c0c989819122049c4c0465f8d9a004c399865ea353417406f81b90b82341c3258d0c8d871d8c36151a7818a1c1e3838078a34b006402491a3832a05e2844d089039546863ab868aa33f467c67281651879467e0ae815b1885356e6828d5b02b231a28cec0cb01ae435a8cdc32506d5466614883eb2329465e68691958bae170281fc41f093240fa334c6690e31406e80d8500a327184c317518f812205ec0bb864100560064089918f041d464627e845b09a211fc28a8bc8a31f098c0ca438b8716365a394c77b0e514636659830f1a1e054c16d8ce08edf1dc43b7518b8d1a03128c4cd1f20ba33da8c3d08d2139461667089bf1961460e67a9181a0ba347238fc71f0e761e12389c77b0e2545fe12c8dbea2fb18042fa82f6a2f70c3468e517983ae0c6a8bbc2510d921b1c3b487790d7a1b4c8808549055a) (ReplayFast.packedGroup 6 0x19b434586bf1b1632441148035046a01da8f6c15901da08e413c8a8e9b1701840ac819723a21a743ab86bf0d2e1ddc33680ed01be03746c591ed151e01dc143800500724314112c22523e715242e251ed846a08f48f650c59b9e08646c74d8b80c205640cb91d10d3a1d5c365808903d609fc1254cb782b203b40cb80dd00c232dc04491d10d2e1a743bb87570cda1a2c35f90c5047208d411e8229236a362a114c19701be03746b781eb04fe031411490eb0a9246de2e28deea18b0564076819701be03740308a8f00ee09e413f8287000a00e46b78225239e15242e28dce996f05640768c95032e037465b8a8f04f209fc68c91cf1a2932de64a80dd047208d48db8d189967018403c4c95832e037c06e80d1037206b48f990c5196e36bc69d92051b26096401783b31b5202340ac92031966071c8a586b3192a1d5c65f867f20a6416604c8c88996f037c06e80d10f5a482c82c8cb707b60f8c1ef90570b8a17048f4c55f23af38e486ec407075d41660458087011a32346e9d06d1b8932de3d681ad036e065c0308cb71b7e34fc07690591ba6031282cc7ad01be0374144827b1b9e46546dc4dd3a18a06b43d68d3f01da483265bd0c5035a06dc82e819700c247e482c8dd302b2352c65b8281006a03148eb8684a0b347e486281b7032e01848f4800320b2050414090dca3f306b403880ed2286039c8fe8d42a3d306b4038920f23f206dc9079211032e01840628c7723d1484614082771bad483e0db819701be03740308c7723fa47a406282810506465471251e9a18a06b40cb80610d0a1a243bb87690d5a1a6c0a0810923d232de6409053196d47f60b384d5035a037c06e80ed190241b48fe8d56a4171eb486281ad037206dc0cb80611c3e35746e480ed01160a0490580c5241b1a143bb86ad23d1482e3d681b91b92022c86281ad1aba056406f80d12412393c1d983291c5e00ec8368c77194d482606f80dd07b20f747208e67240f157c2e25205a3e6480c80590c5035a34ec0ac81b71b3a32cc0cb806101160a048d35203806a00dc6449053197d4806030803b00f147fe1448dcea3fb16148d851978f5a18fc2e385db0abe370c6ee8e15050203bc15650c5a0ba06e468391e3036e33dc8f98ceb0f5a33b414081ad19ca03b40cb80610116031434587570dce1a243b486fb0d0a1ddc3369197218a47bc68651fb8a9208c2862c0df01ba01842e2855f0a92431467f5197a0ba465c67882451a15465e82e81b91a0e478c0db8cf723e633ac3d68ced050206b467280ed032e018404580c50d161d5c37380df01ba465c0cb91eea3af1ddc8eb510581ba03448318221220a33b28fcc0ed2286350a8fbc0dd01a2418c11091051a7d2a3e03090e30e661b04110800d000a2a3a871c0610cea1a7c87151f587c6415a86cd0d9044d47ce82e81b70c0217d410d82f6a3e3355c8078d52a3db47b46c551ef8c960c0a8f6c2191b9947ae69f82191a6d47a60cb915ea3cf00d404c51e5a39e31e28f1c3db07be34048078cfea11f004c062908f0ca9425e346824b0d9b1ccc3664d6f9ade36e40499096843307c410c51e18df60daa8efc06b037a11bc0a851dd87663782379c7690de5476e10a91d983e209ba8eac68f06e21c063758700a39f023c12e8254a39b06145bc511fa23e03128e1c05304be44be0f8820ea1831a1c0625091818a42440b44d7386260bea659c0ed01ce34ec8ac8c88992b042c0848d1320ba33aa3d6c093235d0866049825b04ad05de2bf857d047a090c12286410f5a08640bb8cb31a26366c6b48d97197e0c341898d9d031e34ec0d180a902be3252659c0611ae60b7416c8cb31a3233148608cf11bae042c01b815502821a5c34d87770ed219b4372807901660bfa659c313238632cc65b8cb102b244ba8e1cdd3225e338468790618212452a6e9c15520c135ce0368d1d1ae6374c66481ef051a08c48e183191a8e0ba40af912ea387190430085f5211a040417881af23860afc131819312cd470e15b9073041e005c15d4177843205da65dd155038d05de82e85ed0bfa18fc8e1817719d2150465d8155119d470e30085f51b36365c8d4c30d05ed05de82391a9041e417404886010bea18fc8d78177035a429c8c3826f06260bc20bbd0472352083c0bb82631ba62a2e16c831a82ef02448d7806d0bda18fc2fe90472352085429f820f0c8217d40ca826f02ee0a3415b80df046217042b088d520ba01c41c18d5a843317b430085fd0bea18fc10c809120ba26fc829811302f205ec0be80d705ee46bc5459047235204d40188215069e14fa545c5ed0bfa18fc2a08271151532560308d3b191203b40e3803523b21aca10cc219192a470c6e982d91b2d470e186908d1a3a351c67a91b3821a40f60ac914a992b086430085f505e208642f686010bfa17d431f82f7192a35bc18d805703de195c10a853f06aa18fc09c8135030a00948e14c958c8217b42fe863f0626325415b8b0b0a8214fc106826303220d5409c4d5ba33e356a64ac5ed0bfa18fc32b85411515195e02b8656951708444678ce902b234da10cc1110c8217b42fe863f15160b746b48d9700ae0c4c09781350322023c13180f7043202b41ad853e951704442f685fd0c7e366c6b9805703de325410a47ad847a090c122862b0bda18042fe85f50c7e473454587ad05f6)))) (q (q (ReplayFast.packedGroup 6 0x487e07785d71a85485e06e80d103ca07ac90b50938112486489f80df01ba20ac2e285490b82065c06880610bfa17d4076856706ca403c90f81e5001a07ac12c90d507b6424a912c6a502dd487e2e3906704460f6c35c87770bae1b441568de0a43320ac11c823d229637b2909c3db07be385c8f2d00f1c2944fe06f80dd1056170411281bb227e0a1413c85d71bad44fe06f80dd1056170411281bb1b3a09ec2eb8d96905708940dd882b19f733ec14382891b3933ee6db82851c4920ae67d9105192a065c06e80d100c220ac6db8d331cce415c04480c50d0a1ddc336913f1b9e09640f88d8f046a486289fcc951a6602240cb806120ae41be06286870ef21b1c9094b53a0da32b2415ccfb220a20ac6d78b5307ba0f846d0d06f1c9d2d4e5a98dc903d632546968089032e037c0688061018a1a1c34487790ed21b1c37d82510b0a393c80783b31c820c7c87b4b53992a34b4044819701be0374068806104b200bc0f883b31b0e393c11a803907ba47da415ccfb044a06bc0dd819700c20f8c8f2831b1b4220ac04480c50d121da437d913f16a636746d48d6f8c96487a5a9c0dd244a2d4c11c82351add48960dd81af0636037406881e5196e09643258dc5243f12e459f4b5387c6065c0308089018a1a2c3ab87310d0a1ddc36881bb035e0c6c833855316a615241f1819701be037406b80d11c2e38546df8dd709720964017837f0552115c2d084e896a7192c04483e3167e2d4c90ec4b91bc120ae11281bb035e0c6c1f18c95032e03740688d131a3e346468a864b0472096441581e516a5368611281bb035e479418d83e3192a065c0458da11a2634640f5823916a547961f18cfb192a065c06f80d100c2479426a8d13243e42bc68a89b7018a161480783b30d1244c490e8d24a43f32540cb80dd00c2473c10c8c7d1a22021c01a823523ef03148f5c6850eee19b403d51e587c633ec11281af032e018404480c50d121da435e8da123ca34ec8f5823523ed47961f18cfb032e018404480c50d121da437d8da1227e1a2c3ab87310d0a1ddc33c8225037603748f292250c96487c25c8dc5239e479c6515225811203746df91cf23ce326290fc225035e065c27384fd243e370c911c3871b8d487e64a80dd0c82473c0c88998a3cb0f8c67d819700c2022406286890ed21bec6d0913f044a06ec2fe85f506ca15ac8f28d9d1b52486e32584b915f147961f1819700c2022406286890ed21af434287770cf20374068855323c609648e7821903ca088c11a8c85a3ce32128f1cdbf1b8a192c25c8bf0a27f037c06e80d100c20e5c1d9802f063e09646c990f721a936861f18cfb032e018404480c50d161d5c37386890ed21bec34287770cf208940dd80df01a2478c1d783b3076a0c7c194906d1b42479489f4da181123684644803b0135479603090f6a3c7065c8f792231c2d33ee11281af220a325406e80ed01de039c6878d5d1aca350c64091cf20da34fc674d2231aad08968828225192a065c06e80d100c233846758d070112486c8f18cfb19da09640f88ce9046a487c6868287244a419c07780e723ca33c2912c54d1a15487e1128c9519c2441468380d101be037467d8ced04b233ac0f88ce9046a478c90d8089032e01842e285c10a92489c83382792449419e833822299f708948828d0723c633ac90d8c9519c202240cb80df01ba018413f8cfb1a1a17142e08549243e088c36087330d1a0314913c0ef244b175c6784cfb844a33ac13f91051a0e478c64a8ce119f63404911c4b9244316145794cfba43632546708089032e037c0688061201e0ebc1d98cff076a00b400e831f0652154c67d803b06da1bdc37c86fb0eee1de43b486ef0caa1a241a08013018a10c408580ed01ce32c46728c79030a04c2882c225037a33ac882921f847a342a90ec31f0ed218d290dc0dd01a207940f5825919d944160308225037a06fc67b8ceb050a065c88286bd0ed21b9417f5219807201ea90ac3dd07c247c2112c225027618042fa91b185fa0bda8a5c0df01ba4652112c225027645f28a3c5851b7d2d4e143806101de031434286890eee1da436886bd055a088c2e3859b0a922d4a806c27901be03742e285c10a92171c806422581ba04ec112877b242a451c64a91391a1e452c8d8521784b234fa3bdc1b3037e352a3b3c77b0ece17a28d8d147044a04ec06f80dd2272485c13c82872362350a90bc061021a04ec0cb807123ee1b04399869f23a205246ad8463070e354a90ace1f22723572909c1eb0495452e11e8d60a28f089469d80dd027644e48be4225a29608948a3903ca40b19b433887770ed21a5c3588143240a0732907c15901da4836030807ea41708e411e8deca40b134c26c8a26844b32540cb91ed2366346468e830d044947f60308235007201da8a5c159192a47f48a58d1ea3fb065c8fe815901da0a14547823d2296325469851fd992a0564689914b821a452a8fcc5b10da946b60868089045205a28bfc06100f2362e33887690d62072265bc0dd01a207940f5917e84531a9c35287690ef21a6c35781430392115c27d84ee844b05640768c95032e47b41148d19044a344410c8d1504fe46b4547422582b203b464a819701be0374030823503ce2a3c87182870e6634cc36082248453065c8f68cb702b203b4030808923a21a5c34e87770eae) (ReplayFast.packedGroup 6 0x8943d690af032e01840e090451a8e03141419225021a33b26a3cd4724572ac427490dd06ca08943d685f50bfe070c0d881b31c1a36fc712921b19ee12142318e170b0a12e45de52299b7e0a0c7125225844a1eb464a819701be034403081c1208a0a0c69f8ced1b92118c25c914b1b8a1a741d98757063e1bf41b54d478d0a1ddc3568ab1044a32540cb81c105b2351c8af8ab1222a089406f80dd01ae034468384b9227e3402558c4e9222a437464a82250f5a42bc0cb8061027606ec3de8dbf1c4a0a0c06286870ef21c1490d8ab11c2d486e64a82250f5a42bc88a819700c213a486e8e251b7e0a0c06280df01ba035c068913ea433445486e822501be037406b80d123d244fe89f83b2a42f0ed41d7521382aa01e2902c1550285452e0308159028513a664a82250f5a42bc88a819700c243748d680c50d161d5c398914b23d248146e78dc509d234fc8e8921b1b91481686e8c95044a1eb48579115032e01848d680c50d0e1de4363824b21ba08941b280dd01ae07942fe85f50ac208c28ffc10d02d147ee2ff84d10bea0d942428af915d612e42318d00a3d308943d68c9523bb13548ebc9b71a6547562c283a8a3a3325411287ad1a2a065c03081bd21ce33b28dbc64b09722662274c197035e06cc6768dc908c6192c25c84e8a35b0a048ff514ba22a437464a82250f5a42bc0cb80df01ba035c0688061076646b46e78289229546b688a8c95044a1eb4857819701ba035c03082812297031489fc6890ed21bec18f802f00c247ec1b65115a1ba32540cb806107c20f7c6998e67036606f46b28d0d21cf05648d650dda2960aaa706c77b1c3e06c46ae4d0b85b23812155c225192a065c06f80dd00c20aac68c8d0b1bae06c40dd81bf20a2350c6788de90b8a481c0ac810d0a9237741ef8463028640141b84d0b844a0aac06f80dd01a2342c8758def0b82481c6ee83d921ba3782685c2250f5a0aac6dc8281192a42bc0cb80df01ba018406286870ef21b1c6858ddd201e37849038def1ac3161412743a38502003c008816f07460942685cc95044a1eb485782ab1b720a040cb8061018a1a243b486fb01be03446f68d0b06da0c7c19291dc9a17037c06e85490a9646da2cfc4630c962baa155cc95044a1eb4857819701be037406880610b3e17142e085490abe171c706827b055606bc0d98d61018a1a243b486fb21ce443c7328d0b21f2118c7298373063e0eca887c2452169439e64a82250f5a42bc13d819700c23914122894e9ac3037c0688d611c820f6c8eb4d6181be03441ef83d921ba393a155ce0d04f6037c06e859f0b8208942e2855f0a920aac64a87ad215e065c0688d611aa6091485a83d921ba355a85ac061221d38362cf822501be03742e2855f0a920aac64a87ad215e065c030877b1c1a34fc6a58d531aba09dc0dd83df19ca031423191d49c1b0aac3bd859f044a037c06e85c50abe152464a87ad215e065c03081af036233dc83f8e151c3e118c1ef866506e1167e1558c95044a1eb4857819700c2414483f8e0d0ef6352c68f8e251c3e06bc6d08cf7018a0434343859f0ef212e49124e0d844a1eb4828907f0556383485a8da187ba368285ac22520a21eb483f8c95215e065c0309114a0af031434583018eae1b9c1804e0d992a08943d690af032e01846b281b31cce415c88a4da1a42a0f8c1f081b31b4137ce8078e4e8b3f065c9098e17201e3854231915685570aac11280df01ba170482881c3063642d43d6907f1be6167c1128c951a66065c0308e0d05ba0bfc68686e502b204343b490e68b3f325411287ad215e065c030859f222b031434591058eae1b9c17f4df3992a08943d690af032e018468f8e250b3e37cc062459f8b3e168c5ad50b5844a037c06e82ab0b8241440e1831b158537ce3448df30ed233dc34d9092855718fc15585daa12705648e8482ba22a39241ec8e568f7b387c0de8cf68da71a140624671a0da385a155c63f044a037c06e85c50abe1ef42e38c950f5a42bc0cb8061216a09bc83682ab1b9237346e18dc5037e09141ec9092855718fc11287ad216a09bc83687bd0b8e070c13b8671037e0aaa338c22501be03742e2855f192a1eb4857819700c220ac7208e4f07b2253a155c2770c7e08943d690b504de41b42e381c3192a42bc0cb8061063643341558ab915821b5436983a10ed21de472986710d8e0914125800500f542d60e180bd0636293a3dec22501be037406887bd07c60f6c1ef905723d217123dec5c709a2070c64a82250f5a42bc0cb806110561ef4849d07f129d37ce16e8df2a0ff484413d8dbe8f7b070c2688225105632543d690af032e01843de8277129d1ef611281bb0f5a065c030807119da42d40ac92050f7920ae1128c9500e2433c16e82d90381089664a819701be03740309105044a06bc41585c10b8e44fc8498d131a7636bc805808901da031434287770da2485c6cb907f0559485e06f80dd232a20aa849c0dd105608940d7910501a201848498d5d01da48648a58de9201a07940f582591b91424e89f80df01ba20ac2e28549044a06bc64a819701a2018490c90931a1e03b487291f104b200bc0f283b320ce023469351f1a15e34540f59066a1cb0f6c1ef90e4a127486489f80df01ba20ac2e285490b8208940d7819700c202248499217243e419c1ed83df23e1)) (q (ReplayFast.packedGroup 6 0x489607780e7192118d60308634a1ab12e40d2808900c2353c6dc90d51b26039c01a83df047247da911c29705360a4413a80611b8a37846d480ef03d608e4729921f1c720e04714803b20bf01ec82f866ca43f03bc1ef854f221d48760f585bb0a92088c35e87690d92092a36cc4b9034a0224112806107d617042e285c70bae15246a390b31b8a378472980ef04ee091415686d50db21da439986bd0d1a44040628da907be481c71c51ffa11a37828fdc22507d617042eb8d471bc247ac729824523f61f0c07151fb8c7e47ea6a3c09304b200846a351fb811e09bc3ec51eb85fa18fc08180f9063647a61378a4e9b4302546d083ae9a8f18fc049825504b2038c0f88d46a22b0dac86ec45702a142ce04a83af0766103c72dc02301c5374e1f585fd0bea0a742e282e90acd368620780e29a8f03e41394c9581260a5c12c802f07e20eca2cfc3eb0bfa17d404991af052e13a62b385c485573604114c0c5046a00e48f5422581ba037c64a822901de039c1128d1918fa41b48ca91e8844b08a407380ef044a037c06e82ab036613a48a2859f0cbe374c6a38e4f2442399a6a3cdd30b3e08a407380df09d2451415581b115e62be46d0864b1a8d36862cf8af901ba037c112822901de13a432f82ab035e34346d08adf08b61364730851315d9368611282ab035e037406f822901de13a432f8e49036636826e9c0dd01be089411480ef09d2197c2cf82ab036606c40d787ad1b7e370c6768dc91b9e192c6e98bc308b6488a6e9c22509d21eb415581b3035e370c6d0c5f50bfe33a61c3847e8cbf170490385d71bb9167e11480e701be13a48a282ab036606c40d780ef01ba17d42ff8ab11b42167c861865f1c9e192c674847f1c9a116c5754ce989d2037c11480e7228a197c1c38e388cbf13a415581b301ba037c112822901de039c2cf90c30f5a1dec0d78da10972161472083871cb60574469459f8cbe1702274c2ab036606c40d7822901ce08943d685f50bfe0d942428ce909d242cc86e8af315be2be487385850c96374c2cf8d06a1cf399c2318d0ca1bb17fc2fa8365090a387c67b8e251932118c8368d47177942ce2ff85f506ca12146df8ced1b92373c231864b178513a667485ff055606cc2fa81af06ca12140d8822901ce03bc6d086710b3e374c25c84e91bd1167e5a9859f213741b46534dd39cae393c32591fa89d308943d6822901ce0aac0d98d4f035e36840868ce90166325485780dd064a12e47338ca70b0a13a46c380a9039e46d2338ce1f193212e43384da1a43641b463c4d4f9b92323425c8dd299d317fc15581b30bea06bc1b28485045203bc06f80dd0b82489c67485d71bd234de2318ade99d308a407780df01ba170415581b301ce197e2eb8c911bd241b490e439d8bae36e2155c22901da039c640906d1aae08943d68d3f055635942c2865f06462bcc6a7839d079e2b3a32fc22901da039c640906d1aae08943d68d3f055635942c280ef1a8602cc64a90af19d235740de8ce5021a13a469b81ef04c6426a274c061007207a432f8250855708a407680df01ba487c2e04229844a325406f80dd09d208a4692900f240e47a2114c4e90556325411287ad215e065c06f80dd00c2368411481b10366474488a907d818a1a1c3bc86a502d908a66d084e9192a08943d690af032e037c06e806120fa06fc0de91d1216608a4807816d0d4a1de434380c524322be457990e70b5a35921d1c3a323a942ce06e80df044a41f49038228a0fb08943d6907d21ba037406f84e923a2411414190b2a0fb089415584e9222a368464a87ad215e065c03080c50d0e1de435290af032e05b2273c68b0eae1cc46df8dc31a7e37246e7864b09ce13f4911468f8d1e03126d0c4e90556325411287ad215e065c06f80dd00c236840d781b103662ac48e89115018a1a1c34587790eae1a9437390dd20fa403c8ff921b9a0e12e468050c39cce12e482a507d9c9247bc7204da189d208940cb80df01ba41f40df81bd23a2430c114900f240e48648738da0a43334341ee8d00a1cf01848734229837a13a464a82250f5a42bc0cb80611aa633fc90c810d02b208a28e8d1d105020a0c70a92071c4947463d68dbf1b86481c8d650c3a0fa06f42748c95044a1eb4857819701be037403080c50d0e1de435286c72432403c90391d102d200340868251218634328e8c2250f5a474469f5219a3fe33fa6d0cda11ac9482686a83dd1b9d457e8d69228a0fb13a41558c95044a1eb4857819700c21dec88a9209038248648228283018a1a143bb86ad20fa341c8af8d5ca0fb08943d684e90ef6325490481c12432411414182ab222a42bc0cb84b92436403c6ab907d1a01486e2748c95044a1eb485781971aa633fc83ec15920f948661128c9503820b6427480df01ba481c6fc5209844a0aac27491150f5a1dec64a90af032e01840dd8ab10502031434387790d4a1b1c0b4800d0495445606f80dd232a47d472092091be52ac670a8e1f201e12e470b477ba1aa12e46e444e9992a08943d690af032e018486e911509d234cc68a921905060312274c4e921ba08943d6877b15e62ac40df8dbf1c4a486c6a3c5851c2d2ac6915877b15e62be455890dd06ca32542fe85f5038241142d3856115e11dee55884e9032e01846a381bf0ef6439c67b4d47a4562ac488a90dd192a) (q (ReplayFast.packedGroup 6 0x36bc685854d1cc9342e2fe85f50ac62c42603cdaf1cce17f42fa8e410ad62ac62a98b108ce30a2c8e742ab8db202747338e4f07ba0aac70f83011b921614338868d9a1636ba338c09d081a37a411c89d8881b0894147921d06150c060448061012646bc14a8daf04b20a1c0f281f11b0e08d411086c10d721ccc3bb868d0da2031415381991bd242346ae42ab8db2027473383dd011201840d18289018a1a1c3bc86a50d8e0aac3d68dc90b0a0944006816885571b6404e8e6707ba02240d180610512031434387790d8e36bc15591711b910aae04e8daf0db2399c1ee80890346018414480c5055637a411c83010b923992180c289129d0aae34287770cf20274044828b239e479c653409d8db20894155809d081a0c0455880e70ce20a646a790509563027436c82ab081a0c0440b8283012a47d40d2808900c2031434287770cf2301c8288ab10ce1301e155840d044a2c5e1468d4e860306940448c07051a38d414091f500c2031458b868b0c960c02603c06d012a08941f283af16a710240714b17a3ea0a0403080c50d0a1ddc33c809516a62ac61f28635a42e42c2206c2ab0db2103431a8ab101ce19c41478e3495631b64155840d0c6a205c04a80e107660c7c13a900f23ea06940448061018a1a243b486fb15620a3c72d92270aa60e2a558c6d9102e018455890f71b3918d604a80e107660c7c13a85f5201e17f42b591f5034a02240308635018a039c8a28b530c962c5c2a991328c6b09d40d2868b0eae1b9c8f786348dcb36942a58db28c6b1a2c3ab86e70d121da437d91f500c2392418284dd06d510361558225081a353c71a440d813a1b647128817050617d4155900f0bfa15ac8fa81a50112018406286890ed2370472d840d102e1b946ce838b8716366a206c095044a135c1f28e2f075e0ecc011831f01c618d420685a70b42301a72dcda5245637726e0cdc10555353e04a8d4e9c4b1b642fa82ab201e17f42b5809d034a02241128e250c962c5c58e859b164238be1f290b29c4b38940738b529c4b36dc0f5828123ea018484b80c49b8302541128d4f87ca04143bdce5b0765027636c809d0ef61eb46df905105d2423467691b31a7d1dee36c809d102e47d40d280890ef6353c13a829505162ac46ce8dd70aa603bc11c90b49a9f1dec15580951c5d205e8228e248ef70274155900f0db247d40d2808900c2373c6c98dbf050e205c82f91130ef5205e36c8dcf1b260a1c04e8dbf051e43523bdc69b155a33b416d8dbc813b0aac04a86d923ea06940448061013a038413a83af07660ed4194877b0f5a0a346e08db9007603bc8908d4e8ef70aac04e80e104ea1dec14588171c6b41b491248178db20aac04a83b3065247d40d2808900c20314342868b0eee1d5c33686e723de01846db8def1c6a08e48ad477b8db2205c6e7409d8556025436c91f5034a0224030905f013a01b43d6877b235a03141f2913ea0bf025411280e501ce353c12c802120c9027636c82fd19f60aac04a91f5034a022403080c50d0a1ddc33c809d102e38be12c802f0cb1205e32586d90bea0aac80785fd0ad61dec6c986e58aa62c5a04ec0950112373c12c802f03e20ec46c783b5078a00e404e8cac855712e436c91f5034a022415586e51c2e0a6414791eb24591b9625c82ab04ea1b6472b91f5034a0224030864b0dca0a3440b8de08dcb1b6425c8e570c9638bc6e282ab04ea47d40d2808900c236a40f5905f018a018418286e50ed2236435e80750441417e25c8da903d6022484b4e2f855609d436c84b91cae47d40d2808900c20a541458e171bc2192c40bc0ef20ad0aae36c84b91cae47d40d28089044a01841558dc5050638bc40b8e1723d6031434386890ef21da4363869b22ee417a8f5c0ed01de47fc6ab48178c96205c40980e3020a47aa717c6d90972395c1558dc5050647d40d2808900c2033c71780c501da03bc6ab8de1211a385c325922f05860c4c6fe522f87ce38e48398e530a962c5a717c6d90972395c1558dc50506069411280610d121da434d86bd245e385c1858e2f1b5245de8bb9050a45f1a2c3ab86e71cae0a0c0d291eea453395c2fe85f524510aae36c84b91cae47d40d28089055603bc0738de1239e328a916cda91bc248ae11c90a8a45315ac89b8b16a2ef0ba4846921b2126355a82fcda903d60a0c044824a8557018404991af04b236a40f88287055538be0309063047237f41868de08db3022411280610db245dc04a83f1192a0ecc6e483291c5e00ec8368ca701ce368413a8291053637a46d781eb0472417a364c5b10d91368604a83f10766008c6d085c0a2ef1b6404480611c9e0fac914827505220a6c14e82971bd236bc70f8dc901de07ac11c81a32456390491683a122ed48b603080c50d0a1ddc1c0866d22b638ba915c3d920ce153c732522987d61b647278089044a17042eb8de91a8e39941228dc92452431c0cc806b1aba040c3e280e2a45309dc12280ef0b8a1524030910f1c82481c6d781eb2202419c35e83a10ed21b24128510f81de0f6488752238b76171c4a7500984720ab48049062a43b0c34702422980c246bc12c8daf03e20a141148d868db31b6414b829b052209d407080d3097206940449223201e0ebc83683b3063e4354912840700c216ec2a492271b4a377411c921ca44f01841ef91130c69) (ReplayFast.packedGroup 6 0x1bec3b48689018a06646b48fe51aae352c6d6c28f1a9d35a61ce83651c5e358440b83e1011208948638061013a0dc437d87690d1203140cc86f70eee19e40b38641072e39346d68097006a026c1cf89651fca06421b8c3e106ca089427c845700c235a418f832521aa44dc1b850d5812a0eca863c27505060a1c67d830b1b260c340498105218b42140714d6987c235a285aca3f148a169c52650a5947a28fc2ce8a42a12f446c589505f84fa0a1c6cb439d813a089430085f505fa0e7407280ed01de039c6f28e61011e417c1f490591fca1b646a9505f813a0e7407680e71cc2023c0778de51b5a03941128e2f20b241b4726505980da0a340714e619fca3202726c3650bfa17d46b0856b1fca355c6b28d3b1c8b16145584de59fca350a6d6cfe51a7e19c46404d618bfa17d46f2440b8d8e35821cec40b0739321614d8da088170254642809c873b068c04e8089044a01841ce83d709f2115c6d6840b1c7243b42368d011c9a04340ae90a50285201614d9206881702741ce8dad044a0f5c27a84fb09f2068c03883dd07320e845678805081620ac73090ed08da1a5c7f287771aca356c712c6ad0399102e14d840a900b201c402822507ae0bf430085f520b23914712505985fa3f9418d8ac08817102c2e04e458bfa17d414885c51cb6159a6d6c22507ae13d427d81a300c20d941ec882b1fca14248fd8d571c9a0a4414d81651bc236a411c8d8b00fd0e761ce828103460274044822500c2031434386890ef21da4363869b20b236b46b08e3921da0fcc68084f9021a115c236814302ba39326d6d059073a0a0404481a300c2031434487690d361a143bb86d105fa027482f8e611b5a0a6c90385c10b8a425c6ee8e45048a465a730c22520be13e422b80611c92426c236810d028605747305097851a0a8432f4dad813a089482f84f509f2115c1ce82810112068c03080c50d121da434d8dad03d608a484d9097216242ce20885baa16301842a4920b20cd425e1489096a13739248768d0c8453068c0448228a12f417c17e82250c0217d48ca86d91c91417e1f983f71c9141661ce82810112068c03080c50d121da437d86870ef202741128e2f09f2115c1b586a50112003c0b44e2f87d202726b0c281011235826f2c29109d10e7604e839d1b830254642c3ef044a13d4346c405075d0e760d1809d044a0e743468c8507c220ac1ee920900de43b404991af24323f948ae8d5723da37841458e5a990b1a3414481a3013a02241128061018a1a243b486fb0d3632143d68dc51b82370c87683f319da13e4086845708da050c0ae8dc69b830c941f48d69844a01847174c858d1a0a240d1809d1b8232146b4809d03460a240448061018a1a243b4869b1bca36b611280611b4a43b41f98ceb09f2043422b846d028605746d64de58512018406286890ed21a6c34287770da2089484b80e109f2115c82f90ed08da41640a3c0611bca33c40ae8146a12f089482f83f31a8d417e34287770da20a246ee905984720a9a6b4c2890112068c03080c50d121da435e83651ad236a489b8de10472089a6b4c08900c2031434487690df608941928c9f1b2e35a40708e2f89f2115c1b54d6981261a143bb866d00c209640f88d69007208fc03d4c9f864a018406286890ed21bec1128e2e990b024c0448061018a0274112828b043219c412c802103ca321464f8e5b87e635f608280e2993f1a143bb8679011235f464f8039013132160448061018a1a143bb8679190a00e482c8e3580c2154c11a9066990b1a143bb8679011232126e0c2890112068c03080c50d121da437d82251b8a364c71a8dc321da0fcc6e08cec9c6b089403083251c5f154c1b9845707d213e2346c09d073a0bf411286010bea373c72b8093235e1a34712c82b0db343b417b468d9b9e024c8d78db705fa33ec0d18089044a018406286850d121ddc3b4866d0df61a346f782390db2392487683f31a1a370627c810d08ae455a36cc32501260894030836b00f6115c01a803909f232b46c780e122111a3634487690d7a373c04991af1b6e0bf467d8061218a08d40f38220873b068c044806107ee1b643d6829b240e17046e186350d1a1bec3b48689018a09ec1ce46d9844a0fdc27c81a30602361c36c863521da11b46858d931b8e36e4676815d04722a3a31ac6350b3e370a31ac36507b218d26c3c27b050a365a36cc22506020fdc0d1808900c2031434487690df61af43468d871b861b6414b91f29b0f0fdc27c8457034602248768d0b045233b2685c2971a8d1b660308da51b863774049829704b208e40f282228d1b08941fb84f908ae01848cd83650c6b167c6e2430187ee0aae1489194845304348ab409d8db20274155900f1c8208a431a83011c3e103488190c6881b399c346828307c2022403081eb081a154c6859066860318d404481a3060118d6073909a8603399c141900f1c820f8404a8061018a1a143bb867920da0f9431a8ca684531b6404e8e670556403c72083e1012a02246e491af1b5e0a1c2a98d870602387c0d182289b0f02746e482ab01de417c1458de8845302548d78daf201e390411490b51a1708e46f44229812a0a2c11442ab8db2027473382250bfa17d472782ab01ca03bc0738de9194e023c3388dc90b0a2014685828d01c60f9c72085611cca152c5884d0b9cce))))) (q (q (q (ReplayFast.packedGroup 6 0x17d42fe856b1bae365c6f78de91cc3192c2a98bf09c83022403082ab2422031434487690df61a1c3bc86a500f208943fb816f020e003c086836b21ba33c26f2c08900c2031434387790d4a1a143bb866d00f2364c11c807b000605ba6decde908c633c2556c3651b9237146768325155a118c350870106d535f667d905f04251a3607080d5081b09640f290a2860342ac13f8d9685570894150830100da1eb4146840d07ae0aac32f91f500f208946f2868d0ff6396a155c3d7051a0d946a782ab10551036180840d034644248468fe510ad1036180828d0f5a01b403c8167044a19042068d7d211a0ba46de810501c6023c0c887b69b7b022403085af17860a0c06286890ed21a6c1f38dbc9ab70fa41f58bc31ab60e746f24d5b87ce38525e1c3eb07ce39222d7c3e71b85103618087ad00f2022411283651afa0bf41748d5b055641145e1810d0b5e103427c90f708ae0a0c8ab4d5b9afa0c0417487ad00f20fac8228bc30b5e0fa42064bbd977a03122d7c3650bea17fc26884850b5d2f0e6be8301044a0a3417487ad00f202240308ced1a9e0a0c68080c510ba2ef66ad86868b5f02240868463177a2f0c2d791569afb0c041468e4100da01e411287fb1af9390618087ad07d6457c6e94e3d895612026f2ce411b92399c80792211c9d36f667f90931aa5217619291d4881b10346e448578346069470f4301844a18042fa8301051e0c2c18682f310ae3984147904523ea0f746a7882b21da393a42bc301051e0894185830d210a01e46f28857020a353c15580e31b524114049885d0b0a364a42bc30100f237941559045051e0894185830d210a215c6fc900f020a37f4071809310ba16146de48579bca0c04147822506160c3484280790bfa17d41b28d61208a15ac2a988571af93796180908d1c7a0fa46f24e3d86020a3c112830b061a38f41f38df89c7b0fac1809045051e0894185830d1b360894180828f06160c340448061050e154c6f9823d1c1137ce86c80c49bcb06940cc8d5c8db309fc831430180f20c0436c83d7055645a46f291e48db30c0403c8089044a018436c8e1f218e0fa40cc82ab09f233ec6f28457018a385434490ed0ed233dc34d8e3c8db30c040828079044a069436c82ab102e379470a806f201e385c6f980e3051648846df4df38126451c42e4de5902e36743c9c5fd0bea0d942a9856b15e11b661808d9d011201841f283e707d6385c70a8cfb102e0c942a9910c860301e411286010bea37943c983010db21a361eb822509ea20ac04a868c8f2739848fa8e6707c20f746f987929cc30f5c1554e2582ca07226f2c1a3011201846f282ab19f638940624e2f9b92041458b4e258d0e1de435281a300f2386e044816c9bcb0fac67d81a31ba702240308d69818a1a1c3bc86a500f205b26adc7790e092c5e049828b01c50ebe04a83ae8f4f018406286850eee19b403d800520cd1e8e04982550f2f0ae407147939c8239241cec64b15f102ee6db854f1cd5027664c86711b7d01e6112809d073a01e407280ed01de039c8638de51cc20a3c185808f061a0fa48624079813a089405d80791c4a0a6418582d91fca0c7203cc0bb013a089471784f500e23f9403c82e90a1204146ad879720b101e61508e2f00f202ec146865f044a2c5c1ce91691ad102ee03c809d044a38bc27a84fb09f2115c0b380710f2616643d187a720be3f942848dd3201e43b489e90fb1ab602ec90a8e1b243102ee2cc808900c2031434287770d5a02ea71ec10d229502ee03880bb039a37926e9c5f50bfe120416d8df88f4f1e8c03c809d044a38bc27a84f902ce190430085f51fca0a3c284810506160c3484282f301c611dc0478d531c7a06440b2878c8f471e4c2cc8079073a38546e9900f22d11e4e04e8e2f073a205c1558e2502ef205c14e85c50b82089418584f500e217f42fa8fe50a12105c18e90390ace0b6c0378d5b01c61e4c3d387a302ee3f3a712c09d073a38bc11284f909ea01e427d845700e2385488990c721da3f948cf819919ee386e086914b0d2e1ddc7124d69a3a235a26e9ccfb1ad301e404e82251c5e13e422b839d0112018470a90ed08da33dc70d810d03420574274c0c521b6050a03cc09d044a38bc27c845709ea0e7404480611ad213a46e9881720a20f846eb9113218e09f40cc8165018a1a1434487770ed219b437d8079000e0daa6e9c365013a089427a84f9073a02242fa85ff0536171487b85491fca368428491090902374c6eb92111c46443c70b44e99ad20d94717839d013a022403085fd0bea13a440b856b07c20dc482f86fb0ed21a2406281991bca3f9469d85530472275a274ce2f06ca13a488183d9013a089427a839d1c9a034c14e868d1c2d39361b28e4c89d317f42fa827509d1444e2848e1aa20735a41b2809d044a38bc27c84570112018488180c50d0a1a243bb87690cda1bec1b5831f000e0c9486a807b1bc208e46d45103873a02740cc8e4d053a431e7f28d4a9c9b17f42fa84e89ad30d9404e82251c5e13d427c839d011201842fa85ff1ad22c5c7f28e4d102e20ac87b82832212031488190c71c2d44260b38199227a0ba46a55103864a115c03086890ed2478287bc7ad09ea13e42fa85ff1b7e431e28482e90901393614691949ad30d94717839d013a022411280611ac2205c1f090c706e2) (ReplayFast.packedGroup 6 0x4c01b8cc50472418a3d1c091044a05ec089905d1b72330467687a31b2501fe1f5839b00f23464693827b011a01fc14d85c50a9234c488786f7833a0aac7f28d0e80ff0c941ec839b00f2346407782251a2608e46f284f909ea01fc2558d2a80ff089427c845700f201841b586f70eee19b47f2807f02ca343a6f2c0791a26023413d82ab1a5a487c6984bc3a42241fc6dc49b7806e484a3d1c15522750e6e03c84d5044a46643d18d1f102e02440bd802d0736161443bc6591c2d0e6e3d1839b051636fa3d1d199044a2f0c3d187ad051a27444db47a3978601e411288770f46025480783b31a4a00b40bd47a390ee466467d8bc30c0217d471a87a28d7f01846868dcf1b6e069c6f2869d0eae1afc831823d1cd521e6048822502f6044c083905d00f21354030808d07ba16146608ced02aa050434e87570d16031407680e71a7e429c64647a380f2135411280611a4a34cc6898d271c5e01bc04683dd01260864338828b0f46396c6888c7d055634b40f3823501ce192c833859b149921de8cc8cfb178601e4112806110ee13e422b8879072e02541d9802f005a0c7c8258d331a2644c41f083730dfe1ccc36085b500f201848a08d1490f32f0c112887709f2115c27a8365233233ec2fa85ff10f2417471e487986ca20ac03c80611a66344c6938e2f0aa60c9410c83731a221bfc0f382350e661b0411148778bea46642fe83650ad633ec5e18079044a01841558877072e02541d9802d063e412c6998d2d22620f84325836d10f21bec3b48689018a039c8368c7c90ef17d48cc8bc30c0238d42fa85fd06ca15ac03c82251a66344c6968e2f020a192c2a98093051621dc07149d18c822742717c07923b92f0e03c84d5044a038471787ad1c8240245e14e4181c2036c8cc87ad136e0354112817b005608c42fe85f506ca15826a7cced207a34fa4dbc07909aa08946998d4f136d38be03c83e901c2035426a82251c5e2f0c720817b00560964804c5af0b0a353c1f38e389c830f9c6924e2f81c208946a780790556466467d86010bea38bc71ad05d05ed38be1eb80e101aa01e426a8d331a26349c4db808d043219c412c8d1118fa07940738e349ba70f5c03c84d500c2374c04580c50d121da434d8de50b0a34048b68cd29bcb0184686916d19bd374e1eb80e101aa0184038840f011a031486d916e9b9b3404669808b006e05548d34dc1834e34346808da18b0a33b26b4cdcf0aa6364a6a3c46324092fc61428d929597153c69849d18122421c0bd801f0226038c07b8101032921561b587cda12a19b21cdc079044a347c6df80910735103e03c82251a4e37141cdd0f302f50aae0d381ab1a0e417469641479b3a205c2fe85f50ad638542a98bec818717f42fa83650aa615ac42a8bf10c9638ba03cc07913a2030c03c80751195030e03c82ab028e0e6c061904520a20e2c6b4915c81870e6c0a383d7055601e411280710b320a7418585c10b8e103c6d080c300da0b6418e81031fca038c31a90cf0f99030e17e80c307ae05dc31a8aad201636ba556c061201118d66f083db1bd1103e14e859905fa0f5c11283711b4218d46e2880507b605dc6e4439b828e0aac03c839b23ea2bcc57c85ad129e399a1cdc14707ae0894556806d100a0a6c6d0839b1c2a0f6470b439b87ae17041128da100f247ec57987fb0736038c2078aca955b0aac03c894f1a8e01e45568daf1ad308e44e84d47828e2ab4805823900f22742556c2ab028e01e455690e907b6253c6f44aad828e0aac1ec83df1bc237046f4494f9fca0c6c55c43a39b9e399c04991af1fca36dc18d823913cd0e2e8758dee86e30f5c6854147855601e40a38371074641441c589d08d1b018411c868c87470dc40a382ab00f20894038829d06160fac1d1806d05b20c7486787cd0206038a1d1c371053a0aac0a383a304ee2ab41f585c10b8e166417e808900c205dc6d98daf048a06944a74aad828e0e8c13b83710f270a74030823920c61ae43bb86d1055a171c32fc3eb0b810e8e1128371053a0bf4155806107d6368432f83a3240e0ba487b8aad1b850e8e0a3822505560dc414e83eb0cbe373412285c50a9236846e2859905fa02240b380610bfa17d46c981770ace42ac6f9912d21910dc61d1808900c2051c15583710f5a41fc6b4437187460224030837119f635a21b8c3a305560dc41f582ab044a1e4c6858dbe8f270e8c1f58147055609ec6f243a383460664863885686e348446e94147855601e4112814706e237bc1d18ddd21d20f9c32f92211b71197e14a8d46874741446cb87931bdd0dc60a382fd0556022411280610b320fac14e8ded1a8e17146dc854906e2197c6cb8177047a09fc6f481a51be50dc614e83eb0b8a17f42fa836521be159a0a3c2ab00f202240308dd7034641f46f78289018a1a1c34487790ed21a9436387050d360dc46ee90e9028e1eb41d18db8828f0f9c6eb8def034601e431f81471bd2192c2ed8bf50bfa17d45fb859b0ac62fc21b8c2ab1bae068c044806120fa37bc14480c50d121da437d807906e21eb472043719bde417c1f48370a0fb0aac6eb81a307d641f43d6829b1c82197a83ec2ab1bae068c03c808900c2361c83e4e419c8236e21c5c2390715428e030823920b5051e11284f908ee115c2368146a1271d9c3a34de59bca0894685505f86ca)) (q (ReplayFast.packedGroup 6 0x38f426a808d08da36743d68dbf1786161440b869709d2018432c80c48d2f0f5c1ec88051c29196603090d288db01e403f918908da13a60d4819b218e387a236c39b00fe375c03c91891a3e0244112817b0226332c0aa8e3d227619b43bb86970d0a09e4046810700c203140a183d707b6115c27c8e1e80ff0e6c03c822500fe403c236806d0f5a2f0c64284e9033a0aac1f784f51c8241742868d0e89d3403c04a8079044a19642748d248cb30254112865909d201e411280611a3233848578d3301de0f8406286890ed21bec1f290d5063e0dac22b846309f234b232cc079044a018482e8d19215e34cc07783e1018a1a243b486fb07ca4354016831f222911b603f900f073601e4112806108da02c406082ab07de13e486a8e4108ae0c7c194905d1a4634646928d13007608e442a807a88db0e6c6c3807f201e02541cb8079044a11b48748d251b4a03bc82e817b0472044c668446d873601fc04a822508da13a60bd802d0cb111b66c383a3072e01e40308d331a32344c89883e101de08e43d386610016088a1d1d00f00f2089403083f1192a435401683292096348c68c8d251a26345401d80ef047201ec33687770d722b2c880407f80f2135403f83a30f5a38bc82e8dc100fe0e8c3d68e2f012208940bd8113073638f482e807909aa46b4236806109d241546808cd31b8a00dc0aa808b0d3a03148fa85ad1c9e3f9418d88e28d3b018438344e980fe0e8c3d68e2f012208940bd8113073638f482e807909aa46b4030808d0ca613a406283db07ba0e8466f8e6702aa3f9418d88dc89d301e426a87ad0ca6018434287770cda13a42c289b7198113a634287770cda01844db8cde874711b403f839b00f233ec274905d0746069c0ce82ab1fca33921d1c39b00fe11b467d84e9012208940bd81131c7a41741d1905f21d10e8e03f8cfb073611b4274807909aa1a74124869f07160f6c1ee83a107451a7e8b0808d012208940bd8113020e38f482e8061018a1a1434487770ed219e4336869b0d3e1afc9018ceb197e02640aa8c8900ee097c4e046bf811a428a34fc06119e245b4662469d812208940bd8113020e417443c86be89d301e41128d331a32349c6928d13011a0f7427481a7055643b467044e981de428a236c07f073601e426a846d0f5a38bc82e8e3d1b8238bc048822502f6044c82e91ad06ca20ac03084e90d3a37346e2469d812208940bd810720ba46b41b2807909aa01842fa85ff011a194c06286890ed21a6c1f484f909ea115c240850b14d2050a274ce2f012208940bd8113020e41741b2882b00f2135403084e9011a031434487690d36194c34e858521ce481466f469d80c233046a38dc88ca7368468644e980c237146808cd31c9e022c0aa846309d118d66f08db90b0a37ba236c36500fe0e6c03c8cfb08da417431a82ab07d2390231ac39b00fe33ec2368091044a05ec0898107005617d482e8e3d06ca17fc31a865300fe33ec1cd846d0122417471e822502f600ac08381130c6a0d9441580610d3e031434487690d3638d403f839b19f611b482e869f012208940bd81071c7a0d9441590a30d391a7e2ff85f506ca12142fe856b011a395c6808e4f226e118c424469d9bc233c46de808d22ad18d607082591ba511b61b285f50bfa15ac41580791a66349c68986f70aa6023403c8d19047203bc64f8d2d016f192c521407f80f208941f5807f016e01b414d88051a4a0244843817b01c6044c72640b780fe0fac1cd8079044a342c048905d02f6044c31a80b7034e06741558e411962339427c846d006e429c6828c79230a31da31ac39b07d601fc685809120ba08948438e3d02f6007c0899067052e041c6c380610c6a13e422b869f1b2633ac65f8da9011605540a1869d0eae1a2c4a780c48d3f0fac112863509ea42cc1f582250c6a13e422b839b00fe342c048905d210e38f40bd801f0226419c14b81071b0e01842a48a8f04723794880808b03d61b0485887330d3e253c0a48d00929f0e6c03c84d50742253a547c39b19e233146f68155047a2a3a31ac39b07d601fc685809120ba08948438e3d02f6007c0899067052e361c03086351b2e364c9018ceb197e36bc0458155201603146d98685048a420231ac39b07d601fc685809120ba08948438e3d02f6007c0899067052e041c0168d870c6a08e46f28cd119d23364680900919a5334667f900919a133a62fa85ff19d20dfa66cc1eb011601842a490b122020f6c3608d0719b21ccc0aa90e28c6b0e6c6f08ddd19e218d404691571a56115c1bf5067844a418e0718e4d8c8239326f2ccc1201233b2695cdb90c6a07ac8584d0b9b0e01e41128d191a4e349468980ef0472342c27c847708da338469581a702ba2a3a685c079044a342c68a81eb011a346411c80ef00c20aac69690e52162488a03fc3eb044a190403f8091210e05ec00f81131bca0a6c0718e4d820603e40ca4de587d60d9403f905d1c820e6c71e8091044a05ec0898d871c9a0a5c6f28de120bf36a46808cd3047240260aa8a8e9c8301e411285f50bfe069c0ce82ab19ca13e427a850b090138f611280ed01de43bc9124de5864a0f640468d87012208940bd8113020e417403080c50d0a1a1c34487770ef21da433686550d361af43d18de51c6b33ac65f915124093796048822502f6044c083806103d6) (q (ReplayFast.packedGroup 6 0x2ee533839d18d90276044807f032e037c8838d61105633ec05d8e171b3a205c70a8cb7064a154c05e8cf7021a051c2c28dbf013a08646bb803f002619543bc86870df2031487c80e91c19051e2fa8d9d01be358440b8e150aa617f42b58b10817b367406f8d61102e38542a985f50bfa15ac320813b035e1ef425c81470b0a36fc3388191132902ee2fa807f0c0202ec17b80df1ac2395c0de81771c9d02ee2fa860105ee01fc06f8d6101ba03440de839b0176103c05e8dc880ff01fc03c846d18b101fe03f80930516096401083a309ab04141f380e288db01fc049828b081f0dcc12c43a380fe024c145825900420e8c206c10507670fa407143a3a33201fc049828b04b20e6c1b9c0fd06e50e6e2fa85fd0ad601e46258c7518c2299c7308c6c86e700840b6c01b010501fe2fe85f500fe05b411281a30342215c70b8d9d1b7e205c67b90ed0b0a15ac5588e1482db0dcc68f81a7055605b467043738346068442b8cf702db43b418040c380f20e2462c407f8c0217d417b807f233208940b683730712030a1b9c5f50bfa15ac1b98e171b3a3854722881686e717d42fe856b06e636a471c8e572452154c32590971c9e104427a43738bea17f42b580bb09ea0dcc2c28b11229e1b921b9c5f50bfa15ac6db8e491cd6153c5788b11073e101456640bb8176161458e864b180d02ee2fa85fd0ad6392473384b9017508968eb800882db01fc8cc83e907ce05b470b8e4f1cae05de325922882db05b47338585180d05b62fa85fd0ad612e46ad80bb028e161440b40bb873a02ec57840c380f217f42fa8c4b18ca31d42c28af314ce43b42b58ab118c102fe35284b902d901fe8cc807f1fca01e46268d151b920e2405ecdcf0bfa17d46e1856b1ad2478a03fcdc52332373c1ee8d9300ca01e462680fd1a2a01ac03f90af1a7e02f405f80c501d241ac64640bf9b9e0f746c980650d121da437d80bf21da13e46e18457064a35a41b940bf9b9e0f746c98dbf1b9212e406184e6817b373c2fe85f50b5e0fa41f38d691b9215ac8f140b9809241ea03fc07f050209fc6ce407f97e236fa03cc22500fe02e403c829905d202f405f908d227a10341f789d0817f02f403c807f044a11b205ec07f00f2089414c82d9061602fc0bb831d214e427405e807900fe05dc8288225017e024414c806d210e0c2c16c831d03a6038c1fb82e9017233c40d48de882ef02fc03f8079044a0a6417487ad211a2744207840d07ee411205fc07f0d3a01e603f822502ee025403c905d02f600b41d980e107de44e4206407982ee02541cd80b9016202fc03f80791a2634641d18d15052a0964017868d07650e8e1cd80791a32344c11c8177201e34941cb80b9018202c405f807f00c20e8c82291310cc244021d1c0b9016202fc03f829d07e217042e38aac82ef01fc11283a3012205ec01590f10746089482e839b00fe01e426a8177208a18d420790a7213a02f2207c0b900f2135485d858522c905de03f905d07360bf42cc829d227210341fb8176881b0244112817b020e417405c840d207a06a46ae440d99ca067c68343a3873602e405880bf00fe01e40308d131a3208e41d18093052a10321d1c079017202c405f807f1c5e1e4c68a430187ee358205cc07f044a02e41d18301081e11b66429050881f01fc05c83a30602089414c82e90f5a0254846840f02f619644e8810707e2353c1419044881f02e403f83a30d3a0c021d1c07f044a11b46d68e3c860302e404a822507360c040bd802d076603841eb83f11afa13a2180c0b90736403c03f80790bfa17d46898d251a3208e413c83a3208a15ac1f085530fa242a205cc07f00f2135411283010f5a0ba405c91eb08da02440bd8e3d020e42348cc8d4f0b0a411205cc07f0602089414c82e905b20c2c3d6840f0d3e26fc35c831d214e427435f80bd01723314648803702aa31da35fccf104ee33b235cc69f012208940bd810700fe42346a782832332411234fc0791c5e345413b91991a31103e03f8301044a0a6416c830b00da018434f8091210e05ec4df81070cb20c740e980e307ae1ae4062808b011a103a35cc07f05b2018434487690d361ae48e081408d7301fc16c807923051966048822502f6041c03f829905d21eb40368061211a27445348d4f019e0f5c045908b018a1964672469f80fe0c0434ec2d900f23472180c07f0c0217d4180846d20ba38f434bd1c7061a0bca236c0ef01da01fc03c918d1a1d0c0603f82250c0217d4236827506161a5c048905d02f644e4179802b020e0c3412c83011a9d1a5e03f822504ea0c2c03c8d1304f245ec68c446d80fe0894236809102f600ac8788697073601fc03c84d50d3a411431a915d0b5a08e44ef469d8d2e0f5c2368091044a05ec00f908700fe26fc14e90628d2f11b403f84e9052a1a5c045808d1b891a5e03c84d5073601fc23684e9052a0a7431a904500c2031434287770cda1e8c2c2922b1b5113a6048822502f6041c015905d00fe018489c825914d2353c04580c50d0a1a243bb87690d5a1a6c0e3814119c911b61cd807f05fa01e468c8d271a2611b41eb83db07ba05dc696446d847201e4693808d21510e6e03f8079044a18042fa828f06160c348c082f280ff01e4112807f1a3e02440bd802d10ee01e403f91891a3e0244112817b0226332c0aa81070736) (ReplayFast.packedGroup 6 0x14bc584414780f21eb46268585051a31c458c85ed0bfa18fc4ec82bf0af6098c2a08b0881870f7403c83250186171c2d9854b18e1030e4018b1d163216841b640bd80121eb4857806d00f2215c05e8c591c2e36fc6a58e1f01fa0f6c25c9199102e457c2c288590186385442e87050ef21a1c06280e920d6326205ec0bd1c9e466472b864b00121eb403c8c650c8218fc114839d032209c44aa40bd8012466405e80fd051a1eb403686410bfa17d41148191028e0d942b0816d046108a607e90be82ef0fd440240bf873a03f414687ad00da18fc15f807fa0d609c2004c0091fca002405f8d27011a01fc68f8d131b0e347c1558d1900ca34b48728079187e01a404e8d110466196405c8c7c801302fc68980651a4e023403f8d1f1b0e346418d8d0f033a03c40048d3307ba103a004cd1f1a2600240bb83a1157105de078819d011a16a42e38177045116a6078819d00ca031434287770da205dc156459f81263f72207c0c50d0a1ddc3688177055a171c1148d330b9234c2114c06507d617042dd82970a9247c20bbc23b1a6102fe03f80bf1c2e08a40e190c71b3a387c25c8dd700f2316404e8d77046605dc31f826d137108a605f807f1c2e0c6c11488171bae17f42fa863f0bb6158c71185c916b108a66ce807918b2103c114446d852e1712207c3f70bea17fc2368389072613d41c5c4ef037a1202114cd4b033201e462c80891c3e0f6c11483890b3d08a603c8c591bae03c40328279018a1a243b486bd1b7e388c11d91010a9e0e2470a40bf84523f9405f417781f601a4049809d0b5a020a05dc079017502fe114817700fe361c0d1808900f202fc6328da91bc2393c034809d00ca47d46c082330cb202e465140bf80fe08a40bb8079017e0e2c2078c4b1b5e01a425c864b10be02e42d7440f871616a403285af081e01e45338c6d0c96289c8e191668b5f0f742d480931b0e068c044863f04aa036406685af013a09cc0b682568cb303ac82d45af80f231b48b5864b20ad0e2e2d48d870346022403c8c751cce01a404e91f5071602e4656438b81d60e2a2d4c09300f2314407d809d0b5216b600d80490d02095a2d4c0791fda314205fc07f045202fc35f8229845218042fa86a50b5d0e2e6db8d8f00ca08cc82d424b8b0a399a114c07f063605dc6c381a3011201e41148c651b52378472b8d5700ca03c4125838b1c9e16b404b83e909ea43d435987570d1616a406245ad9bc2355c07880890c82064412a80e112ee25d427a85ad09f642221c5ce570c962b1a125c07918ca01a418d829f09d2023c07983b30d3908a603f831b02ee092c1c585af0452196403c83a3188519666c381a3011203c432c8db722ba0fa427a90f50d661d5c34580c500c6441c8768cea8cb303c40d1808900ca19641ee80c50d0a1ddc35683e921ea13d232cc06501e2068c04483e909ea13e422b90f50d621acc3b487570d361a2c06283d9213604340a442299b0e068c04486410322095407084f509f213ec22b86591a76359490a8c8100ca03ac06282290d1233943b490ed0df643f46a946598346022407887af0cb116be03f831b02ee1a341d1807918ea299c2d78c6c8d1b0c6c320819112ad0e2e18d8d871b2e350c1c58def1ade37a434680650346022464880e9018a1a243b486fb04aa038427c8457045233c487690fe84ab024c31f909904a916be3258b3e849701fc18d8177053e16bc35c80690496023c07983b28d7301e463a8c4d0d3f1614560417782ee1afc34f41778c7e01fc0bb8093052e095412c81f104e61a7c07a8021216d1a7e03f817701260a5c12c81f103ca17f42fa86b901be1714360869f00f2312c8a191670d8f019480646c180f217f42fa869f18a11ae631f8093052e095412c81f104e6008400d83711b0e068c04486b920f601e4625914322ce41d235cc07918a203cc85b417782ee1ae435fc1af22f91ae60bb86010bea16bc352c1bd05ed1a7e1c48566849701fc18d84e882ef01fc6c381a3011201e40bb8c651b52371403281eb0d3e103c6e28de10c7e09bc65180eb14ae092c53286c70ef21a1c06284df22e51a7e03c8c6506361a741fb84f508db17f42fa8389082211b234ecab9158e190472784dd09ae2adc55d84ab0a2905de03f869d1fca02fe34f86a502ee103c7f2807f1b0e068c044807918da02fc3bc86e303460bfa0bbc07f1b0e068c044863f04de05dc0758a570fae297c25c83a120de36ba352cfe500f218fc6288de9097202741368a568d3f3f946c381a300f231346dc8d931b9201941ed84b9081e01e46268fe51b92040c0448c8d01d6031434587570e621a7c0ee84fb0a2613946e384590712370a34fd1191fdd1a7603f831b07d616bc27a8ac115720e7c2028ab28d1b01e41d18c508cb3072c4ba896d0d660e848d046358d1603122d7c07f0636139c1d184e98c7e47a2273c07914ce2ae2236c5670b75103e0248fee87470124034907a82ef18fc1378ca70972295a04ec04d1fdd01fe30085f500fe065c04e8d1f1a4e344c0468065050a46641128d33043219c41ee8d1118fa00fc0bb912101d2343c0d782f682ef01e461f83b7071e348a04ec17700f231641c4809c873b013480a439b809240520bbc6010bea0bdc8cc809d00fe06f41c480bc828f051c4ae90c30b0a25920a3cdcf236e372205ec07918ea)))) (q (q (ReplayFast.packedGroup 6 0x18ea340c057202102b604780ac8a8318342a043ad812a0eb21d8c095076108c6036823084b3024c12c42538126094a12bc09304ad113e307844e8157023c05540af811e02ba0a8c06b02a114fe306853e8a8f18342a345438c1a150a2a2c60d0a891156307845488a3183c228444d8c1e1132229c60f08a518de30586368c73182c31c4175812205d20b9c09102e505e6048817880670e5c01945b5812616d233dc07922a519c630f90288cb301e463a465380f231b22d7c07918d116b603c8c648b5301e463044e980f23142273c0791899136e03c8c4a874301e4623437f80f2310a181c07918790c0603c8c38849701e461f422980f23162112c07918e1084e14e90b680ef32ec03b41cd8112042c0b4417b87a63f9a0bbc27b01e20a9a0b6c50d1fed05ae26e84db20ad03f6028812e818b06cc28581dc817701bc1bf40b98e661ba2019c0090c0217d4019905d0d2d020e26c8a8680670314842817701fa00cc049816d0b6900ce0bb8009018a423404180330c8206444b24083a10a02e2019c0090bea180406282f303764214846828f0c8217f40c8803321da0c042b590450b0a364c6e185530f721032019c0bb0012423414785f50c02031417981bb061600cc3208191010612e43db408381aa05ac1254033801242340198d3f0b0a46641094033801205dc2fa8601018a0bcc0dd908500660024320908d03222572019c28f01fa038c1eb808d09720e7c6d78dc9194e019413f80e9224600cc0414177818a102a0b5c5c1056e1ea2062c009211a0a3c046830d05b60c2c89e80d101ae032c0df80c502d60024147830d0616032c06b817720d60024147830d0616032c0bd82bc82ef05dc004828f061a0c2c0df908d00f2312c53381cd00f2288c8da8c47046e31c20e6c6410322265a0bbc0c500120a3c186830b037e032c06b80d1211a0b6c89e808d02ee05ae10c86710b6a006c0418079187e310c5338c47186a043401f80e9013205ac33c87770d4505de004828f061a0c2c0658177057a035c835817b8c7e0e74138417780f20e82062c009051e0c3418581bf05b6338490d8177018a2cf20bbc00905b60a3c186830b037e338490d908d0c8219c40c8896c818b466432940bd810e03ac01f8098801302f4004809100f205dc0d6817b003e00648278c6518b202340d6908702fa429c82e807918a230f48b58c35187209ec03181a7007a026433d87790d0e03141ed8fe518d905de00480790606002403c8229017a05dc3d68bc306360024112808d20ba01e46289143187a310c03181a709ce30e4084815309d206e463683db018a1a1434487770ed21ab434d81cd0286134c55c44e980f2417461e8063011a071c35886b30ed21d5c34d868b0286031422b83d707b613e463644e78c7e414c8f44303844a3162114cc65044b0c0c11480690c82020c83d80cb04490c0e089919d209502f6004905d0c0217d405e82f1062646fa05ec177001202f403c8c59045201b480940bd82ee01b4004830301fa02f2125c24b1b91103e0168362860705dc14687ad00da002403c8c65189a466463a840f18da192c2c283dd050201e482e8c3d00c6310c0ce808d060624a4062815301d230e48298c34881f02440dc840c86071a2c3ab86e70d0e1de432a828100f2417461e80631886067404680910606192c63681b91cb605ec8c78c61020e044c6238325187207a40218012881701e462a43a1989a16148cc8c748453012c0488641234908960ca908682ef002482e917c817f081c7ec40bd81221904041906b0032012c8d1407f80c60194675400980121eb403f8d27044a05dc692806707b202f405f8d191a3e347403c8c3f01f61eb468a8281215e01b404180330092013c16e8c7d1a46338407583b7034e448205fc31b00f230fc4548d190f5a18fc688826d235626c205ec07f00121eb405dd199044901fe05d8009017a01fc03c8c5901f61eb470b806d0c8218fc04e808304da012488c804f193208a4708407f80f2316407d87ad00da18fc03f40bb817a02ec07d80090f5a02fc036863f013a020c1369119128902ee05f80bd01760e8455c80791fd50e86004831700f205dc63085f50bfe0b747f28c3d14ce31b42428d3684530f541db8948817f02f400487ad00da18fc0809199017601fe114807f02020a3403686010bea0afc15e80bf06260e8205dc07918ea3f9405d43a18036005c11882f120e60e2e0d780e2855700bc1b1422980da013482740c380f20c4c62a40bf820242f205ec0bd063600243d68079017e3194274804900da458a05fc009017a0c6c05f806d22c6190431f80492232013c1ea895d12ca0e7c4ac40bf8f5a139c35c829b07ee2b0455c85c1073e101c55940bd80121eb403680790bda17f42fa863f051a466405e8c591c2e36fc40b8585071238542b08e230462152c0f7838f1aee1504708852f181d02f68cc8009051a01b403c85ed0bfa17d431f80bd18ca395c1c48e390ac2394c118854b03de0e3c6c085411c5214bc58340bda33202f4004828d0f5a42bc03685fd0bea17fc0618389017e15841188027081a0e4c208838a828f0dec24040c383461eb48af828d00da01e42f685fd0c7e31d46268c4307ba1614401840b0ef21a1c37c8755018a03940748c35018631840a385c70b6631c42a48231070207bc62e853f188e) (ReplayFast.packedGroup 6 0x17843174dc58362334a6dfc4d71b7e178c2ef858720d219326e1d0451b830a742de4dbf89ae1b9c6d74dbd8c2618b26dcc191031e01440564db78a3e14fa374c6e90e8536ce314847a9b5f135c25d4dad8b2e029c1374da986920d64018440f8032103a6d2cf511ec616147b54817902e01ea6d0c7110e36119a6cec61f0c6d365e37584369b27023c0128017012204d40c94d8f811e024c137826b0b2a351a6c3c4b10899353e0478093056e353a6c0c64704dd359604780911ac9051e31281469afb13142528c5c9aef146c2994d698afe18ba6b2c4c903ae06426b0c57b0a651ed61cf84ba8f1b1e3409387b49abb107424684388e63023c012801701221cc40c64d5b8c8e06426abc017004e083a6a9caad04e1353e2c8826e959b0f645664d4b84e2351e00b80270429350e01a87d69a7f188431c4d3b81a6031c15f4d378cca0daa149c29303ee08c2699d20114f20502698c28d1a4d34b602a80ac83fb07f40ff86089a57022c13b918a9a4f07bc1184d25820a1062691c10106260af268fc08d07b61b4a68cc2451ed1345614281ab2221344e0288d1181ee09740564d0f820234360d880e29a1706cc0714d078efa1daa682cfd70c5d33b60358cec9a03146c29a4cff8ea2162267dc5cd19ef199c3b94cf19dd2161477a4ced80de11f2675c4b9074933a613e8f5299cb1af43674ce180ae04d266fc09923761ad266cc28f05791d96022876499a7024c14a80e299a310d424e4691886a32cc348812899970f4c05685910831331632a866e9983016c0184cbf8a4a32ee31386088e5b09dc0f482508de30f842a5836c8dcf1bc43c2872d0dce16742c385dd0c9932de07b80ac99630c640c38648995b133c0538194994f326426c87111f961932651c4892065327e28c8532993310742448438992b116421c4c91883a12248ba84390e2a1e0a646c4c50899322631186368273044c0b9413382720064099464f8b3a193a35fc0f908310eee35f83ba990b17f43244c8181f202b263ec4d70a0131e6389873f0a62178c21b44c389ba130a63bc41d0e2610da63ac60d0c9131c6314848498db18a41784c6986aa3196212845098c30d5422a4c5d884a113a62cc35b0a8931563a7870b8ebe172a2c5c59d0b151afe35f870a98a31cd427f4c4d86aa4062625c523006112fe26b84be988f0a541854c438e6a1cdc389876f0872177c3184c3f825a114a3cbc5230a4200c20eac2b10f2d07460ea81d101c530f615b831a98731b6439647518ede1d4261ad1c90e56301e3b7863097e3146c2c644c1883e13025e1c08d07ba1b4a5bcc08f01ea038a5acc019041d2cfe8498556967b01540554b1180ae0852583d1350df12bc61228acd864a2b2e1b68ab18f9a01ea1d9c1b302060eca382c06308c61c148028148955b183410a4a8f807603bc122807a950f13240ca4a6980760db43e68cb294cf012405549d18522175c1f585be938306d408c8172936f165c1ea4995819e03342e04077833a01da4b6c113035a25560be8172929f06bc18881e09293143c3244879807201ea43bc5290c11217e0808fe1030a014413380ab0272217626588598c1e192242ac08f0325212626686489057022c1409090902f253411143d187a20624055475584ce1d523a6c0490152098c3a6480583ce47f44a68220900701ac0dd80e28faf32cc3e8d1d301351ef602b8b78871701ac1c547b98bb219223dbc28322211ebe2c88270881b0a3c0df840c8f4f06fc3bc47a3894e1094821479386420daa109c1bb00d6084a3bfc3f70ed10bae17582e50c111de614e8ff88eef1a4c33e47718286400c32d418b81f2062c1e880aa800f1b4c347866d0e0201ec003836a841314bc1044769853a170a3b2c43502511d8e13486488eb701ec346c94d0d191d660268fec8eaf0f9c05d475587a602b23a9c5191fb11d3605684cf031d085e01582168e970d4c2c990230a7d1d2639384ba8e8303e41e780ac8d931b2403d432d83121922195c32d0656182239dc04b1fd91ce637a84fe8e6709e411987228e6304d4397c4cd03211c8e075803f0e451c9617a81508d17056434542f58c520bba176c2ed0bf60bd2365d1050d951c8e04390e08e3b021c890471980ca37ca387c0e922451c3613c8aac849b121c126466180ce1982383c27b05591c161ed90f88e07021c63b44d580de135235dc27f0d7501e603c8a668c7b182c31e407b80c201ea03ec06100f905a6044816884430194110416f811205ba1b7c06706dd0db6033836c8133021c04c43a7811a0e9a1b5c06706d5088e0328222844f0194113414980c605220a1c0630285051603181448283018c0a043a5811a0e9204dc087013509460458250875302341d4424f8116093a37dc06b21ad1bde3b8871c8d6f1da435b46938ed21a4a369c7770da51bb63bb87028dc31bb437046f58e761ce2378c73b0e5d1bae39d87188dd31cec38746e78ec61d4a372c7630e911b663b1870c8d831d8c3a045e98efe17a235fc77f0e991af6375875a8d731bac39246b38dd61bd2352c7330eb11a8e399874a8d3b1d5c398469b8eae1c8a34bc7570d6519563bc86548cc71de437845e98eca17a2009c6630025196e32d80128cab1954009407781da018403b468d80ca1b62345c10d00c641da344c19903991a1e30f90408d0b024c810463b8c16)) (q (ReplayFast.packedGroup 6 0x14c05551058dd610fa881cda90a7d327e1038c9ea20316642ed50ff8ade18ba87ecbff09122f5287dc33d202d43e61898fed081543de3b687291f8543d626e84baa1e70f9486a50f1805a4352603c613180d43be015802d04b2038486a50dd81ba037c86e50ed836e0c2a875cce12096064a874c127125540fe093903ea1cf0bec6b850e58b3a172a871c02d003a04d2870c6eb0e85437e0ff81f10a81437612c802f21a9430e2b990c3212f425c3c150db8c4a158286cc6030bee11ea86bc3531b6d434e24a84d71b5e31463948c50a19f179c21c50c98af21732863c76d0c5d43163b68632a18718642d0864c9763146c6b04ba997522ec285fc10505852ea62d08ba8a17b16742d38baa9703135c26c8b80a177049c44b4daf883e36ba859c42d0c1140ae20f84c1205610da858c05b042942be28d80bf8afa02fa854c01d0429429e1038dc6a1470ad4139509d8b362eba683cd070c61426e1af9099841a151284bc76f2325424e0d680e2a123184c7ec47518eda18b22c5c7510b15423e1c38564a117044c09b5089891e23aa842c2970b8142060ee831a82d30f740b44de189923782001c27b00052bc61ec8af09057068c415474d81ee1d326a9c6431aa534560328d149c4b03b47124ca78c36329a382c1a90e090c1614083048e1b03bc386424d827609323bcc08f0ef1253e080894ea0ff00fc04d4f5380ca3d4a6dfc59d1b7d373e3078dce999703e46654d0f851e343a83ec03d0131130e21184c2a0f70a0435a507781e21c1a381c0350e05361e2628d86a01306e48044173837205ca76cc1af02a11d5607c875487a303d41e845a982f200b484380df21aa06dc00440338042036412c801f01ae412c857806b00d20c0c125810d00de16a401180db21aa16b41ec803300da136c13c8ed90ca613e422b81a1001244e48a1915682eb06e40ba418b80a2062a83ac5530cc141be1fb829701c541ae0938d5c9ac3081c6b05067870236ca831c4a70899417e22685f92051415e01580190429415631382f320a318142b3504f8ba233dc319503d8c0e0bca281c1c30a050dbe190836e815f03e4057503b87e240ce14b85be8cc30014330502387ee06fc27a502180ae04da80ccfa31f5a16147c15013898a113a808c61d0c2e186c615500d8c4e147c2b0477980d203cc3bc4a6781e6299a0f1c04b03c5402e29380308d0b07dc342500987de13d27fcc92f040e254273dc4c91cf516f600e83291bd116ee2dd80e10b793fae1468230973b1234248849317393f86885836a9fbb125424588449faf133c0ca4fc18996114a7dec5f10bd612127dbc17f015519ae335864c9a57142427846cd8d6a1b346954fb584721f527bec1a908c6050a7a9c08b03d61952799c62905ed3bee1db809a8eef00f407487769dd7180c2294ee9899610942294edd80de01b431285669db3134406d80d700de01ac0348023003e17fc2fa830321aa412c242846300f2210a76bccf70b953b4e3b986329d7b0a1c38e4eaf80de01ac30185f709093aae30385fb09093a9630b86309d17118c4224805846a2012741cd07232539ee2c88648806701a427480db00da01a401190d5006616b2739c51f0a8139be30185f70901387e70f8ea48e1f02243874569978619b22b2c5690bee15926f7c6251bdd39ae309864c874b0c941d24acb8dea14023bbc09b0eee04a2002c011000a2b2a733c58f0a7d39861a18e5b8cc619ba72bc2b706392c1e583809a80e701cc8474e538c460be431b4e4d842a16543244a69864229a2722c233046a3aaa154d1f90551388e037806b084a12023c7c78f1913036c06b84f48f1f391417c8c891c4601ac7888e4d1c9e035c06481e11e5e05640368f750f1e08f47de4e23991239347298e571c9e01ac0368f0501ae03240f08efb02ca388c3c74e5785f23912729ce4d08ba3224727815d0f1e01b40378f6f047a3ed2727c06f00d601a475f8e8308ba3af2726ce4505f201ac644806f08fa2072722cc891fd13906759815b1cfd38f60a98e7e9c7338e40ac815f1d9d38e676c81551ded388e11e8f149913322406b80db095e13dc71184b300d20324035801f002a38e474182f903c23bec0af81351da538e606b80db095e13dc71184b31c720be406b80db09ee0324034801f002a07847458153026a39ea71cc0d70192007c00a815502b20be40f081351db938d67178f7b1ede152c7be4e2f9c5e3ed42a68fb69c5f153c2a98fc09c47388c6444e298e721942711c2f90f311ce639c87849c3f08cc7574e179e4e3a2c11e8f329c2b01b40348edf1dae08f47374e119dd639cc11e8ee29c1b08e411a8f3e9be716542a34def80de01b46f6c51f0acd32660938c988cc319841114de9826a04bc266844c99bf00740118029005e3f14228470981be033c0f046ab819e03342e243a786520eb20b4c3a70b661a9438440038d5605a4001800d19bd1aae35586a90d9a19fc35a80050131337e13b8cde8293068408681488d9f0cd430446bd803604ba09cc18302711aee046858503d61aec12886cf22561af486082a50b6537962558ced1fa137860c88a870226412a6eec15105ed375e446812712f9374e0358151004a038a6e7c4250c5218223abc757072937362f282d29b93146c2984dc78af2371c36085330bba1794317903b05a5371e36e877305a6) (q (ReplayFast.packedGroup 6 0x48ea079c0f301590d3e290834f0a7d000e0758002a4cf423400452658c0a17dc17851b9a14219ba2aec55d0c112a1e0eb8a869e9b189c2b34f479e8e46e47a652638852412a930c5230416150286fd0df04b1497e0d6904aa4bb06540c8811319c1496e165904aa4b317f429f520581be46ce1d78008a023148c8e34daf8c5246ca5edd01117b51c5638a8dae9c7b126c5b142e185c2182271cce391d0e38f473a50b38c4a42ca8e3c58f0a8145ee06380d122f53b4604a8ed0a373192c7a442bd818e034c15e4169864a16142a98168a1df46e40c850eb85fa3f3a86ec1b502a1420e06e908297bb437487790ea83e718140f991c696b300ac5ac4bc1978248145ee4edb806606440ca809120f2044c4df805900123b4619480309d030ec429083290a8939e67408edb1cf2056476852578212050a77cc2b704e53a2624a88c69d033a24740815f1df13a260a981551d11495614a8258a4a716141285079805e00ac825907901be494686a8008a49f0ccc1d6524d85e60bbc0dd8150a49717fc3244c89991233b2924c29904613e1614e85c49d7f05c40c781af02451c3675f8f851f161c347ba47258e4a0bb2923c6271eb21822922cb0309b22ba2921c03719653aa62c281689c1b3aa47498e0d1e6d4906179923f823a182291ec0cd01960c2a8c4c629231148ee31490b29eb30b247ac474180aa1d0291bc47308d61822754d2371d513d6616580309d5b3ab47ac82451d453ab611d823d1d593f3614d82309703184c7e646bb850e1aea335c6130cd523f65c088fca47306ec1855237847e08cc74f486190de21842698850a46b3adc7c482391ed148ce314842d05961822918c4cd1f8a00c4095844e9e67408c27a84ef037a3cca6d9cdb30c522e4630382ee9213238c0938b3091fb2e0c26e8b9091f723ec48484dd11f948be48684d3120d3aa67aa8e0d1d5148b602c8134a457053c6384115822a045c304522983620c2a90dd21b1eaa08f475449b7899e26da913c2fb05dd48963e7857710c9488e41392218f8e15dc411521f8226064290ec0a10321462617d918897b718545ed521b8476091474f5097a12e39aa90cc4c90c91008e00a802300d201bc1b1839497132e2424584991201485e24988f4a42b2ed4495848d17bd484e2be89c2916f484c2458499116d484e53d849311692e265c4849311e50f0e1e18648a423184c30b8be08b1b09242c6520b8bf211322c6c3970b19482617d82eca40f0bec179477b87e21dea328c61b0ca148161cf8b6aa407189c2b14dbd8b3a33ec6de470b8e7e1c2a256c621095a40a28ffc62322291c7e30d871f0c9947f630f9114a3f7133422751f9891e2e128fac6250c12402e292900aa363122c5e746518e363f2c21184dd08ce194409d91b0a3e712644515165867245928f8c493123128c62be8a30a3df0d2c229471f8e3e119a8f6c579212e45c28f5c4d70c264072769c7132359341e3098d06980f3b4c2994783a2ea301c3c14c35891e30d28f4c4a718b919e637686789da71b0476946cd84ee1b328f3c56f0afa28aa8f2c499091623f28a3c71b0ed51d26211914709791a763a4873c89cb18d434e84e4a1eb0e7c87a51e382a6119a3bdc0950ef5478610389b8842f015c10b50fb891243ea5dfc4d709b22efa041c4d7010523ee26b84d911f545a626b9168a28f451c23351dd87e21b3c86a4b5387f22d4a8ebc4a90ce10fce23f848107e613d28eac3391ccd47460c78191239f014409a51c78a7e016c1074da1883a36827e6cfcd0c6130d630b8c34a3830dd42b051ad8e6a46b28dfc3ef075d46de67b8dbca36710ac30451af8b3a458238ac72b0e2a46f28d6c4d909fd46ae8c791a780aa064a8d2c3590a85468e1f783ac8dcb1dcc3728556a343147c8cd515182ce45428cac625232922fe24b88bea33f147c2a1519b86f6436a8ccc58f1ce5465e2c78546a32b0dec2b346d98db21c5a80ed01d0c61463e0c7819301ea02b265dc60d0a3e32ea869c39f21a533fe67f862ea31b403c23d518982a20bb28c2c51d0b36162225dc39f0975460e0d8818ea3030a2c07b82bea2fb031c06881e10e6121560488854a2f707840c8517781c2033c15f5173831e064c07a81e0a1e743cc1ea47dd866e00c2094c1290fba07228b8c59d1cd5418e21284cd20c536fe1cf8dbea0bf12cc82f4c5189a631447e1516f89b2123c39c8e6aa2db1094831516b83a60c6a8b4c4d916653f4e0b38fd2a2cb106c226516389ba39aa8b0ccfb2325457e2d085730b95435e14d85668dcf164c86b44bb8846137437384ba9daf167476b9192a2bb1374326515b9ffe083a8a9c29b0b8143d621190f4a2a3070c0c7514f8b263f7a8a5c3290761451e37b872aa28b081c4dd5141851a176a89fc6270a4e182289ec2071389443e2c78db6a1ef18943044d059a0a3722834d10f20d244e26cbcd970e8526c610389b0a0570cf481546ffa1ee18b2352c6a50dfd44ee093843887fb43541fe83b0a273169c30c864ca26f0cf463c4a278afa289a50ec57d143944ce2f585ef0ac144c61f283aea20b44143a1512d840e271a893c4d90c99312e28c8615224d0d7e2a3854106be312a891c62705e544863109028a23718941bd847aa22b12d481450ff8c2a43fa367c3330d9d444e24584951789443e28e85a70b0d442608282bca20f) (ReplayFast.packedGroup 6 0x3ee630b84d3203d04a6084819b02511b2e26686ca81e701240794fb580a632027d8c207135d3ebe3098d048d3b107c28d833d0a620e7c34e4f9b9afa13142528f8b80b211327bdc4230f6916262ce85889eeb164c2a34f73899a114a7b8c56d0b4218643ae4f6f81260a5c9394f6d8c8a063a5c8c5f917213cfe1f090749cc300ec19183b71cc23cbe073807a9e4f0a5c12c42339e4e3d147c482331ed13c9e7938241046e3d52793cf3f04763cda609c4cb08a929060818514947f28fc7b88faf0aa63eea51fca3f1eda152c7b94a3f8a9e15347d84a37946e304c51c8a4b0ada2902432c8650ba128de7938a3f146e15cc5194a3f8ade15e451f4f278aee15f42bf8c10983701348ad4c139e4e306c2ba8c129e4f15c42bd8c269e2f00e465946d7853a17020e5c1cb0d2e1b5a720ce4102ca056478342df84620b7c0fc4f15806a0262788c10d0285216626288589e1f44d404c413d8336056409e4f05898a49da766c277054d198611e854f0cc13a8e22e849c9cef0c941ec836c9cdb00d46594e4fa19641da341c6b30d0538be0268215041e388e2ca853e9c2b03ec0d781e09a0f06f47f14cf7a2e606bc0c74cc58232437263bc04b026931565fd8ba1092a304a54cc3ed065e02ea541c32923451a9635285b294fb0f8c27f48bf8b2209b245cc2a10ba11d4e30a8752916b03bc154807a8c43188425490289167049c459487f845a083a3c1c48f0f050df6292837d0acd21be43788b9092a22d243aca83117e2a62437c49b093229f2365cfc50899138e27186348d6b157c1ca41ed83da1b2c35a48698b3a43ac18d82a122c1218662a85868db33ff48c646bf878a1afa1dcc48907721b6480b4851891631da426c4b91e3121162a9854d1f39210e39f87130a6e0b4421e47ff87660f9c23d47f3835a024408190648cb70c8c023865a8faf01848fb47bf8126023c13587be8fab00dc08580ed02de46e465947a58352116c92b47a187be1e4a348c3d9064a0daa2b5c3b70fad154627e819f1c49118608c8172858b02ac00e83ac843f00dc348407581de01ea039c2c500be087c03a8073090e1e74752876b1f9601bc036806b102613648ba866b05fa166417b86050ad61ffa1b4c3550b2a36da162c05f043e01d4039879d01b6035c27b8813090e3a943b58fcb0c2e01bc036806b09b245d433582fd0b320bdc1628e2f00de01b40358f6f1e0a154423085e886cf0bf4176407380ea087c24388510f3a40dc3ba86f500e613fa03ac075101a1e743c784d9102501d603a884c843f0d9c42883690f4a087c03a887e843f214406d80d709ee1e740358ea50eea1bd40398e4f043e3c421b4c79d09221e921b3c7f300e60d9c06d80d709ee393c3c7879d019201b403583690f4212447ba8f1102b23cbc0f083131f6a3e2a1b4c06f00d63c247d2845d1f350d9e3ce848f0c36407202fc05f06ce18ac3cd43678f3a0d9c3ea849b06d11f561b387d50f3a12443d0436780be0d9c3cd47d58c5221323cdc79d104e1e3c31088290f13136440e436780be0d9c314881c86cf017c1b3879d09a6207a1b3c62b00be035c036801f06ce341c17e918886d3017c3cc43679052017e1b483670f3a017c308901c86d318a402f879d091e126c3cd43678c5201ca10fc1590a0104f607681c722aa32ca03ac78f00e71e7443084d900e5017e311805e80e7135c421405f8c52036c06b806d00d6213403a805f1e0613dc422405f80ea1f543d0862900d601a402f8e7f047a3c2a02fc84d0f121e7406d80d700de01a402f813d027e189c43a84f710d2087410f8eb500e63e6a03ac6290faa21bc3ce80db01ae01b403480750f4213dc4348ea31ef6056475683131e4d01d6314879d01b6036406b806f0c4e21d427b88690b8a38ba039c36706d201d4039486f8f3a036c06b806f00da01ac313887509ee21a47828f0f0a9e3c52435c3551ccd21a643f84d91099219e2538e2290cb33dc317484580de01b47b084631ecd20d60aa81531d1920b630285f705e51f3e662807a8f3b1f3c06b80c900da01ac00f8015105a21ac3c7902f108a394c31190410f3a078441a8135024e385443388651d99219e037806908c6056473b486580d601a476a823d1cd9218e1018fd8905b218c4328615244a20b4863476387a21d8a429c591056e176a416c8630e9e21a4203882d10de2194433851d0b4e161c1cf885290c721a478b857d2502218c41a886f1bde147c7338fdd108a0ce463bd03718ee1db278bc06f00da15942cc886f1f9e0bf4037806d00d63a2e3138f4d0c0a0bda434c86901b603642e0486990d24a14435928310ca15d43c7886f250621942d0806f00d640bc78b8e8b1f714a16434928310ca21bc6b4c6151ad2457e3b9866722bd3bae2ca8eeb0a894a0e036806f0ac94a062bf857d10d2218c93fc58f24fb0d546db52618abe3f32182c1a3060909360e1824c936f029c4db509b8b2e426a62cc59318b11de60df8778a0ff03ac83f507d81d241f2822c59524c13b660888ed89c933924822900f001116f619985bc8087010c190852f086a0d1293dc2b5055e038a93cc73f0a6d49de2588514a4eb185c249862ca4e7040c85b52719dda3acc0aa8f06a4df09cc13882af04b1428e05090a2a4db037406f85c0a2f70244047917aa4d7023c04a83d4a4d30534179523b9eb2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x367c6438d911b4e0a0c19183b71d5124260308da30a9a0e1c6d58c871b22369c0b28e6d050615a232dc60d0c1e36246c68d671af2153411e8a33140e101c19e89f68573175c30685ef0bd60ac420383810ac20aac11890b11b1236346bd8d67050e08f479f42ab8c1a183c00d82aa82df183415c859103aa2c5c0478d4a804b182c15b82fb004a3a4408882b1056e0c2c75f402581be3a440888cf30226346c0d0860d20ae35c44848061020e00b400c801f004a183c75f81bf1a1e380c0998d1b01121914306860f032209740538dbb06c60eb40f48df51bf6196c25c86a902dd3afe2f585f305e13a4648482b70c160bec749860d20ae35c47488e9b9bfe0adc30582fb1c0e090c74d815502be33cc6a28e9d835e453274dc60d114a14bc1c68df49d27182c17d8cc69d2324243069057003e009432285f30c1617c415c82b1056e10040718ebf05f6381c6b88cc70486058c4404e8f906210ca484c01905720adc74748318c1a182c418890909162ffc1038a2e90631834305860f0912123c4184e47940a28e467ec48b14292f6667e8e3b199e41d42194a1797b215f450b4da39b4615342a78e469b4736d42a58da29d1f3fb4738c60b05f6314a70fc3c50755354e017801d1aa53846007836a92ff08dc7a28f69046a3ada11bc97f047a08dc749497f9e6e090c74f488f911e049c4bf4c75a43648d2630c237047a3a6a11dce11047639f411c8ee684773b8c11d8e70908f387c6308c75108e387c6308c751d21318670f8241048608dc74e484784763a3a41bc059022204d2419c3810a7d202e06980c7011e024c161826e8fd71fac2458495108d1fae419848f106d1ece2c990c68e5f023c048872e8f531fac405808f01221ecc0c687a88f67202c012801718c11ea63d98d4f0f51431e265835b24d53186398812e900f0d548b647fb898a12c463047ed8ff61fb41cf88069017431c3f5c80b0fd615fc3e250c781a2031c20881e11a9e1f623d7c08f01261eba84cc4b120253b8e11e82451dc541462cb8fde9edb17ec30285609e6b188c8204c75847a09141218f348fd71fac4084c398bf64142382c10d0e091fae72987ea86bf164c1af4a978b2614fa4c7c59518e924662ca8361213123e613880f701551f2e30687ca91e70cf46e448f1804e024c00b808f1aa61f6241cd0590ac50516084814490632e941038a0c8dd3451454b43bd877a1ba429b47cb84c608423e4d0950e4110ce3e4843302c2357c24384330f9223cc24c88310936058c0b087cb024a190c47c83a3013a03ec47889091072263c6f2915503b6038448c927b04e524663068ff8921318343078b97040e280a47cc43302c61f2463748f3824e183c3058ada91e302746c448398c1620e417d8e069073075c54383a3188110ce219860b11ad1d4e203836288671f2424385eb0c1e17c48ba8433113a23ac103883911ea1d4c478837b08f6134447c860f23da23ca41cc60f113a081c41c875311e120e62438838886745d44848433086a1f248638906921312548ba87c9121224642198435218d242644284870f9210d48b984d1086604943079189121a30e40eb89089873191420281951eda30e447451898f9210d421990c722e930e604b8167077a30e425e51758c1a233a8b9c5eb0be2435c23d50c78c26210c863483b8f9a1a42418c60f107620c28adc1d70a29455627580e2931f183c444898f093225ea111c1e704f2088a875c7cd00f90f1e1e38362a1d30e5486ec0f9079e2cf286bc3811c6134e62768514931f182c4c741699aa2358c69e8d3902d235525d0c60d0c16183c5d04de58bd617c40d981af08fd13ae2758de49fbb15cc48e4c559732126c4784911892a12644884985824e26123e5c1250c8a183c3e54bad892a126448a4ba1974a2ed42b68bac924b183430789250ae615e45d049258c1a183c5d1856f175520ee2f585f100d601bc24047c98f923154492883a98ab182c30790d717192496306860b124a049c48249258afa22b624c88fe9077182c307889f13fe126450c47c9890e18343e4883b115a126445285790ade22ac41c88a6915b20ec24387c90c16049c456483b890e1f24305883b0ae215f42bd892521d220e62f585ef06f615842f8847b07ee12040de85b9082a20e2492c60b024e249242ac5b924e520fe2dc85da9077121c3e4860d0c1620ec093891e9077121c3e484950aee15fc41d84870f9212642bb860d06f6246a41dc5f10bd6121c23d8481037a18342f7883b07d220e47ee860d0c16183c62a8411146d20ee20a841317f920e603581250c8a183c07187cb90aa1e323e4c60d0bde17ac305860f0be21f243e5883b174a20e42bb857f174243748758ba28f9717bc2f5860b0c1e17c42b8857d0af62eb441f884122aa2ed23e4c60d0bde17ac305860f0be21f2450287cb141a15e42b78a0b140e45561bd90eb8902158423d81bd07ee16e420a80e2a1bb1834307837b1741435e306860f170a15f44ff507588ba116c71f506591f648bc48c4cff8c4e0bda28ec51d0b3615cc67f501f8b36172a7fec11302e53f8e050827298f3183c424475198f21d427eed0d70ac13d6e2ca82729e8716542a04f3ba47600c270fcf3b1c3e3a6279dcf3b047208d47a14f3b9e7608fc7ad463580c203bc13b86349f7709ec3914b1183de2c42735c4d71cd5) (ReplayFast.packedGroup 6 0x3032724c4251f3519ee2fa85fd0b76159c1fa900f0dae0022126c5fd0bea158431f83890ac641cc20383af00120ba4208837b09de194c2ed926706fe0d9433d8e490f5a139c2c283870b5e0934181507585964902799c3f71e651aee03286ba95e303bc5784bdb8c262f6a82fc35520bd0cc6164913e864f0c9c1988452a07b03d459e4fb781ea3eda81ac0572069409607481c89e230684788502384c634aa031c063034e462a80dc1b719a53f7e2fc903c9f8304b4095900a8ea30cf424a87509eff106c30191d5086d38a626c8e289e9f164463c4f3d98fe09aa77bc2311a62148c2a04ea5a0363a92773c1f11e4d3a1e2c882b71d0e3be2281c50318793b8e116820099f733ec3174c598a3e3162767c37b0c4a109423d4c318992456a617c6232051309e1f58d0c9847308c61385a71859308e2ce85a1184530ae6158c310b3630ba762c62509013afe20884b68e1716743858dc89d7b132c2264ea98a3e43da753c10103c1347e17882f30532347a74dcf251e06056474f468380820d04341809a8ccb019c3324e939a7a158a748c48f1d493a1e10882150b2247623eec12d08921f7273fc19b039139d681183f708221b5a2eac5d50c9139c60b087648fab057c3ea4e5b8c0a0b2c1648da91ccd1af65e68529204a1af2720c3531ee9343e12d8d0e9bf70f7c27e845906d61f2424e40b58df219bc1b580b519653736121852f00fa396c1a247198e32154210fc10b043d33ae1ed8cea9b770644028818e98a3015c029819295632ac43484c0d81ea2b2e02880aa92f326b426284cb12f226641cf899f090e129c62889908f0b49146064665804a0f84332471f8c36449c38f8ca70f0a054c5654335866a0ec2630c73f0db63734299423598c23dfc7a782351d8931866308ea704863cf26dac33d0a610d761ae8fc09a17147c8d244398bbe10e262ac37b1bd92fde2cb8272979b00b400e812e9307049c4c14b83973a2f3424c849b170524464888c5497cf02541f78d0a979b2e745e68b9d092e2e325f0c1dd02020c5a48bc4d317c124165f38bbf17ed23b6476891711ee12244824d3381da34ca6d3c1b9209536469388d911d9e058c73f4d9182ba055c73a48ed9b2247944764d91892a42226b5c5f90c0e0bc2391c27d0e45359e15b8316865701b419548759c8221d2609c3511825358e2ca85449aa7081c4e94d4d86720e5c4db4d4b86722142600c4cd089e0e347b94a31946230026a1c1bf09ed34f630285f705dd343614e8d0c9a5703dc02980ad1fbe02a21c8c069072248c2195c1ef0655324e25782fa85170a2c6494d1f83f208c268dc04f1fd9343e026912e99e7067c68f4cc1820a330238cc6b10b623292000c0010e310aa61548a8e8abb15642ae4ce5847201d2170c2cb023a0b82660c291216d329607681651965326e1419252992f400c339920c9927096c15f45b3837e16ca645c1010715321e14d83f50b7d1aee1ee86ba8237046c91f4c7f83fa096263dc19d04f61b4a4a6c08b0502444240bc94d044d16ce1f58d2a86570cac66043f1837a0542128c3f1075d002e141825119ca16ca000c0010016205a0e5c177033a072a519c2630e8127de24c849b172d242656d8497160521d67948e8702ba3bda438c86f10e91d4e7ac8c6c8cb7053c26ac62908fd0ff644181271295009619086f08047009401182b7072639c2012c025056e0ff43078c7709a9154e1fa92610abe00bc05d44d58c160bec1ce8e931bfe10447478d7087fb008c15b8e708047182c15b82fb08220ff401180250c1e0adc8e78e931d1e3a6a1fec0230072182c15b82fb13ee039c70382431e5e3c3c33742b99cd2390c2a98db082df117421940238572196c12d8d530c1a183c011805b0ea5008e15c865b04b6354c011890902de0ff4650416f8bae32ac12d85ef1952322c3068d470bd60ac42c28a3309aa32742b0854b10e210040b74a33995606b40d881b318f6325c652864b09722fd2484c2b7004a008c32d8a3301ce24246a14a338c16183c17d8ce11d26058c0aa8dff1d3a33ca484c2b9056e24244fbc60b05f6324a484c3b50572196c12d8d530c160adc1d88909076e0bec6fa49098c160bec6fd471d80a204da1e3c0550c1a183c1e3402385620adc01180ed01ce34d48da8c7e878f0ca41e3465b856e05a22b4c037245a32e215cc2b704c605a630590e6804701842f785eb05620adc2e385d7057215a469a8d4d1ac646d412d803b18fe354c69e8283004635642038387076215846aa8d31076e05a2011c5d71ac60a0c63f8d4d090e175c6b1860d0c1e101c20083b1004605bc6aa819707ba0edc38e45698572175c2f785eb05620adc32d85630ac201b41f3816f080e0dd41c385691af238ac8da81650e06326a2b4c19700c200ec484825d04c635ac6c68d830506387c0b28d7f0ad232ca484c60b121207bc556805707620bec7498dfb1926057c2b5c03b0ad524266c18c8302ca1c0a32dc0610562196c0368d3104620a4c01781e51ad6175c6c682830116101c20083b102de35fc0cb858507ba449232dc2b90bae196c4848021002a2ab2484c5d70572196c12d82b7056246d46a980610b8e101c20083ad02de065c4848e311cd232a47288db100760edc1ee8ebc9213182c4848e331b6a32ac72a823d1cc20edc4eb856f13f9242648489d7047a)) (q (ReplayFast.packedGroup 6 0x45e26e2c1251ee504a60a98128948312945204da9814e133c0c8402180423a0a17cc48f05f1365e21288549a973c9c137407380e6064a07bc26d04e203dc1614d0d9ffe42c2676c1b7230519a664c86691d21005600a906e99a700548494cc1802a3cea649c0152069322600a91048ea700543a94c27802a440a5fbc015224d2f9e00a8fc096f300546134b53802a406a3eec0150fb92c5e00a8e5a94f300545f34867802a402a42ac01523e920a600a9026904f00548684825802a3302411c0151a19208600a92468f2f00543cb46cb802a1b2a40fc01510a9207600a8f6e9037005493d4819802a49ca3f9c0150fe51ffe00a87fe90270054768480d802a48c23fbc0151eb11fbe00a8b5286bf00541af47c3802a36a23d5c0151b891e9e00a8b168f2b005466941d5802a07523c5c01516f1074600a81d0876700541d945dd802a1e9a206c01508190aee00a82ba81c7005407144ad802a3f42018c01500610d2e00a8fc485f3134c752411b8bc636d206dc76d059a1d9a06cc33d0ea217742ef8d970a61032624c80c881af165c0538270819344dc8624073a4be0652037c34b1d7901b66068185025e04cc08b9042807f00fc0f48099237641ea035c22d240501a6088815080bf046c0a84015802a01bc17c805f1fd2005202fc4ad002900ce1908340802b00543e1402189a230c200ac795002a017c03988670fde20343fb903f0c26204a00fc48f1f7100562088033003e01b40348021002a083c06c80c9057e211a019c4c90f55007e037801f006601b4035806901b6035c32485f30bd60bdc186884686cf05640a98c3681af01bc00f80d706ce0c4c1338de10f550d9e06d806d00d2211a06dc033002a00845568e4c803f00cc0368069002a008440d881d003e19242ca881901b5007e40e84c90f16007c1b3481d81b203240368069002a008415f820f1c19206e036806b0be617ac179481980da01a4132897e803f008400a8aad006601ac034801f025e085471c8d910b2a25221b3c36700d201b4037806b003e00541768311025e38e43ca47c7854221923d8c4b520711e762b986150b3633ea3cdc4d309fd1e660538bf68f1f02c4659478994f23c4231ec449245912b625784b500e5036e10a8e0c80df01bc06d80d9019201b403487c7058631d21b3c06d00d23832037c06f10460d9c41484ad002a008410a927f1bde443c40d8d4b10390d9e06d806d00d225fc3e3406f8a9212b4315922301b60d9c037806d13050d9e03580db00da0d9c31e46e58a321b9231ec5990c7a12b47e788288c7b152491084ad904e036c31e879b0c6d036e41480db095a4874649881c895b322403940db895a1e2406d82fa8b8708fc75040db8b8e036c06c806f00da47f425a88230b8616847d98f790a9e3efa256c789090e12b440e878f0f6112b6037806b19da39bc2688799095a209a3cccedd2186208a3c7c7890f321e3c4134799899247f43cc8823091a206c82f88211ee2137440f4789904a10443c4478f89261e623c4c8250f12209c40c879c8f131e7481787890f1d206620388190c26489440d84950c6240743b684d109b220746768eaf071a3b747338823104215bc89b52258c26489480e84d109b220742538ceca44b126c3cc521d88ae01ca90dc493206d485e0e9921ca34f01648d351f78242463a8f7c4cd08a931362fb85f9096631328f2c52303de15024c9c993131613744cf50938122424a8eac577162540ae1cf902aa37312c426284549e7736bc79d48ed970623b2524c59b1491443603383e122191b8e21a8dfa860b068c18286e32142386a8dac435008a0d12717c4951415325e0268fed019a349c1c781ef192e15647174c97a36a01347f680cd192e349a8dac04d1fda0334693838f03de156c71751a586aa08527e3c48b092a284a64bc1ef201a0852160c10106220b0221cc7130871147630a851c9813014c10a4bdf9f8e30245ef84891769050e0ae8c970285468e2459216a0df024c837518d88b63c424c1cfad108a3da2449c983112546260dd81af0632420a8c0d05d031945368028f109857022c13b91109847308c61550eb8f2600ec87551058b2a45348228da8a1e30cf48828db487df06e41f790f1209545d62fd86050ac545ce053859721e5456e214812ea10f06e48435157894e04ca135c08f04d545368a6853ea17742ec4c35155829a048a8a6c797041a151a881d04522052d765ae86b0a0e335ac14c8fde8ea7034c7ac875289cb022425c83db09c92d765ae8f108ea718a48388752a28f0f748ab4a41884a32324c2ca4103b6145244ac98511294516161826aa27f16842e54edf9dbe20d477e512f8c0a347a893c6050596440a71ec4991c7944966048497176943de14282811ea1439e17d8d1ea18f0e341c08e6ea16f17ec2f986010c0e31fa0bcc6050bf6180430381fd0f5a3c9c2b1411f823e05e2232c6170846134c316914708c92fe69228bf8a04b06648124c278206309a4bcc4cd12f11f560cc87d48e3300ec38c50898c36449a766c0eb1d9918d604586348007068c0014d19847234621d2c3d9074941ce12e9180990f157c6434ba1899647ba492c925174139b60738e6c9f370adc45f4f2f806a3cba1bec62506f91afe1f286be8f4b055c3d247a188b21e82634c4a718d12f6e3158bda9df3164477c4c0d830a) (q (ReplayFast.packedGroup 6 0x1004208887510ce43747438441023e07062ae81c10ca3124c466455d8936123c47f857d113d1106313855c85ab1ea41be80010cd6101c3078627070e44c400486510ac23d342e985d705aa110432442d58c1e182416a83168ca30df41c684a71d42121c3d484110c0621d422986470ca225e2335c309060e2e9a328c52706fa00042a9855a8abb0bbc178822f0296374a2adc95f0ab3020c80e4553856e214c60485b904b10b8e4a1857d1541048e457857d1241047e1be86050c06000410887a905c6048c16e814b0aca0aec2cc8847128640dc335876b023e283c26b81c085c7059c1718a31143630d45138aa085c740dc3ba86f502ce0b8c04184fe8a4b426422884a709dd0cde30786090c82113a08fc62722de194408f42e3823e070421184dd097a1cac3b7921b11990706509857d1789047e50e8be4800300041be8bbb1802047c17e862b06fa00045dd855b1d4216e42db859905f6183c31385490f521044203841516f22e9c4018197036e44c42929055045a156417181c10c12109c1a583571872121c1c98443170238e45189065203907066fe8e051bf234743828cf4823f1ea41be855b0b722e9c2e984070822189c315800117760bec48a85530ab244c4004855d05e235ac08f81c118da0d1c19b411f8c1e212408f455d86fa156c20391310012104448a822d00022eec2cc860f0f520b9c2ae84270696311c2438b37172e3aba623c35718731ea469949158c56000417d86270f520bbc61c8375122a255a2adc37d00022eec2ad8c01882213ba2adc55b06fa00043158bbb05f6311c174822f0c4e1ea42088ba7032e06c40db85250ac2255c43ac60317ce3002292c389070e0e0443a90651e123ad47ca8f1d0a4a3caa623c6270ac615948ba860305e606ec0a88111211e0e04228455b8c560df40008bbb05f6189c3d484110ab63db42b082f1198a255c2668be719ed156e1be862b05f6311c12680010f5208b41ba855b0c4e18ac1be8bbb05f6350c4ab4dbb8c1e0d2c4104d438c1e133448a860905e20d2c662805f035e36ea699c9571c9a47ba636c1df035e24541784c478c4e3a4a5ddc425094e446c1bd8ec50822341a5d3c4011db92e5e5cb866a941f283c5dd4b9789ba284626c8aec941f15f45084783941e15f45d3469fa3f22e5a27bc9ff091e280a000c37d080200042688ea50c4e18ac34f878311da12dc623860505ce0b541718f0709ee06cc0dc8f1b021a3e3c78381a718da15842cc866b1d5d31b67948f0707120e0475988751a663e4a623cea50c561e0c0008d430c4e396a3c1c69f000213441bd87830c0e0b9c7b68ec50b32121c3358ac691fb164460447838d3e08bc000862706fa18ac3d4841501c6053c0df91ca8d3f0004752862b0d3e350c27b81bd24111a7e1be87a906f6159461c85b90f063b72000c37d08020002292c10d1a6500061be8c6d1d423a9431588ed0c621db438984b705f63e9420a84070c4e171c3d48525000208bc3d680e31f021a7c2a98f9911fa0b9c7838463166d23f631588ed096e0bec7008dff1f4a182420d8fd51e3638046ff91dd20ca3e8489d84b90d7723f45ca469f9f5215841d5869f1f41000620a84070c4e15243d485631e9a3d942dc85d707120eac0718f871d6631d47d0819701de09e41ed80008a4b1524302852507623e841ed86bb0f5a156c2ac8f811f323ea414185850d4a39da35dc6270a920bbc1798f65198a06ec1098f1b238a311c7d481a51f0e1aec7c04c6d86fa10041bd86271da231b479dc60705ce1212636ced106fa3cec1178c6d1eb13dbe1d1827098db121c2cc862b05f60df43d4841501c6053c63682fd17022b1a7acc37b0f523d6423e4f3b9da208bc79d837c9da30df41bd8c391da13d660a78edc9e770dec3d490db0c0648ac76ec41501c53b4631582fb0c4e1ea42b282ef05e616e420a88029d43184c7504b3793ca15f459b4eaf93e615f45a84ea588220df2750c61714372f5c2be8a1a9cb70bec17881bd09f130261368c0904dd39260119082987f180c2ad848497df05340974be99f16113a5e7c6470bb52e8e30184751e991e0e2768f3288d340dc3b5871b1f96184c3c1908909b20bf42cc917508d21592483cba3179e126c4834ba3891e47c2234c36519fe04ec2344b4f837e038a51ad03f17dd287e1a3803086fb0df42bc857d13b5245626686070fee0d5c61f485590aa2f2c249891490ab126c24789028f8f04ac649437d8c5628dc3e38855143e2d3c51a8c1d0c2612ac5f4891d0f5230c427684ad045e40fc1be8ba2943f18ac50f8a3686fb0df431487a90c1e10946be8e4917ce208433d8562943f28d41bd8855095615fc3d487c7114a28ec2648a1f140a45b48f48e49068e2f9c748880c943f184c2bf8a1e946b28d43e34def8926122c4774b738c4e0a3c1488e92946b28d45e9861710aa2d3c48e8fc91cb61db45d18729096230c4268840516e62fa47bd8c16946b15fc51d857f142a185c42a8def114a3a847e48a050ed612c47e58c3109a245c451a4ea1914a287e81f8a1e9c9b04b440648559c9a2152748c22d1e9939367268b0a9cb740fc5f44e4d8afe287c452849b23d628ea6f7c57f13d5378631385631e9a0de42e04bfda0ea493249dc30901c521565fe857f14511f1e4d1857f127510ae21588548043184c01082fd0f8e) (ReplayFast.packedGroup 6 0x45a489c8abe88a313fc8f584d915bd0cd64d7857714b2141439b876f206e2a9a041c11f088218ac00084070f522c5c2c7860d0a8e15041aa86030bfa17dc3c18335112e167c277808321ce0bec25b811102323bb478d8fa51f42419425c81270d75020e2c7854706aa1e0c2a085230bee17f41ac87a9162e183420a88ad096e3fb420084ef0b8e1ea433582f702960aec41485db108e0cb440e8ef90e1a271c04189ba823f1104000858f0c561ea408f835510d60d3c8cb86030bfa17dc29186690dd211446348453090e25e4456846905f634f417e81bb170205442cc8b59179e0ac45d34469823e00041aa886b0c06163c3158441069e465c2fe85f70cd21ba4228845312f231a45ed8487082a11a43828ff1187a156a334c7a9162e18342ac90e6823f1004220811f0cd215dc4b14669926a24e44998669110122b61188fcd2281047e220862b00021ea458b858f0c52047c17d8455029a32244a347838b1e1ea42a390110f85047e31484410002101c3d48b170b1e225c08f8c890f0619ac452c14d05ed047e0008441112e105431487a9152615640a781dd0576047c071465b922215dc452865b09362272452c49523e515663d4866b0ab1225e2c787a90a8e15041ac8797029a431a2cfc8970b3e123c32d4897892a122c5e38577142521d60df83f28f07349c1498d310f052126146826c8cb72e642bb8a028b3f2e1c2bb89fe88d31ea458b858f0a7e17dc291866b0b3d1106000858f1b6e189c8cc883f0a3e49fc3d48b170c1a18ac234865b05f6102c65d844117fa12dc476832b022a04742778d9120ca3e9232dc58f1b6e0d241ac8401233249fc3d48b170c1a10541008309039e494418d8c3d1a56083c5ac8ce123ca460467f44698002163c6db8627233220fc93f87a9162e18ac099846905f6077c2058441096e23b44bb865b09de23ec7d244698002147c424858f1b6e0d6420091990c4e49fc31584070f522c5c20a8201167a0c2443a820f08d2479462a88ec90eb163c15b904504b209ba234c4010b1e36dc1a49251197649fc1ac91990c4e083c8f28ded06f611a444b8987132219a44cf44698c4e37b41bd927f206e1db44af871308d23dfc4bd48498c4e16e41178562907f0e1464b8dec8f732e7c2478b8e8dd3044409780570dd11e0e066872ba20e09ba2aec629084a0cda2acc7a90ab2399c02d87f70aba0bda2acc58f0c0a1562382c2fd061a44045c045538c0a154a374c7a90a8e15041b0c3610f2d07ce30281f28cb73acc776815f1e51167e177823105660c5a2aec58f23ca3f34429820e8ab3148c17b8fcd1a62176a2a9c5f708a907ce0f985408a4b214c5bc8d6688ab0bcc22a82f085bf0a3416f4455a3ca4922220c51f0c4e18343d48cbb24660cac5d1920686fb37bc4568b8485ab243c24a88ee84af0d1c40640018002095c16a800104ae15bc2be89ec85c7125450342d5969615dc4f5425786fa10441be87a90cd611542cc80010882095c8f382e322de0b5212bc5250ab245bc12b444188820df421284a70aa630f420a8fe50cb6070426681dc84af095c51444418002048c1be8441187a070c2ae856f0afa479c17191eb1441157629290370eea1bd42828afa8ab328542bb8bd08aa700042204525947615dc60a445580020df44298441935e15f42bb8a9a85c715bc2be8a4285ab18ac2b78a1684af15dc5fd41c1894e1094833916c824724442bb856f13ee2292057c1cf06310006752800080bb0eac004400186fa189c000805d024a095c18482d5038204cc0e7831b0bae048c1bd814f0ac215947378c3f090e134405787831462310c27f41238c563a8447684b709de048a0e0c25700020c241be82e303820dec0a78425094e3b12171c60f099a073c18d85d7049a1ee20e0c37d00020b540e08ea10ab60b8a12bc37d0002100420a82570b22080202ec37d080e0172100c7a9057620fc071405d86fa104402e411f860e0c6a02ec11f00ba0df400086270f520dec33582d504ae053c737847d1fca15842eb831a823f13bc1be800105aa095c08f8441039e0802220c11f06fa000416a87a90cd618ac4768ea100ba0c6c2eb812388821e0c5188a1b0cd2048a220c2111e8e156437442578f5219ac22087a90cd610043138ba70576207c117829f0ac6149c12b444188021ea441442d58f5219ac20a82b710a6164461e881f039e11042f982c902f2302202ec11f00020df431587a9090e12dc1c38393080219ac1c682d5174e053c1d78e8b00121eb402e84d11fca30f405787831462048c27f8127188502be309901d14b10176745822d0c4e1ea42428f3b187e17c42b08cc10ba6175c47e821100ba02bc196831a85ab08bc2dc908e840318ac25b88ed042208044a8852f07fa3b8208fc11f05aa46e4292842509dd0b5608f837d08220e341c08d0709de1094762420185c640dc4a889650eda1cfc7fc8d00823f00041be87a90822101c20a866b05aa3b3c8988009023e114422a91ef0c0e191c22080af0382000410884510c0e180c8f78cdf1d420df431387a9040236ec02e83890ac2175c18d81c30ab628c450d82f915290806116806b0b3e0802220cc3d0aa607740d7822d19fd047e3d4837d000219ac203913100120d1c1ab8381023e3d341168dba823f1ea41a383570fee0e3c1c082d506fa3b3c000866b082a)))) (q (q (ReplayFast.packedGroup 6 0xa3c16049478c823b6a22ac52108a924d62138ba0924f249c88c49338c7e16d613985b504e1249e00c85a90c82012402580728fbb110c3ee400780ce001a3e7c0610f9d16f601685bc872300e46e6404f809e0e423ffc0d50ffd24561468ef68b1b00ec558421f82c6087a143c0f118f5072e07881ca85030a1c79f41ed850207b206bc0d70b1a26da487c5930a81240e481848b09322322481c8c709262b4a47fc01d014a016487948fd80b20d8a47dc1d1031d23d60aa8f12915f12dc7d348ab83ae132490f8a86914f191c31f8609022a47da44ec263196d225e2538ece9103468c5c584991205004e00986b3068921d68d0862510a30a6c32f48338b3a30523e3c4a718c91ee61aa91968f6b159484785630702482a3b7c7b9092a46c23b1c47f0706121234fd1130d3d1d5e20f87b48e570eac27983948e0b2ebc24c89268cf72ebc24a8c0485ab27dc16a46518ca22b82335c33d165518963128c548cb71cac13640f581ea09ba2d7c5991cd515de2cb885c8ae7183c6cb455b82220fc229cd25b05ed11561a68a9688a30a4c382443b80a6015c0ca443780621e5c6d74083975a2e6c24d88f48003000422884370876020c3fd83550962361c2138757087f104c39d40838002020c21b8451087610fc2ca863f0ff60d546c3919f0c0e195c22a443fa4fa000221dc4c5100e000221bc083086e15fc2bb843b175630a430985770afe28d4491443b886e00042ad863f0b2a15fc0418a810002020c228843f0876080c2d792110f06049c45e443b81060004228843f0b5e147c30687a9233e342c19c83490a722084093841b08761bac3ba90371641156e000851f010610dc2bf8451087e2b64908853f067216bc29c81270f8d14e62ad8851125910fe313837b201a37b41ff9152886f114404180010c5610dc33d857310661264093876f0b76196c17e87630a722f6c318876d0e261e0c101843f0cd6151a3c1c6310eda1c4c36d877da19e0b4a29cc5f70bfa18342558fa91dea0bec0999179186213244c78b390dd2192417b853908ee0e523b1c7630f051dbe04184370ae620cc093849900021dbc5ed87c70b2a1df23e3c6310eda1c4c29f843f867210fa3bed03f13711dbe04184370ae620cc093849908a2000430684ab0efa1f1c31f92330b761e0c916876e8f8f000404184370efa0d641a9867b0c1a114425585731066049c24c87a90a8216ec3c1914b0cb60bf40049233198233840f88cf11de11df6041843708a212ac2b98833024e1264000860d0a8614fc2dd87830c7e48cc670876f9dea1d8e85a859d0edd15ce5038573141519ee00087a905921d8c5fb45598fee083c11684558a3e189c3068ded0ac60de42ac443780021d8c43a80010a3e189c04187a91b6e016c1a487f708aa309c21b84870cf60dec216814d090119ee2d789ff092622722d7c48b0932156a21bc62710ea00046db805b0c1a1ea41a4851f0efa20fc19c86e7086e16bc1d8838300120b646f644379042106c4ef90370eda1c4c21b89cc88ab36dc02d851f0c4e183410791e500d611546f6867b06f615623bec7a9000236dc1a4887500b61fdc313883f0a3e020c30687c70f861df4243840b1042220408a811d1b222274245855a8efb189c43a80011b6e016c3d480830f8e1f0c41f840b000236dc3be87a906921fdc28f862708a218344109075023a08bc17881b109591df6000834906721df41c685ae8efb1ea43fb80010a3e189c041860d1042220408a811d05e238e417e88af113a22842ad91bd09ba1df438847c78f5236dc1a4805b0fee147c3e348818a3e189c30687a906f633041168dec90ff045c91648758002147c7a189ae8f8f189c116806b1bc20a74177470d805e1c32171c7c710ea15cc1718a2a90eb38bc51647c78afe15dc6018495175519a62ca8c2688a3020c22886690f8d212606e80cb057d20ce453857311551f1e4ed857313ad1e0e3c18a448cd71654335465b8cb62e0485a859d0f0715cc51e476f8ae6290a3b1c595135d1c36016801d1526165408f4705909208c2374c28d0d77041415f466b935e19a62bf91d48cb7290c2b98a4c8b3f033407084188ab7240c2bf889e8ab3189c93686d700be33fa27bcfc709ed11a611785c088ab147c31391e500d60fd46f644518002147c041846908a216543738833083226548064451800211a428f80830dce11443238419019a265408180f91bc240341c0854308aa195c0ca894688ab10640818d2515161152234c3e707d6403222acd25205a1062228c51f0c4e39cc29f883306b221fc6f640838822020a20bc4170806200a220c4a710ea11fa19ac49509162da208fc7a90f861e5c29f40838002163c30687a9023e020c19a835510d60d3c30185fd0bee1f1c7b943358882115423480830002163c30687a9066a214c15b8c89208a0834793866b08020c6c016826f24a21d8a19ac11f000218ac22a84b70882101c32d808316b233847da8559066a17dc0e189af1cce46042bb838f1cf229644938bdb0c621dd437a845088ab18ac00084410f522c5c2c786290ab60bec22a814d1912293a2adc001088218a43d4866b0ab218a43d48b1710a632248228fcd114915660008441023e101c32d808316b22a4c7da833519c215640e1918088d32b1c2cf846913a615dc57e446997b618c43b58fcb1582) (ReplayFast.packedGroup 6 0x27c000851d129214e66b284ac85c71ccc04f80010a721ba4150862b05c622043828b8885c72f6c31687730cce1db43898a6505c61efc2e68dbd0b422a8a3dfca8d20d622f2374c58f238e10548cb9011116e22b430285f71a5a0c4c17b8837230114e639982a1013e00043df8539171e19ee33d89110106220c67d4539909218a420986e9172e417429c47bf8c52163c8e38415232e404445b88ad0c0a34b418982f7230205349164733813e45e4000862b0f7e12dc4768b8f0b1e10548cb9011115a3e347bb8f4b1a5a1ccc76547bf813e45e400087bf129321bc5c747bfa38e465c18d838d07023f9486c479d8eda27643a789d7230a276a171c92b0b9a2b6204fcba505c61efc1508001013e1e744d4409f813e1efc1868001056e2e7a49ec6030bfa44ba3dfc09f128a165413692550a463d0a28ec58f232e40444568ba7071e1efa04fc09f05c70d546f98944813f1474315809f05c6466443a88ec92533eb4441c92b0b42166c59b42e3813e24a428e800111062e8c33d82e30ee6199c3b6874f0b2a020c488800104da09248c289a49253027c59e8ef91105027e5d28949013e0a8400086330ee6199c494409f8a3a25142ca826d0526363c139862b127a12dc3148f430c0a0bdc0a6814f0f2e027c84049a5935626b489f89a4927b00044a486330eda1d3c4a2859504e609b453382490526170c4a0893f230a24f24a4cb3d1df22512494c5d112cd22de2c791c7202222b469e451d92520c1c184851d06aa1fec6c384291741147628e84111292147c7a18875116d252628e8411000225245d1c2a10f3925264948309060e2e8c2ca826d012612b2494c94912522e9628f8f43128924a628e892905421044000879d92ca259c382d1af0f3a1c125cfc133173d24a628e841100022e8c2ca826d04e60c6c124903d125215148c985170eda1d3c4b2858912cd2e8e441851c974304bc00b84ac8a3b14744a4c3551b0e180c6b189448a3b000428e82a1128a165415b8e7317423d0c2fe898f0a1e25224d4cba30c2618544d44ba38c5a1dcc4b289670cce280c2e64ba1928a165428e81331ce60adc150800112920c4c4b289671dda1e74447494992ca259c434879d13511476306851d128a16541368e8112920c1c86f4949863600244a44b9f87fa3bba28ec411173e165413682731ce609243d68a670b8614744a04b9f800204cc1fe8ef29737133400c812d00e52e66004830d08152e5e0eb84c91b712e3e53291b716f12e2e1648ee2970f1eb47a1904524aa34f25c2c60d190a15025c0ce8100112df63b9866716f32de453045538aa61502589cb1315ea2c0459085a71cd52da68cc8b6896f3297480f8a5e96e713346b189951dd52dbe2ca85230f2e028c9374b6b8b2a183490c85fd1e852da67cd885307d611b25b1c58f0c1a48642fe91c6967b105459e91969297165473944f9837e13e228ec9650a3a258a441c8830932252a115c1b901c503de149822b01ed2d7e314860909022d2e16d8008925b23e456580cd04b124a64948499169524a638289290a3a24b25a5c705176614745db4b37893224a2544c33d15112a5e54b807300a62912569c093011e031c06991448f7f211c3df4aa7804e00a42944a9b87460e7413748779ffe21da54bcc51231d28064fe857b16f927fe523857b185927d65068ba50af62ed244ec053113927ae24d8e8883ab16440ea49e194b21e6c52a498b93fe28244fa8f7b140103664f589e113d203644f14751939a274c3a889ca91cf1264466449796de2d9424b88e69147277458f857b161919464c586509117222c24d88a2952b0abc2564a2f952a2dba509d0fd1749262e24d848f1191228e249898a913f228c24d848f113d228e5098493114528667918f0102b23a6227bc4f7145e28642448a0c952b12245b549139792124c4894a81880a0ec2526c4cf22e528ae8769229032118c65d2849717fd0b8e31882e30c5d22064409214906b28ac41a8e7c948b01cc05680cb209524ae49590bd175124ae5db909d176523e647c826c90db15b449547eb8fd621044368489109d290e6118dc29067166c4194a3ba24a24aa3c2d2450f0a2fe42698be2946b3cbc33a90cb055a3b346744a318332066c125905d060523d677988f51d8128b65038a4694573b7c0af81591da910ae859842b006128a67968ebb02b23c32513cbcf144b0c745bc8316906b20d47424a21a2ce136a292c5251cad287628f8cbb0c7e14fa50dc4b91771285e7b2815d1e05285650a854d0a9e3e7a50acf610a963daa507cf311d82056478945c38b86391474a82391e81170e7ab85c31e7114966a78524922f033406e81dc89bb2f545f584dd183d241648b8904940f27f41cf8a249407166c88e49059796302c26e8904922f2efc48b890493db040c20c49c79f3e3dac2a78fac92432f5c249892090cf32fc43388208cf71854309867a933f178c21e411b8236210a4bcc093011e09c2444c51b1a0a25e46bb41d58f5e07547f180e2910f2d8c2478b5e8a63146c29891650bd1122e443848b1111222e445848f11112656096812b0f2d261e1c6919692f708fc45a48b991721e624bcc2030672035a3ffc0e10ffd15ae073856a92ef0a345b940d9892a0362232c48f08c905e62f9817892a3039c78a435f88aa0d7a43fc44510fd01ae293806a8583)) (q (ReplayFast.packedGroup 6 0x81c44c48e9859649a2473c14f036635ac63848bd979a24d2367c6cf076122de2538257116704b41ab8f72815f0c2405748af8c06181c5fe488783fa23e219ac335110d229621691549123028c5cd4883a4aa1eb417746cb81ba037c2e2430b861635aa135c09304d5095e12b86ca90ff410c8ad8c1290b30e347d34847a3a63cba421c1cf10391f763df8c928f9749b441247bf805e42a23dcc9eb11ce2b523a8c21100411cce26c89888d771aec2da471b8042255a374c33d087919ee2938b8a80df109c037462d989a410227cc4ef080a44c400483ff09f1110621284408bbf04ac3ee45c3899223ea272c1a509c901b6028806c8807186c71443bd85922fda027c347009d0b7e3e59022831f0b7c17b40c9832226fc0ca4021800203dc01080c9161e277c1038b1d160a146c603849b11b1032601089df031e0324010820708222c7459088d90a36371c60381251afa124c575418f8042277c20180c90042081c208818f16fe2d9c6e3812711d1063e0eb84c9077a2ecc5db851b1aee371c7ec873d024a177c393818f1fa62e521dec33d023614dc3b687450c5e1b842f082d3077a049404b8a86880700844b540c9804203dc587402181ee464c3b6873f01920084201862d0dd2170c3df91930ee6199c3b6873f0cf643944ec82070a6e318419c812523de121c8f58af28b871ba48c9876d0e7e276c2e1867b10851ba68c9876d0e7e2c044e98bb115fd18b658591930ee6199c37445c3a3261dd437a876b0e361db439f861313b6081c05f853718c2178c19c812523de418c57a848711aa2b9c48291e318f9100e01080c923261db407b81d70c5a100c2e189d910d2276a316c0c903ae00848c9876d0e7e18b4399811b0f7d1cce3998a0910d2282a399c2071aee2b5a316c0c903ae008407b8403961621a45844021819200842c882b708063d3c898800905fa44047e744038c5a0324010840323261db439f86130cf6210c3a8467ba3261db4309811b0ea242bc56b462d80423be41d18f9b056e03dc4ea87ad108d032631680c90cf61ccc8c987730cce1e748c9876d0e7e2ec4448899d093647ac4cb467b8cf618b606480210b220adc8c9876b1f96257c4ae91011cd5032607b80c90c5a1ee44b047bf8f7e210e10387fb9aee2b3a3dfd1930ee6199c4fd90e513f11ee68c987730cce1db439985c30f3b439449f47338c26250485789aa82371cfc08d467b81ee464c3b986670cf518b64b0895923261db439f896712b624c46b0833d0c590326010879d01921ee439989ca8f73184c4628ac90932049c3c18207139503263ce80211df2299c2c880c910b21ccc89889d90b5a0e7c49b40c992b60324442479d81ee2582399c591056e3e6c77c88590f5a299c51084e88e0b244c247849b1201100e7cd82b722f20a54184840303a91ba68728b088cf7268c87289a080432994374867b00421c144dd88991372126c8f54705928a008400091930eea1bd43b6873f040e318429b812506723dcc8f78425090e278452b402180021ccc00087050962104401089c28e6724bc382d1930eda170e39f820718c214dc09285c28cf71ba400080f723261db439f867b040e35dc630853714fe0cf445946e981ee296a2bfc57f0af2484a2bfc9bd0afe2a7233dd1930eda26f439f89b3136a046e19e811a8c5b178c42145cd867a14da2e1c3392371150614e831a85c7081c51e40f7813e252c374409f8cf6027c17186e901ee0d548be8b7281ef173404f80f705c6000431585bb0106244417d892881ef1734374859505c6027c000862b0b86358c07b86050bee148c17d854105de0a8439945c38dd2027c31582e30b9a0004306835915a63d0c2e187968b9b1ba4171809f0c1a18ac8e387af191217dc2e6862d11d9173617186e90f5e32248e3809f0002183431585c38bee173417d814d115d154e0a68d1e85c719ec264809f0c560b8c1aa84b10ff6201c6c3812d02560bec3018d630aa635ac838923d015a28aa2a9ced907e21452171c705013e183431586e90b2a0b8c6b186050bee148c07b82fb0b9a170c69e924d0296154a399d25504d90b8e33d86e9013e18ac38284c906b2364c7a187971e8617dc2ca860d05f6173407b8b871a7a052c17140f781ee1142382cb630cf51ba604f8a4e8d770144496467b813e255a316c14d0b9b0bec49e45c388a218a449e8d3d0376154e92a82e3a38a09b204fc09f05c6147c8cf8d0b1ce63d0c323863f06920d54313851f0c1a364c41087f710fe229c52291aa85c7027c17183550aa616545b98027011e49ba2a9c2e306aa027c83187b90002154c18383090a7219445c7455385c60d5404f87b90aa634ec28e85428aa7027c8bc82e306aa418c32882e30f7200045c7451d8c0626547b942e3813e00041718b690a3a0a845b5867b013e0b8c5b4851d16d60a8400085418c661dcc33385528a3b0b8c28e83070b2a437c136451d813e0b8c2ca85410a3a0adc15080010cf6147417185950002027c2a082b70c661dcc33382a10aa71744319876b1f962c4c58c45418c1a2e0490c451d813e0b8c2ca826d1b1e09cc315917916d20a4c12483a3000214745ed84b711da18b42e1879c8a3b16542a086290c0a22945b742e3813e0b8c183851d061a0c4439886bb0b1e10548cb90110aa634b43e18111230114761718309060e) (q (ReplayFast.packedGroup 6 0x442c2718f62827301c40e181651eca131c49e8f67033e057c7728e9b01da06d409c8ec7198a115c7b08111006a156c7b1863d1ebe1a441db8b068ab7021c6628457036a044403080c70c7a3d7c3c9910b09c7444413a882680bf01c40e181651eca131c7b3815f1dca3a6c08880ed0c0e17ec302805f1d8e00d417282c91eba18f47af855b1ec224f4271905d1e31138e7b3819f01da3d7401a8f6700c2138c354816b9ea243dc0b546a9810e3c9c7b580990512447a2adc1111b32366c2388151198a034478c86791ec60cbc54c8c930ac63cdc793803f1ea1138e2ad80350f260c1678786f880bf01c40e181651eca131c7b3819f02be3b9474d80ed00c20c1402f400f9ec23d44415894d001e3f82182c1b51e3202240dd8f5d01ba01440478f67033e0b243fb814f063e094c7a890f702d62b7c25c8f63065e3d8449e8d3682d702240b580891c360c1435484e284a73d740e1825304ba097c7aa83151c1a072c4f384d313c9017e028808f0c0a17ec2638e9b1b32366c02f82e505920bd422b84711eba04e418f8f61127a3c64044836b221625348888f5105123c9c7b547cb821a3c0a385c7d51e311c267b2816312da3b922d9cd991b361922263cf25098e3a7a2adc63d1ebd11566c58e6c85d7346479740e587563d8a063c0e501f203fc7638e9f006a031c22a8cb283ff41f477240eb82e63c62065c19f033a066c7b38f5d1e0611bc2d940c781fe3a7c03080f91d8e00d404381031e4a04147aa80cb018e36646cd81651d36057c7b28ee500d2044422b847108de3d8449e8f67033e156c33685b1212a0a1c075879306d63d747a88f5f063e0bac0ff80590061156e0728d1900f5131e74d815f08de156c77244558cde44d407f8e9f01f2254476343fb99ba336c32443ed8a361c2a1a9c2b706a6214a1afc5630ace0fd484243538f323b9c6d6434d82be201217ac7f705e90cce26382958bfa16541a9853e84b728c41bf42558b2a1834053825520a217f44a3853e84ab029c267825504b600b400e834d136e144c1998de900e5096e12a80a70b2a18341fd8fe7230e494212ac2550e12258422a90d484ab096c267859504aa2e1212dc09512c1095622a835f04aa32b40898da884ab133c3068595039e027412a8dad056e1924189881b0f9617d42fe82250cb2499c31b83ed0ac220a212ac0a708aa133c306859504b60954070829524a2453a4b0c353136d095630682550c91256e8d98648929714d4375899e921f186c2ce915c8e73136439c9088921301243aa85068cf30c8c1db8ceb0cf2026a441c3e9169d1b9630a86e521fd1ede04587b6905300046114813911e225485d8893000245820e9c82903a6038a406c2110e0a362221dc43b041d1c1689e8a9e8dff008451644378c1a10da330c2030041175648780f68b6f00048484521800246ba222c20d041600c20c7c5f70c0a063c93244438f72242446b4427945e2d92185c3df0cc10936733852107610756033808d07b244420bcc1950322044c63b40a1936229b2027c83f1b6d002e0008627001500a602d80550b69002e01485910016101c266860f009e18cc3b6873f01420ce49258452814314dc6e482030042081c4f7404f8b221334307848723f647bc62e85ff067248644838faf0e0900a6203852b04220084527400b825604b4203860f0a5618ac014844501420bec027824d0662085440985c70a923d1400581791105002e7d68fa307ba3e0c80c81e90015013e315852b080e00a422280a105f6183c09684cd1c120cc42ea8215009e3d147c48eb7047e2722027c12d1fda031c02740a1825604b4307894b0b7216dc0504029880e1334295862b005211342ff81d500423d3c10841d5899a113421384250bfe04ac096860f05f622bc116822f101a400406380d11ba60c2a014c12b025a101c307852b0c56110c0ea894b05f60934198802917ce470401840298052034c06a86fe929704ac30780211a8e09343ee41d58c1e04b40958443080e14ac31585b90b6e028417d85b70b7214ac37f802f0f7e09644a580cb03aa26c47a2494b825a133430785c71fda102c2ea8eb71f2e3e0c7a28f89007609dc4bd46ff8886133437f84b122f51bfe095812d0c1e2f9c3fb8031104208b49289239224502860108d4704221f743df8e8724a2028449d415b82b60574746448f891e1bfa38fc48909b2107438f44c78c1a131a4a4cfb504d2141a075c0eb1855198607782790cc10f0e856909508c60f7c7088f7c87830f041e147af81ba032c16142bd81a6031c15e87af0585250675380dd02020b0a263c593098d24fe03080671d61027e04f835b86b63dd2457c5f9115d24f67b083df1ecd24de0008fce911f224c85d85a1111d21ee3d480950126406443d49358c96194a497cfed192e29d4177492d946e0892494ccc51db2356a48cc5450696361a489c5f712791d4e1ac83490ea61f0a28ec3550a3a14fa488c4b3207124065f083188aa7183430185fd0a42154a399c4d70e650d7e8228031041a0d7a2a9c6290fee154c0184753829a23a43a982308a8b1654291820b0a890d2e3018919069503d607a865a861741c418548e98c5223a2275c4eb01c5229616588a491f716648d0436186c21472430c5a118311c2e3858d4d10c1113e30382c905962fa42278257025d0bae23582ea9133) (ReplayFast.packedGroup 6 0x458a400f9b36003c0098f61007e0f9c03784cb018e3af4301842501763da43da87a91fbe084c5c84013801e3d94218800500263c941a88f5f1d7a0c842128dfb1ece0fe427881bf037a0bb2021cf111e31004e0078d9b002600fe1e6885c806720ec73640139eca00147af8ebd084a05b44b68ed91ece3c64781845b229a1e82007c3b5086200146cd839308923a7c7af803b001e0e1c7b080330d6619dc7368cb31d8e03bc42f8f54801f3d7c1c98e9f1e4a03b401d8005070e32cc7b0866f0cc600ca002c00f1e4a004c74f8043142e3d940b18ee5022206bc4aa803f1eaa003c79280131d3e010c50b81af018a0ffc06380b70f2a3d4413b850d1ece13ec7b281631dca3b6422b80051d8e039c0308f1909ca3d8c2de8a80816f003c79280c50a1a3d9c20284fb007e3d540098e9f0086285c7b281631dca3b6422b80051d8e039c0308f5d1b6609ec05b40c59b363664063800f1e4a001476380131d3e010c50b81af1eca058c772803f1eaa031476c8629022207740be8f1902323d745c880030ffe3d444f6881d0f463dac6708f371c1a1c8a08cc00f1e4a004c74f80431eca058c77280c7142e06bc0ee817d1e32061c0f08ed902220014763803501ce0c1c4138f631fca3d9c0e08679245a3d7a062c0e70b8e104420081dd03c2061c324831718ea174c3ca8a34807f004c74f80431eca058c772800f1e4a285c0d780c71b32366c01f84110bb207740f0894f196100fe0078f2500263a7c0218a17035e031c01f840507fe1e9c846800f1e4a14347b384fb00263a7c0218a171eca058c7728ed908ae001476380e700c23d746d990f7016f1c241d58f1909ca3d8a01fc00f1e4a004c74f8043142e3d940b18ee51db218a408881af000a3b1c07380c7129e3d745c887ff0f4e27b47a887a3007e338479b4043800a3b1c0098e9f01ce0184043800f1e4a031c289804303ba03140cb81b1035e3d9c7ae8f03070e0e347b48f61127a3d7c231832106d6442c38091110cee0a2413d90f71e5e3dac7aa82370bae0a2a021c0051d8e004c74f8035001e3c940638387071a3da43d480430b8e100405b85d710463d5463a8f5d01e709ec45a40b79ebe3d847b480051d8e004c74f803501ce3dac182802480870e347af83871ec20c847b487a9001e3c9428980051d8e004c74f80e7010e031c05b82eb1e5e3d5411b8941211a010c14581cf1eba3c6487b882502fa3dac772866502aa06ac0f28f02816f001476380131d3e00d407380c70cda19bc84a91350de2026c7b583b507d61062021c7a91ec2001476380131d3e039c043800f1e4a250484681cf1eba20940d18f6b142a0a2488640138726003c79280130a1a3d9c7b2838f1ebe0e247b48f610f421be43319191013a3b940218f36810746447924013801e3c9400991911dc9004e7b2838f1ebe003c79280c7024a055c21a8f03035e3fcc70a91ef0026133c0c08f1901063d8c04a882707ca167c15d8a2681073d940028ec7076e2d8471e84b9092e3d9c7fd8638802704940078f251eca055c7818ff3000a064c08c8072800b00141e9800f1e4a04e40c485b2800b003c7928139030a3b940098e9f02aa3c0c0b18f65062a3a740b58f67070e06bc0478f69000a2094188889d1ed628548478f5d12fe02da002c00f1e4a04e40c28ee500263a7c0b18f65070e3d841c68f5f06423da40aa8f03062a05ac49e817f1e3206940d780370112042c0478f5518ea03bc3e787d7000a09d440c8a1480270c540078f25027205fc78c8089030a3b940858189018e01241c780f307260e247af91ef1eca3da47b0843502ae019c1908f03002633dc7aa85250832020c1f585c91ed50c560078f250272061477285131eca058c18a4139801e3c9406383a31d3e0d140ee85131eca285c0b181391dc90d161d18e9f00c243747af800f1e4a366c0cb81ad036606c40d78f191ece3d74781808902aa3b9442f8c0d1eaa0ed41e280ef04f63d8c19183db177a33aa18ac3a31d3d094e2588132834b06940f2cf6702d711bc277413980a24732087cd470fb9020e0418fe91475017e0418a3a801f031c0078e9f00be3c0c0a9873b1dc9004e1ce8d111e6e3d44023852f03d2004a02fc00f1d3e017c772816100e30e4c7b2405f801e3a7c06386fa801f05947b2838700be01c40e181651eca131c7b3815f1dca3a6c08880ed1ec204e478c84e3001e04cc21884491ebe00ec190812f179a014476386790d063d8c1da83b0801f06ec06f80dd1e323d9c0cf811101da18f47af803b08d60bbc3088623001e438c8e784b71d8e101433c83ad1ec5003e78c893d1ece070c2238191086206ec7ae80dd1ec2067c076806100e2003c22f816b04a60c8401d81bb1eba037c044819f01da018403881f108e60db4087866f00f6383412e9188821f07c479b81e5005e0c847ae80890386198c32a8033068a043c1da852d0a5e0eb46898b3f1ec60c546b744738df2442c3319111006609ec1da8d131ea9003e2188f61064200ec7ae819f01da01840388793001e1be438082530cc619dc0f8834500f6081c79b446b9eba3c6449e80611b32366c22b846b08e631fc00744e3827201c40e181651eca131c0af8ee51d3604440a884e31d8e129c8e744e39e3224f47b08f67033e03b401a811102a2115c0448061018e18f47af87930cf2))))) (q (q (q (ReplayFast.packedGroup 6 0x1a22056c0050522026e01f8f54809713cc7af404387123d8201fc0f1038d004e00088f6801f00fc7b080ad1ebe010c00783891d3e00ec0c0400f8cde198c01f8f61015a3d7c04d8043001e031c1c4840508223a7c5658f691fd200ec7638013063e0cbc1ba8f63076e2dd41a14013807e3d847b487a90136003c7f484050712004c7818111015a3d7c0218d991b36012c30385fb0c0a324c79b897f0a861c6c2978a38809700fc7b080c70086003c2028acb1d8e3da43d486730d2e004c781809b09f600140258f25204a270478c404b87ce06bc76c838b0a1a14444c28479060e0bba009c0ad1ebe026c7b28043001e13ec00280c70096044c78c80131d3e00ec0c0866d0ce642b434b918d1ece10142868acb1e4a4094763404b808603ac78c811701fa3a7c025812e81fb3c940568f5f01363d94021800f09f6001402086730d2e409407e8ec6822f003c08b850d1ecd045e0758f1901363d9400784fb000a031c22d918d0d42400c35c8673093a10c408c8043000a39b438e8ec681d725b40758f6701363d9422d803f1ec202b47af8043001e13ec0028f2507123a7c02086730d361274218813281d702b404d8043001e05d46468132808300ec652403f815a026c7b28043001e13ec0028041086213142268117007e3c0c22e8ea30e4242b41e18f1101d63d9a01fc00f00821314056809b089a045c52084311ebe0c847b280051db23c946fd803e80830104202800e8083031c0218acb1d8e0d9404d8f65001e13ec00280411e061174098893d0a1a3c9409b8ffd1e3104de5ae90248083026c7b280ad1ebe010c00281e31d3e39b433690950f423d9c23080408263010c04d8f65015a3d7c00784fb000a11743c986fd20061a6c78884a11e321c6c0899020815b026c1c78e9f0086437476383811ec201647b280051cda19b433990ad0d2e1a6c0568431026e04440898f031e32117478840ad81363d94021800f09f60014751849d1e06115c22c81111db23d9c0b98f19204a3c9204dc00f04a6010e04d8f5f00863b1c0c28f2503063c640cc800f09f600140568e9f007603b48bf40ad8712003c7b0840501363d7c19083931eca019c0218ec7030a3c940c18f1903320224028800f018e36646cd80ad02621d541318d110a0e3cdc7a88f67008e07a43d086f90caa1bec3e5413189f600146cc8d9b1eaa03c40e486b122161adc3d08f671292141c79b8261008e3d447b4823303d2082204dc0431d8e061479281831e3206640078381013603961c78e9e813713ec00280ed03921ac434b85b101363c5c79b409b8e820f3c6cc8d9b1466097c4a48f551ea224f431a404380863a7c00287028087010c041c38f1ebd010e02180e701d2020c74f4043801e010c7b280e51e060e4c27d80051d3e144c792809b1cfd03960218f65001e13ec00280c70222477c7b386fb1d3e144c792819f08a9026e35885b11cd9010678c84870082003c27d8005015215ac73683b51ec619cc1f28697204a3c942868ed90c52493c1d5847a8087010c781809b076a0edc8988f628137010400280c701521bec74f4043808611747b08005071204c2021c00f008204e437e867f0086026c7b083b5076e039209cc00f09f6001480186971e2239fc78c817d1e49010e190804109f600143d0836b0d223d9c1f08f630a1a3dac7928e7f0d5e44d404d83b504a1003e6cc8d9b00860f0400740a99cda039c3e8400f81523b1c002800f1eca0e4c098c7031d3d003e0ab8043018e0eac24383951fd21bec00791bf08f9003e00788ec8153010c1f2816a8087055c7af800f018e3d8c02181110df63a7c7b481390262014402b80a91d8d04e60ab8f5f018e010c37d8e9f00763d8c00281391d8e39b407383b70fa104e602181391eca04448ef8f671ec60e1c7b083d91ed2031c37d8e9f02ae3d7c002818503063c9478c80ed097229a44508a150aea31d42eb890a8273031c02186fb02ae121c1ca83e702723b1c0b5c0511996062c2d94139818e010c37d81571d3e3d7c7b180050ad5010e7818f6302ae3d7c7b480431eca04e4028804b00ae3b1c74f80a99e6e25fc2978e608087055c7af800507260e1c74f8f6107b205ac019869121d63b1c37e8c7512fe400c02180a882d70e1c7b083931d3e055c7af845708c63d9c1f4813d1fea3c9209ec03b027904e609c8457090e003c7f488ec82733c0c7b181571ebe001409c83891ec21a4437c86fd226a400c7888f1902d605f40c18f251d8e01040748efa82d700141c48f610d221bf48018f111e32003c84541399e063d8c0ab8f5f001e001474f803b02d6060433690ad1e2204e20c0ce9f000a01f47368c7512fe02a4763416b82ae3d7c01d80050ad63b1c0c281831e4a3c643c48ca482af00141c6838f07023d9474f8f6102ae3c0c22e84f31ec600cc3488ec70dfa437480180438306010a0abc00f106d04e68458f1882331cec74f40c5818a3f7448f40c58ade21b2009c0c70e75003e009800f1ec602dc7af83230862001422b916d03163b1c02083b706821bbc35990950cee1a447368f6107123a7a05bc00509de41947b3400f801e44c201fc3f11ecd004e279800f018e0e047b08f63064a3da42248f65089610c40028001002610641f483eb1ece3dac22c86f10f92127a009cd991b36004c2e9864880273da47f48565142a) (ReplayFast.packedGroup 6 0xf47b1808d004a3d7c00683db033e010c0548e9f001e3b9421a8323000a0e246fd8f608087003402580431d3e0e241c98f6108b23d92021c0b304ea003c77280251ebe011401e8f63001a0f6c0028043196619b404d8f6114d20f0c781804901063da47aa87a9104a285204dc00f1dca031c1c383e71eca3da43d287a91e06038c041c03d1ec606d44268130809702cc0258e9f001e3b940128f5f008a00f47b1800d07b60014659866d0ce6425434d87931ec20e1c7b284fd19a1012e01e8f63004a3d7c191800d001e3b94002838907263d843718f648093031c13d827704fa3d747a88f6b0126084a021d0030ce602cc0078ee5004a3d7c02280fc804b009478c8091008606d4072803d1ec600341ed819f001e3b9400280c700c200dc0768cb30cda19cc84a86ed19e61a5c13a81c901c60fac1f38f6b1ec20c943488e7709a616ac1d44043801a003c77280051e060e3c74f803701da32cc33683c3022d0096006803d1ec6003c77284b90faa0392006c03d1ec600341ec8f61004a00fe1c08f5e804b3d9c025803d1ec600341ee8f6b1eca003c77280251d3e00dc65286730d2e19bc33180c107ae031c21a832306820edc1cc8ec70faa023c78c81b9015a038a012c03d1ec600341ec8042801b00347b5809b1eba06740258f651ece00f47b1808d001e3b9406380251d3e00dc0768ca5010619bc13d90f7226a3d5400a80eb03723b1c78c825d043e1d047af4025801a3dac04d8f5d00963d947b3803d1ec6003c77280c70092009401f827b21ee3d5400a8d0f03723cdc78c810b071e3da47af852f064639c48da86b30d2901267b383f700963d940e1800f1dca00146cc8d9b01d203c47638f55011e012441285d70eaa06e47b4874d071e242479b85471ebe34942978c13086a23ba01fc09b1eba012c7b2819d007a3d8c04690c1226a1b4c35680eb1d8e44443798005007e3d541c78f6901963d7a075c00f03fd020e0308082801b026c7ae8289033a012c7b2803d1ec602340078ee5001a3a7c030803701da020e85c8ca4801b020c04d8f5d051206740258f65007a3d8c04680a91d3e0034012c0670085003601e8f63011a012c7b2809b1eba067414480a91d3e003407480f11d8e3d547b480cb0dde42540128042819700f47b18323001e3b9421a8045236a0d0429783b5113a3cda006c03d1ec602340ce828901523a7c191800f1dca10d40228005222243045e186930de644ac3568341076a0edc7638049007e1d947aa800d1a22326c7a840a980c203b485c80408137012c7b28f67007a3d8c0078ee5018e06fc1f487951ea2026c7af8045086a0c8c0548e9f00c203b4020866f0b62198c1a083b71d8e023c2ee8f6b0f6e06640cd8f1920ba3c0a054c00f1dca012c7b2809b1ebe10d47b3803d1ec6001406380a91ed61de42ee8ec701220edc3bb80b182163c62054c00f1dca026c7af80451ece06fc06383e90f2a3d440e1803d1ec60a0c054840d0122023c78c818d1d8e1e1c1db870e81533d547a88283007a3d8c2c28f5f1ed2172402180250a961a9204dc0e501da003c77280371ece012c7b28ca50cde44d404d80991d8d026e33686c5037e031c1f487951ea200f404785dd1106369413a824e8097012c7b34087a0ee0a1c368404b871a00f47b183871ec20f64033808d000a031c7af83e907263a7c7b480ed14d248043d48a150cda032c369827501c606f409e8f02807b00f41c3804b1d8e02c4792800f1dca021c7af8045007a001404d83b5072602a474f404b809602c4792803d070e026a058c00f1dca021c7af8045007a00140638d991b36042476383e5078a144c1c384191ec20e4c0338e9f1ed203ac13a81191ed6423c50a802507c2200453480b1022504661e283e50ba60cb416241139d3e00148858701222219dc077807d1eaa227411b40eb807a0f941c38f61010e3d7c04a800f1dca00140638a790fe60e2c7b3893d1e323c0c231810b01d63df2084c00f007a021c77283931d3e3d7c022800501520ed489840eb8d421c043c94087871a00f2025c3cb079216ca01ec03d20da3b1a01ecf65001e3b9404b803d010e3c9407481371ece012c78c84f31ebe10d40758f03025213ec80440eb87ca044c1d7404b810e3c940078ee51eca042c07586931ce2012a043c0871d3e00147b2900f1ec239b4339869b0cde198c3369095072e04647b3800f1dca13cc0b68f5f08ae10d4190879306de127c8da83e10ade1b92043d00f1ec23d940078ee5000a0e3c7af8f69086a021c78181091ece11643d086fd0d36000424f41098a1a3fcc7f491ef0025021e7b08321001e3b9421a8067007a021c00280c70212117409c8f670366055c3c9836f0182285492b8771002a1a643508f510cc61ae40f491b51896127a0abc6f90cba1d9209cc7a5200a1e8209bc39702323d9400280e9033e13f40e4838f0d623d7c88587a10085046674f80e702323d8a098c00f1dca06bc0da870b1e4904660078ee51d3e00dc0028131196619b484a84f31eca04647af41319b32366c1e041198f420eac7b0411787023d82089cfd71381026e04d83931d3d026e7b080ed022619b433990950d2e0f9400280c7071a3d7c08b84191ed200947b585d70196026a08bc00509f614240e4819f1ecd044e076800f1dca00dc07ec005196503ae0078ee50d4e)) (q (ReplayFast.packedGroup 6 0x405c203898a81c3394c2438623096646b438980e10672405c4f140e18c3613642c7853f0c0a148c456840309fe0bf439b82f70dee04ec233841d13c5033e0aa9060806708fc019404f809e39ca066c617091d032e1aa8918818f06c447340c18af2172a05bc5271d2100b68ac918724be00647f78229005a494407080cf035a00243bd865907de24d2041c5a90c8241e421d826321de06dc82382150106481205aca41088102ce4fb8630816300048c940ad80320adc61e83d11a9502a61a48db68143109445b409b9f5a01f4852400fa16a003c524409794b22aec04b809b15f610542c7860d1ca62c0c00087fd056e214c644859900322c147e78fed05fa089461e864907a2257c4218d808137025c55d8e53160600043fe8d5314b2214c2cc8b051f9e0bf46258c3d12be2bf40e7881e812f025c5818e531575025e55d895f012e2c0426689d3013647a44038125214e2bea04dcb05160223340008ae124ea1dac7e5809b22c62bb204dc59d15fd025e5808ad5000223343dc81270c6629644af876d0ee610e43338783040622e40104091824e43c2042c58f0a39020e14a898e8103034c06a85c480fb28544c140718c1a3aa2029d12d1541012e3828d708093226445d40458b3a0fb201fc4cd100d00f66d0906a806703bc39680390d91003e00790b4805f028c13740138026028410882fb1e89004e2bf8a72802312dc4768e5c800b05e488b808119a5000e009801100060014817862500022c542a6803318ea08f44e88eb88027000c474803d007e00443868445000240bc4e240118026000c00280331d6e00bc0088ec900923e0a009c0330816000c01e803f11d218a430680530f2e19a4549820f0fee3ffc179923708ea1d041ca4011805e00cc75b80030c4a00f401f80050a5607c48e187531d923e5c01a8f2f04323984336866f1f123e8c84f866304f2089c110801106860ed412683ab2076004a017c045029e000c0198c75007e23a40178b170e4a0a3c5d3402f808a000c0198c75007e012c00d802f208a0bd48bb828f020a200a025c03f000623a4312803d009608342a986688097000c312803f0ea63e5c0228005006631d401e820f22ee015c2418c691dde3eb449584351f4e11c40098a5c808b000c00280331d6e08e463a8625007a00fc4748629205e20b417982ed0cd22c5c16483bd041e0b0432380570876201c4098eee807f000c002803308ae02440498085011e02543d48ec91d6e3e0c7d18f1f01ce09fc01f80451e163eb40d0810d228d01263468f2e807f00cc0018625007e001404987a91f0609fc75b808f1d92039c0488f1f012a3e8c032902f08ae0114009887b203211c423b879f1f4e3eac24d84e4808b035406980030c4a171201fc0950f52024c3e9887318ea274480c40038066115c001854906f624fc01f80910126023c04a87a91d923adc7c18fa31f3a3c7c0738e7707b21bf4885900302923c2c1748f910346253201fc60d0006147c01e81ef0066102c91987c3221e21d2001c03d03de00cc8178d3105261d8469380d301ba102c01f804505ce053421b8053041a000c00089c4808b00f469380d303de1d4c3b08d310c1a244c022403f807a349c06981ef0ea61d84698803f008b14fc2ca8317149d00fe01e8d2701a603740f78761052634c4817853b24ca154c0a68053041a00fc0018001162a15d455740039d923e447c48f830006412c78f403f9f9a176a01ec03d232e0e3401e91970822471c1c090c71a0e436201ece4101ee40bc531902f1c8203dc01990451be63d0c2ca83390a2e147c58a8451007e025c01e8a47149627f4503859b0776161a01fc595208a3d0c28f845101ee2c547ad82710542092401e8a47149646142cd874f0ebe173a01ecc230b7608d2019c38f115239046f9902f01ee298a012c61500022df43174013908a271a007c5a10b3a28f2006c0cd052220e2002c013007e00cc7b2800f1dca009474f803700260034792803d1ec600146cc8d9b064610d41f38f6907223cdc022866f1cda01f40c08ec718ea014c196889d02f6332a022c00f1dca00cc7b28435000a009474f803d1ec60c8c01b8f6907223cdc0068f25018e198c32e8341076a0edc763910702fe02c43b24033870e004a012c3890027003c7728005008a0094019838f1ebe0e4c7b291ef086a23ac7b48d3f002500ce74f800f1dca00dc0128045007a3d8c7b0832500ce0034792808d000a36646cd80330d2202d4763870102fe19dc78c807d2486042c07786551eaa08141968f3700a61d52012c00d1e4a012c28980251b32366c024800d1e4a012c28680c7004a06bc0ed800f0a263fa42888ee521b231746d986290f1a42ec44a82fd060e105c49b8567111d012e0068f25004a06bc06381dc809322bc00790131eca003479281af1dca001406381db2072122c44a404588ae003479280450a2602da022cf611eca11647b38457016e00342868f24804b3d847818025008a117403840459e0600f47b18f610d22003c77280050dfa400c0a240259e063d8401e8f63001e3b940028e9f006e01140128690808b3c0c7b0845708c611747b38f65001a3c942858ff68087000451c40258dfa1c0480186770f1e495a006c00d033e00f47b1800f1dca00140128f5f008a010c0248393070e3a7c7b080ed196616c40ea40499eca) (q (ReplayFast.packedGroup 6 0x18a4307814f08ee031c0fe862905f6489c91e91c51a3622fc7068a370135031e0c08009247a1bea052c0a120c60d1c21288b300fa04ac05281730061029600b82bd04d5028603e84a7084a02842268be9021d028603e87a30c52109430786470c82029203ec4a70f4601c40148629084a183c8f481870f8e15748fd86470c820d5c0c289790ae6031a00bc4a70f4601c40148629084a183c00b80d31b9e01f48f4818723f6191c063407d81a6005c03880291b9e1af483190c70c1e034c31487a300521b3c212801700e2373c55386bd014207f47cd81fb099a18840a7905d242e1bec03e83771036038c183814880fb1e8c010807c81a7129c3d180290c52109431f85fd0c8225e419b844d17d2452c087800921460c2418384eb07e61bec0c04017894e1e8c0148629084a183c0a3837b112e005c2fe8337237e2d7c004815b14ea1bea00bc4a7084a051c0a687a3005218a43078cbf0662060c00b80a110ce2fa432380a4802f129c2128147029e053444b801701a60354097853909e9060e8f487c70c8e0d5c4bc8030813716ec04d407d8b762c54611807d147e08d437f82fa8303056c19486d8814b029435d415b9696102a05ac4cb11fd01c6014815b1b9e109403886210c52183c6348355094e361c83181830f7a0fcc05a84d501a206cc0c7831b0301060e1aa906318d21e8c014815b1b9e148c2ca86ba82b71904403410f82b604ba063c52910ee029600d88868053029401482cb0592129c3e39063021e04ba052c02905960b2406384cb0b2e49ac0528ee9006204bc19789b6818f00a406382cb059210940528ee9025e066c6d4402980520b241658a1f06aa0b241658029018e1cc409781a523d100a606382c9014a016402d80550052043c32384a9032a0662063c2c9018e0294253810e814b10942cb80a506ba015c2da410f884a2fa432384cd0052319434086ba818f043c06384a5098a113a063c2c9021e031c05081de818f18042bb82c90306031c63c8917216e085447c40c7821e06b416482cb0062191c0d8812f200e063419380c709ea3aaa0d8c10f059202820d6c18305920b2c08780310c0215dc31483130f7e06b432380a1084a183c097891708a640f479e41ad8592180431484250c1e31e4604891718fd060e2ca810f05960b241a78030821f18042bb810f03050696323821512f1060e25380d501a2109427a84d505ae060a087c0d301a21804165860f1afa1314324898f0b22043c29c812e821f0b2c3008629084a183c0878ad283370b2c6d3922b2095066638d8968831b053c17282d71201061e1a387c6830b056c4528629085a0534843876282b70064015815b234a04ca0add15702660d4438d912112d104de507815b026d060e3d480950fda3e8a0c0c51f0a46083417d855282fb0b4c529812701f905ee1ac83490fee18341bd851f016e10aa0bac29b0b7d05ce1bd80b682db073c18d416b95160c720abccc719921922085c4571326136408541498b760a7a09ec133074646440bc4139874646448ce9263032104de74281651df904c66da85e30dd104a6103833d05a61b7436f86c1129504661f59032822f0e8c3ac82728227415c67040db8ca2240c06d8113090e1314826898e8227045c2498a5481b7036c55e800101b6044c490811903ae2234249898c82331044434891d09262f4a06dc0db02272b9424988d281b7240c08c84c50226146c243800101b6184c8c9859d23da1db43b589370e7e1d3c29881ab03da162206dcaeb0926185c486862f1fb2108c06d41198226000476b89068227146c48184870002046442a8129099a002c4838bdb2326044c2db41299116046628d8903090e00042628411242218bc7ec81138eda1dac39f82cd0a61042e269899881d7143c4c740c5818a248c48d8579162903964618885116203ac04b88d901ca234c089810b11aa0d4c46241139162045c46780eb012e236407280450225045e0758097022e046446a88d90226234a08bc88504aa22c2075c8c301fa12d481c80fc81cb03f407280eb0c5a233a075c0fd01ca1a1c07588d081cb234c09b88d5118e04c408b88cf01fa04e404b813d067204a424390290bea0392094d0170e223f2c094413d822e233c072863f24b104e609b88d5118e04c408b88cf113615d446886e7118a04e419c8db70b2a22c209cc8d307720e7c4654137822e233c08cc8d3080e2314208809702322362098c8c9205e03f208bc131022e2352098c89b01fa231c2b8902f11a2232407e91fd012e04c4338848709fe1cd4389840721f62312098c4d911b104a646c890f119503f646b800111ae236409488d50822025c07e88d2825304a43b9866711b24394469412991b2464c46b40e5910a03944584119919603f446b84d7073e41a44688671221e121c19c87150c5a231a089c1131189045e2bd889a8217042c46a81139b7e232a085c0fd11ae40bc08588cf01fa235c46484d90c5a231c24491ad0e521d5c465410b81fa235c27d88b11196135c1cf869d20d2231c4688f4f23ae13bc73240fd916200048c9876b1f9603f446188cb0b5e214a084c0011dad03f600091930ee6199c872890b0002135c8c9876b1f9645c446a40eb8ae2226a074c4891da50396264898e81c3276c0708e5313e50386070927f01c2443c19c84d908ae121c8d687130e52) (ReplayFast.packedGroup 6 0x183c321814f202a46741d18157000a02d4703414f8046053c84181350bd617cc8d44147826a051c305802305f604142f585f319b20bba0a3c60b0c1a008c10882b3026a19142f585f30c1e051c07e8705188a35c4691830d1a6a0bdc0af814f197204cc6c98ba6828f008c30684070ea104d601181471a620a34306860f0462006c015813502b63114629804905ba348c61d83671881056e01181730002056a0b9c0230c1a182c38280fd02d235c465c815f02aa0c4c16e8ce282b70a343068e071b120b7469188350091051e1b98fea821713246c940e1866a109a035d057004100be14885408007394c3119029095e00bc001858f00d624548f28db723320d64107406b8b1e01ac6db851f028d01ae31180030b1e07cc017908301c22d640a882f7051e3364355806a81c3188c4c3902881ab042c4c98733132100be61780030b1e07cc2ed83eb071a443c2a3853f03ea22b42fb8f850d9640bc5ac8ddc800702b40ad902f02f603940b985fd029a263c2c780d502fa175c137818b005e0f4400185f7205e40a41c990450a3e22b40ad85c701c23ab470b823b02be3b0a0bec1730a3e17dc8148595000602b48178387208a22b40ad817b1c6a2afa0bdd169158d038607089ce82e7388c311838d2051056e2088096829b02b44ab4003980202b481782fb0005051e30f86710706159a096c65b1e4e006c0558026815b353c2ca860d208a214c1f58c89082a101c02b80ad12b504061018d77165903ae08082fe8153457c045406ba212176a027c51f0baa013c03589450152181c16488b3041d02a693e86470c7e147c43583550dce28742148a97025a051a035c04f0a3e1754481808b0eda1b6c10187130c5605f407e85e72276294a027c08b0eda147c38983691c460ce406d804f0fea405c3f8404f81b600043138595009e089428f80a9029a0da4035860d104219a421782e10002089431580fd11ea20d407584b6828f2a4c6ab85588117022c0a380170002464c532414d841a426c07b414982f636da080c0b90201051e00091930c660226315808881170004045408995ba126407e40878112021a031c08900c5001e0448006828302243eb412f81123452090c0890ca9047e044868e823b0224369411581124442080c0892315034e04490cc816f022482d408f81a637fa035c1210a3e01ac7118d9d1cce023c00087a90dce02dc1178c97022a0de4539810105d20c240718657023a38e4072411d83b227b2080c317063221240809058822b08bc28f8e670cbe403205bc51f00d6399c047853f1b3a18fc7118121000218343138ded0ac60de436b85c1172225dc60d8c75138901ae313863700d60d6405b8121041e0d2404787a906b21fdc313860d0a3e01ac05b8121107e102c0bd8cbb0a7a047c08e811502820d5407284b701d638e2035c379011e1ea4313860d0a3e0e0c090883f08160d241ac87f7197605043e1806b06560bbc14e91230376038c20a86d68243023c3d4851f0c1a189c8e3919f1ce6342c1a4863f104204841c1838502821f0c116835f0cf5048604787a9233e39cc1a4860d0a3e342c3fb8f431b3a00043738627016e04843e1408f8dce147c3068627025e053405b808f1b3a467c7398d0b1e860d243f287c30fee04864538952811f147c0a68f4d00063e740a4812f0dce152464b8eb707d6051c1aa838d10b20e9c31d8fa31cee1c0433b8121011e213c4208ec9091a39b2090c14d1f3a15240a483eb0dce051c1d38fa31cee1bf480183590692147c7a68c971d6e02dc704860d0c4e1f0c0908820828f147c7338146829b04bc0a486e707563e8c2af86e70a3e14ac1c38389070218ec75b919f1c46399c7cb8fb51d9239841db8c75105e21244124149825e1b9c28f86270ac640341d58387070218ec711868520322aaa0a0c11d022a3644072412f8282468409741418b32147c2ea86e702923e9c1c68e231cce3e5c7da8ec90c662a4c3b983b10cce3e8c2e583b714ed04867048107023a048408a8f0b1e3e3bbc0d081550281052600180da825f40341c3812e828f189c7a684690ac104be06d8fa682530cf410381290bca179c29a90e10dd1048e5a8866b1661043e2ca829517010356822858f21be3c9c15885da81a710cc66340c7a3a204ca062c1af103902ce10b8ce080bf031402f8123016615b458a40b580022252058c279054e1b542d88ce4814b0fa4115409b814e2a1a046c571193d022604d8089011a026c3098814811b18bc000809a8117036c319408981161db43948089011a202440a8411012e12fc3fc408b81161db4394887d014a1f82045c81501360234045858b01610296044808d10b61304261883d002e212a050c4892359026e3f48e53101d01f60b681d280af0c1c49d4031a3b61e62014c5970169009e8ec8272802f10940148071002e1e8c2538027068e00c41d880090c52412402d862903020b6c4974031802e183c0148071004e18a42128d0c804f45b43e390630c82015c6e786bd094e10945f78146802f01c40148629084a183c0528017004e023c55389330c11005e05280a120c60d1c21288b300fa04ac00b86210c52183c018809b052607e417d863f1ede102a04dc4250142418c2539067002e18840148629240e1e8c050906315061094459834700fa04ac01880a5002e129c03886210052)))) (q (q (ReplayFast.packedGroup 6 0x340028c6f1bd636247108e4301de08fc01c8099076614342cf807b076a0f3c3378ca9226a41fa04ccc6f007200146f5823f04f6357c0ce809907b239441e38fbb1951026663780051bd603bc0a0400d804e0032035cda305710036006806b0c1a17bc2f58099016602c408285671622041e16e8cae820b020400640b180d6003404c80b3072a18342f785eb0162041461b40b38f52001430685ef0bd6182c3078a37016a44cc2b383eb05b208bc17d916b02da038a058c00501623764122810701663332083c60d0bde17ac082cb110ace020206ec54f162902063068080816304ec072815502b202c4002860d0c16183c6678cc3196a2a3c289866d096e425422b836f01af152451b40b1800218342f785eb0be6182c588856705ee2c546e08da281330264006806b000a18341c38c671bc638ac0778245151e19d486580b119aa2c446d580cf84f20a9a058c0051bc600ec122860d0c1628dc2a480b11a0602ce0aa889a816300146f182dd019e36aa04cc00d00d6182c3078487072a039404c8c5b01ae30dc21a8433016a05845ce84931882075c59740998c1a183c08980e502ca058c0ae860d0c16183c6668caf196a00ec000809911da220428680dd19ae15b426e409980021834305860f06f6017c492840516e20cf4586400d800a19143068643001a435c6378deb007603bc04c83fb162236c411c80b0813300341c38e5d18de058c072400d80d619143218c6f072a38c4721803b064202641fd800d1a120b7405940df98120842059c0051bd603bc72185ef0bd6159c6d88239050239a408c875b1b9502660028deb01de18343078b11016636c46708ce5020e19bc7a991351b96026412f8ca8801b00146f580ef1c860554921866d215a0f0c7318509028a115c00640dd800a330c16e80cf1979035e306860f0225016e306860f06520efc1b1402780b60014306860f0c8608443df8aad06c60f3c013406b8c1a351c629806b1c0d033e11c8279102e3392035c0051ba209144ed85c91c1601a403540c7941a0cf44fe406b8c1600044f84069800a2892024c03b007235e2002c8f10009008e34f8a1280331834305860f09ee20c4103869f17a900461d18178801b182c3078010800b182c0028d73018e0032002c00d018e008c00680011abe062c30582fb061a388400286450c1a190c16e815100d236c400c905707f60a1480a8d8918de03b41a640238c1e0034305800505421914306864302fa008c063830d0002022c7108d5f0ee61b0c333804902660fec6eb90bb00d606f4731864b01aa432428a8ebf112501ae15085eb0be6342417b8187019e086c123889a809300046af86450c1e01248e881b5031501260008d5f02fa1834035905702e2052c6d48d891a12061c02440c78002381a011c0df01ba17ac2f980c6801b17ac2f9800d01ba037c0be8023018f0c4c1888c8b05e1008e006860b01ca1914306860f01ae008c1088705018e31141cd813d02f2225465c40c79a6a1914307815f02ae32e40da814b018d035e00680d70c16183445140d78c160394322860f0c86357c0c38d09036a052c8e88133112a0fea006c60b020a183400687050046056c0718169146e035a0b4c37907d644ca006c60b01ca0414322860d0c1e190c006802302b60b0c0b483131c0e35c44fa9057030105a6006816902b70abc0ad4169801a008c30580e5020a0014322860d0bda183c32180e302d20b7c82b875919c249740a8817b112a06120b4c60d0c16362451b8379104a44ca006c1050c1a0844006816905662e9a0c1c0011b1105ce2b38a36826b2c8c58f859d1635003630685ef0bd6182c4249177057e04d40068a3680971c0408f40058096060c00241578c1a183c0af8159195e044c673404b82e6012c18982dd02ae357c0c5cd0901ca061e322864302b2054c6378b3907f5055e02582dd02e60c4c306860b000203940ab802304221c1469a8ce702b2054c6228b391971055e305860d015f0004451404b800a05cc322860d0bde182c30786431c0e1ea4000804b004627d48cd80e5024e055c09980af1049012e306860b0422012a0c2cc3702b232d20c1c5ef23290606670812702ad05f672487ae82f7182c3078d09016a32ba0b9c5eb0be6182c0b9828f051a489a0b9d0bf004644220adc60b1589051e3228de51a71003e307886e800b0014306860b146e003c00280d6826b1834305880c81af182c2dd8c231cd102063058a36801f001430680010b7639a404082191b12035c09a8207001d04d60a385a70b36307206bc0010b7639a430680d7026a303a06bc00104323624124860f0b7639a449582a10c8a190c045876d0e7e1d3c1718dc911e62fc419c815b072e41cc1ea4081800a183c00085bb1cd224ac1508dcb0102035c6128c210c26219206bc60d01ae04d64198c1081af183c495800101161db439f88f302b604d4000858301161db439f85330406372419c874f01ae2a920adcb7b0a422dda09aca03134d020630680810b4e166c60e808b0eda1cfc04689da810318340a38081083e04d20a3c861182d04d630a80010a32022c3b585e9059a3f62040cbf50b422fca002c023000a1ea404087e30fce1f7c2d38e68800b051c1c98005028e04d42f585f30c1617c41c4847b07d2103415d9226829f1c1465c400581be03740a386450c16) (q (ReplayFast.packedGroup 6 0x88c6cf4033806a0034015804701de0074122807b0cea1a8c02c83950c1a183c01985490d6a0dec4ed85c91b1a38cc297837d0b0100d600680591b0600740158e2b0a5e0914306860b008500ae02c802b09e6392c02c802b18ce00146f1800d1b0600e41c08e3b003a2bc42a48032805700741c0802b00ea1ea4002806d00aa016c01a807701da35041d980e71bcd00d60028643001a00d43a0826d003a0e0402c90e901f21834307805b081e0154036802b00ea1ea42f785eb0c16024c01c8051010219cc34b8095013238fc5ec85511aa20e2c06283ff0ac2017a04cc3e9014a170c20c40958c1e48b2049c3810c1e35ec2b48080806b0154036800d003a0e040588077012635ec64180350101024e01c80510cde44d404080bd19390206306860b01ae2bc203bc00d003a0014306860b1bb635b4121803901ae2b3202dc05500da003400e8381005601d43d480050c1a182c30783b5080a0fe41e787ef0162065c02d8ddb1ada090c01c8ab1159a115c5ef856d0045016e058824500b635ec64183d9006a05045788ab104fa09ec2a484591b1a35d43bf8d8480b700e4028866f226a41fc64e8af10a92152c2df8caa80ab01b4006800500aa0ed41df83cf1afe377c0688ca080ab01b4006801d070200ac03a80590f520014306860f00b603e487483c700aa38dc6bf8ddf06c600e4028831f0cda19cc84a86970de239541f5841901c613ec0e881971c4a355202dc06d001a00741c0802b00ea0014305864304e601dc058800500b635fc6ef8ca1048221e48e980bc80b71914306860f0652016c47e808080db003400e8381005601d4322860d0c1e01b46318329078e0efc02d88fd012602068d387f3032901d62f785eb05361584040406d80ea00740028c4f001a31141208059070201b43d48645012a03e4874841901c613ec0e88c410a2a072c0df8c56812b0e0462f800d188a0014627801d0c1a182c61980bd0cfa442c06b8e768127001432182730c1601de38d895280eb0e0462f832500b201b40068c45000a313c015801d076a0f3c619907f0cfa442c3788e7718e615240ba406b988a14bc62d4059870e00ac4288387003a18342f785eb0c16158451b404983ee0962019c081003900ae00e860d0bde17ac3058172803b00340028049003a0e1c1c680471c6231bc6f58d891c86014433690950056115c1b787930a920f7c1f08e630efe39a2015c01d18de00341c68047000a37ac6c480510cda4254024860b0c1e00ac28484b680570e1c721838d1c620c8473183df06da0dac2a484631a123704174806a803b00342f5860b0be200741f383e907fe11ec72e80db0f0a00646c2401d9cba31bc006801d005600ca028c23f00e900ce0028deb1b120e54721823f01de00e403d866d212a39dc2798e50805700746378049001a00141c08deb1b12011c11f80ef00f619b433790ad213e44d41118db100a2372c0198c87005639a42c28e5080a30a646c480051bd6014407c80bd19510146049888310061eac5a98e631a1204dc8c68d2e805700146f5872b1c3e0ed483f8ca8803b31bc024800d000a1914321854900b20e0486b8deb1b12011c11f80ef00f619bc331802b153202ec728801d063e01441fd843506820ed41db8ca901f202ac6408ced0f2a09b2028c60f21c500ae00680590702011c6378d89000a37ac11f80ef00f619d4865866f226a152402486450c86115c21983fb00ee014401540779b1200146f5860d0c16190c1398ca900261c143a883b520fd00ae01580cf1b6100ae2f89249005637a202ccc6f001a001432286431bd636241ca8e43047e03bc01c807708ae10cc55883fb1ca2016402d4077872a00346c485490092006420282ab24921da4035406d98be319c2f5860b0be20f941f483f918c631ac23d80db08b22f02024cc6f009201b42a480050bde17ac03b8387071a159c72191331c6237ac14d8321047e03bc43c866d0cea4254865836d1cee0f7c7288e63012a0ecc0598d5e80ef00346c44049801a362463780491c8600e403680490a9200142f785eb020a37ac7108567226608fc077827b01320a6c03d8077020619b4731909514f239dc728410580920e5203bc1ab02090126036800d18de362472e90d706f600646c48039000a37ac077823f00f619cc34d866f226a3884322864309f61014085804907f610d40b184a30e3601dc05e821f1abe32a40bf8d2e809301242868ed91cc6116c6844049807200146f5823f00923882085cd89007200146f5823f1c421914321843307f6042c60680498092357a085cd89000a37ac306860f0c8609cc654907f151229ea082c3df0281039e00280ef0162376c60684590866330a036c06d0b7600340028c6f1bd636247108e631cd203bc11f803904f606ac1f1814081a308fc423907e8163001407780e7191d01b6006860b0c1e0fa403680d109ea1014085871b0f7501b61f484d1001a001405880471c6231bc6f58d891c4203bc11f827b020a040c2868419076a01ec336866f0b62425437691350cc641fc65486bf1ca20c8c1a0806d090e0e1c72181d50b1a39dc1d281a7034618743a4406d8c8a190c72e843500da0fea082c0051bd631bc0068d89047e03bc71080b1008e357c03d8675219605da059c0051bd605dc710404982ca01da023c04918b6011c62240b18702) (ReplayFast.packedGroup 6 0xff48bc8e8e801f003400286430bb6003c3058e5d0c1a28dc0068e5f000a378c72e85c9000e17bc2f58563192e360c12089da801f0e4c003400d800e1834321800d009a084455681f1153500360038393002200542198457024a003c006860b0c1e225447680070c160e8c54382fa802b003c00380050c1a182c3218d830e0a0e8c1394011800e1914307813d0c86001400e8273001e1834305814e801f001c00880fb013a003c00380050c1a190c08b80530305003e003800f00020e4c72e400f802a166400091930ee6199c00c8487002a001c008809d000a17ac305860f0c8617c4476800f1bca11ec139826d07ea0a5c3c54019890e001c30685eb0c16183c2f88411071211ec44080c106f900562cc84d10046001432180070022027407d81b3002a09b430780191182126454240198032001c008802723223352013c01103660fdc28584f48033001c008809d01f606cc00a84d100321664011c001212d0066002864304da183c4608127150900463078599003213440118001212e004485d40238c8a190c008804100020fea00cc0190023183c0038645002100761d180068033006400385eb0be201041c9838908f600740118e631cba390c22c84328047183c30580b4803b1914306860b0c1e190c66a83fb004615f427b4019800e19141c98514801b001c00683931bfe001c2f5860b0c1e17c44768457011e31dc08883890901003620880070c1a17bc2f5860b0712381c0b980071c0e1ea41c78df5072637fc0028dd1192e0a6c6b884ad048214bc0a3860d0c16183c7234007801a190c00284110bb617cc00c8f33000d006600680050c86176c14d8049000e0a6c2cc84d1000a182c321801d04da00643d48001076605ac56240199b1218343058705212e014a003c039006a00342e380050c16183c00c8387071a001c6f38e2d1cc603bc54782450cea432c0138fbd1d7d009e0028de705b61c1c70e4007800a0e341c38407082210542e3860b0c1e3afc22b8fbd05b6001c6ec8ddb1baa0c841ef81ab06d61be488590a1004e03b40588d411fe230340bf8cc3039a345a013c06105ba00aa003c06101de009c1ef80071c6238843c981ab04f6012a003c3df048a001c70787930f9a2a3a003c3df01de06ac13d8006804f389c72180471c25006600685f10bd600ec23d8033082200d41ca80050c16183c01384f7003235b41228d88806700cc01d800d080e00e401a8061000a18343078e591bc6386471d80ef04f606ac1ef811d0cda0e5472e840f048a0c2c03d80071b5600dc231922d020d00ce2f885eb007611ec307800d0822100420a8039006a00143058643006639745c187eb0bb6390c7318deb05b6208c0778d091abe0f0c27e86ad1cfd00ce01d800d0802105401a80050c861ea42ed8213104600cc6818e591bc6356471d824502b2010c9074033807600342f885eb08f600ca021c3c30cd900ee01a800d000a190c1c085db008600ec14e805119f2435c7168dd91c5606a43d4845b01de09145d38143036e0434690405185fa17ac2f8847f000a190c2ed8599080e1044306860b0c1e014472e8e631a12008c070845b067a2e347e7876e80a3001432185db053a17ac2f8847f0802101c20884150f52208c5d381b7075601446f38cef1bc6350468b8ddf08b613f450d40518be217ac23f8245151e19b485680511a0635643458d2880a3183c208860b09ed00ee2f585f1008611fc0068411006a0014305860f0076375470c8e21048a13da021c00d000a0e0401c80350b8e0b6c0218de71c5a398c70e804781de091413d82a8808700342e38035082a104400286430bb6010c1c084010076383c6ea8d491c4203bc1228a8f035e3fc43d4867503c2074c8658275055900ee00685c7006a10440028047007601446f18e5d048a03ca028c00d0822182c3078442808f0e04305860f088638aa021c381000a03b402190d71bb238ac3d4824502ca084c9068e0f1c9e19d2021c0050e32378c72e82450f522a3c10986751c9e3862020c60f026500e601a800d0b8e001432180391ba2380c02180471a8a105420880511bfe13f402a83811bea176c70380410f52091433a8213219641dc6f840559bfe380c2f585f11bee11ec22c8b3480a310540028dd100c2171c32183870bb6381c6fb87a9048a0f7c10980871be1011e0068039008606bc081841103c1010e2088005063a040c18b81bb0c8a183c32181dd1b2601a42ed40398bd617c4021803908fd010e0068033001a182c3078ebf1bfd00d600685eb0be200d40218c6708fe00ca021c00d0c16183c75f803500730e1c7de403598d60014627800d0c16183c321803518ce3afc22b847118be019c1ef841508020e342ed8c6f18b61ea43c982130e02315c13d81ab023e03c46208e9d035e2064100829b000203746244035800a0034305860f0c8600cc22b8433186e04448e78ce104e6104443840338c16183c20888ec805700140d5812f022a09ec6ca401d800a183432181ef01bd0036002800d003a016401583950066313c6338c4500d6090401a403380b200740158395001a00140198de31ada3764121852f006b1834305860f146e28e4502837b19f900ce02c801d00560e5400680470c1a182c30780ef048a01ec336909f006a00cc51b854906f613dc2028001147227d44fe833d1af2))) (q (ReplayFast.packedGroup 6 0x44f990e513dd0016000808b0eda1cfc00f800500721c6a002c08b0eda000401680210852006c2668043000a3184092804104d201ca002c0210c0e080c2ff85f9003e0014000800b005e18ac01b8ac1073e0bec7d14043804217fc63c802c80830084016842501b6133404587750dea1db4394873f0002002c20d8d770a6e0ce46308125237200dc55b8b4509a6008a010c0410042081c4e440418002022c3b6873f0a6e0ce40168d77004231846e289748043022c3b6873f000200b400f8021040614dc19c80411ee6049463040418002022c3b6873f003e008401cc2031aee2592017c039005d00ee0048f4e805f007c559402d803e00b401d802f156500ee016808b0eda1c4c39f8001007204c416885cc8073007c010801f0002022c3b6873f04061fea01bc01f004100b604587730cce0004016803595b22b748728ad6805b0004045876d0e7e00d4101802d003e00dc2e6800101161db439f8d77165100de016800101161db439f8101006b006c00f871b005a1644315803500520bec20583a3124e40541394035803e00b401a8613000214ac55a80d9005e02fc28d8b28806b2ad4595802f81161db4000811a805b007c0108411005a2b54045876d0406000439f8d7717661ee4007402d8406007c000808b0eda49e419e873f1aee318409388e4803f006c01a808b0eda133c05380010b2e007c0178c61024a32b40c9802d002900be045876d0e9e000400d80350e7e007c3098889005d007e045876d003600d431580fd003e1d3c39f800115ba0224093843911122c7201ac08b0eda000401a8c61040e24c201ac01f080e022c3b986670002224c85d90e5130100be10389d88037297c000808b0eda1cfc7d88d76801300bc31f801b04e60e8c017863f003609b43d6827301461e64274840b0742136c032827922ce079c004825b0636450c3c880b70d8e0dc2004c30f1f6e002412583af237e452442b83d7016d006e31f802f214600dc2da8035003643e201bc013014e0e8c06183a3006e194c2fa85ff06fe00e4829905d06020c0c0a9840b20ca0c3402e84848073002c8368078806b190431f85b520f20642017c02f073a190404e831b07460322017c40b005e002401a86410626098c0418190806b44c4320801f014e2f746d6402f8c820c3c064830d05b20b6c12d80a704be13a426d807f2156139c3c891431cea194c01785c72262034c1ed85ac805f07ac03f86d707ae1b32009c01304aa13244c780ad0b2a1ec40178e7301ee290c087402f8026359406584c9131e075c92e83a304c600ba009c013074610fc5434013802645e46b2841307fe015a017d12922f21ec40eb837f146213a43c8802f1cea30c478284ab1d7e197a009c7b1055e0adc00985f50bfa24b401a83870cbe158201bd1bf173100d66b28c31152a13b427c4013855e0ad46b281d70992005413381910026029461840138992075c00a82670322002c0b38a871156099415b87b10026121c25584b1125200840728b0d0c7a00dc5148035143100de4fa89ff2056280201ac20300422c3410380c68067135c005403181161dcc333800121ca2c3a015c1210df1001e27f85cb0ba20f8c13e8006800b00143674029800a39ea013c96b2272258a011c4bd22a2140200fc023149e008c202835109961e8c488802700521134609802b0272002c10884ef003e039438287851d2e3d240ae81651dfe3b64790401f8002025c072801f093647ac575402b8422254c7fc84ef01aa036c7a440299222008c20284870016025c53191eb14c9009e1ad800508120fe43d980570b26008c2658a9324a21922011c0050046009c1c984b305f6102c8288956804f0d446098027005221fa013c06f1499008e2658351004e008c22640278726121c01385971222101c20287a30056029c44880330f0a2414000904f054200c2019c4ef0ca615da015c4cb06a2165c935840907f2015c45e92510aed009e20289110996165c1a8926b0f46151412a834b2086121c4b4808b0eea1bd404b80d509fd008e2ff8576803b005c06d4019824e10e43c14015800a1922003c4ff0a0a001c0cf80b68027001426481d70b2e026c82880a71b5223fc83c82150b69003e8f5800b801640bc00791ff0015003e005800f1ca62372007caf9001e2844009800a801f002c00780139ca62cca007caf90016003c59d80131e6a2ad2009c4910c361c7c64c803d024e1c4c09f8c910e6a0a242808a7d00230bfc0e280b900c5003e729800a801b03a487d400b95722bdc57c800d011600043b6873f001602a400789db040e35dc5f9400f880e0034005851915ee000457c861310c60082005c00f15ee0034045876d0e7e00044ae80110042080c6bb8bf317da2db4005811b172500460088af7001a022c3b6874f0e7e000457c861312ba2224579401195ee0044006400f801e26e457b800d15f22574511808b0eda1cfc0008d77008a1982008c08b0eda1cfc00091e11aee2a42007caf7001a022c3b6873f17622bca006caef14ae2bdc57c800123261dcc333800d21ca2bca006c0ad15e9001e0e28504800b001c322860f027a0044007800d000e0014322860d0c16190c1c485db226628dc7218d0902de0fea008c00f001a001c00286450c1a182c30786430bb604f407f83890eb2045c8998013146e381c1fd8d8905b6) (q (ReplayFast.packedGroup 6 0x1424390170e221c4c39380130096007c87a8034802746b47e18055073e008a003c00f002e013400e800900320cf4003804b091246b4389906b00850026001806100b600c402c85f5001200a40164009809e000e00780030032000402b8041004a049c005801320621c4c0078019002a005c02380a10099000e0078019007a00240138571040e318428c808d0e7a1d0c3a286eb0dc20b4c2f3843d06760cfc01c87810e8e1864001864d0aaa00bc015841d192900be16384210bd1009e004808d0012009c2468571040e318428c87430e8a1bac37082d30bce1784163843d06760cfc0158062804f081c013808c80571e043a380030c9a15542ab83df00ce0874015836a804f1d0c3a286eb0dc21df2004c89b024e015c0048003002e0054007800900ca00ba000c0010021006e2e3801181ca003c00881270031004e24380588023004c00d800f004e00640198017009a019430d84d9192216942d18ca300760674008402780be003c00c802f004e00cc02e8037008e04a42bd804b008a00d201bc033004e017412a804b006a00dc00b804c8067005c0078019009a015c2468015003e357438987350f36002a001c5a70066169c2d0805700360054000800f002e101c02c8019009a121c01f800319321c5c360808d00a1000e00080190c32010402185190ae243c41678002807f011c01f804b0a3215c40484065809a329c00c40038a32013401f8019083a1d9c8d6400180060002003c0070245018e0038ac680c347f4000405f800e29aa02ec00712dd016e25a800080b340a400040578c46000202ac0071655014e0038b4280a3001c5a6404f800e25ca026c007156d012e0038b248093001c5934047800e2d02021c00711b5010600388e0807f001c46f4039800e238a01ac007168900ce00389ee8063001c5aa402f800e27a2016c00714dd009e0038b46804b001c5a84023800e2d6a010c00716ad007e0038b48803b001c55e401b800e2b0a00cc0071569005e8178000802b44540004013a3fe0002007cf35000100264f980079ca60002002c6710003009400080310045000600a800101ca005c04b801f003a00bc01c40018042000401e80188003001c01685c7004a008c0098019012e0074000801f005e329a000c023005a171c00e8019001200040578129003601140024009801e00940098097001200b401a80270b4215d430c80330eb9005e00b8621004500f609380e48063004c010402d806200b201dc48d007900e62488738806f12ec00540358b2a0522018c025002b008c203885300620adc2c884011f0a30f400a846d01e90056004801502da062440e8d808063164420a88530b72353c20080e3056e101c184807d025900060008b0c805f000409a402d80022c7a013c001162900960008ac4804700045314021800225a200fc00115d100760008b2280370004568401980022b6a007c0011021001e00089dc800b2c6c000c00f00320014000804f00e2022c3b58fcb012e002c53288fb1cd5000600280190042007c0008085015a1f62000c00b000a0064010801b001e022c3b68097099a1dd437a876b1f961ca40008007004e3144016820b003a009417c84650846033426981c306ca008c1cb872f0256095c1b085de805b29947358aa914bd009e00580050032003c045876d012e1ca40038167239200960138071004a2972013cae315ce35a45754021928a022c3b58fcb0032003c002807101aa009c4b24019803225ac04587730cce008400c800112ce43944b24019800a008401780310116294c00c820301ee1dcc33386e700590066045876d00320392018c08b0ee6199c3b6825501ee080c0188001003200d2018c62b01f900be00787b8805b00045bc4021800a007c056800f128a02b43a5800b012e297c5298a6521a6294200fc021001e00140168a4f04aa2b1c5598097158200bc00f8ab4805f45f4042402d804200140a68a4e80432b0c04587730cce000456390e51581003e010800f12d6003c0098ac680432994007c00f128a0014208800f0b2a0084199800123261db4005874f12ce2594290859d10d20a8407a82491fb62562010c957001f001401080f7001e004c2ca84111016032c264802d074602740bc402d800a003c315801305f61324205898e801f00b400740218042001412a802d8002001c01681d710d2297a016c00123261dac7e5802d22e229c2016c02d0016138426f8a710a421f6c15282a301d500b600091930ed63f2c309864f14e10086002841104aa2982007c41114c10016010802d001e00bc00289a0805f003c002802f0212268a017c411001e00144cd800f005e00048c987750dea00140198e8305fa00dc4be801701b600c201bc2fd000a1254018c50312e100be007802f0002464c3b58fcb001639ac2ce8005134500be00780051335003e0028b09001e00140188b0a805b0014587400f800a2af4002800f0026296a007c021001e001401d809700160b548f58b0e8043001452d401b81ee316404f400f800a2af2003c00513aa24c400d8007001e12544e6400f8036003c4ef4007803613ec01f80011136227c31987730eea199c37a87c50f82021400389da803f434c005401b8036007c2088938803f276c00d808b0ee6199c000879d1285006e04b801b002626ba00dc0970822276c04587730cce) (ReplayFast.packedGroup 1 0x2000c20380108007006c0078017009a007400480190006002c00380050092014c0068020800b003c00b804d0032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38059 : (runProg 6 (evenMask 217) (s38059,get4 s38059 0) p38059).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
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
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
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
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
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
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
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
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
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
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h64 h76 h84 h90 h91 h93 h100 h104 h109 h116 h117 h127 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u29 := (R u62 (R u30 (R u26 Z1507 26) 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have good : Claims4 f s38059 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4403 u29 29) u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z859,(R (R Z5149 u84 84) u109 109),Z859,Z859⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z5842 u127 127),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u121 Z2960 121),(R Z6556 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u100 Z180 100),(R (R (R Z4733 u14 14) u76 76) u84 84),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u7 Z1143 7),(R Z5274 u22 22),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2239,Z6044,Z2239,Z2239⟩,⟨Z3378,Z6760,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4872 u76 76) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1577 u29 29) u32 32),(R (R Z5569 u29 29) u93 93),(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6212,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3651,(R Z7213 u116 116),Z3651,Z3651⟩⟩,⟨⟨Z682,(R (R Z5017 u14 14) u117 117),Z682,Z682⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5753 u109 109),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R Z2690 u36 36),Z6380,(R Z2690 u36 36),(R Z2690 u36 36)⟩,⟨Z3882,(R Z7648 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4446 u32 32),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z938 u27 27),(R (R Z5167 u84 84) u109 109),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u57 Z2093 57),(R Z5863 u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3047 121),(R Z6594 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z287,(R (R (R Z4760 u76 76) u84 84) u109 109),Z287,Z287⟩,⟨Z1182,(R (R Z5302 u22 22) u127 127),Z1182,Z1182⟩,⟨(R Z2267 u36 36),Z6078,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3430,Z6814,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4893 u76 76) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1663 1),(R (R (R Z5585 u29 29) u93 93) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2541 121),Z6262,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3725,Z7408,Z3725,Z3725⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5043 u14 14) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1885,Z5774,Z1885,Z1885⟩,⟨Z2830,Z6420,Z2830,Z2830⟩,⟨(R Z4042 u76 76),(R Z7755 u28 28),(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4584,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z983,(R Z5185 u84 84),Z983,Z983⟩,⟨Z2163,Z5970,Z2163,Z2163⟩,⟨(R u126 Z3198 126),Z6644,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4783 u22 22) u76 76) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1232,(R (R (R (R Z5517 u29 29) u32 32) u93 93) u117 117),Z1232,Z1232⟩,⟨(R (R Z2320 u46 46) u61 61),Z6124,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3505,(R Z6879 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4918 u14 14) u84 84),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R Z1734 u36 36),(R Z5632 u32 32),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2608 u116 116),Z6306,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3780,Z7518,Z3780,Z3780⟩⟩,⟨⟨Z754,(R (R (R Z5069 u22 22) u84 84) u117 117),Z754,Z754⟩,⟨(R u104 Z1952 104),(R Z5794 u109 109),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6464,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨(R (R (R Z4133 u29 29) u84 84) u93 93),(R Z7852 u116 116),(R (R (R Z4133 u29 29) u84 84) u93 93),(R (R (R Z4133 u29 29) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4646 u109 109) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1112,(R (R (R Z5232 u22 22) u29 29) u93 93),Z1112,Z1112⟩,⟨Z2204,Z6004,Z2204,Z2204⟩,⟨Z3326,Z6700,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4832 u32 32) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 Z1377 91),(R (R Z5552 u29 29) u93 93),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2417,Z6172,Z2417,Z2417⟩,⟨Z3570,Z7091,Z3570,Z3570⟩⟩,⟨⟨Z559,(R (R (R Z4973 u14 14) u29 29) u93 93),Z559,Z559⟩,⟨Z1758,(R Z5709 u109 109),Z1758,Z1758⟩,⟨(R Z2660 u116 116),(R Z6344 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3829,(R Z7590 u28 28),Z3829,Z3829⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z5116 u32 32) u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u7 Z1996 7),(R Z5815 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2941 57),Z6512,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4239 u22 22) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4411 u29 29) u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z887 u22 22),(R (R Z5153 u84 84) u117 117),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u104 (R u100 Z2069 100) 104),Z5850,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨(R u121 Z2964 121),(R (R Z6564 u28 28) u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4742 u14 14) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5279 u22 22),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2243,Z6052,Z2243,Z2243⟩,⟨Z3385,Z6789,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4876 u76 76) u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1585 91),(R (R (R Z5573 u29 29) u93 93) u117 117),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u104 Z2485 104),(R Z6226 u116 116),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3668,(R Z7254 u28 28),Z3668,Z3668⟩⟩,⟨⟨Z693,(R (R Z5021 u14 14) u109 109),Z693,Z693⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5757 u117 117),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6394 u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3967,(R (R Z7695 u28 28) u116 116),Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4466 u32 32) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z943 u27 27),(R Z5172 u84 84),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u121 Z2119 121),(R Z5867 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 (R u91 Z3060 91) 121),Z6608,(R u121 (R u91 Z3060 91) 121),(R u121 (R u91 Z3060 91) 121)⟩⟩,⟨⟨Z294,(R (R (R Z4764 u76 76) u84 84) u117 117),Z294,Z294⟩,⟨(R Z1205 u22 22),(R (R Z5307 u22 22) u117 117),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2271,(R Z6094 u116 116),Z2271,Z2271⟩,⟨Z3446,(R Z6829 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R Z462 u14 14),(R (R (R Z4900 u76 76) u117 117) u127 127),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u65 Z1692 65),(R (R Z5604 u32 32) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2556 u117 117),Z6278,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3735,(R Z7449 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5050 u14 14) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1897,(R Z5779 u117 117),Z1897,Z1897⟩,⟨Z2837,Z6428,Z2837,Z2837⟩,⟨(R (R Z4056 u14 14) u22 22),(R Z7765 u28 28),(R (R Z4056 u14 14) u22 22),(R (R Z4056 u14 14) u22 22)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4603,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,(R (R (R Z5189 u84 84) u117 117) u127 127),Z1023,Z1023⟩,⟨Z2177,Z5978,Z2177,Z2177⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6652,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4817 u29 29) u76 76) u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5532 u29 29) u93 93),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u126 Z2390 126),(R Z6132 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3521,(R (R Z6999 u28 28) u116 116),Z3521,Z3521⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z4926 u14 14) u22 22),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u100 Z1741 100),(R (R Z5637 u32 32) u127 127),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2613,Z6314,Z2613,Z2613⟩,⟨Z3789,Z7561,Z3789,Z3789⟩⟩,⟨⟨(R Z780 u14 14),(R (R (R (R Z5102 u29 29) u32 32) u84 84) u93 93),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1959,(R Z5798 u117 117),Z1959,Z1959⟩,⟨Z2885,Z6484,Z2885,Z2885⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4662,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1121,(R (R (R Z5239 u22 22) u32 32) u109 109),Z1121,Z1121⟩,⟨Z2214,Z6016,Z2214,Z2214⟩,⟨Z3337,(R Z6710 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4858 u76 76) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u91 Z1384 91),(R (R Z5557 u29 29) u93 93),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2427,Z6180,Z2427,Z2427⟩,⟨Z3611,Z7114,Z3611,Z3611⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R (R Z4977 u14 14) u29 29) u93 93),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1782,Z5718,Z1782,Z1782⟩,⟨(R Z2664 u116 116),Z6352,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3854,(R (R Z7595 u28 28) u116 116),Z3854,Z3854⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5120 u32 32) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5825 u109 109),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6524,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R (R Z4371 u29 29) u32 32) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4416 u29 29) u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5157 u84 84) u109 109),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z5854,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨Z3018,Z6572,Z3018,Z3018⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4747 u14 14) u76 76) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5288 u22 22) u109 109) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2249,Z6060,Z2249,Z2249⟩,⟨Z3413,Z6795,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z415 65),(R Z4884 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1640,(R (R (R Z5577 u29 29) u93 93) u117 117),Z1640,Z1640⟩,⟨(R u104 Z2495 104),Z6240,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3707,Z7287,Z3707,Z3707⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z5028 u14 14) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u100 Z1859 100),(R Z5761 u109 109),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u126 Z2813 126),Z6402,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R (R Z3979 u76 76) u84 84),(R (R Z7739 u28 28) u116 116),(R (R Z3979 u76 76) u84 84),(R (R Z3979 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4554,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z966 u84 84),(R (R Z5177 u84 84) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2136,(R Z5872 u127 127),Z2136,Z2136⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6622 u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R (R Z4770 u22 22) u29 29) u76 76) u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1212,(R (R Z5311 u22 22) u127 127),Z1212,Z1212⟩,⟨(R u100 Z2279 100),Z6104,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3471,(R Z6841 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R (R Z4907 u14 14) u29 29) u84 84) u93 93),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u65 Z1700 65),(R (R Z5616 u32 32) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6288 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3754,(R Z7484 u116 116),Z3754,Z3754⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5060 u22 22) u32 32) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5783 u117 117),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2842,(R Z6442 u116 116),Z2842,Z2842⟩,⟨(R (R Z4070 u14 14) u32 32),Z7822,(R (R Z4070 u14 14) u32 32),(R (R Z4070 u14 14) u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4618 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1049 u29 29),(R (R (R Z5224 u22 22) u29 29) u93 93),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2186,Z5988,Z2186,Z2186⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6666 u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4821 u29 29) u76 76) u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R (R Z5540 u29 29) u93 93),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨Z2401,Z6144,Z2401,Z2401⟩,⟨Z3545,Z7049,Z3545,Z3545⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4931 u14 14) u22 22),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u100 Z1749 100),(R (R Z5642 u32 32) u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2625,Z6322,Z2625,Z2625⟩,⟨Z3805,(R Z7568 u28 28),Z3805,Z3805⟩⟩,⟨⟨Z788,(R (R (R (R Z5107 u29 29) u84 84) u93 93) u109 109),Z788,Z788⟩,⟨(R u104 Z1965 104),Z5802,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),(R Z6494 u28 28),(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩,(R Z4171 u84 84)⟩⟩,⟨⟨⟨Z141,(R Z4694 u117 117),Z141,Z141⟩,⟨(R Z1127 u94 94),(R (R (R Z5243 u22 22) u32 32) u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2224,(R Z6024 u116 116),Z2224,Z2224⟩,⟨Z3353,Z6735,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z342 7),(R Z4863 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u91 Z1390 91),(R (R (R Z5561 u29 29) u93 93) u109 109),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2449 u109 109),Z6192,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3633,Z7159,Z3633,Z3633⟩⟩,⟨⟨Z626,(R (R Z4985 u14 14) u32 32),Z626,Z626⟩,⟨(R Z1790 u36 36),Z5738,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2670,(R Z6362 u28 28),Z2670,Z2670⟩,⟨Z3861,(R Z7621 u116 116),Z3861,Z3861⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5125 u32 32) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2019 71),(R (R Z5831 u109 109) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2952 121),(R Z6534 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4384 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4426 u32 32),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5163 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u104 Z2080 104),(R (R Z5859 u117 117) u127 127),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u57 Z3029 57),Z6586,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R (R (R Z4751 u22 22) u76 76) u84 84),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u71 Z1172 71),(R Z5296 u22 22),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2258,Z6068,Z2258,Z2258⟩,⟨Z3424,(R Z6804 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4888 u76 76) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R (R Z5581 u29 29) u93 93) u117 117),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u57 Z2509 57),Z6252,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3713,(R Z7322 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5035 u14 14) u109 109) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1873,Z5769,Z1873,Z1873⟩,⟨Z2825,(R Z6410 u28 28),Z2825,Z2825⟩,⟨(R (R Z3998 u32 32) u76 76),(R Z7750 u28 28),(R (R Z3998 u32 32) u76 76),(R (R Z3998 u32 32) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4566,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z976,(R Z5181 u84 84),Z976,Z976⟩,⟨(R (R Z2159 u46 46) u58 58),Z5960,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R Z3120 u128 128),Z6632,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4777 u22 22) u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1224,(R (R (R (R Z5513 u29 29) u32 32) u93 93) u109 109),Z1224,Z1224⟩,⟨Z2310,Z6114,Z2310,Z2310⟩,⟨Z3498,(R Z6847 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4914 u14 14) u84 84),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1712,(R (R Z5621 u32 32) u117 117),Z1712,Z1712⟩,⟨Z2592,Z6298,Z2592,Z2592⟩,⟨Z3762,Z7497,Z3762,Z3762⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5065 u22 22) u84 84) u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5789 u109 109),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z2858,Z6452,Z2858,Z2858⟩,⟨(R Z4104 u14 14),(R Z7832 u116 116),(R Z4104 u14 14),(R Z4104 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4633 u109 109) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R (R Z5228 u22 22) u29 29) u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2194,Z5996,Z2194,Z2194⟩,⟨Z3322,Z6690,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R (R Z4825 u29 29) u76 76) u93 93) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u91 Z1372 91),(R (R Z5548 u29 29) u93 93),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2407,Z6160,Z2407,Z2407⟩,⟨Z3550,(R Z7072 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z551,(R (R (R Z4968 u14 14) u29 29) u93 93),Z551,Z551⟩,⟨(R u100 Z1754 100),(R (R Z5647 u32 32) u117 117),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2652,Z6334,Z2652,Z2652⟩,⟨Z3824,Z7585,Z3824,Z3824⟩⟩,⟨⟨Z804,(R (R (R (R Z5111 u29 29) u84 84) u93 93) u117 117),Z804,Z804⟩,⟨(R u7 Z1990 7),Z5809,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u104 Z2920 104),Z6502,(R u104 Z2920 104),(R u104 Z2920 104)⟩,(R (R (R Z4200 u22 22) u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4707 u127 127),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u7 Z1135 7),(R Z5266 u22 22),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2235,Z6036,Z2235,Z2235⟩,⟨Z3372,Z6744,Z3372,Z3372⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4867 u76 76) u127 127),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u91 Z1427 91),(R (R (R (R Z5565 u29 29) u93 93) u109 109) u127 127),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6202,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3644,Z7198,Z3644,Z3644⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z5011 u14 14) u127 127),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u100 Z1797 100),Z5745,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2677,Z6370,Z2677,Z2677⟩,⟨Z3868,Z7629,Z3868,Z3868⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5144 u84 84) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 (R u100 Z2057 100) 104),(R (R Z5837 u109 109) u127 127),(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨(R u121 Z2956 121),(R Z6544 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R (R Z4391 u29 29) u93 93) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4405 u29 29) u93 93) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z864,(R Z5150 u84 84),Z864,Z864⟩,⟨(R u104 Z2064 104),Z5844,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u121 Z2961 121),(R Z6558 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4734 u14 14) u22 22) u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1145 7),(R Z5275 u22 22),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2240,Z6046,Z2240,Z2240⟩,⟨Z3380,Z6761,Z3380,Z3380⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4873 u76 76),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R (R Z1578 u27 27) u32 32),(R (R Z5570 u29 29) u93 93),(R (R Z1578 u27 27) u32 32),(R (R Z1578 u27 27) u32 32)⟩,⟨(R (R Z2479 u40 40) u64 64),Z6218,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3661,(R Z7217 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z683,(R Z5018 u14 14),Z683,Z683⟩,⟨(R u100 Z1846 100),Z5754,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2732,Z6386,Z2732,Z2732⟩,⟨Z3883,(R (R Z7650 u28 28) u116 116),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4450 u32 32),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z940,(R (R (R Z5168 u84 84) u109 109) u117 117),Z940,Z940⟩,⟨(R u57 Z2095 57),(R Z5864 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z6596 u116 116),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z290,(R (R Z4761 u76 76) u84 84),Z290,Z290⟩,⟨Z1189,(R (R Z5303 u22 22) u117 117),Z1189,Z1189⟩,⟨(R Z2268 u36 36),Z6080,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3441,Z6815,Z3441,Z3441⟩⟩,⟨⟨Z436,(R Z4895 u76 76),Z436,Z436⟩,⟨(R u1 Z1666 1),(R (R (R Z5586 u29 29) u93 93) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2542 121),Z6264,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3729,(R Z7409 u116 116),Z3729,Z3729⟩⟩,⟨⟨(R u7 Z719 7),(R Z5044 u14 14),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1888,Z5776,Z1888,Z1888⟩,⟨Z2833,Z6422,Z2833,Z2833⟩,⟨(R Z4044 u76 76),(R (R Z7757 u28 28) u116 116),(R Z4044 u76 76),(R Z4044 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4590 u109 109),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z986,(R (R Z5186 u84 84) u127 127),Z986,Z986⟩,⟨Z2166,Z5972,Z2166,Z2166⟩,⟨(R u126 Z3204 126),(R Z6646 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R (R Z4813 u29 29) u32 32) u76 76) u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1233 u84 84),(R (R (R Z5518 u29 29) u32 32) u93 93),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R Z2321 u61 61),Z6126,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3512,(R Z6881 u116 116),Z3512,Z3512⟩⟩,⟨⟨Z515,(R (R (R Z4920 u14 14) u84 84) u127 127),Z515,Z515⟩,⟨(R Z1735 u36 36),(R Z5633 u32 32),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2610 u116 116),Z6308,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3782,(R Z7520 u116 116),Z3782,Z3782⟩⟩,⟨⟨Z758,(R (R Z5070 u22 22) u84 84),Z758,Z758⟩,⟨(R u104 Z1953 104),(R (R Z5795 u109 109) u127 127),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R Z2876 u127 127),Z6468,(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R (R (R Z4134 u29 29) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4650,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1114,(R (R (R Z5233 u22 22) u29 29) u93 93),Z1114,Z1114⟩,⟨Z2207,Z6006,Z2207,Z2207⟩,⟨Z3327,(R Z6702 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4837 u32 32) u76 76) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u91 Z1378 91),(R (R Z5554 u29 29) u93 93),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2418,Z6174,Z2418,Z2418⟩,⟨Z3608,Z7096,Z3608,Z3608⟩⟩,⟨⟨Z561,(R (R (R Z4974 u14 14) u29 29) u93 93),Z561,Z561⟩,⟨Z1763,Z5710,Z1763,Z1763⟩,⟨(R Z2661 u116 116),Z6346,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3830,(R Z7591 u28 28),Z3830,Z3830⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z5117 u32 32) u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u7 Z1997 7),(R Z5816 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2945 57),Z6518,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4240 u22 22) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4412 u29 29) u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z897,(R Z5154 u84 84),Z897,Z897⟩,⟨(R u104 Z2070 104),(R Z5851 u127 127),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6566 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4744 u14 14) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5280 u22 22),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2245,Z6054,Z2245,Z2245⟩,⟨Z3386,Z6790,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4880 u76 76) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5574 u29 29) u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2487,(R Z6228 u116 116),Z2487,Z2487⟩,⟨Z3671,(R (R Z7255 u28 28) u116 116),Z3671,Z3671⟩⟩,⟨⟨Z696,(R Z5022 u14 14),Z696,Z696⟩,⟨(R u100 Z1853 100),Z5758,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6396 u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R (R Z3974 u14 14) u76 76),Z7727,(R (R Z3974 u14 14) u76 76),(R (R Z3974 u14 14) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4467 u32 32) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z954 91),(R Z5173 u84 84),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u121 Z2123 121),(R Z5868 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3071,Z6614,Z3071,Z3071⟩⟩,⟨⟨Z295,(R (R Z4765 u76 76) u84 84),Z295,Z295⟩,⟨(R (R Z1206 u22 22) u32 32),(R (R Z5308 u22 22) u117 117),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨(R u100 Z2273 100),Z6098,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3447,Z6835,Z3447,Z3447⟩⟩,⟨⟨Z473,(R Z4901 u76 76),Z473,Z473⟩,⟨(R u65 Z1694 65),(R (R Z5607 u32 32) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2560,Z6280,Z2560,Z2560⟩,⟨Z3737,(R Z7450 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5051 u14 14) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1919 u109 109),Z5780,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2838,Z6434,Z2838,Z2838⟩,⟨(R (R (R Z4066 u14 14) u29 29) u93 93),(R (R Z7766 u28 28) u116 116),(R (R (R Z4066 u14 14) u29 29) u93 93),(R (R (R Z4066 u14 14) u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4607 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1044 u22 22) u29 29),(R Z5190 u84 84),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2180,Z5980,Z2180,Z2180⟩,⟨Z3231,Z6658,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R (R Z4818 u29 29) u76 76) u93 93) u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z5534 u29 29) u93 93) u109 109),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u126 Z2391 126),Z6136,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3522,(R Z7032 u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u91 Z531 91),(R (R Z4927 u14 14) u22 22),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1743,(R Z5638 u32 32),Z1743,Z1743⟩,⟨Z2619,Z6316,Z2619,Z2619⟩,⟨Z3799,(R Z7562 u116 116),Z3799,Z3799⟩⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R (R (R Z5104 u29 29) u84 84) u93 93),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨Z1960,Z5799,Z1960,Z1960⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),(R Z6486 u116 116),(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩,(R Z4152 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4666,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1123 u94 94),(R (R Z5240 u22 22) u32 32),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2219,Z6018,Z2219,Z2219⟩,⟨Z3341,(R Z6712 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z337 7),(R Z4859 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u91 Z1386 91),(R (R (R Z5558 u29 29) u93 93) u127 127),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2432,Z6184,Z2432,Z2432⟩,⟨Z3613,(R Z7126 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R Z621 u14 14),(R (R (R (R Z4978 u14 14) u29 29) u93 93) u127 127),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1787 u36 36),Z5723,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2665,Z6354,Z2665,Z2665⟩,⟨Z3858,(R Z7596 u28 28),Z3858,Z3858⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5121 u32 32) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5826 u109 109),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z2949 121),(R Z6526 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R (R Z4372 u29 29) u32 32) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4418 u29 29) u93 93) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z913 u84 84),(R Z5158 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z5855,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u57 Z3019 57),Z6574,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4748 u14 14) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z5290 u22 22) u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2252,(R Z6062 u28 28),Z2252,Z2252⟩,⟨Z3415,(R Z6796 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4885 u76 76) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1649,(R (R Z5578 u29 29) u93 93),Z1649,Z1649⟩,⟨(R u104 Z2498 104),Z6244,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3708,(R Z7288 u116 116),Z3708,Z3708⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z5029 u14 14) u109 109),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u104 (R u100 Z1862 100) 104),(R (R Z5764 u109 109) u117 117),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u126 Z2815 126),Z6404,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R (R Z3980 u76 76) u84 84),(R Z7744 u28 28),(R (R Z3980 u76 76) u84 84),(R (R Z3980 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨Z35,Z4556,Z35,Z35⟩,⟨Z971,(R Z5178 u84 84),Z971,Z971⟩,⟨Z2140,Z5954,Z2140,Z2140⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6626,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4773 u22 22) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1217,(R (R (R Z5510 u29 29) u32 32) u93 93),Z1217,Z1217⟩,⟨(R u100 Z2282 100),Z6108,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3472,(R Z6844 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4911 u14 14) u84 84),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u65 Z1703 65),(R (R Z5617 u32 32) u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6292,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3756,(R Z7486 u116 116),Z3756,Z3756⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5062 u22 22) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5785 u117 117) u127 127),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2848,(R Z6444 u116 116),Z2848,Z2848⟩,⟨(R (R Z4072 u14 14) u32 32),Z7829,(R (R Z4072 u14 14) u32 32),(R (R Z4072 u14 14) u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4622 u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1072 u117 117),(R (R (R Z5225 u22 22) u29 29) u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2187,(R Z5990 u28 28),Z2187,Z2187⟩,⟨Z3318,(R Z6668 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R (R Z4822 u29 29) u76 76) u93 93) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5542 u29 29) u93 93),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2402,Z6148,Z2402,Z2402⟩,⟨Z3546,Z7050,Z3546,Z3546⟩⟩,⟨⟨Z547,(R (R Z4935 u14 14) u22 22),Z547,Z547⟩,⟨(R u100 Z1750 100),(R (R Z5643 u32 32) u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2632,Z6324,Z2632,Z2632⟩,⟨Z3806,Z7577,Z3806,Z3806⟩⟩,⟨⟨Z798,(R (R (R Z5108 u29 29) u84 84) u93 93),Z798,Z798⟩,⟨(R u104 Z1966 104),Z5804,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u104 Z2907 104),(R Z6496 u28 28),(R u104 Z2907 104),(R u104 Z2907 104)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨Z155,(R Z4696 u117 117),Z155,Z155⟩,⟨(R Z1128 u94 94),(R (R Z5245 u22 22) u32 32),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2225,Z6026,Z2225,Z2225⟩,⟨Z3355,Z6737,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4864 u76 76) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u91 Z1391 91),(R (R (R (R Z5562 u29 29) u93 93) u109 109) u117 117),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z6194 u28 28),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3635,(R Z7168 u116 116),Z3635,Z3635⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4986 u14 14) u32 32),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1791,Z5740,Z1791,Z1791⟩,⟨Z2671,(R Z6364 u28 28),Z2671,Z2671⟩,⟨Z3862,Z7622,Z3862,Z3862⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5126 u32 32) u84 84) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2021 71),(R (R Z5832 u109 109) u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2953 121),(R Z6536 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4386 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4430 u32 32),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z917,(R (R Z5164 u84 84) u127 127),Z917,Z917⟩,⟨Z2083,Z5860,Z2083,Z2083⟩,⟨(R u57 Z3030 57),Z6588,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z269 u14 14),(R (R (R (R Z4754 u29 29) u76 76) u84 84) u93 93),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u71 Z1174 71),(R Z5298 u22 22),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2261,Z6070,Z2261,Z2261⟩,⟨Z3425,Z6805,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z427 65),(R Z4889 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R (R Z5582 u29 29) u93 93) u117 117),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u57 Z2512 57),(R Z6254 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3716,(R Z7358 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R u7 Z710 7),(R Z5036 u14 14),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1874,Z5771,Z1874,Z1874⟩,⟨Z2826,(R Z6412 u28 28),Z2826,Z2826⟩,⟨(R Z4014 u76 76),(R Z7751 u28 28),(R Z4014 u76 76),(R Z4014 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4568,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z977,(R (R Z5182 u84 84) u127 127),Z977,Z977⟩,⟨(R Z2160 u58 58),Z5962,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R Z3121 u116 116),Z6638,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4778 u22 22) u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1228,(R (R (R Z5514 u29 29) u32 32) u93 93),Z1228,Z1228⟩,⟨(R (R Z2316 u46 46) u61 61),Z6116,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3500,(R Z6861 u116 116),Z3500,Z3500⟩⟩,⟨⟨Z493,(R (R Z4915 u14 14) u84 84),Z493,Z493⟩,⟨Z1720,(R (R Z5625 u32 32) u109 109),Z1720,Z1720⟩,⟨Z2593,Z6300,Z2593,Z2593⟩,⟨Z3763,(R Z7499 u116 116),Z3763,Z3763⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5066 u22 22) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5790 u109 109),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6454 u28 28),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨(R Z4116 u14 14),(R Z7842 u116 116),(R Z4116 u14 14),(R Z4116 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4635 u109 109) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1103,(R (R (R Z5229 u22 22) u29 29) u93 93),Z1103,Z1103⟩,⟨Z2196,Z5998,Z2196,Z2196⟩,⟨Z3323,Z6692,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4827 u32 32) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u91 Z1373 91),(R (R Z5549 u29 29) u93 93),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2412,(R Z6162 u116 116),Z2412,Z2412⟩,⟨Z3564,Z7078,Z3564,Z3564⟩⟩,⟨⟨Z553,(R (R (R Z4969 u14 14) u29 29) u93 93),Z553,Z553⟩,⟨Z1755,(R (R (R Z5649 u32 32) u117 117) u127 127),Z1755,Z1755⟩,⟨Z2655,Z6336,Z2655,Z2655⟩,⟨Z3825,(R Z7586 u116 116),Z3825,Z3825⟩⟩,⟨⟨(R Z805 u76 76),(R (R (R Z5112 u29 29) u84 84) u93 93),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u7 Z1992 7),(R Z5810 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6506,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,(R (R Z4201 u22 22) u32 32)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4716 u117 117),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u7 Z1137 7),(R Z5268 u22 22),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2236,Z6038,Z2236,Z2236⟩,⟨Z3373,Z6745,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4868 u76 76) u109 109),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5566 u29 29) u93 93),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2454,Z6204,Z2454,Z2454⟩,⟨Z3645,Z7199,Z3645,Z3645⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z5012 u14 14),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u100 Z1799 100),(R Z5746 u127 127),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2679,Z6374,Z2679,Z2679⟩,⟨Z3875,(R Z7630 u116 116),Z3875,Z3875⟩⟩,⟨⟨(R u65 Z853 65),(R Z5145 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 Z2058 104),Z5838,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u121 Z2957 121),(R Z6546 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R (R Z4392 u29 29) u93 93) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4406 u29 29) u93 93) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u26 Z866 26),(R Z5151 u84 84),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u104 (R u100 Z2067 100) 104),(R Z5846 u127 127),(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R u121 Z2962 121),(R Z6560 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z194,(R (R (R (R Z4737 u14 14) u29 29) u76 76) u93 93),Z194,Z194⟩,⟨(R u7 Z1146 7),(R (R Z5276 u22 22) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2241,Z6048,Z2241,Z2241⟩,⟨Z3382,(R Z6762 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4874 u76 76),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R Z1579 u27 27) u29 29),(R (R (R Z5571 u29 29) u93 93) u127 127),(R (R Z1579 u27 27) u29 29),(R (R Z1579 u27 27) u29 29)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6220,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3663,Z7224,Z3663,Z3663⟩⟩,⟨⟨Z689,(R Z5019 u14 14),Z689,Z689⟩,⟨(R u100 Z1848 100),Z5755,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2735,Z6390,Z2735,Z2735⟩,⟨Z3885,Z7682,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4458 u32 32),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z941 u27 27),(R (R Z5170 u84 84) u109 109),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u121 Z2112 121),(R (R Z5865 u117 117) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3058 121),Z6600,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z292,(R (R Z4762 u76 76) u84 84),Z292,Z292⟩,⟨Z1201,(R Z5304 u22 22),Z1201,Z1201⟩,⟨Z2269,Z6090,Z2269,Z2269⟩,⟨Z3443,(R Z6816 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z440,(R Z4896 u76 76),Z440,Z440⟩,⟨(R u1 Z1672 1),(R Z5601 u32 32),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2547 121),Z6268,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3732,(R Z7413 u28 28),Z3732,Z3732⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5047 u14 14) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1893,Z5777,Z1893,Z1893⟩,⟨Z2834,Z6424,Z2834,Z2834⟩,⟨(R (R Z4046 u76 76) u127 127),(R Z7763 u28 28),(R (R Z4046 u76 76) u127 127),(R (R Z4046 u76 76) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4594,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z989,(R (R Z5187 u84 84) u117 117),Z989,Z989⟩,⟨Z2171,Z5974,Z2171,Z2171⟩,⟨(R u126 Z3205 126),(R Z6648 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4815 u29 29) u76 76) u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1235,(R (R (R Z5519 u29 29) u32 32) u93 93),Z1235,Z1235⟩,⟨(R u126 Z2386 126),Z6128,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3517,(R Z6883 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R Z517 u27 27),(R (R (R (R Z4923 u14 14) u22 22) u29 29) u93 93),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R Z1736 u36 36),(R (R Z5634 u32 32) u117 117),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2611,(R Z6310 u28 28),Z2611,Z2611⟩,⟨Z3783,(R (R Z7529 u28 28) u116 116),Z3783,Z3783⟩⟩,⟨⟨Z776,(R (R Z5071 u22 22) u84 84),Z776,Z776⟩,⟨(R u104 Z1954 104),Z5796,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6472,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R (R (R Z4136 u29 29) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4654,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1115,(R (R (R (R Z5234 u22 22) u29 29) u93 93) u127 127),Z1115,Z1115⟩,⟨Z2210,Z6008,Z2210,Z2210⟩,⟨Z3328,(R Z6704 u116 116),Z3328,Z3328⟩⟩,⟨⟨Z334,(R (R Z4855 u76 76) u117 117),Z334,Z334⟩,⟨(R u91 Z1379 91),(R (R (R Z5555 u29 29) u93 93) u117 117),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2423,Z6176,Z2423,Z2423⟩,⟨Z3609,(R Z7097 u28 28),Z3609,Z3609⟩⟩,⟨⟨Z564,(R (R (R (R Z4975 u14 14) u29 29) u93 93) u117 117),Z564,Z564⟩,⟨Z1765,Z5715,Z1765,Z1765⟩,⟨(R Z2662 u116 116),Z6348,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3833,(R Z7593 u28 28),Z3833,Z3833⟩⟩,⟨⟨Z811,(R (R Z5118 u32 32) u84 84),Z811,Z811⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5817 u109 109),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u57 Z2946 57),Z6520,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4248 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4414 u29 29) u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z909,(R Z5155 u84 84),Z909,Z909⟩,⟨(R u104 Z2071 104),(R Z5852 u127 127),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6568 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4745 u14 14) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5282 u22 22),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2246,Z6056,Z2246,Z2246⟩,⟨Z3388,(R Z6791 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4882 u76 76) u109 109) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1637,(R (R Z5575 u29 29) u93 93),Z1637,Z1637⟩,⟨(R u104 Z2489 104),Z6232,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3675,(R Z7270 u116 116),Z3675,Z3675⟩⟩,⟨⟨(R Z699 u94 94),(R Z5023 u14 14),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u104 (R u100 Z1855 100) 104),Z5759,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6398,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R (R Z3976 u14 14) u76 76),(R Z7728 u116 116),(R (R Z3976 u14 14) u76 76),(R (R Z3976 u14 14) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4526,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z958 91),(R Z5175 u84 84),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u121 Z2125 121),(R Z5869 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6618,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z296,(R (R Z4766 u76 76) u84 84),Z296,Z296⟩,⟨(R Z1207 u32 32),(R (R (R Z5309 u22 22) u117 117) u127 127),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2274,Z6100,Z2274,Z2274⟩,⟨Z3469,Z6836,Z3469,Z3469⟩⟩,⟨⟨Z484,(R (R Z4902 u76 76) u127 127),Z484,Z484⟩,⟨(R u65 Z1695 65),(R (R Z5613 u32 32) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2570,Z6284,Z2570,Z2570⟩,⟨Z3738,(R Z7466 u116 116),Z3738,Z3738⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5053 u14 14) u117 117) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1920 u117 117),Z5781,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2839,Z6436,Z2839,Z2839⟩,⟨(R (R (R Z4068 u14 14) u29 29) u93 93),(R (R Z7768 u28 28) u116 116),(R (R (R Z4068 u14 14) u29 29) u93 93),(R (R (R Z4068 u14 14) u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4614,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1046 u22 22),(R (R Z5191 u84 84) u127 127),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2183,Z5984,Z2183,Z2183⟩,⟨(R (R Z3232 u61 61) u64 64),Z6660,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4819 u29 29) u76 76) u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u30 (R u26 Z1293 26) 30),(R (R Z5537 u29 29) u93 93),(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨(R u126 Z2393 126),Z6138,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3524,Z7040,Z3524,Z3524⟩⟩,⟨⟨(R u91 Z535 91),(R (R Z4928 u14 14) u22 22),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1744,(R (R Z5639 u32 32) u117 117),Z1744,Z1744⟩,⟨Z2620,Z6318,Z2620,Z2620⟩,⟨Z3801,Z7563,Z3801,Z3801⟩⟩,⟨⟨(R Z783 u32 32),(R (R (R Z5105 u29 29) u84 84) u93 93),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u104 Z1962 104),Z5800,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6488 u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R (R Z4160 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4668,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1124 u94 94),(R (R Z5241 u22 22) u32 32),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2220,Z6020,Z2220,Z2220⟩,⟨Z3351,Z6731,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z339 7),(R Z4861 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u91 Z1388 91),(R (R (R Z5559 u29 29) u93 93) u109 109),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2434,Z6188,Z2434,Z2434⟩,⟨Z3620,(R Z7133 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R (R Z623 u14 14) u29 29),(R (R (R Z4983 u14 14) u32 32) u109 109),(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨(R Z1788 u36 36),(R (R Z5728 u109 109) u117 117),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2667,Z6358,Z2667,Z2667⟩,⟨Z3859,Z7612,Z3859,Z3859⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5122 u32 32) u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u71 Z2016 71),(R (R Z5828 u109 109) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2950 121),(R Z6528 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4380 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4419 u29 29) u93 93) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5159 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z5856 u127 127),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u57 Z3020 57),Z6576,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4749 u14 14) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5291 u22 22) u109 109) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2254,(R Z6064 u28 28),Z2254,Z2254⟩,⟨Z3420,Z6802,Z3420,Z3420⟩⟩,⟨⟨(R u65 Z421 65),(R Z4886 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1653 u94 94),(R (R Z5579 u29 29) u93 93),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2503 u128 128),Z6248,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3710,(R Z7290 u116 116),Z3710,Z3710⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z5031 u14 14) u109 109),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R u100 Z1868 100) u116 116),(R (R Z5767 u109 109) u127 127),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u126 Z2816 126),Z6406,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R (R (R Z3994 u29 29) u76 76) u93 93),(R Z7745 u28 28),(R (R (R Z3994 u29 29) u76 76) u93 93),(R (R (R Z3994 u29 29) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4562,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z973,(R (R Z5179 u84 84) u117 117),Z973,Z973⟩,⟨Z2151,Z5956,Z2151,Z2151⟩,⟨(R (R Z3118 u116 116) u128 128),Z6628,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4774 u22 22) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1222,(R (R (R Z5511 u29 29) u32 32) u93 93),Z1222,Z1222⟩,⟨(R u100 Z2285 100),Z6110,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3473,(R Z6845 u28 28),Z3473,Z3473⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4912 u14 14) u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u65 Z1704 65),(R Z5618 u32 32),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6294,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3759,Z7490,Z3759,Z3759⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5063 u22 22) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1924,Z5786,Z1924,Z1924⟩,⟨Z2851,Z6446,Z2851,Z2851⟩,⟨(R Z4084 u14 14),(R Z7830 u116 116),(R Z4084 u14 14),(R Z4084 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4630 u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R (R Z5226 u22 22) u29 29) u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2188,(R Z5992 u28 28),Z2188,Z2188⟩,⟨Z3319,Z6670,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4823 u29 29) u76 76) u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u91 Z1369 91),(R (R Z5544 u29 29) u93 93),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2403,Z6154,Z2403,Z2403⟩,⟨Z3547,(R Z7051 u116 116),Z3547,Z3547⟩⟩,⟨⟨Z548,(R (R (R Z4936 u14 14) u22 22) u127 127),Z548,Z548⟩,⟨(R u100 Z1752 100),(R Z5644 u32 32),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2634,Z6326,Z2634,Z2634⟩,⟨Z3820,(R Z7578 u28 28),Z3820,Z3820⟩⟩,⟨⟨Z799,(R (R (R Z5109 u29 29) u84 84) u93 93),Z799,Z799⟩,⟨Z1975,Z5805,Z1975,Z1975⟩,⟨Z2908,Z6498,Z2908,Z2908⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨Z158,Z4702,Z158,Z158⟩,⟨Z1129,(R (R (R Z5246 u22 22) u32 32) u127 127),Z1129,Z1129⟩,⟨Z2230,Z6028,Z2230,Z2230⟩,⟨Z3357,(R Z6738 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z362 71),(R Z4865 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u91 Z1392 91),(R (R (R Z5563 u29 29) u93 93) u109 109),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6196 u28 28),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3641,Z7169,Z3641,Z3641⟩⟩,⟨⟨(R Z647 u109 109),(R (R (R Z4987 u14 14) u32 32) u117 117),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u100 Z1794 100),Z5741,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2673,Z6366,Z2673,Z2673⟩,⟨Z3863,Z7627,Z3863,Z3863⟩⟩,⟨⟨(R u65 Z847 65),(R Z5138 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2022 71),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2954 121),(R Z6538 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4388 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4434 u32 32),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z921,(R (R Z5165 u84 84) u109 109),Z921,Z921⟩,⟨(R u57 Z2086 57),(R Z5861 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3032 57),Z6590,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4758 u76 76) u84 84),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u71 Z1175 71),(R Z5300 u22 22),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2264 u36 36),Z6074,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3427,Z6807,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z428 65),(R Z4891 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R (R (R Z5583 u29 29) u93 93) u117 117) u127 127),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u57 Z2518 57),(R Z6256 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3719,(R Z7359 u28 28),Z3719,Z3719⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5038 u14 14) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1876,Z5772,Z1876,Z1876⟩,⟨Z2827,Z6416,Z2827,Z2827⟩,⟨(R Z4022 u76 76),(R (R Z7752 u28 28) u116 116),(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4575 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z980,(R (R Z5183 u84 84) u117 117),Z980,Z980⟩,⟨(R (R Z2161 u46 46) u58 58),Z5964,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6640,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4781 u22 22) u76 76),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R Z1229 u84 84),(R (R (R Z5515 u29 29) u32 32) u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6118,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3501,Z6866,Z3501,Z3501⟩⟩,⟨⟨Z497,(R (R Z4916 u14 14) u84 84),Z497,Z497⟩,⟨Z1729,(R (R (R Z5628 u32 32) u109 109) u117 117),Z1729,Z1729⟩,⟨Z2605,Z6302,Z2605,Z2605⟩,⟨Z3775,Z7500,Z3775,Z3775⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5067 u22 22) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R Z5792 u109 109) u117 117),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6456 u28 28),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨(R (R Z4123 u22 22) u84 84),(R Z7849 u116 116),(R (R Z4123 u22 22) u84 84),(R (R Z4123 u22 22) u84 84)⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4636 u109 109) u117 117),Z87,Z87⟩,⟨Z1105,(R (R (R Z5230 u22 22) u29 29) u93 93),Z1105,Z1105⟩,⟨Z2198,Z6000,Z2198,Z2198⟩,⟨Z3324,(R Z6694 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4830 u32 32) u76 76) u109 109),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u91 Z1375 91),(R (R (R Z5550 u29 29) u93 93) u127 127),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2413,(R Z6164 u116 116),Z2413,Z2413⟩,⟨Z3568,Z7079,Z3568,Z3568⟩⟩,⟨⟨Z555,(R (R (R (R Z4971 u14 14) u29 29) u93 93) u109 109),Z555,Z555⟩,⟨Z1756,(R (R Z5651 u32 32) u127 127),Z1756,Z1756⟩,⟨Z2657,Z6340,Z2657,Z2657⟩,⟨Z3826,(R Z7588 u28 28),Z3826,Z3826⟩⟩,⟨⟨(R Z806 u76 76),(R (R (R Z5113 u29 29) u84 84) u93 93),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u7 Z1993 7),(R Z5812 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2939 57),Z6508,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4224 u22 22) u109 109)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4719 u117 117) u127 127),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u7 Z1139 7),(R Z5270 u22 22),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2237,Z6040,Z2237,Z2237⟩,⟨Z3375,(R Z6746 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z366 71),(R Z4869 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1553,(R (R Z5567 u29 29) u93 93),Z1553,Z1553⟩,⟨Z2461,Z6206,Z2461,Z2461⟩,⟨Z3647,(R Z7200 u116 116),Z3647,Z3647⟩⟩,⟨⟨Z679,(R Z5015 u14 14),Z679,Z679⟩,⟨Z1805,Z5750,Z1805,Z1805⟩,⟨Z2681,Z6376,Z2681,Z2681⟩,⟨Z3880,Z7631,Z3880,Z3880⟩⟩,⟨⟨(R u65 Z854 65),(R Z5146 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 Z2059 104),Z5840,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u121 Z2958 121),(R Z6548 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4396 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4408 u29 29) u93 93) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u26 Z879 26),(R Z5152 u84 84),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u104 (R u100 Z2068 100) 104),(R Z5847 u117 117),(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨(R u121 Z2963 121),(R (R Z6562 u28 28) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4741 u14 14) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5277 u22 22) u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2242,Z6050,Z2242,Z2242⟩,⟨Z3384,(R Z6783 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z387,(R (R Z4875 u76 76) u127 127),Z387,Z387⟩,⟨(R u91 Z1584 91),(R (R Z5572 u29 29) u93 93),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u104 Z2482 104),Z6224,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3666,(R Z7253 u28 28),Z3666,Z3666⟩⟩,⟨⟨Z691,(R (R Z5020 u14 14) u127 127),Z691,Z691⟩,⟨(R u104 (R u100 Z1849 100) 104),Z5756,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6392,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R Z3898 u14 14),(R Z7693 u28 28),(R Z3898 u14 14),(R Z3898 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4462 u32 32),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z942 u27 27),(R (R (R Z5171 u84 84) u109 109) u127 127),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u121 Z2117 121),Z5866,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6602,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z293,(R (R Z4763 u76 76) u84 84),Z293,Z293⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z5306 u22 22) u127 127),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u100 Z2270 100),Z6092,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3445,Z6817,Z3445,Z3445⟩⟩,⟨⟨(R u26 Z456 26),(R (R Z4897 u76 76) u127 127),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u65 Z1689 65),(R Z5603 u32 32),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2548 121),Z6272,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3733,Z7420,Z3733,Z3733⟩⟩,⟨⟨(R u7 Z722 7),(R Z5048 u14 14),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1894,(R Z5778 u127 127),Z1894,Z1894⟩,⟨Z2836,Z6426,Z2836,Z2836⟩,⟨(R (R Z4048 u76 76) u127 127),(R (R Z7764 u28 28) u116 116),(R (R Z4048 u76 76) u127 127),(R (R Z4048 u76 76) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4596,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z995 u28 28),(R (R Z5188 u84 84) u117 117),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z2175,Z5976,Z2175,Z2175⟩,⟨(R u126 Z3207 126),Z6650,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4816 u29 29) u76 76) u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R (R (R Z5520 u29 29) u32 32) u93 93) u127 127),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u126 Z2388 126),(R Z6130 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3519,(R Z6961 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R Z518 u27 27),(R (R (R Z4924 u14 14) u22 22) u32 32),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u100 Z1740 100),(R Z5635 u32 32),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2612 u116 116),(R Z6312 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3786,Z7535,Z3786,Z3786⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R (R Z5072 u22 22) u84 84) u127 127),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1957,Z5797,Z1957,Z1957⟩,⟨Z2878,Z6480,Z2878,Z2878⟩,(R (R Z4138 u32 32) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4658 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1118,(R (R Z5238 u22 22) u32 32),Z1118,Z1118⟩,⟨Z2212,Z6014,Z2212,Z2212⟩,⟨Z3335,Z6708,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z335 7),(R Z4857 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u91 Z1381 91),(R (R Z5556 u29 29) u93 93),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2425,Z6178,Z2425,Z2425⟩,⟨Z3610,(R Z7105 u116 116),Z3610,Z3610⟩⟩,⟨⟨Z599,(R (R (R Z4976 u14 14) u29 29) u93 93),Z599,Z599⟩,⟨Z1779,(R Z5716 u127 127),Z1779,Z1779⟩,⟨(R Z2663 u116 116),Z6350,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3835,(R Z7594 u28 28),Z3835,Z3835⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5119 u32 32) u84 84) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5820 u109 109),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u57 Z2947 57),Z6522,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4252 u22 22) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4415 u29 29) u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5156 u84 84) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u104 Z2072 104),(R Z5853 u117 117),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6570,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4746 u14 14) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5284 u22 22) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2248,Z6058,Z2248,Z2248⟩,⟨Z3390,Z6793,Z3390,Z3390⟩⟩,⟨⟨(R u1 Z404 1),(R Z4883 u76 76),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1638,(R (R (R Z5576 u29 29) u93 93) u127 127),Z1638,Z1638⟩,⟨Z2493,Z6236,Z2493,Z2493⟩,⟨Z3677,Z7275,Z3677,Z3677⟩⟩,⟨⟨(R Z701 u94 94),(R Z5027 u14 14),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5760 u127 127),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u126 Z2809 126),Z6400,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R (R Z3978 u76 76) u84 84),(R Z7737 u28 28),(R (R Z3978 u76 76) u84 84),(R (R Z3978 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4548,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z961 91),(R Z5176 u84 84),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z2131 u109 109),(R (R Z5871 u117 117) u127 127),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6620,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z297,(R (R (R Z4767 u76 76) u84 84) u127 127),Z297,Z297⟩,⟨Z1210,(R Z5310 u22 22),Z1210,Z1210⟩,⟨(R u100 Z2276 100),Z6102,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3470,(R Z6837 u116 116),Z3470,Z3470⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4904 u14 14) u22 22) u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u65 Z1698 65),(R Z5615 u32 32),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2576,(R Z6286 u116 116),Z2576,Z2576⟩,⟨Z3739,Z7483,Z3739,Z3739⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R (R Z5059 u22 22) u29 29) u84 84) u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5782 u127 127),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2840,Z6440,Z2840,Z2840⟩,⟨(R (R Z4069 u14 14) u32 32),(R Z7821 u116 116),(R (R Z4069 u14 14) u32 32),(R (R Z4069 u14 14) u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4616,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1047 u22 22) u29 29),(R (R (R (R Z5222 u22 22) u29 29) u32 32) u93 93),(R (R Z1047 u22 22) u29 29),(R (R Z1047 u22 22) u29 29)⟩,⟨Z2185,Z5986,Z2185,Z2185⟩,⟨(R (R Z3233 u61 61) u64 64),Z6664,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4820 u29 29) u76 76) u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u30 (R u26 Z1294 26) 30),(R (R (R Z5538 u29 29) u93 93) u117 117),(R u30 (R u26 Z1294 26) 30),(R u30 (R u26 Z1294 26) 30)⟩,⟨(R u126 Z2394 126),Z6142,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3525,(R Z7043 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u91 Z538 91),(R (R (R Z4929 u14 14) u22 22) u109 109),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1746,(R Z5640 u32 32),Z1746,Z1746⟩,⟨Z2623,Z6320,Z2623,Z2623⟩,⟨Z3803,(R Z7566 u116 116),Z3803,Z3803⟩⟩,⟨⟨Z787,(R (R (R Z5106 u29 29) u84 84) u93 93),Z787,Z787⟩,⟨(R u104 Z1963 104),(R Z5801 u127 127),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),Z6492,(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4670 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1126 u94 94),(R (R Z5242 u22 22) u32 32),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2222,(R Z6022 u116 116),Z2222,Z2222⟩,⟨Z3352,Z6733,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z340 7),(R Z4862 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u91 Z1389 91),(R (R (R Z5560 u29 29) u93 93) u109 109),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6190,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3632,(R (R Z7135 u28 28) u116 116),Z3632,Z3632⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4984 u14 14) u32 32),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R Z1789 u36 36),Z5736,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2668,Z6360,Z2668,Z2668⟩,⟨Z3860,Z7615,Z3860,Z3860⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5123 u32 32) u84 84) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2018 71),(R Z5829 u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2951 121),Z6532,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4382 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4420 u29 29) u93 93) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z915 u90 90),(R Z5160 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u104 Z2076 104),(R Z5857 u117 117),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u57 Z3021 57),Z6580,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z247,(R (R (R Z4750 u14 14) u76 76) u127 127),Z247,Z247⟩,⟨(R u71 Z1171 71),(R Z5292 u22 22),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2255,Z6066,Z2255,Z2255⟩,⟨Z3422,Z6803,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z422 65),(R Z4887 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R (R Z5580 u29 29) u93 93) u127 127),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2507,Z6250,Z2507,Z2507⟩,⟨Z3712,(R Z7292 u116 116),Z3712,Z3712⟩⟩,⟨⟨Z705,(R (R (R Z5032 u14 14) u109 109) u117 117),Z705,Z705⟩,⟨Z1871,Z5768,Z1871,Z1871⟩,⟨(R u126 Z2818 126),Z6408,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R (R (R Z3996 u29 29) u76 76) u93 93),(R (R Z7746 u28 28) u116 116),(R (R (R Z3996 u29 29) u76 76) u93 93),(R (R (R Z3996 u29 29) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4564,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z974,(R Z5180 u84 84),Z974,Z974⟩,⟨(R (R Z2157 u46 46) u58 58),Z5958,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6630,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4775 u22 22) u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1223,(R (R (R Z5512 u29 29) u32 32) u93 93),Z1223,Z1223⟩,⟨(R Z2291 u76 76),Z6112,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3491,(R (R Z6846 u28 28) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4913 u14 14) u84 84) u109 109),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1706,(R Z5619 u32 32),Z1706,Z1706⟩,⟨(R (R Z2586 u54 54) u58 58),Z6296,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3760,(R Z7491 u28 28),Z3760,Z3760⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5064 u22 22) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1931,(R Z5787 u127 127),Z1931,Z1931⟩,⟨Z2857,Z6448,Z2857,Z2857⟩,⟨(R (R Z4092 u14 14) u109 109),Z7831,(R (R Z4092 u14 14) u109 109),(R (R Z4092 u14 14) u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4632 u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R (R Z5227 u22 22) u29 29) u93 93) u109 109),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2189,Z5994,Z2189,Z2189⟩,⟨Z3320,Z6672,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4824 u29 29) u76 76) u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u91 Z1370 91),(R (R (R Z5547 u29 29) u93 93) u117 117),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2404,Z6158,Z2404,Z2404⟩,⟨Z3548,Z7069,Z3548,Z3548⟩⟩,⟨⟨Z550,(R (R (R (R Z4966 u14 14) u29 29) u32 32) u93 93),Z550,Z550⟩,⟨(R u100 Z1753 100),(R (R Z5646 u32 32) u127 127),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2635,Z6328,Z2635,Z2635⟩,⟨Z3823,Z7584,Z3823,Z3823⟩⟩,⟨⟨Z800,(R (R (R Z5110 u29 29) u84 84) u93 93),Z800,Z800⟩,⟨Z1977,(R Z5806 u127 127),Z1977,Z1977⟩,⟨(R u104 Z2914 104),Z6500,(R u104 Z2914 104),(R u104 Z2914 104)⟩,(R (R (R Z4197 u22 22) u29 29) u93 93)⟩⟩,⟨⟨⟨Z162,(R Z4706 u127 127),Z162,Z162⟩,⟨(R u7 Z1132 7),(R Z5265 u22 22),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2233,Z6032,Z2233,Z2233⟩,⟨Z3359,Z6741,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z363 71),(R Z4866 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1393 91),(R (R (R Z5564 u29 29) u93 93) u109 109),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2452 u127 127),Z6200,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3642,(R Z7192 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R (R Z4990 u14 14) u32 32) u127 127),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u100 Z1796 100),Z5744,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2675,Z6368,Z2675,Z2675⟩,⟨Z3866,(R Z7628 u116 116),Z3866,Z3866⟩⟩,⟨⟨(R u65 Z849 65),(R Z5143 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2023 71),(R (R Z5836 u109 109) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2955 121),(R Z6542 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R (R Z4390 u29 29) u93 93) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4438 u32 32) u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z924,(R (R Z5166 u84 84) u109 109),Z924,Z924⟩,⟨(R u57 Z2089 57),(R Z5862 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3046 121),Z6592,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z285,(R (R Z4759 u76 76) u84 84),Z285,Z285⟩,⟨Z1177,(R Z5301 u22 22),Z1177,Z1177⟩,⟨(R Z2266 u36 36),Z6076,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3428,(R Z6808 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z430 65),(R Z4892 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1659,(R (R Z5584 u29 29) u93 93),Z1659,Z1659⟩,⟨(R u121 Z2535 121),Z6260,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3722,(R (R Z7360 u28 28) u116 116),Z3722,Z3722⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5041 u14 14) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1879,(R Z5773 u127 127),Z1879,Z1879⟩,⟨Z2828,Z6418,Z2828,Z2828⟩,⟨(R (R Z4036 u76 76) u117 117),(R Z7753 u28 28),(R (R Z4036 u76 76) u117 117),(R (R Z4036 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4582,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z982,(R Z5184 u84 84),Z982,Z982⟩,⟨(R (R Z2162 u46 46) u58 58),Z5968,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3197 126),Z6642,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4782 u22 22) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1231 u84 84),(R (R (R Z5516 u29 29) u32 32) u93 93),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6120,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3503,Z6878,Z3503,Z3503⟩⟩,⟨⟨Z500,(R (R (R Z4917 u14 14) u84 84) u117 117),Z500,Z500⟩,⟨Z1732,(R (R (R Z5631 u32 32) u109 109) u127 127),Z1732,Z1732⟩,⟨(R Z2607 u116 116),Z6304,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3776,(R Z7512 u28 28),Z3776,Z3776⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5068 u22 22) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u104 Z1951 104),(R Z5793 u109 109),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R Z2874 u117 117),Z6460,(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨(R (R Z4124 u22 22) u84 84),(R Z7851 u116 116),(R (R Z4124 u22 22) u84 84),(R (R Z4124 u22 22) u84 84)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4645 u109 109) u127 127),Z88,Z88⟩,⟨Z1108,(R (R (R (R Z5231 u22 22) u29 29) u93 93) u117 117),Z1108,Z1108⟩,⟨Z2200,Z6002,Z2200,Z2200⟩,⟨Z3325,Z6698,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4831 u32 32) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 Z1376 91),(R (R (R Z5551 u29 29) u93 93) u109 109),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2415,Z6168,Z2415,Z2415⟩,⟨Z3569,(R Z7080 u116 116),Z3569,Z3569⟩⟩,⟨⟨Z557,(R (R (R Z4972 u14 14) u29 29) u93 93),Z557,Z557⟩,⟨Z1757,Z5708,Z1757,Z1757⟩,⟨Z2658,(R Z6342 u116 116),Z2658,Z2658⟩,⟨Z3827,(R Z7589 u28 28),Z3827,Z3827⟩⟩,⟨⟨(R Z807 u76 76),(R (R (R (R Z5114 u29 29) u84 84) u93 93) u127 127),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u7 Z1995 7),Z5814,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2940 57),Z6510,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4236 u22 22)⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4730 u127 127),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u7 Z1141 7),(R (R Z5273 u22 22) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2238,Z6042,Z2238,Z2238⟩,⟨Z3376,(R Z6754 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4870 u76 76),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R (R Z1574 u27 27) u29 29) u32 32),(R (R (R Z5568 u29 29) u93 93) u117 117),(R (R (R Z1574 u27 27) u29 29) u32 32),(R (R (R Z1574 u27 27) u29 29) u32 32)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6208,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3649,Z7212,Z3649,Z3649⟩⟩,⟨⟨Z680,(R Z5016 u14 14),Z680,Z680⟩,⟨Z1817,(R Z5751 u127 127),Z1817,Z1817⟩,⟨Z2684,Z6378,Z2684,Z2684⟩,⟨Z3881,(R Z7632 u116 116),Z3881,Z3881⟩⟩,⟨⟨(R u65 Z856 65),(R Z5148 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5841,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u121 Z2959 121),(R Z6554 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4402 u29 29) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38059 ok38059)
