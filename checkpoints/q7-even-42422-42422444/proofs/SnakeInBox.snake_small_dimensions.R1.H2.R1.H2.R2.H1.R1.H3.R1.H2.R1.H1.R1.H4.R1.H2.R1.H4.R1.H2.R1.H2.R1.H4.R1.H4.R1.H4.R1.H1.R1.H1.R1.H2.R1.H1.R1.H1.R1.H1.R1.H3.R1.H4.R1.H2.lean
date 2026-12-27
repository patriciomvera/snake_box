import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s36019 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195179) (lf 8560145025396877279270) (lf 155653)) (node (lf 368677) (lf 1035945568885194776) (lf 368677) (lf 368677)) (node (lf 1908933) (lf 15435874362) (lf 1908933) (lf 1908933)) (node (lf 7046996005) (lf 1130531062570352702) (lf 7046996005) (lf 7046996005))) (node (node (lf 7527046280383705464964) (lf 3473755) (lf 8781695123058330501190) (lf 7527046280383705464964)) (node (lf 4228259887) (lf 105563585773596) (lf 4228259887) (lf 4228259887)) (node (lf 16040845519) (lf 136353133035596) (lf 16040845519) (lf 16040845519)) (node (lf 1941613) (lf 828753600296828940) (lf 1941613) (lf 1941613))) (node (node (lf 14295474325) (lf 1138712) (lf 14295474325) (lf 14295474325)) (node (lf 105015777091763) (lf 8265060173910305767468) (lf 105015777091763) (lf 105015777091763)) (node (lf 122609976631495) (lf 131957099724906) (lf 122609976631495) (lf 122609976631495)) (node (lf 679987) (lf 7969714098252183502870) (lf 679987) (lf 679987))) (node (node (lf 990879889489084564) (lf 15704612970) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 106115691323553) (lf 9150539923744552026166) (lf 106115691323553) (lf 106115691323553)) (node (lf 6241820749) (lf 882793496149786656) (lf 6241820749) (lf 6241820749)) (node (lf 17249018049) (lf 7305703374689027883040) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1335443) (lf 3522875) (lf 972878686393663536) (lf 1335443)) (node (lf 7046750245) (lf 1117021358502264856) (lf 7046750245) (lf 7046750245)) (node (lf 129206375243971) (lf 8634031095177303195712) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407277777063) (lf 1130534362850115672) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1302667) (lf 3506533) (lf 1302667) (lf 1302667)) (node (lf 16040452263) (lf 8265123215508996046876) (lf 16040452263) (lf 16040452263)) (node (lf 5839151123) (lf 126458065109076) (lf 5839151123) (lf 5839151123)) (node (lf 15906480301) (lf 8560081960708442816524) (lf 15906480301) (lf 15906480301))) (node (node (lf 117659959222418) (lf 11543863340) (lf 117659959222418) (lf 117659959222418)) (node (lf 9076653869361651925142) (lf 117659287601196) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769431) (lf 1130512367516958732) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147447) (lf 8191147084731138834454) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805829783) (lf 10469212184) (lf 10805829783) (lf 10805829783)) (node (lf 5570617411) (lf 126456051843126) (lf 5570617411) (lf 5570617411)) (node (lf 53332690034767) (lf 16844980260) (lf 53332690034767) (lf 53332690034767)) (node (lf 3514795) (lf 909815091028377632) (lf 3514795) (lf 3514795)))) (node (node (node (lf 188423) (lf 3211591) (lf 8560262124484747264048) (lf 188423)) (node (lf 129204361732267) (lf 9150359765465805717532) (lf 129204361732267) (lf 129204361732267)) (node (lf 51132727140421) (lf 9150666030031676768320) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584161895) (lf 7969660049559096819724) (lf 7584161895) (lf 7584161895))) (node (node (lf 11879456909) (lf 3441009) (lf 11879456909) (lf 11879456909)) (node (lf 132503030849709) (lf 9150666010240467468316) (lf 132503030849709) (lf 132503030849709)) (node (lf 51132995625029) (lf 126458199326806) (lf 51132995625029) (lf 51132995625029)) (node (lf 1080995317913796814) (lf 8781559983183671934988) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 85232590831888008332066826) (lf 475143) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 94905178115550791936065562) (lf 9150666019036560490540) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101272277) (lf 1130496975025029142) (lf 15101272277) (lf 15101272277)) (node (lf 141303956299961) (lf 8191327228716233981974) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 35736342700049) (lf 105557411708952) (lf 35736342700049) (lf 35736342700049)) (node (lf 5704818693) (lf 954875276826345530) (lf 5704818693) (lf 5704818693)) (node (lf 1008928926440472734) (lf 138001058709546) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3326229) (lf 101166881308708) (lf 3326229) (lf 3326229)))) (node (node (node (lf 42333143965709) (lf 3342673) (lf 8560172060188781084734) (lf 42333143965709)) (node (lf 90673421184014633310388236) (lf 981870486714007580) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1695823) (lf 8855419052257054507084) (lf 1695823) (lf 1695823)) (node (lf 61030076604459) (lf 6125012663782550487052) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 12013723795) (lf 3187075) (lf 12013723795) (lf 12013723795)) (node (lf 12282388643) (lf 1053936877918699564) (lf 12282388643) (lf 12282388643)) (node (lf 990909030104334484) (lf 9150666044325327929434) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 141303419363505) (lf 855765298430066708) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 18143888187405) (lf 1008922874092453972) (lf 18143888187405) (lf 18143888187405)) (node (lf 864796144030826654) (lf 8043645207327418089526) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 122610245066907) (lf 138001058578458) (lf 122610245066907) (lf 122610245066907)) (node (lf 1007725) (lf 792721498568949792) (lf 1007725) (lf 1007725))) (node (node (lf 1008894837821505680) (lf 1116998268757737496) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13893165251) (lf 1080981565829988410) (lf 13893165251) (lf 13893165251)) (node (lf 1153045214564909216) (lf 972874284790382640) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3375389) (lf 7010555472807673069606) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 548875) (lf 3457325) (lf 8191246172719034187814) (lf 548875)) (node (lf 6912663591) (lf 1008926169741606936) (lf 6912663591) (lf 6912663591)) (node (lf 50033081294923) (lf 16107044922) (lf 50033081294923) (lf 50033081294923)) (node (lf 1603340847549022244) (lf 138001997496390) (lf 1603340847549022244) (lf 1603340847549022244))) (node (node (lf 253969) (lf 3277151) (lf 8781695132953935151192) (lf 253969)) (node (lf 7449468971) (lf 8265060165114212745244) (lf 7449468971) (lf 7449468971)) (node (lf 62127843418129) (lf 9150548947436481200212) (lf 62127843418129) (lf 62127843418129)) (node (lf 7315742765) (lf 7969741114352389636108) (lf 7315742765) (lf 7315742765))) (node (node (lf 30238247673875) (lf 981870490002604060) (lf 30238247673875) (lf 30238247673875)) (node (lf 105015777091735) (lf 112161729380396) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804653068439) (lf 1130484879725854732) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023635) (lf 855766396733521942) (lf 2023635) (lf 2023635))) (node (node (lf 1302559) (lf 16643981323) (lf 1302559) (lf 1302559)) (node (lf 141300197695649) (lf 8486466144289054965814) (lf 141300197695649) (lf 141300197695649)) (node (lf 15101305051) (lf 972865488697360416) (lf 15101305051) (lf 15101305051)) (node (lf 1157561459784024256) (lf 8191147090228696973344) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 1089541) (lf 3375425) (lf 7453340386469849055280) (lf 1089541)) (node (lf 162734700544036) (lf 16643981336) (lf 162734700544036) (lf 162734700544036)) (node (lf 129207314768067) (lf 8265105220901695832128) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407143297191) (lf 5682263784414951669772) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695903) (lf 3424615) (lf 1695903) (lf 1695903)) (node (lf 4362477615) (lf 119857237147676) (lf 4362477615) (lf 4362477615)) (node (lf 14430150867) (lf 9150666041026793046100) (lf 14430150867) (lf 14430150867)) (node (lf 62129856929871) (lf 855760900383555596) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 48929945346069) (lf 918834388870463542) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953526455) (lf 9150566939844758159404) (lf 12953526455) (lf 12953526455)) (node (lf 53332287332377) (lf 1130525561656688652) (lf 53332287332377) (lf 53332287332377)) (node (lf 16712130791) (lf 1044936278686892054) (lf 16712130791) (lf 16712130791))) (node (node (lf 12819095707) (lf 954857684640038936) (lf 12819095707) (lf 12819095707)) (node (lf 15235326147) (lf 9150666024534118629430) (lf 15235326147) (lf 15235326147)) (node (lf 12913148743045081579550) (lf 1130500274633703462) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3195149) (lf 1071944679627030560) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1179780) (lf 3342663) (lf 891817192172601406) (lf 1179780)) (node (lf 1053937981860438154) (lf 7527091322972686172188) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 100344827939109294114947140) (lf 8043735291414593568844) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 991337) (lf 675616912335618060) (lf 991337) (lf 991337))) (node (node (lf 1204243) (lf 3359091) (lf 1204243) (lf 1204243)) (node (lf 132503030833297) (lf 7084369473998944649260) (lf 132503030833297) (lf 132503030833297)) (node (lf 12544200349672429731908) (lf 131955757547606) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1080995317645164718) (lf 7010438369321756573716) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 120407060603027) (lf 12885426183) (lf 120407060603027) (lf 120407060603027)) (node (lf 4362575917) (lf 918834384642457654) (lf 4362575917) (lf 4362575917)) (node (lf 1117015867454570708) (lf 1130511268676403222) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 141303956054201) (lf 6125039693076896153626) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 87045020344130017658339344) (lf 119852807700504) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 117111747289283) (lf 1080976068271767610) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332690018337) (lf 1130514568553513002) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293463) (lf 104465953177636) (lf 3293463) (lf 3293463)))) (node (node (node (lf 81000834017446539126980612) (lf 3424597) (lf 8781541996272953114686) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 1080949679992553500) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449747535) (lf 8634085144969901506636) (lf 7449747535) (lf 7449747535)) (node (lf 109412288167125515646877738) (lf 7010456379322219577356) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 7748434236364146507923) (lf 3416479) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12349489300) (lf 7527136367765052981292) (lf 12349489300) (lf 12349489300)) (node (lf 52232775720983) (lf 8855473106447699329120) (lf 52232775720983) (lf 52232775720983)) (node (lf 1085498367919587504) (lf 7453367392674450538516) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 85837127663781805736280076) (lf 1053959967663112203) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 864796144030826654) (lf 105565330604086) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9224371956933029675162) (lf 1130514567479771162) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 892989) (lf 999887084515000352) (lf 892989) (lf 892989))) (node (node (lf 2617548835) (lf 1035940071326973976) (lf 2617548835) (lf 2617548835)) (node (lf 15503843527) (lf 1035947767908483130) (lf 15503843527) (lf 15503843527)) (node (lf 876643) (lf 138001461477438) (lf 876643) (lf 876643)) (node (lf 3522845) (lf 891813892429758502) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408183) (lf 8781650069469870669862) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 1053965465221333016) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979607107) (lf 8043699256020504772672) (lf 58829979607107) (lf 58829979607107)) (node (lf 61029942616103) (lf 138002265931850) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 647179) (lf 3408225) (lf 647179) (lf 647179)) (node (lf 11879702699) (lf 112160655638556) (lf 11879702699) (lf 11879702699)) (node (lf 101553901350691461298487312) (lf 119860995244116) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 893005) (lf 7305676342096147333132) (lf 893005) (lf 893005))) (node (node (lf 84022336846697872777953286) (lf 10469212171) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015642841255) (lf 8486457131592242069548) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076798002144061571222) (lf 1130491476795719692) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056371) (lf 7969741119849947774998) (lf 2056371) (lf 2056371))) (node (node (lf 6375612447) (lf 85765799510040) (lf 6375612447) (lf 6375612447)) (node (lf 1153027620231119008) (lf 9150566945342316298294) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15101305045) (lf 1130534359092019232) (lf 15101305045) (lf 15101305045)) (node (lf 3219847) (lf 972878685319921696) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630683653) (lf 3506497) (lf 8560145030894435418160) (lf 4630683653)) (node (lf 58827831877675) (lf 7527046286976412385308) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634058123378647646346) (lf 8265123235300205346880) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 9076843046387410583718) (lf 6272559594774731063308) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 2214731789) (lf 3441003) (lf 2214731789) (lf 2214731789)) (node (lf 7583703085) (lf 9150593952646429409308) (lf 7583703085) (lf 7583703085)) (node (lf 14698602707) (lf 8486484176279750525014) (lf 14698602707) (lf 14698602707)) (node (lf 13503516619794991923246) (lf 8191237151226128269324) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1261056275853262868) (lf 12214255627) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 136352328261814) (lf 8855446056262632734764) (lf 136352328261814) (lf 136352328261814)) (node (lf 12691900407449987498008) (lf 1130491477332590612) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 16577781943) (lf 855766397941694486) (lf 16577781943) (lf 16577781943))) (node (node (lf 14966841503) (lf 1080958476085461016) (lf 14966841503) (lf 14966841503)) (node (lf 14161633475) (lf 954868679756480570) (lf 14161633475) (lf 14161633475)) (node (lf 123710025162959) (lf 1130512369261789222) (lf 123710025162959) (lf 123710025162959)) (node (lf 3326221) (lf 8781695102167609573408) (lf 3326221) (lf 3326221)))) (node (node (node (lf 352267) (lf 3342667) (lf 1044939579503476798) (lf 352267)) (node (lf 26941055131685) (lf 8264961085922410414108) (lf 26941055131685) (lf 26941055131685)) (node (lf 121509793849541) (lf 8855392030659290234956) (lf 121509793849541) (lf 121509793849541)) (node (lf 16712016103) (lf 7010438364923710062604) (lf 16712016103) (lf 16712016103))) (node (node (lf 3422740499) (lf 3252619) (lf 3422740499) (lf 3422740499)) (node (lf 1080961229026328720) (lf 100067101294636) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12544200349672429617172) (lf 9150593986731289870426) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 62129856913457) (lf 828753600833699860) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 981870491076804746) (lf 963882476215304203) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 35738356244535) (lf 1008906378532044854) (lf 35738356244535) (lf 35738356244535)) (node (lf 52232909840411) (lf 1130522263792844822) (lf 52232909840411) (lf 52232909840411)) (node (lf 1153058410315055288) (lf 7305676349792728727578) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 106113677910173) (lf 136347495383064) (lf 106113677910173) (lf 106113677910173)) (node (lf 117111747289221) (lf 1008922871206674490) (lf 117111747289221) (lf 117111747289221)) (node (lf 12986944728738600517664) (lf 1130534359763107882) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3424537) (lf 891817184522125348) (lf 3424537) (lf 3424537)))) (node (node (node (lf 112710479126669) (lf 3359063) (lf 1044939574134571070) (lf 112710479126669)) (node (lf 96768634470540) (lf 7822284264148849655836) (lf 96768634470540) (lf 96768634470540)) (node (lf 6375989319) (lf 8634112166567665778764) (lf 6375989319) (lf 6375989319)) (node (lf 131407411962027) (lf 6493974566855176880140) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 46730922074117) (lf 3539325) (lf 46730922074117) (lf 46730922074117)) (node (lf 34638307680279) (lf 8265006130714777223212) (lf 34638307680279) (lf 34638307680279)) (node (lf 65427317907527) (lf 128657893703776) (lf 65427317907527) (lf 65427317907527)) (node (lf 1007735) (lf 8781695095570539806740) (lf 1007735) (lf 1007735))) (node (node (lf 88521223397517) (lf 1008926172627337306) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356162593) (lf 8265060179407863906358) (lf 35738356162593) (lf 35738356162593)) (node (lf 1810525) (lf 1130534358689366042) (lf 1810525) (lf 1810525)) (node (lf 2056429) (lf 7010510433512864399392) (lf 2056429) (lf 2056429))) (node (node (lf 6644097059) (lf 13690830872) (lf 6644097059) (lf 6644097059)) (node (lf 14564253893) (lf 14630469690) (lf 14564253893) (lf 14564253893)) (node (lf 15772475619) (lf 138004682702958) (lf 15772475619) (lf 15772475619)) (node (lf 3277089) (lf 999900283486847014) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 972878685991010346) (lf 1597573)) (node (lf 126456052375714) (lf 1080990361923141656) (lf 126456052375714) (lf 126456052375714)) (node (lf 113813212455107) (lf 9150503900445091135552) (lf 113813212455107) (lf 113813212455107)) (node (lf 108203214755541699262988326) (lf 138003608223824) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1187979) (lf 3375461) (lf 1187979) (lf 1187979)) (node (lf 11745452199) (lf 8855392004271011168284) (lf 11745452199) (lf 11745452199)) (node (lf 5839167571) (lf 9150593983432754987092) (lf 5839167571) (lf 5839167571)) (node (lf 15906726093) (lf 8560054939110678544396) (lf 15906726093) (lf 15906726093))) (node (node (lf 118209782145171) (lf 981879282806915079) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505322647) (lf 116559775957036) (lf 135802505322647) (lf 135802505322647)) (node (lf 1777753) (lf 1130496974353940492) (lf 1777753) (lf 1777753)) (node (lf 1126035161941164210) (lf 7231916392896497319958) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 4228112407) (lf 1035913683047514136) (lf 4228112407) (lf 4228112407)) (node (lf 4765294659) (lf 8855446061760190873654) (lf 4765294659) (lf 4765294659)) (node (lf 14832803997) (lf 138001460477988) (lf 14832803997) (lf 14832803997)) (node (lf 3318163) (lf 8191210140623480274976) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1613957) (lf 3195205) (lf 7969885249331675054128) (lf 1613957)) (node (lf 90068884478223274941366282) (lf 8264916049926136627228) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132727140427) (lf 123158187999296) (lf 51132727140427) (lf 51132727140427)) (node (lf 7584161895) (lf 7231790286609372577804) (lf 7584161895) (lf 7584161895))) (node (node (lf 5436088337) (lf 3309935) (lf 5436088337) (lf 5436088337)) (node (lf 7583703057) (lf 126454307012636) (lf 7583703057) (lf 7583703057)) (node (lf 14698569875) (lf 8855446079352376918102) (lf 14698569875) (lf 14698569875)) (node (lf 132507192058063) (lf 8191246158425383026700) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 50031738724379) (lf 119856096297018) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576050203) (lf 9150620983040286703660) (lf 34638576050203) (lf 34638576050203)) (node (lf 136903762043093) (lf 1130488178931875862) (lf 136903762043093) (lf 136903762043093)) (node (lf 1693419988264484952) (lf 8781505945485701529622) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 35736342732825) (lf 954863182198259736) (lf 35736342732825) (lf 35736342732825)) (node (lf 5167947843) (lf 1053947873035026490) (lf 5167947843) (lf 5167947843)) (node (lf 1008928926708973774) (lf 1130525563401519142) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3260687) (lf 792726996127137828) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1400971) (lf 3490125) (lf 1044953873154637912) (lf 1400971)) (node (lf 24741897609229) (lf 864776894657544220) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062962225558880396) (lf 9150548943038434689100) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 61030211084363) (lf 675616915288408076) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 10403094675) (lf 3449251) (lf 10403094675) (lf 10403094675)) (node (lf 3959873587) (lf 963864884029112364) (lf 3959873587) (lf 3959873587)) (node (lf 121510330671253) (lf 126458467762266) (lf 121510330671253) (lf 121510330671253)) (node (lf 13577312605488510992432) (lf 8560081965106489327636) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 18143888236557) (lf 13690830855) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638576148527) (lf 12214288438) (lf 34638576148527) (lf 34638576148527)) (node (lf 104576584816600607743361050) (lf 137999044345882) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1007707) (lf 7010555466210603302938) (lf 1007707) (lf 1007707))) (node (node (lf 123705863938193) (lf 963875879145439256) (lf 123705863938193) (lf 123705863938193)) (node (lf 12027664488512300269574) (lf 1117009263874179130) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1153045214564942040) (lf 1130507971886301232) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195163) (lf 1071961172301299748) (lf 3195163) (lf 3195163)))) (node (node (node (lf 112711552835717) (lf 3342681) (lf 8560289153779092930622) (lf 112711552835717)) (node (lf 129754184654988) (lf 8486367050803601473564) (lf 129754184654988) (lf 129754184654988)) (node (lf 14966972619) (lf 9150639015030982262860) (lf 14966972619) (lf 14966972619)) (node (lf 9224444023324234498218) (lf 855760899175383052) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 10537312403) (lf 105557411430407) (lf 10537312403) (lf 10537312403)) (node (lf 11437512784544503578662) (lf 105564659515436) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 103367511405016791359471638) (lf 9150666050922397696102) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1007715) (lf 6125039690877872898070) (lf 1007715) (lf 1007715))) (node (node (lf 121506572230797) (lf 1117015860944044043) (lf 121506572230797) (lf 121506572230797)) (node (lf 1441187618913386528) (lf 8043735279319965663286) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6241869853) (lf 792721503602212896) (lf 6241869853) (lf 6241869853)) (node (lf 1941725) (lf 7010528447911373914144) (lf 1941725) (lf 1941725))) (node (node (lf 12013887651) (lf 1080980466318344216) (lf 12013887651) (lf 12013887651)) (node (lf 1777863) (lf 1117015860944044090) (lf 1777863) (lf 1777863)) (node (lf 15772442787) (lf 138001460625470) (lf 15772442787) (lf 15772442787)) (node (lf 3309863) (lf 7305766428382346068006) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 548869) (lf 3260715) (lf 8781505954281794551846) (lf 548869)) (node (lf 303109) (lf 1080981565829988376) (lf 303109) (lf 303109)) (node (lf 1908953) (lf 1117021358502264890) (lf 1908953) (lf 1908953)) (node (lf 1603340847951921220) (lf 1130534361105285182) (lf 1603340847951921220) (lf 1603340847951921220))) (node (node (lf 7527046286980976582794) (lf 3490139) (lf 8781695125257353756746) (lf 7527046286980976582794)) (node (lf 7449485359) (lf 7822338307344378200092) (lf 7449485359) (lf 7449485359)) (node (lf 53331750412365) (lf 8265105231896812109908) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584194667) (lf 7010510422517748121612) (lf 7584194667) (lf 7584194667))) (node (node (lf 14295408773) (lf 864776894657298439) (lf 14295408773) (lf 14295408773)) (node (lf 101717107957927) (lf 8633995055385167888428) (lf 101717107957927) (lf 101717107957927)) (node (lf 122609976631447) (lf 136355146301546) (lf 122609976631447) (lf 122609976631447)) (node (lf 13651140118577370775602) (lf 8560009908611962896406) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 990879889489084556) (lf 16107044875) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 141300197744801) (lf 116560447045686) (lf 141300197744801) (lf 141300197744801)) (node (lf 6241820701) (lf 1130512368859136032) (lf 6241820701) (lf 6241820701)) (node (lf 17248952545) (lf 7453277327278972731424) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1597587) (lf 3277119) (lf 1044936280431722544) (lf 1597587)) (node (lf 7046832167) (lf 15704342552) (lf 7046832167) (lf 7046832167)) (node (lf 129207314784459) (lf 8855392024062220468288) (lf 129207314784459) (lf 129207314784459)) (node (lf 128108608413863) (lf 1130534363252768862) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1433739) (lf 3539301) (lf 1433739) (lf 1433739)) (node (lf 16040583343) (lf 8634058096983858167836) (lf 16040583343) (lf 16040583343)) (node (lf 6107586627) (lf 8855491114249139077204) (lf 6107586627) (lf 6107586627)) (node (lf 1080994218401956012) (lf 855785093665898508) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 117659959279767) (lf 100059450884103) (lf 117659959279767) (lf 117659959279767)) (node (lf 9076626847213796245654) (lf 8265123224305089069100) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348761) (lf 909804098797781004) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986798679) (lf 8560081966206000955414) (lf 7986798679) (lf 7986798679))) (node (node (lf 12819112095) (lf 819749693805658136) (lf 12819112095) (lf 12819112095)) (node (lf 13356277955) (lf 8855491097756464660534) (lf 13356277955) (lf 13356277955)) (node (lf 105784551419033653416149022) (lf 138003608223780) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3547567) (lf 8560199065293870940192) (lf 3547567) (lf 3547567)))) (node (node (node (lf 319495) (lf 3227975) (lf 8781623053369664536624) (lf 319495)) (node (lf 129204227498147) (lf 94568469331996) (lf 129204227498147) (lf 129204227498147)) (node (lf 59928820162629) (lf 131954281152576) (lf 59928820162629) (lf 59928820162629)) (node (lf 8121032807) (lf 8191020978444014092300) (lf 8121032807) (lf 8121032807))) (node (node (lf 1319057) (lf 3457393) (lf 1319057) (lf 1319057)) (node (lf 132504104607919) (lf 131951865233436) (lf 132504104607919) (lf 132504104607919)) (node (lf 46734814781461) (lf 9150639020528540401750) (lf 46734814781461) (lf 46734814781461)) (node (lf 1080995317913796782) (lf 8781623033578455236620) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 85232590957989897477251082) (lf 475147) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362575931) (lf 131952938975276) (lf 4362575931) (lf 4362575931)) (node (lf 136904298930389) (lf 1130500273559961622) (lf 136904298930389) (lf 136904298930389)) (node (lf 136905775456441) (lf 8560262110191096102934) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 53328528744465) (lf 112155286781976) (lf 53328528744465) (lf 53328528744465)) (node (lf 11953868503918561476612) (lf 981896874993221690) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1004422578034032798) (lf 1130507971483648042) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3162391) (lf 855780690384781348) (lf 3162391) (lf 3162391)))) (node (node (node (lf 42334217805837) (lf 3342675) (lf 7969885257028256448574) (lf 42334217805837)) (node (lf 90673421238059478307651596) (lf 1008892084880883740) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436465227) (lf 9150566957436944203852) (lf 5436465227) (lf 5436465227)) (node (lf 58830516477995) (lf 6272586616372495335436) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 14161207443) (lf 3219847) (lf 14161207443) (lf 14161207443)) (node (lf 12282388627) (lf 1080958476085575724) (lf 12282388627) (lf 12282388627)) (node (lf 990910679573102740) (lf 131956025983066) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 141303419314353) (lf 7969849205141493235732) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 51129505521677) (lf 14227767307) (lf 51129505521677) (lf 51129505521677)) (node (lf 105565935550638) (lf 8265006136212335362102) (lf 105565935550638) (lf 105565935550638)) (node (lf 122610245001371) (lf 1130507970409906202) (lf 122610245001371) (lf 122610245001371)) (node (lf 1007709) (lf 101165807468576) (lf 1007709) (lf 1007709))) (node (node (lf 1008911880453079196) (lf 12885426200) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 14430036163) (lf 1117010363385823290) (lf 14430036163) (lf 14430036163)) (node (lf 1153045214430691488) (lf 1130525564072607792) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3391773) (lf 8560081975002093977638) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 286739) (lf 3522861) (lf 972868784883367974) (lf 286739)) (node (lf 88859811120685952352403462) (lf 1117012562409111576) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829174317131) (lf 16643981370) (lf 58829174317131) (lf 58829174317131)) (node (lf 1603340847951675428) (lf 1130525565549002822) (lf 1603340847951675428) (lf 1603340847951675428))) (node (node (lf 385041) (lf 3318163) (lf 8781695136252470034526) (lf 385041)) (node (lf 4228243495) (lf 8633995046589074866204) (lf 4228243495) (lf 4228243495)) (node (lf 62128917192721) (lf 117661971955796) (lf 62128917192721) (lf 62128917192721)) (node (lf 925805) (lf 8191102043237306908684) (lf 925805) (lf 925805))) (node (node (lf 30238650343447) (lf 1008892087766876188) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107859607) (lf 7896161321232462676012) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116066455) (lf 1130485979237498892) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023603) (lf 972859988789985302) (lf 2023603) (lf 2023603))) (node (node (lf 2214846491) (lf 16644137080) (lf 2214846491) (lf 2214846491)) (node (lf 141300197630113) (lf 9150548930943806783542) (lf 141300197630113) (lf 141300197630113)) (node (lf 14832853205) (lf 1130525562998865952) (lf 14832853205) (lf 14832853205)) (node (lf 3162371) (lf 8560081971703559094304) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409392645) (lf 3408193) (lf 855780691592855600) (lf 1409392645)) (node (lf 162734700625958) (lf 6715389547731715719196) (lf 162734700625958) (lf 162734700625958)) (node (lf 8043708269824413548682) (lf 8855401031261475225664) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9076870068535266394310) (lf 5903624713299868942348) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1695919) (lf 3457383) (lf 1695919) (lf 1695919)) (node (lf 7583703087) (lf 8486511165991677591580) (lf 7583703087) (lf 7583703087)) (node (lf 14698586323) (lf 131955623329876) (lf 14698586323) (lf 14698586323)) (node (lf 62129856929839) (lf 7969849200743446724620) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 48930482233367) (lf 981884783653765174) (lf 48930482233367) (lf 48930482233367)) (node (lf 16711622839) (lf 119858310889516) (lf 16711622839) (lf 16711622839)) (node (lf 66526426865689) (lf 1044912087619141644) (lf 66526426865689) (lf 66526426865689)) (node (lf 16712130775) (lf 1071957876451164182) (lf 16712130775) (lf 16712130775))) (node (node (lf 14966579355) (lf 963864884028997656) (lf 14966579355) (lf 14966579355)) (node (lf 13624729795) (lf 131953610063926) (lf 13624729795) (lf 13624729795)) (node (lf 123710025195735) (lf 138001058676774) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244301) (lf 8191327234213792120864) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1138699) (lf 3162443) (lf 104465953325118) (lf 1138699)) (node (lf 1053936882281627786) (lf 7822239228152575868956) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100344827939109294114947084) (lf 8265096220299510841420) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8121098345) (lf 6124994649384040972300) (lf 8121098345) (lf 8121098345))) (node (node (lf 1543675923) (lf 3391859) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607889) (lf 7822239236948668891180) (lf 132504104607889) (lf 132504104607889)) (node (lf 12544200349672429731860) (lf 136353804124246) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1076488969238724782) (lf 7010456383720266088468) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 711654513434574986) (lf 12885426187) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 4362575901) (lf 954863182198292534) (lf 4362575901) (lf 4362575901)) (node (lf 1794139) (lf 1130512368188047382) (lf 1794139) (lf 1794139)) (node (lf 136904835801273) (lf 7010483408616565243930) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 87046200935750735069642768) (lf 123151745237016) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14295867589) (lf 13690830906) (lf 14295867589) (lf 14295867589)) (node (lf 53332689952801) (lf 138000118448170) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326231) (lf 118759604551716) (lf 3326231) (lf 3326231)))) (node (node (node (lf 81000834017453136196747268) (lf 3473749) (lf 909831583702794302) (lf 81000834017453136196747268)) (node (lf 130304007577771) (lf 1116978477548388380) (lf 130304007577771) (lf 130304007577771)) (node (lf 5302214727) (lf 8855446073854818779212) (lf 5302214727) (lf 5302214727)) (node (lf 131407546245347) (lf 7453178237092054122508) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1220629) (lf 3441021) (lf 1220629) (lf 1220629)) (node (lf 1458324) (lf 7822284272944942678060) (lf 1458324) (lf 1458324)) (node (lf 48934106488855) (lf 126458870415456) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153054011731837104) (lf 882786896194338836) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 85837127663780156267462668) (lf 1080981565829988363) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 105015575691422) (lf 7822338321638029361206) (lf 105015575691422) (lf 105015575691422)) (node (lf 9224371956933029609626) (lf 137999044706330) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 761917) (lf 1044923081459793952) (lf 761917) (lf 761917))) (node (node (lf 2885984291) (lf 1053954470104891416) (lf 2885984291) (lf 2885984291)) (node (lf 15503909063) (lf 1053962166686400570) (lf 15503909063) (lf 15503909063)) (node (lf 811075) (lf 16845832272) (lf 811075) (lf 811075)) (node (lf 3178785) (lf 909828290939273254) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 7010555475006696325162) (lf 1138821)) (node (lf 127005875364007) (lf 1080987063388209176) (lf 127005875364007) (lf 127005875364007)) (node (lf 99739700883462732043010058) (lf 8265060184905422045248) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 57731273252903) (lf 1130525565817438282) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 253959) (lf 3440993) (lf 253959) (lf 253959)) (node (lf 11879702695) (lf 8043735265026314502172) (lf 11879702695) (lf 11879702695)) (node (lf 12396716473473078771728) (lf 8486511196778003169364) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 892973) (lf 7453250294686092181516) (lf 892973) (lf 892973))) (node (node (lf 84023517438318590189256710) (lf 10470121500) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015642841239) (lf 8634031084182186917932) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076770979996205891734) (lf 137998104821772) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1859795) (lf 8560036930209727168534) (lf 1859795) (lf 1859795))) (node (node (lf 2080595991) (lf 864776894657298456) (lf 2080595991) (lf 2080595991)) (node (lf 1153027620231053472) (lf 119858981978166) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15101305037) (lf 137999849668644) (lf 15101305037) (lf 15101305037)) (node (lf 3227907) (lf 1044936279357980704) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630814725) (lf 3522881) (lf 8781505959779352690736) (lf 4630814725)) (node (lf 58827831894059) (lf 7822194192156302082076) (lf 58827831894059) (lf 58827831894059)) (node (lf 8634058124478159274122) (lf 8855419045659984740416) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9076870068535266164902) (lf 6493920523659648335884) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3288473613) (lf 3457387) (lf 3288473613) (lf 3288473613)) (node (lf 62126769446957) (lf 123155772080156) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430134467) (lf 9150566962934502342742) (lf 14430134467) (lf 14430134467)) (node (lf 132507192090855) (lf 7453376395475658784780) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1261056276323049494) (lf 12214951990) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 34638710399019) (lf 9150593961442522431532) (lf 34638710399019) (lf 34638710399019)) (node (lf 12691900407449987481624) (lf 1130494775867523092) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 16577650871) (lf 7969849206241004863510) (lf 16577650871) (lf 16577650871))) (node (node (lf 1318945) (lf 1116987273641295896) (lf 1318945) (lf 1318945)) (node (lf 15235375299) (lf 963875879145439290) (lf 15235375299) (lf 15235375299)) (node (lf 123710025162911) (lf 1130514568285077542) (lf 123710025162911) (lf 123710025162911)) (node (lf 3162383) (lf 101166210138148) (lf 3162383) (lf 3162383)))) (node (node (node (lf 614411) (lf 3375437) (lf 1044942878038360132) (lf 614411)) (node (lf 33538393350187) (lf 8486322014807327686684) (lf 33538393350187) (lf 33538393350187)) (node (lf 112713566560397) (lf 9150539935839179931724) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712081641) (lf 7231799293808627335180) (lf 16712081641) (lf 16712081641))) (node (node (lf 5570224147) (lf 3375481) (lf 5570224147) (lf 5570224147)) (node (lf 1080969475564880016) (lf 864785690750566444) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 119311307530389) (lf 123159932829786) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129856716849) (lf 7010510426915794632724) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 981871590588432522) (lf 981896874993221643) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 35738356244527) (lf 1035927976698921014) (lf 35738356244527) (lf 35738356244527)) (node (lf 50033349713947) (lf 1130525562327777302) (lf 50033349713947) (lf 50033349713947)) (node (lf 1121531562716496056) (lf 7453250302382673575962) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 123705863954589) (lf 475160) (lf 123705863954589) (lf 123705863954589)) (node (lf 954875284410613892) (lf 1035944469373550650) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 12986944727638820388896) (lf 101166881923120) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3490073) (lf 104458973855780) (lf 3490073) (lf 3490073)))) (node (node (node (lf 112711552868493) (lf 3408215) (lf 8191327250706466537534) (lf 112711552868493)) (node (lf 129754184655018) (lf 7896071240443822080028) (lf 129754184655018) (lf 129754184655018)) (node (lf 7449731143) (lf 9150621000632472748108) (lf 7449731143) (lf 7449731143)) (node (lf 131407411765419) (lf 7010483400919983849484) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10182728842672787832836) (lf 3383707) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 34638307581975) (lf 8486367059599694495788) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641372183) (lf 131956428636256) (lf 52232641372183) (lf 52232641372183)) (node (lf 974947) (lf 693636808403271702) (lf 974947) (lf 974947))) (node (node (lf 121506840682651) (lf 14630469639) (lf 121506840682651) (lf 121506840682651)) (node (lf 1441187619047702576) (lf 9150503894947532996662) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6510321755) (lf 137999446999072) (lf 6510321755) (lf 6510321755)) (node (lf 2056413) (lf 7969741125347505913888) (lf 2056413) (lf 2056413))) (node (node (lf 11476983971) (lf 963886874261880856) (lf 11476983971) (lf 11476983971)) (node (lf 15637995717) (lf 1035951066443415610) (lf 15637995717) (lf 15637995717)) (node (lf 15504007363) (lf 1130511271360757822) (lf 15504007363) (lf 15504007363)) (node (lf 3326241) (lf 1044936279760633894) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 1204363) (lf 3440955) (lf 1044936280029069354) (lf 1204363)) (node (lf 126456052433063) (lf 1117019159478976536) (lf 126456052433063) (lf 126456052433063)) (node (lf 120410416455883) (lf 112163071557696) (lf 120410416455883) (lf 120410416455883)) (node (lf 128108608643239) (lf 138004682096720) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1302673) (lf 3391845) (lf 1302673) (lf 1302673)) (node (lf 12819226795) (lf 116558702215196) (lf 12819226795) (lf 12819226795)) (node (lf 6107603027) (lf 123159530176596) (lf 6107603027) (lf 6107603027)) (node (lf 15906726061) (lf 7010555458514021908492) (lf 15906726061) (lf 15906726061))) (node (node (lf 118209782210711) (lf 981879286095626284) (lf 118209782210711) (lf 118209782210711)) (node (lf 135801968320663) (lf 8043744281021662281772) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348821) (lf 1130500272888872972) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023543) (lf 7305703369191469744150) (lf 2023543) (lf 2023543))) (node (node (lf 6375596055) (lf 1053928081825431576) (lf 6375596055) (lf 6375596055)) (node (lf 5033730115) (lf 123157516910646) (lf 5033730115) (lf 5033730115)) (node (lf 14832738461) (lf 138001863180324) (lf 14832738461) (lf 14832738461)) (node (lf 3326211) (lf 8560145022098342395936) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10000375941) (lf 3227973) (lf 8191246178216592326704) (lf 10000375941)) (node (lf 90068884532267570048622602) (lf 8486276978811053899804) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535388921869) (lf 126456722931776) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121032807) (lf 7305577262904345001996) (lf 8121032807) (lf 8121032807))) (node (node (lf 5436219409) (lf 3342703) (lf 5436219409) (lf 5436219409)) (node (lf 62126769446929) (lf 8855491083462813499420) (lf 62126769446929) (lf 62126769446929)) (node (lf 8043744303020015894674) (lf 9150593984532266614870) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507192058031) (lf 909804095912099852) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 50031738740763) (lf 123151745236999) (lf 50031738740763) (lf 50031738740763)) (node (lf 32439015923739) (lf 126455380754476) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101272279) (lf 1130491477466808342) (lf 15101272279) (lf 15101272279)) (node (lf 206716307161192) (lf 7453367393773962166294) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 53328528777241) (lf 963870381587218456) (lf 53328528777241) (lf 53328528777241)) (node (lf 5704818755) (lf 1080969471201902650) (lf 5704818755) (lf 5704818755)) (node (lf 8265145767599913156766) (lf 1130531060959739942) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3293455) (lf 855777391849848868) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1663115) (lf 3178833) (lf 1071975470918910040) (lf 1663115)) (node (lf 33538393350181) (lf 918820090991296540) (lf 33538393350181) (lf 33538393350181)) (node (lf 1062970472097464460) (lf 117661435084876) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 61030211084331) (lf 8191029985643268849676) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 12013707411) (lf 3473785) (lf 12013707411) (lf 12013707411)) (node (lf 1499315) (lf 981879282807029804) (lf 1499315) (lf 1499315)) (node (lf 990910679573217476) (lf 8855491117547673960538) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 13577312604388730732592) (lf 855785094202769428) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 33537319477275) (lf 13690830859) (lf 33537319477275) (lf 33537319477275)) (node (lf 96111964126363120197550110) (lf 7527136373262611120182) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122610379350219) (lf 1130494776270176282) (lf 122610379350219) (lf 122610379350219)) (node (lf 1007675) (lf 1044936278955327514) (lf 1007675) (lf 1007675))) (node (node (lf 123708011454621) (lf 1008911876090232856) (lf 123708011454621) (lf 123708011454621)) (node (lf 12027736546106338197510) (lf 14227767354) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1013431976714764448) (lf 1130512369932877872) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3244315) (lf 1071984262045827108) (lf 3244315) (lf 3244315)))) (node (node (node (lf 112711552966797) (lf 3359067) (lf 8781695118660283990078) (lf 112711552966797)) (node (lf 1433647) (lf 8633941003393546321948) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 128656551526476) (lf 16040714443) (lf 16040714443)) (node (lf 9224444023324234301610) (lf 909804095509135372) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14295408787) (lf 123151744958475) (lf 14295408787) (lf 14295408787)) (node (lf 11437512784544503578646) (lf 7822338316140471222316) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610110881991) (lf 131956831289446) (lf 122610110881991) (lf 122610110881991)) (node (lf 1007699) (lf 6493974572352735019030) (lf 1007699) (lf 1007699))) (node (node (lf 88521223348365) (lf 15033171979) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691389105) (lf 8265096208204882935862) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510321749) (lf 1130500274231050272) (lf 6510321749) (lf 6510321749)) (node (lf 140754267504860) (lf 828759099197227040) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 15235113123) (lf 1117009263874179096) (lf 15235113123) (lf 15235113123)) (node (lf 1908935) (lf 15033172026) (lf 1908935) (lf 1908935)) (node (lf 1053968771877191842) (lf 1130522266477199422) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3408169) (lf 855775194034716710) (lf 3408169) (lf 3408169)))))) (node (node (node (node (node (lf 155659) (lf 3326251) (lf 7969876236634862157862) (lf 155659)) (node (lf 1368103) (lf 1117010363385823256) (lf 1368103) (lf 1368103)) (node (lf 127557845958852) (lf 15704342586) (lf 127557845958852) (lf 127557845958852)) (node (lf 1603340847951921188) (lf 1130534361507938372) (lf 1603340847951921188) (lf 1603340847951921188))) (node (node (lf 7527046286980775231620) (lf 3178845) (lf 1044953867785797712) (lf 7527046286980775231620)) (node (lf 3154468903) (lf 7896125283639350624284) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192783) (lf 8486466160781729382484) (lf 62128917192783) (lf 62128917192783)) (node (lf 893035) (lf 7231871351402665394188) (lf 893035) (lf 893035))) (node (node (lf 954848892909928580) (lf 918820095219302428) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107957911) (lf 8855355984270085161004) (lf 101717107957911) (lf 101717107957911)) (node (lf 118211661586583) (lf 136355548954736) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056439) (lf 765694402843934742) (lf 2056439) (lf 2056439))) (node (node (lf 990878240020267148) (lf 16107266160) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115288670369) (lf 8043744286519220420662) (lf 106115288670369) (lf 106115288670369)) (node (lf 6241755165) (lf 1130514567882424352) (lf 6241755165) (lf 6241755165)) (node (lf 17248952513) (lf 792721500716531744) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1597603) (lf 3309887) (lf 7231979457584931782704) (lf 1597603)) (node (lf 7046832165) (lf 1117024657037197336) (lf 7046832165) (lf 7046832165)) (node (lf 120410416439491) (lf 9150539929242110165056) (lf 120410416439491) (lf 120410416439491)) (node (lf 131407143526567) (lf 1130534363923857512) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1695883) (lf 3359079) (lf 1695883) (lf 1695883)) (node (lf 8781505959783715651750) (lf 8855419025868775440412) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107586579) (lf 9150639019429028773972) (lf 6107586579) (lf 6107586579)) (node (lf 1957999) (lf 1044936278015803404) (lf 1957999) (lf 1957999))) (node (node (lf 963870386419851410) (lf 100064886734902) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 9076653869361651826838) (lf 8634058105779951190060) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426882073) (lf 1130514566540247052) (lf 66526426882073) (lf 66526426882073)) (node (lf 7986798647) (lf 855785094336987158) (lf 7986798647) (lf 7986798647))) (node (node (lf 14966595743) (lf 94561892663320) (lf 14966595743) (lf 14966595743)) (node (lf 13624713411) (lf 9150639002936354357302) (lf 13624713411) (lf 13624713411)) (node (lf 12913153249393756454942) (lf 138004682096676) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3383707) (lf 972865486348484640) (lf 3383707) (lf 3383707)))) (node (node (node (lf 581639) (lf 3260743) (lf 8781695110963702595632) (lf 581639)) (node (lf 783720904639398026) (lf 819740897981153308) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 44535388872717) (lf 136352327729216) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121098345) (lf 8559955859918876213260) (lf 8121098345) (lf 8121098345))) (node (node (lf 1450129) (lf 3482023) (lf 1450129) (lf 1450129)) (node (lf 106114751766673) (lf 136349911810076) (lf 106114751766673) (lf 106114751766673)) (node (lf 48933972254741) (lf 128657222615126) (lf 48933972254741) (lf 48933972254741)) (node (lf 8855513644349823500462) (lf 8781650055176219508748) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 85232590957989897410068490) (lf 918839882200645639) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4094124077) (lf 136350985551916) (lf 4094124077) (lf 4094124077)) (node (lf 16711885013) (lf 138001058545686) (lf 16711885013) (lf 16711885013)) (node (lf 136905775325369) (lf 8781695096670051434518) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 53330676293657) (lf 116553870163992) (lf 53330676293657) (lf 53330676293657)) (node (lf 13758931139) (lf 1008918473160097850) (lf 13758931139) (lf 13758931139)) (node (lf 1843297) (lf 1130511270018580522) (lf 1843297) (lf 1843297)) (node (lf 3227927) (lf 972874282441244708) (lf 3227927) (lf 3227927)))) (node (node (node (lf 80999653353768227677749252) (lf 3375445) (lf 8191246185913173721150) (lf 80999653353768227677749252)) (node (lf 90673421238057828838834188) (lf 1035913683047759900) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5436465223) (lf 119860458373196) (lf 5436465223) (lf 5436465223)) (node (lf 109412288176133265261609034) (lf 6493947545257412608012) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 12013756563) (lf 3375485) (lf 12013756563) (lf 12013756563)) (node (lf 12416606357) (lf 1116987273641410604) (lf 12416606357) (lf 12416606357)) (node (lf 1761367) (lf 136354072559706) (lf 1761367) (lf 1761367)) (node (lf 1153054011731837160) (lf 8560145015501272629268) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 85835946946058649289785356) (lf 14228217940) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 105565935550622) (lf 8486367065097252634678) (lf 105565935550622) (lf 105565935550622)) (node (lf 120410684874907) (lf 1130511268944838682) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007677) (lf 855771894291660832) (lf 1007677) (lf 1007677))) (node (node (lf 1008911880453079184) (lf 954875276826345496) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15503777987) (lf 14362001466) (lf 15503777987) (lf 15503777987)) (node (lf 1859683) (lf 1044931878828441648) (lf 1859683) (lf 1859683)) (node (lf 3440925) (lf 855785095410728998) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 548883) (lf 3309873) (lf 8560262118987189125158) (lf 548883)) (node (lf 100617059360931) (lf 14630469656) (lf 100617059360931) (lf 100617059360931)) (node (lf 58829979623499) (lf 7822338327135587500096) (lf 58829979623499) (lf 58829979623499)) (node (lf 1892455) (lf 1130531063107223622) (lf 1892455) (lf 1892455))) (node (node (lf 253963) (lf 3342687) (lf 253963) (lf 253963)) (node (lf 7449468967) (lf 8855355975473992138780) (lf 7449468967) (lf 7449468967)) (node (lf 12396644407632502292496) (lf 8265123246295321624660) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7584194637) (lf 7010528436916257636364) (lf 7584194637) (lf 7584194637))) (node (node (lf 47830836387863) (lf 1053928081825431559) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802102669479) (lf 8043735273822407524396) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571270) (lf 1130488178260787212) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056419) (lf 828753600967917590) (lf 2056419) (lf 2056419))) (node (node (lf 2214846487) (lf 774704900767711256) (lf 2214846487) (lf 2214846487)) (node (lf 869299194036617376) (lf 117659958689846) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 14832853197) (lf 1044923082735419424) (lf 14832853197) (lf 14832853197)) (node (lf 3187075) (lf 8781442900588476366880) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483134469) (lf 3440961) (lf 7969849220534656024624) (lf 2483134469)) (node (lf 162734700625956) (lf 774704901707366428) (lf 162734700625956) (lf 162734700625956)) (node (lf 8634004080183119200394) (lf 9150548936441364922432) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9076870068535266394278) (lf 666609713080860684) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 927837191354318986) (lf 3359083) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 62126769446959) (lf 8634085118581622439964) (lf 62126769446959) (lf 62126769446959)) (node (lf 14295916739) (lf 136353669906516) (lf 14295916739) (lf 14295916739)) (node (lf 13503521126143666798638) (lf 8560145011103226118156) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 48930482233365) (lf 1053942377691824182) (lf 48930482233365) (lf 48930482233365)) (node (lf 136902151184567) (lf 8486511174787770613804) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526963769369) (lf 1130534357749841932) (lf 66526963769369) (lf 66526963769369)) (node (lf 16712130743) (lf 7231979443291280621590) (lf 16712130743) (lf 16712130743))) (node (node (lf 12819095703) (lf 1008900880973791256) (lf 12819095703) (lf 12819095703)) (node (lf 14161600707) (lf 136351656640566) (lf 14161600707) (lf 14161600707)) (node (lf 123710025195727) (lf 1130507971215212582) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260685) (lf 8560262115688654241824) (lf 3260685) (lf 3260685)))) (node (node (node (lf 106507) (lf 3195211) (lf 972881985465417790) (lf 106507)) (node (lf 1053937981793255562) (lf 7896026204447548293148) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 100344827939107644646129676) (lf 8486457149184428113996) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136905372803303) (lf 6272568601973985820684) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1812111379) (lf 3473779) (lf 1812111379) (lf 1812111379)) (node (lf 864788446912544912) (lf 8264961094718503436332) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12544182333624451366932) (lf 8486511200076538052698) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1974385) (lf 7010483405318030360596) (lf 1974385) (lf 1974385))) (node (node (lf 8043492070650799079562) (lf 12886040640) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4094009373) (lf 963870381587251254) (lf 4094009373) (lf 4094009373)) (node (lf 51133398278171) (lf 1130514567211335702) (lf 51133398278171) (lf 51133398278171)) (node (lf 1153058410315186392) (lf 828753601236353050) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 87046201075363972919820304) (lf 128649974464536) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13758931077) (lf 963886874261880890) (lf 13758931077) (lf 13758931077)) (node (lf 53332287299617) (lf 1130522265135022122) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375385) (lf 127555697704996) (lf 3375385) (lf 3375385)))) (node (node (node (lf 95117487743109) (lf 3490133) (lf 972881979022901310) (lf 95117487743109)) (node (lf 130303739125901) (lf 10469457948) (lf 130303739125901) (lf 130303739125901)) (node (lf 6375989323) (lf 9150593979034708475980) (lf 6375989323) (lf 6375989323)) (node (lf 130307900137643) (lf 693631313797922828) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 46730922074131) (lf 3473789) (lf 46730922074131) (lf 46730922074131)) (node (lf 1507476) (lf 7896071249239915102252) (lf 1507476) (lf 1507476)) (node (lf 52232641470535) (lf 8855491120846208843872) (lf 52232641470535) (lf 52232641470535)) (node (lf 1153054011731804336) (lf 909808493958610964) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 85837127663781805736230924) (lf 14362001419) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1581121) (lf 7896125297933001785398) (lf 1581121) (lf 1581121)) (node (lf 9224362949183415074970) (lf 1130525562596212762) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1711434935858593852) (lf 6494001599448057430048) (lf 1711434935858593852) (lf 1711434935858593852))) (node (node (lf 2886000675) (lf 1080976068271767576) (lf 2886000675) (lf 2886000675)) (node (lf 127008023044291) (lf 1080983764853276730) (lf 127008023044291) (lf 127008023044291)) (node (lf 811043) (lf 138003206307928) (lf 811043) (lf 811043)) (node (lf 3211553) (lf 101166210482214) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1204357) (lf 3522871) (lf 7969786166841337839658) (lf 1204357)) (node (lf 100067236438178) (lf 1117015860944044056) (lf 100067236438178) (lf 100067236438178)) (node (lf 99740291179273090748661770) (lf 8633995066380284166208) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61029808136231) (lf 1130531063375659082) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647215) (lf 3490145) (lf 647215) (lf 647215)) (node (lf 12819243183) (lf 8265096193911231774748) (lf 12819243183) (lf 12819243183)) (node (lf 12396716473473078755344) (lf 8634085149367948017748) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 7315497005) (lf 7969759128750899150860) (lf 7315497005) (lf 7315497005))) (node (node (lf 84023517546408279848181766) (lf 94561892663303) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015642742935) (lf 8855392013067104190508) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061472918) (lf 1130494775330652172) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1859763) (lf 6494019608349008805910) (lf 1859763) (lf 1859763))) (node (node (lf 4228112411) (lf 963856087935844376) (lf 4228112411) (lf 4228112411)) (node (lf 1153027619828400288) (lf 8486511180285328752694) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15101304989) (lf 138000118136868) (lf 15101304989) (lf 15101304989)) (node (lf 3252619) (lf 855771895499833376) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1155205) (lf 3547567) (lf 7969876242132420296752) (lf 1155205)) (node (lf 58827831861283) (lf 7895981168451274506268) (lf 58827831861283) (lf 58827831861283)) (node (lf 1679437) (lf 119859653066816) (lf 1679437) (lf 1679437)) (node (lf 9076870067985174806694) (lf 828743704692031500) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5435957261) (lf 3506539) (lf 5435957261) (lf 5435957261)) (node (lf 4362477585) (lf 8634112140179386712092) (lf 4362477585) (lf 4362477585)) (node (lf 14430134419) (lf 119861129461846) (lf 14430134419) (lf 14430134419)) (node (lf 132507192090831) (lf 891789697402585100) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1261056276323049492) (lf 112159514787898) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 34638710399003) (lf 123156845821996) (lf 34638710399003) (lf 34638710399003)) (node (lf 123709622509781) (lf 1130496974890811412) (lf 123709622509781) (lf 123709622509781)) (node (lf 1117028512710705334) (lf 8191210135125922136086) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 18144022470681) (lf 11543085080) (lf 18144022470681) (lf 18144022470681)) (node (lf 8338874188302428700867) (lf 981890277923356730) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 122610245099727) (lf 137999850012710) (lf 122610245099727) (lf 122610245099727)) (node (lf 3211535) (lf 855775192826560548) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1155211) (lf 3391821) (lf 972886383511928902) (lf 1155211)) (node (lf 26941055131661) (lf 9150404801462079504412) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062970472097464516) (lf 116561923440716) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 136355549880550) (lf 7305586270103599759372) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 5570256915) (lf 3408249) (lf 5570256915) (lf 5570256915)) (node (lf 1080969475564863632) (lf 918828887084318764) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 121510330785941) (lf 8634112174264247173210) (lf 121510330785941) (lf 121510330785941)) (node (lf 62129454063665) (lf 7010555462912068419604) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1286173) (lf 981896878281670732) (lf 1286173) (lf 1286173)) (node (lf 35738356244511) (lf 1053942375476838454) (lf 35738356244511) (lf 35738356244511)) (node (lf 104576584825608357357961290) (lf 1130534358420930582) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2056315) (lf 7969759136447480545306) (lf 2056315) (lf 2056315))) (node (node (lf 123708011454623) (lf 918839882200645656) (lf 123708011454623) (lf 123708011454623)) (node (lf 1630279) (lf 1053958868151468090) (lf 1630279) (lf 1630279)) (node (lf 123710025212065) (lf 138001058758704) (lf 123710025212065) (lf 123710025212065)) (node (lf 3522841) (lf 972881979022753828) (lf 3522841) (lf 3522841)))) (node (node (node (lf 95118293049477) (lf 3424599) (lf 8560262132181328658494) (lf 95118293049477)) (node (lf 1062946280693907596) (lf 8043645193033766928412) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449862223) (lf 126457528238156) (lf 7449862223) (lf 7449862223)) (node (lf 129207851638955) (lf 7453205258689818394636) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10182981046450943836164) (lf 9328607239) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 65425170161687) (lf 8855301941074556616748) (lf 65425170161687) (lf 65425170161687)) (node (lf 103367511432038939215151174) (lf 136354475212896) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974931) (lf 6125012669280108625942) (lf 974931) (lf 974931))) (node (node (lf 86322065875085) (lf 14630469643) (lf 86322065875085) (lf 86322065875085)) (node (lf 1441187619047702560) (lf 112162400469046) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 6241869909) (lf 1130494776672829472) (lf 6241869909) (lf 6241869909)) (node (lf 2105581) (lf 8560036935707285307424) (lf 2105581) (lf 2105581))) (node (node (lf 12013854883) (lf 1008922871206674456) (lf 12013854883) (lf 12013854883)) (node (lf 1630405) (lf 1053965465221333050) (lf 1630405) (lf 1630405)) (node (lf 15504007331) (lf 1130512370872401982) (lf 15504007331) (lf 15504007331)) (node (lf 3227943) (lf 1071957877524906022) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335435) (lf 3473723) (lf 7969849217236121141290) (lf 1335435)) (node (lf 1035927981531652258) (lf 15435874328) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 129206509478091) (lf 7896161332227578953792) (lf 129206509478091) (lf 129206509478091)) (node (lf 135805726957799) (lf 1130525566756962392) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1433745) (lf 3424613) (lf 1433745) (lf 1433745)) (node (lf 16040452267) (lf 8265105201110486532124) (lf 16040452267) (lf 16040452267)) (node (lf 5704933395) (lf 8634112170965712289876) (lf 5704933395) (lf 5704933395)) (node (lf 16175177933) (lf 7453277316283856453644) (lf 16175177933) (lf 16175177933))) (node (node (lf 100066162565266) (lf 11543085063) (lf 100066162565266) (lf 100066162565266)) (node (lf 7010591510958326464662) (lf 8265105209906579554348) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882133) (lf 138001058463756) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147495) (lf 792716003158392854) (lf 8121147495) (lf 8121147495))) (node (node (lf 6375858207) (lf 1080949679992307736) (lf 6375858207) (lf 6375858207)) (node (lf 5570601027) (lf 8855473083357955145782) (lf 5570601027) (lf 5570601027)) (node (lf 1826911) (lf 138001997414436) (lf 1826911) (lf 1826911)) (node (lf 3449251) (lf 8560172043696106668064) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221601413) (lf 3342661) (lf 972874282441506864) (lf 13221601413)) (node (lf 90068884532267569981440010) (lf 8633850931400998748188) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 51132458688581) (lf 8855491103254022799424) (lf 51132458688581) (lf 51132458688581)) (node (lf 860263) (lf 7453151215494289850380) (lf 860263) (lf 860263))) (node (node (lf 1187981) (lf 3375473) (lf 1187981) (lf 1187981)) (node (lf 91882494649641645491191824) (lf 9150638988642703196188) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1744981) (lf 123159664394326) (lf 1744981) (lf 1744981)) (node (lf 131407411994831) (lf 7969903243938975268876) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 50031738707987) (lf 128649974464519) (lf 50031738707987) (lf 50031738707987)) (node (lf 94905178124558541550665770) (lf 8855491092258906521644) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 136904298930391) (lf 137998775910422) (lf 136904298930391) (lf 136904298930391)) (node (lf 206716307161176) (lf 882787995705966614) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 35736342732817) (lf 1116992771199516696) (lf 35736342732817) (lf 35736342732817)) (node (lf 5704884293) (lf 1116998268757737530) (lf 5704884293) (lf 5704884293)) (node (lf 1008928926708973726) (lf 1130534359494672422) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3326223) (lf 972870983906312228) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1155085) (lf 3211601) (lf 1071984267011932264) (lf 1155085)) (node (lf 26941055082509) (lf 954848888547131420) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854107422429315212) (lf 8486484170782192386124) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 59930564976683) (lf 8781325796003048243212) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 14161191059) (lf 3506553) (lf 14161191059) (lf 14161191059)) (node (lf 1466531) (lf 1008900880973905964) (lf 1466531) (lf 1466531)) (node (lf 990910679573217428) (lf 9150639022727563657306) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 132507192107185) (lf 7231979442191768993812) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 51129505521691) (lf 13691347020) (lf 51129505521691) (lf 51129505521691)) (node (lf 106115691372719) (lf 7822284278442500816950) (lf 106115691372719) (lf 106115691372719)) (node (lf 122610379350171) (lf 1130496975293464602) (lf 122610379350171) (lf 122610379350171)) (node (lf 2056427) (lf 909811792493494298) (lf 2056427) (lf 2056427))) (node (node (lf 123708011454609) (lf 1035933474257109016) (lf 123708011454609) (lf 123708011454609)) (node (lf 12027736550504854511622) (lf 981902372551442490) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 9445746397716005191840) (lf 1130514568956166192) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3277083) (lf 828755801064947750) (lf 3277083) (lf 3277083)))) (node (node (node (lf 6346382602072256233604) (lf 3391835) (lf 8560289158177139441734) (lf 6346382602072256233604)) (node (lf 3288719403) (lf 8855301932278463594524) (lf 3288719403) (lf 3288719403)) (node (lf 14966972615) (lf 9150666036628746534988) (lf 14966972615) (lf 14966972615)) (node (lf 9224435015574619766954) (lf 972854491231846412) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 10537312389) (lf 196615) (lf 10537312389) (lf 10537312389)) (node (lf 11437512780695877238806) (lf 7896125292435443646508) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610110881943) (lf 136354877866086) (lf 122610110881943) (lf 122610110881943)) (node (lf 811091) (lf 828750302432985110) (lf 811091) (lf 811091))) (node (node (lf 121506572181645) (lf 15435874315) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691389089) (lf 8634031089679745056822) (lf 106115691389089) (lf 106115691389089)) (node (lf 6510321741) (lf 138001058627616) (lf 6510321741) (lf 6510321741)) (node (lf 17249018097) (lf 7010555469509138186272) (lf 17249018097) (lf 17249018097))) (node (node (lf 1017911383730471075) (lf 14227767320) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 15638143173) (lf 1053968763756265530) (lf 15638143173) (lf 15638143173)) (node (lf 7315677253) (lf 1130525565012131902) (lf 7315677253) (lf 7315677253)) (node (lf 3457321) (lf 7969849215037097885734) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 286731) (lf 3391789) (lf 7969885243834116915238) (lf 286731)) (node (lf 3691372583) (lf 14362001432) (lf 3691372583) (lf 3691372583)) (node (lf 1663051) (lf 1117024657037197370) (lf 1663051) (lf 1663051)) (node (lf 1603338648525766692) (lf 1130514570432561222) (lf 1603338648525766692) (lf 1603338648525766692))) (node (node (lf 139275) (lf 3162463) (lf 1071975465952673872) (lf 139275)) (node (lf 4228243499) (lf 8043699236229295472668) (lf 4228243499) (lf 4228243499)) (node (lf 62128917192781) (lf 8855401042256591503444) (lf 62128917192781) (lf 62128917192781)) (node (lf 7315742797) (lf 7453232280287582666764) (lf 7315742797) (lf 7315742797))) (node (node (lf 1237015) (lf 954848892238331932) (lf 1237015) (lf 1237015)) (node (lf 105015777091751) (lf 9150503889449974857772) (lf 105015777091751) (lf 105015777091751)) (node (lf 122609976533143) (lf 666609718919331852) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023651) (lf 792716001010810902) (lf 2023651) (lf 2023651))) (node (node (lf 990879889489035404) (lf 16643981319) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 141300197695665) (lf 8265105215404137693238) (lf 141300197695665) (lf 141300197695665)) (node (lf 105180088500219139439820828) (lf 137999447359520) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 17248821441) (lf 7969786161343779700768) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 873787397950750852) (lf 3350935) (lf 7305766433879904206896) (lf 873787397950750852)) (node (lf 1333122667527847972) (lf 16107044888) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 129207314800843) (lf 116561118134336) (lf 129207314800843) (lf 129207314800843)) (node (lf 135805726941351) (lf 5534689831825006821388) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1433759) (lf 3408231) (lf 1433759) (lf 1433759)) (node (lf 1450033) (lf 9150566931048665137180) (lf 1450033) (lf 1450033)) (node (lf 102157552558725185994768402) (lf 128657088397396) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 62129856929895) (lf 7453340366678639755276) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 18143619768341) (lf 864791193341919286) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076653868811560468630) (lf 8855419034664868462636) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769429) (lf 137998105182220) (lf 66526963769429) (lf 66526963769429)) (node (lf 7986667575) (lf 972878684648833046) (lf 7986667575) (lf 7986667575))) (node (node (lf 10671579287) (lf 864785690750451736) (lf 10671579287) (lf 10671579287)) (node (lf 14161584323) (lf 128655075131446) (lf 14161584323) (lf 14161584323)) (node (lf 12913153249393488019486) (lf 1130496976098770982) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3178765) (lf 1044923081460154400) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1187973) (lf 3293511) (lf 882809992917844030) (lf 1187973)) (node (lf 8633859947400709554314) (lf 7084369465202851627036) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 51132458639373) (lf 7896161338824648720460) (lf 51132458639373) (lf 51132458639373)) (node (lf 925801) (lf 8781316788803793485836) (lf 925801) (lf 925801))) (node (node (lf 11879587985) (lf 3539313) (lf 11879587985) (lf 11879587985)) (node (lf 132504104607917) (lf 819749694074175532) (lf 132504104607917) (lf 132504104607917)) (node (lf 51132995510293) (lf 9150666042126304673878) (lf 51132995510293) (lf 51132995510293)) (node (lf 1080995317913600174) (lf 6493929535256949604372) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 120407194837147) (lf 963875879145439243) (lf 120407194837147) (lf 120407194837147)) (node (lf 4094124061) (lf 864791188308705334) (lf 4094124061) (lf 4094124061)) (node (lf 16711950553) (lf 1130507970141470742) (lf 16711950553) (lf 16711950553)) (node (lf 141303956185273) (lf 720660605190799386) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 53330676293649) (lf 117653516009496) (lf 53330676293649) (lf 53330676293649)) (node (lf 14295802051) (lf 1053954470104891450) (lf 14295802051) (lf 14295802051)) (node (lf 53332690018385) (lf 1130512369530224682) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277079) (lf 1044931877552914468) (lf 3277079) (lf 3277079)))) (node (node (node (lf 81000833945388945089052676) (lf 3391829) (lf 8560181067388035842110) (lf 81000833945388945089052676)) (node (lf 90673421238059478307602444) (lf 1053928081825677340) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6376005711) (lf 8486511192379956658252) (lf 6376005711) (lf 6376005711)) (node (lf 109412288176133265261609002) (lf 828747003226963980) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 14161240211) (lf 3391869) (lf 14161240211) (lf 14161240211)) (node (lf 1507506) (lf 11543199788) (lf 1507506) (lf 1507506)) (node (lf 52232775721031) (lf 8634112177562782056544) (lf 52232775721031) (lf 52232775721031)) (node (lf 9445818464107210014896) (lf 8781505944386189901844) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 85837127663781805736280084) (lf 1008923970718318603) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 105565935485086) (lf 8855301946572114755638) (lf 105565935485086) (lf 105565935485086)) (node (lf 9224371956933029675210) (lf 1130512368456482842) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 893021) (lf 909815090625413152) (lf 893021) (lf 893021))) (node (node (lf 1008911880453062800) (lf 1008918473160097816) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14430101703) (lf 1008926169741606970) (lf 14430101703) (lf 14430101703)) (node (lf 843875) (lf 1130534360165761072) (lf 843875) (lf 843875)) (node (lf 3490077) (lf 882806693175001126) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 548899) (lf 3359031) (lf 8560289140584953397286) (lf 548899)) (node (lf 127005338427555) (lf 1035951066443415576) (lf 127005338427555) (lf 127005338427555)) (node (lf 58829979639883) (lf 7896125303430559924288) (lf 58829979639883) (lf 58829979639883)) (node (lf 61029942616135) (lf 1130534361642156102) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 385035) (lf 3375457) (lf 385035) (lf 385035)) (node (lf 7449600047) (lf 9150503880653881835548) (lf 7449600047) (lf 7449600047)) (node (lf 12396716465226540220432) (lf 8634058127770183745620) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 7584194605) (lf 7231889365801174908940) (lf 7584194605) (lf 7584194605))) (node (node (lf 47832447000599) (lf 10469212167) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802102669463) (lf 8265096202707324796972) (lf 135802102669463) (lf 135802102669463)) (node (lf 8191327264458147414166) (lf 720652914447876108) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056403) (lf 7010510428015306260502) (lf 2056403) (lf 2056403))) (node (node (lf 4228128799) (lf 819740897712504856) (lf 4228128799) (lf 4228128799)) (node (lf 1153027620231119024) (lf 8855419040162426601526) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 14832853149) (lf 1130531060557086752) (lf 14832853149) (lf 14832853149)) (node (lf 3195139) (lf 855785095008075808) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630618117) (lf 3473729) (lf 8191210149419573297200) (lf 4630618117)) (node (lf 1400875) (lf 7084324429206577840156) (lf 1400875) (lf 1400875)) (node (lf 8634058124478226456714) (lf 117660629778496) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 8781695141208057757862) (lf 6124985642184786214924) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1187857) (lf 3391851) (lf 1187857) (lf 1187857)) (node (lf 4362477613) (lf 8855446047466539712540) (lf 4362477613) (lf 4362477613)) (node (lf 14295916691) (lf 8265123247394833252438) (lf 14295916691) (lf 14295916691)) (node (lf 13503521126143398363182) (lf 7453367388276404027404) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10330573015638421454868) (lf 12214255623) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 16711688377) (lf 8634085127377715462188) (lf 16711688377) (lf 16711688377)) (node (lf 12691792317210438565912) (lf 1130488178797658132) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 16577781975) (lf 7305766419586253045782) (lf 16577781975) (lf 16577781975))) (node (node (lf 14966579351) (lf 1053936877918584856) (lf 14966579351) (lf 14966579351)) (node (lf 15235342531) (lf 918839882200645690) (lf 15235342531) (lf 15235342531)) (node (lf 123710025195679) (lf 1130511269750145062) (lf 123710025195679) (lf 123710025195679)) (node (lf 3293453) (lf 8560289137286418513952) (lf 3293453) (lf 3293453)))) (node (node (node (lf 221195) (lf 3244363) (lf 999903583229689918) (lf 221195)) (node (lf 1417261) (lf 8043600157037493141532) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114897932) (lf 8634031101774372962380) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175145191) (lf 6493929530858903093260) (lf 16175145191) (lf 16175145191))) (node (node (lf 1812127763) (lf 3506547) (lf 1812127763) (lf 1812127763)) (node (lf 1080969475564880044) (lf 9150404810258172526636) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12544200348022960848916) (lf 8634085152666482901082) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 62129856913489) (lf 855765297221894164) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 981871590655615114) (lf 954875280517398604) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1564735) (lf 981884780365168694) (lf 1564735) (lf 1564735)) (node (lf 51133398212635) (lf 137998776270870) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153058410315186360) (lf 7231889373497756303386) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 87046201075363972919787536) (lf 131948912001048) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14295801989) (lf 981901273039798330) (lf 14295801989) (lf 14295801989)) (node (lf 12986944728738600517712) (lf 1130525563669954602) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408153) (lf 882809985133166628) (lf 3408153) (lf 3408153)))) (node (node (node (lf 95118293082253) (lf 3539285) (lf 999903577189777470) (lf 95118293082253)) (node (lf 130304007577741) (lf 7527136358968959959068) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731147) (lf 123158993305676) (lf 7449731147) (lf 7449731147)) (node (lf 131407411962059) (lf 8191048000041778364428) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 46731190542357) (lf 3506557) (lf 46731190542357) (lf 46731190542357)) (node (lf 1499191) (lf 8043645201829859950636) (lf 1499191) (lf 1499191)) (node (lf 47834326425623) (lf 9150639026026098540640) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153054011597586608) (lf 8560262109091584475156) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 88521223397525) (lf 14362435670) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356260897) (lf 8043699250522946633782) (lf 35738356260897) (lf 35738356260897)) (node (lf 9224371956382669815962) (lf 1130531060154433562) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105595) (lf 828753601639006240) (lf 2105595) (lf 2105595))) (node (node (lf 3422871587) (lf 1117004865827602456) (lf 3422871587) (lf 3422871587)) (node (lf 1035945575865442498) (lf 1117012562409111610) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7181492323) (lf 138003608961118) (lf 7181492323) (lf 7181492323)) (node (lf 3244321) (lf 972878685722574886) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 8560081977201117233194) (lf 1335429)) (node (lf 126455515504802) (lf 15033171992) (lf 126455515504802) (lf 126455515504802)) (node (lf 99740291233317385788735498) (lf 8855355995265201438784) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 108203214782563847118798886) (lf 1130534361910591562) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 81605370723245044590002182) (lf 3514795) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040468655) (lf 8634031075386093895708) (lf 16040468655) (lf 16040468655)) (node (lf 1728595) (lf 8855446078252865290324) (lf 1728595) (lf 1728595)) (node (lf 16175177963) (lf 8191120057635816423436) (lf 16175177963) (lf 16175177963))) (node (node (lf 84023517546408279781031942) (lf 864785695783780396) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802505322663) (lf 9150539918246993887276) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798001593970114710) (lf 765688910721662988) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1728691) (lf 7010555464011580047382) (lf 1728691) (lf 1728691))) (node (node (lf 6375596059) (lf 1008892084880637976) (lf 6375596059) (lf 6375596059)) (node (lf 1597507) (lf 8634085132875273601078) (lf 1597507) (lf 1597507)) (node (lf 14832804045) (lf 138000520839204) (lf 14832804045) (lf 14832804045)) (node (lf 3260675) (lf 7969849211738563002400) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1220741) (lf 3178821) (lf 8560172052492199690288) (lf 1220741)) (node (lf 90067113590792198824411146) (lf 8043555121041219354652) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921925) (lf 8855446067257749012544) (lf 44535388921925) (lf 44535388921925)) (node (lf 1908841) (lf 7010429357724455305228) (lf 1908841) (lf 1908841))) (node (node (lf 3288604689) (lf 3285391) (lf 3288604689) (lf 3288604689)) (node (lf 7583834161) (lf 9150620974244193681436) (lf 7583834161) (lf 7583834161)) (node (lf 14698569923) (lf 8634085150467459645526) (lf 14698569923) (lf 14698569923)) (node (lf 132507192090799) (lf 7969885229540465754124) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1269787) (lf 117653516009483) (lf 1269787) (lf 1269787)) (node (lf 33539064422427) (lf 8634112148975479734316) (lf 33539064422427) (lf 33539064422427)) (node (lf 14564384981) (lf 1130534358286712852) (lf 14564384981) (lf 14564384981)) (node (lf 2039929) (lf 8560145016600784257046) (lf 2039929) (lf 2039929))) (node (node (lf 53328528793625) (lf 918834384642424856) (lf 53328528793625) (lf 53328528793625)) (node (lf 1613893) (lf 1008911876090232890) (lf 1613893) (lf 1613893)) (node (lf 122610245099679) (lf 1130522264866586662) (lf 122610245099679) (lf 122610245099679)) (node (lf 3244303) (lf 1044926379994693668) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1269899) (lf 3457357) (lf 127555697705040) (lf 1269899)) (node (lf 33538124898341) (lf 100066027552796) (lf 33538124898341) (lf 33538124898341)) (node (lf 990904631520952460) (lf 8265105227498765598796) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1925227) (lf 7453160222693544607756) (lf 1925227) (lf 1925227))) (node (node (lf 10134659219) (lf 3424633) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 954857684640153644) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 9150621008329054142554) (lf 117112149942421) (lf 117112149942421)) (node (lf 13577312605488510992464) (lf 7969786154746709934100) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 18143888236565) (lf 1008918476045942860) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356211743) (lf 1116992771199549494) (lf 35738356211743) (lf 35738356211743)) (node (lf 104576584825608357357961242) (lf 1130491477735243802) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007723) (lf 8781415875692177211418) (lf 1007723) (lf 1007723))) (node (node (lf 106113677893777) (lf 954868679756480536) (lf 106113677893777) (lf 106113677893777)) (node (lf 56630687883331) (lf 1080980466318344250) (lf 56630687883331) (lf 56630687883331)) (node (lf 123710025179297) (lf 855780694478536752) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162395) (lf 1044939574134423588) (lf 3162395) (lf 3162395)))) (node (node (node (lf 112710479093893) (lf 3490135) (lf 8781623061066245931070) (lf 112710479093893)) (node (lf 129753983303820) (lf 8265006121918684200988) (lf 129753983303820) (lf 129753983303820)) (node (lf 13893198023) (lf 8855491109851092566092) (lf 13893198023) (lf 13893198023)) (node (lf 9224444023324234498250) (lf 8560009903114404757516) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 10182981046451145187332) (lf 100059182202891) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 11437260579116744491030) (lf 9150449846254446313516) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 103367511432038939215151126) (lf 128658296356966) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974899) (lf 6272586621870053474326) (lf 974899) (lf 974899))) (node (node (lf 121506572230805) (lf 14630871130) (lf 121506572230805) (lf 121506572230805)) (node (lf 1441187619047604256) (lf 7896161326730020814902) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6241869901) (lf 1130496975696117792) (lf 6241869901) (lf 6241869901)) (node (lf 2105565) (lf 6494019613846566944800) (lf 2105565) (lf 2105565))) (node (node (lf 15235080355) (lf 1035944469373550616) (lf 15235080355) (lf 15235080355)) (node (lf 15638143175) (lf 1080987063388209210) (lf 15638143175) (lf 15638143175)) (node (lf 15772442819) (lf 1130514569895690302) (lf 15772442819) (lf 15772442819)) (node (lf 3260711) (lf 7231979452087373643814) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1597579) (lf 3506491) (lf 855785096081817648) (lf 1597579)) (node (lf 3288653861) (lf 1080992560946429976) (lf 3288653861) (lf 3288653861)) (node (lf 120410282221763) (lf 8265096213702441074752) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407277777095) (lf 1130531064315183192) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1695889) (lf 3457381) (lf 1695889) (lf 1695889)) (node (lf 12819226791) (lf 117658213859356) (lf 12819226791) (lf 12819226791)) (node (lf 6107619411) (lf 9150621005030519259220) (lf 6107619411) (lf 6107619411)) (node (lf 16175177901) (lf 7969786150348663422988) (lf 16175177901) (lf 16175177901))) (node (node (lf 117658348609682) (lf 11543085067) (lf 117658348609682) (lf 117658348609682)) (node (lf 9076653869361651925158) (lf 9150548925446248644652) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106603545) (lf 1130507969470382092) (lf 48934106603545) (lf 48934106603545)) (node (lf 8121147479) (lf 7969786155846221561878) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805829787) (lf 1116978477548142616) (lf 10805829787) (lf 10805829787)) (node (lf 5033746499) (lf 9150620988537844842550) (lf 5033746499) (lf 5033746499)) (node (lf 53332690034775) (lf 138002265882660) (lf 53332690034775) (lf 53332690034775)) (node (lf 3482023) (lf 8560181050895361425440) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221666949) (lf 3162439) (lf 8191327243009885143088) (lf 13221666949)) (node (lf 96218878664867) (lf 8855211860285916020764) (lf 96218878664867) (lf 96218878664867)) (node (lf 42336231399437) (lf 128655746220096) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528037642343) (lf 666609716033650700) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10805715085) (lf 3408241) (lf 10805715085) (lf 10805715085)) (node (lf 106114751783085) (lf 128653330300956) (lf 106114751783085) (lf 106114751783085)) (node (lf 48933972369477) (lf 9150621006130030886998) (lf 48933972369477) (lf 48933972369477)) (node (lf 131407411994799) (lf 8191264172823892541452) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 85231410240267290920763402) (lf 128652189450298) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 94905178124558541550665754) (lf 128654404042796) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711885015) (lf 1130494776001740822) (lf 16711885015) (lf 16711885015)) (node (lf 206716307046488) (lf 909809593470238742) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 53330676293661) (lf 12214255640) (lf 53330676293661) (lf 53330676293661)) (node (lf 5167947781) (lf 12885426234) (lf 5167947781) (lf 5167947781)) (node (lf 1008928926708908190) (lf 1130500274902138922) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227925) (lf 1044928579017981988) (lf 3227925) (lf 3227925)))) (node (node (node (lf 24740152582149) (lf 3244369) (lf 7969876249829001691198) (lf 24740152582149)) (node (lf 90673421238059478307651620) (lf 963856087936090140) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1062970472097415308) (lf 8634058123372137234508) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 61030076801099) (lf 693631310845132812) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 10403111059) (lf 3539321) (lf 10403111059) (lf 10403111059)) (node (lf 1466515) (lf 1035922479140782124) (lf 1466515) (lf 1466515)) (node (lf 972894631594852500) (lf 128657491050586) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 132507192074417) (lf 7305766418486741418004) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 15944730714125) (lf 963886874261880843) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691372703) (lf 7896071254737473241142) (lf 106115691372703) (lf 106115691372703)) (node (lf 122610245066955) (lf 1130500273828397082) (lf 122610245066955) (lf 122610245066955)) (node (lf 2056411) (lf 747685501624156192) (lf 2056411) (lf 2056411))) (node (node (lf 864779649745649808) (lf 1080969471201902616) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 98531217821735768159698950) (lf 1008923970718318650) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1153045214564941984) (lf 138000521101360) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326235) (lf 828759099599880230) (lf 3326235) (lf 3326235)))) (node (node (node (lf 7526974222789667537028) (lf 3440987) (lf 8781650087062056714310) (lf 7526974222789667537028)) (node (lf 3288719399) (lf 9150449837458353291292) (lf 3288719399) (lf 3288719399)) (node (lf 16040714439) (lf 131955086458956) (lf 16040714439) (lf 16040714439)) (node (lf 9224444022773874507946) (lf 1044912086343516172) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 117108525670533) (lf 196619) (lf 117108525670533) (lf 117108525670533)) (node (lf 11437512784544503480342) (lf 8043699245025388494892) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 119311441649815) (lf 9150666053121420951658) (lf 119311441649815) (lf 119311441649815)) (node (lf 811059) (lf 7010483406417541988374) (lf 811059) (lf 811059))) (node (node (lf 720662262378037388) (lf 15704342539) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 141300197744825) (lf 8855392018564662329398) (lf 141300197744825) (lf 141300197744825)) (node (lf 6510321693) (lf 1130507970812559392) (lf 6510321693) (lf 6510321693)) (node (lf 17249018081) (lf 7231916398394055458848) (lf 17249018081) (lf 17249018081))) (node (node (lf 303139) (lf 1008923970718318616) (lf 303139) (lf 303139)) (node (lf 1777861) (lf 1117019159478976570) (lf 1777861) (lf 1777861)) (node (lf 6644342821) (lf 1044939575409836094) (lf 6644342821) (lf 6644342821)) (node (lf 3522857) (lf 8191210143922015158310) (lf 3522857) (lf 3522857)))))))
set_option maxRecDepth 524288 in
private def p36019 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43e470451af84a2344a8d6c75d174d46ae6d986151c0d1ea647187a889ff13fc2ec51a9817636d285ac7030eda42d446451a79c12451470c4d219a424514694515f8e06457c44c51a591c620028d1c1db0729451623e9144a343062c0ac809700ce467e3d988e10f4d467602a803500f9466e3b99199806a00dc0c2519788de11cc70351958f6e025a8c9c09707b61edc8c8c8d110851fe63fc888b108d463e02180451b61463623c85c29bb7376c8c5c615073e0f7a8c4c39f09e60f7a8a2c75f228946168a1829b004209328a2c5070b8538163af875d08de11cc6ee90f91bb5375602b8e049b8343e47054d1da28a45bc07a91851b8237540449145230a45bc8c48d1ca2f702ec234917aa2f345e404b518984aa1dc43b786eb1bd61b4c5a14dd5a30a37528c3c0370091461614f8307228e45cc10a5183a2fe025a8bed17d012d460646887c4a2ff1f1446887b6a2fb1ee48788110a2f7025c36991798f760af4406c799101945de02780511ab945b602a817b22991f0e47087c2a28b451414f871122da08528a2c017228a45d604d9173802e01223eec8b70fb9451614f836b060e4514024516d860e0b9a8a2c76f013602fc8a24089811245b48a9515d8a1a047a8abc17122c1022604480a122b90226044877122ae09da8aec08922de0a548ae8366a2e3238c3ec51579a5a02248b791671b2202c48ab8295009a093c3af875d049a36940108025005a2c6c6b8815900ca1e9c3c687d722e20d9c05481b1035a10cc7118d551c2e033c2a88140a2e302248ae916f8ee209e28b6c0890ee2026c04e8367058a02f413c516b91c220fa8b4c8e30f69459e0d182951be30e041b34089811237c28b2c7eb0395458e05b81c9012e1e463c887eaa2c31d7c0a7c057029d453e8a7815900aa34b28adc1a306fa0d9a58dc1a92285246e06b811c8fef1f1c45b87f68113456c58d8329011203d46e8836701360b3448d515b811203d46e8829512352c6e04480f51ba20d8c1bd891b9bce09446d2408981122c6c6f8832912360daa58dc08912360d9a044d15b0111246e14f8295123336f46f38233843e3692044c75f1236246404480f51ba21d743878705013606c40d681a90346388c6aa8d71019e08cc70b90f91c1e145c2798b1aa2bf23cc464515b8ebe1d743878705036206b40d48e231aaa35c42a88e1721f2456c707515d86f637c28adc51709e62c8207ac75d00b203d2874c05b21d145663cc87f8a2a700d402448af91d222ba710c309023938163af915281eb0a6c1244089a2ae36440448d71032635546f8809386120df41b14089a2ae36440c48093011a02243af8057029e054c0b7815502e2032406f8d371a5a355401580650f4e1eac3c687950f161efc6d281ff01e603d40088129077638841ff8e04a2af06243af818b031a35c46aa915580ae454e06f81528f2323843d942339ae236448a7914b009e1d7c3ae8551164a2b6c11981410fb21e443da809722a302e470d514f82aa055c0ac8d371a5a453601d807ca2971d7c3ae847108da452670790f91c2d451e04d809d06d5230e36c879f8f3e230a8a2c39506cd450e3af836580ae054a1b1c365014e0d8a8a0c3cb102b165c26d47a38f4620520fbc1f503ee1c6289fc545227b19443a6513b899644e6436873d0f431e8446e51378afe06ec2e8482990520dd289ac07108bd44ce09c8166a223444440b479d91ae1e744168372a2630b6c1745121836244841b3512f8e5a0cac3a8512d8e5a1e041968750a21f1df488747a58f4a20a2895c4a90a72449a894c4a90b32449e08084dca24b0dd417d91239052203e479880ea24302ac2e0511f8ca61b9288ec1bf06e9446e2c6877aa233043c17d51178fca21a646c886890f721ec47987e08fa71e843e9481f9106225c40f511590ca444e479887aa22323cc469510f8c9a1d32886c6530e9921c6479887085870b2c16180aca217166c03881d9030544263938523021e13da883c29b04890aee15d81c106f1441614c8246894b126c25283c3002220dc470878aa2071a64880c58d0846115287fc73921fb173c449c8d711b2224a87dc0c5009114561d58514a1f3016c23b83ab086543de04d809f0b7d43d604f80a903c143ce42290f1916e1f1a877c0a5004d43b630590eb8eda227446c88eaa1d311e421950e78e5616e2872c74d0e521cac1f750e3818606840ef50e1890202b286fc0dd097543762c9845aa1b71c1c3898510a1b3030c0d081e0a1af030c024488791c2221a86ac0d70209079e2c9845e83c7079c04d81e2a1a71a843bd50d18eba3012867c0c7070a0b4a866c83f2197238442d50c9852e1b2228ac05b08ee10aa287c5150e12143a2dec76f0ee6178a2dcc5bd015216e2863c76d06e6239c474882aa18b1c84296873ca1871a8485f50c19ca204ac75550bf8e1e42f62cd877aa17715dc3ac840d0d0e42e62aa90b78eda21ec85ac8f311c942ce0f98244a1631cec30290af91aa226e474889aa15b097c855c76d1012231447650a98e1e429e35090a58b261dea851c7590aee10342ac50a18ae6155a84fc0dd01ce060284ec71f0a4a1cf284dc7210e79426684c8343069629a284cca7d068e2eea84bc4ad095e009a84ac68f05661b6a849c75b05b20d441a1833ca12307cc14c821ca11f15cc3ac859f093e1552846c209044d) (ReplayFast.packedGroup 6 0x792926c85b091d487e12a921ea49701643ae829d049a00943af847b086549269068e08a48f352c6e38df5019e0ce40a252458f7222dc4448d771b9e16942e58dcaa4871d7c920c33917e148fe6c88e03229e0ce41278145001608da3dec7bd012d48f619c875d245548ee6a985511a9945267118551229148d69059234a473483470584671c1145263af875d229148de3af875d1bea37f487c85511bed456e8ad85511b9d48d66e182891c0534d66bb81571a6948ce2e58bfaa463086c16682ef06da0d6a710ce211ae148be3308416a45b1d7c2a88aa8a4170a1c90550cb8b96432a915c661180948363ae920ca4530a1c19c800d001e0514208823c85eb0ce45df42f185ea0bc485a522789e646f2912c2af1885465e8cb8e0f08d6385a911c15906e22a02910c7b3012d487e1b8833915a5487690782811b85363e6c78d7a9b833704709521b8ebe37242a88cd8a43335543af870d0e0a1d7411e8bfd100218d447190f90f6a35342378096a40b1d7c3ae846f08e64812465c8e911961c0a903c75f240e0d445f852178ebe30d290ac33906b5484e27285c50b7148461a889d292cf1dcc3af87050ede1d74387805100a635dc6e4915b21f213cc28b85df1b96172c4b3520f850e09f46ec520d8c521b2a905c28f1ba148262e58492a29711d48a54d8f9b1e1b7c6c852078ebe2e4a902cd8521f2360a3c8c0970f22073a901c24f059948062368096a3ff37641798d42a3fb46c45dc51698022025c8b4878ea3f7035c17451f98dbe1b0a8dfc309237d47de42183d8a3eb06bc27e811ea3e703ac175483b91a220ea8f8c6df219d21264138848a3df1b7c16951ed80aa1d741348248a33f467c04b51eb8f6a025a865c0970926432c3d951e99b7e0ce46ec4c3d80b230f28f3d1db06f1479619c8236a3c715cc24f859f0aad477e8e48096a3b31ae48eac76f0ee21b92697c349055e0de268ec7710eba09e413b8291049930f63ae91d4903323a440c4abba3021fba0dac2770599024e8f18d5723be357c8ec8d2f0ee61dbc3b8875d006e01248e0809d030634746b58d710dd61b4c50f8abb037206d461e839501260e4a8f1d1d91a5e478601b90d6a3bf47648d98d2ea3bb218441387b0a3b7235c41651d981d646ea8ebc773030a466c8e051d583e60a6412651d3852608528e8c73b239f1db446a88e911cd1ff646287fc930326048dd51cd802a00d40c38150a39703648e39142a39322dc3dc4981930246c48d7834f0ede00dc02480c501860e4a8e3c09b230d44ee24d852b0aea44ea3d0c7a110d9471644985d09b33087c6cc51bf86f60d8a8ddc71105d521f6474887c93031d744c0871105d646ec6b19147230d46ee3af80d902a2450c07e91b581360122414c2b706e5205e40b88f31051235e46c88d68f771eec04b516fa2ce45ba433c8e910cd46ce0629186a3630db48d6d1ad21a146be3ae8bb9235b1d748d68351187d1e961b987a5102d46a60ed8392a2f3015c3ae9178a30b06a41b551798496092401080a72285455e0cf9156a2db18ec8584dd5834e37528a6c0bf22d938866ae86611ad1385624085be9a3b00dc68e4e0d835a0c241b54db7817a467258dc0d91635366e04d80a1229934c66988d9b1a12055c6864d9b82c205646974d319a62355c0af8d109a3b1dbc3b8875d0092027c36586c71a27193c377478d835a38821bec75d0d861b2c366846122f10cb611c80f5812e45a440040938112024c021828306fa02dc6db832d00a6025c3d9878d0f4e34740148035007245bc07a890d043e344c6cd843f00d1243648691af1a313476024809b013a451c1948366865b024c196875d0ebe43e41fd82231c290cb60498d1d01121dcc3b8876f0ebe1d7438687050c6a1bac1968d3300b610cc2178019074a470422f4d33843e367a196c7730ee21d7c3ae809f014a02a4055804906d60d9c00c803500720cb48b7845f0caa10c47068d331675456e3af875d1b9243e46e3437d86fa024a6dbc46908de11cc8d88e109b6307b430a820a9b5f23443fa4d33a36a367a486c25d04aa36521bec79903460df406181df0092466c00a91428f33087c6b94795a2a63442049c089050634748d487990f2a06b4184809306c60dac1b680a301560a6c6d3811d1baa356c6ba818b237e1dcc3af875d0046035c2198d33030236cc0ab8661121a2a8c04b85510f6636e43c685bf0fd617140e647959a3a1e648d480890ee21dbc3af875d1a7e1e540c4818d032635d46ad915b00ae450c8ab80ab0536008c8b78d150dd636d46d3843304aa1b4c6d9866116791e663ae804b009e01446ad8da7035246123cacd1d1a7e46cc0208089237e0a0c3af875d012e1ecc3db87bb0f1a1e543cc87eb0f8a210c45c91c51b4e36bc6ba81a322b60df4055836305de46f48dd8db121f236cc3308db50da61ab26d7c041237e471c093812b1a6636dc01b83f907fe01242018db11b5e026c04f8dbb073246ec30783dea38f46cc020875f0eba044408982ef09ca0d8c1b681cf0b8a16e46dc84f30b3e36c466f90f90cc236ca8e2c75d00b20a6c124824d22de470e00b91c1817a01228dfc4691b6946f6020809722fe045a8d9c0c9019e46ca8ddc75f09ca13cc2e18db8a37302ec04b51b791e6205a706c6110c2a38328dac24f04a203d46e451b39636356a8d8c75f0eba)) (q (ReplayFast.packedGroup 6 0x1b7c8bb875f0e1a1c143aa92410b3a45148c786351a6e37dc6d98e071b9a385c19c8615012e2fa43da87b711c623441d0914e9a6f12448bb87f5248245148c7859d08c21b7c69b8dad1bea3714044839f0c2a464a8a7c84307b534de8c78461013e041c3af875d0672453c69b8beb0cc2364405c80970f6a238c3ec8801247e050a8a7ce1b234d34de19c918f247a118404f8dbd1b2207b405c80970f6a238c3ec8801046e08f4127840d229e04fc00080cd234234dc696803b238149069208df71c260ce491952418ede1dcc2ef92411bfa48f471152418ebe1d742a89241248635fc04485cb0cc2333a92ad2551bee0ce49275255a50a37f471183390cc24952942c55124863354330808889231d7414b8491250a498436583eb1c014a1624880c70e221c14387848108fe3804286928525470e1418f92a192ae0472942c53b03c9436686c9271a336435a700c11f12af005486b4491852e1b7c3b9876f0ee238040498d691ad6355c06280b909224984056914500aa4a542ef8d6d08b610342e589569c030a5c7009245818a02b490dc013009138063fa86df090212446e28dcd1a6a362c05c928e9b9b384405c8d849b8b37e405c8d7e9a6b154492147f58dbe45dc6e48d5d1b4e010c3fa8dd108de34d47008dc51b9237442378da700861d7c3db87b911a222dc42188891b9a4a146e74dcd9b9237442378d5d0ebe154490d85a50b52283429183f91b9938066e48dd108de369c02186df1c02371604b8dc51b95486e38687051b8e18d4278921a9c0337442378da700861edc3dc88d1116e210c4448e0108de15442d285a90b8a13949384d359b921fd46e8846f1b4e010c0628d5d0dbe45dc6bb8d35248a025c0589293a2a63462922cdd108de369c021875f0f6e23444219245250b45142e18dc709ca0e7c27883dea48b37442378dcf0aa2491269acd771b9237442378da700861b7c69a8097244f02e46e54d359ba211bc6d380430f6e23444218d351c034a141cf84f107b534d63dc88b711121ed447187d908de370c2a88d350b511fd6062875d052e1fd493086cb015a006c1f5811e8feb37246e584631b4e010c36f9177090211fc3fa80971b8b02d468c8d8f806a47023facdc91b8e0e7c6ae8dcf0aa2118c8bb87b511c6213420984370876371468c803923811b7e36f8287050a36b236fd2931b85124623f918f0902118404f829722ee025c3d987b70f72238446888b710b61fd441192a11b1e1b7c1778e010126358c6b48d6b1aae35b490385cb081a124436682d29c03118423f918f012e1ed447188010fb21ecc470885b0902027c14b82d3059a1b3412792a3067237e46bf92091bf91b7e230847f231e025c3db88d10fea027c14b86df1ab6359c0f6820b0c26489c16946df88c211fc8c780970f6e23443fa87b511c620043ec847f231e120404f829705a60b3436f824f25460ce46d68df51c0207b4309820aa54708dc00581ed028a36cc2a88db89b1f027c6c782ef023a00540244d8f86da11fc8c7848108c24a8c90a8d5b1ad635b46c78d66a54711fc8c7848108c236b46fc8dfd1bea363e14b86a5054e1d740f6820b0c1a184c36186cd2412363a950c7b9116e22243da88e30fb211846e18dc91aba372c6e78d770aa2172c2d18d3589ca34d294fc48124c14a76230846b241a37d294dc6d3091d4a662798b8c9a7b0bcc69e5297a52e355290ecddd1b7e19846f3520fa41e48746df52978cc23502278cdd10c2a369a276c4f109da42d294ac7730ebe1dc402b805500b6343422d928d1ad14a4e1458da6a44f1b7c6b7521785e6489a6a9c199033a354c6ea8d6c99ab36b4044875f0e1a1c143ae86351bea185466a48c7918e20d44198378a40f481c90b4dc18ebe1d746e04e059c0a379a948c4e50b854a3e2408e18a4831d7c6fc92411b954a3621d8954a517167493f4abb9576073a917c39f245d4a263af8bf0a50f1c3c38283d50a2e1dbc3b985df0ebe35dc6a085cb09e632ba942cdcf08fa371a941c195032e37f293fc7730ede06cc2e585df24fd4a066bf82871aed49fe3af8cd2a4fb172c6695273811236b43af870d0e0a0f54939527b908249e6471884ca4ef016414880ac885f016c2175275859202b2939c6350c2a33628f6c8411086238c468884d0f6e104c04b843b050a347c8f68dc2a4e3027c3888705024607941c2831e9a6b047c0ca80ab014a013c3ae80210192035c126814502820ce469a526f89f6178a8bfc09722fe044a931c76f0ee21d74931526d862a0daa935c0c124a549a63af875d0867016c21952678cc22d52929c2930159386e7088e1b0cc2494a930c70d0e0a1d74930525387aa1c34382875d24a636d2906c2a1241949961798b58a34f469c6a75257832a013c92b465b88fa120470743a190021f64027800d001e0e8409f823d046e15e41a6865b2171498e15086c70d9618843775261852e1b1c36586df0c61497e249921307b1496e92d8e0724bb118c704525b88d61194708525985020a2c6d4461f8ebe12042e184e5032a013c8a2861f1b4e495c6a0461f8ede1dc43ae829d0d8e1b2c30f86eea4af033c17991bca4ab36e4711870d0e0a1d7470592538c6a494630a8bfca3db0a448f64e03813e0b4a044c0891c05493e70b870d0e0a18d48d58c00a46738443b9876f0bbe48cc6c244ff89fe) (q (ReplayFast.packedGroup 6 0x50e02f81431b4e0ce430f89291b52369c6da87730ee209d422d8d150876095456a461f8286369c19c805f1b521dcc3af876f072635d41b88bb50aa2248c6dc414380be050c32d89290c3d24ae23191b88c3f12043af85c309ca167402192590ee61dc43ae827508b6187c19c892b1bbe349c12a8ae115b6103456a492b808606540278463125a346c05d809724ae1edc68588d112563482496c33908762b5412a82591b2d187e240875f0b86139492c8195009e36fc68c8dcb0166118c04b861f0f6e371c468892b873e47da32dc65b125300d486b465b8ee61d7c3b8827508b6196c19c892b1252377c70c82550aa22b6a495c77104ea1d7c68d8d290aa2243456d49298ebe10ec56a8bc304aa15446f1465b8ee209d43af8dbf1a32373c6e585510876243457f414380be49643b9875f0ede0e4c32d814312471204401c5bf0b861f1629d85e2828702f40218195009e1b7c19c81ed0fb61ed447187d9100208dc127919d0f8a05540a1813f019e48ea3edc7c71bbe361c70c80b724011f1e2318097017602e46bd47c5806a02f402a87730e0a1dc4387919d0102060422a80d707fe0fd48ae46df8ede1dcc2ef875f1b7e35dc6e78dcb06e215442e58c308cb71dbc02f83930ee61d7c38887050ee2116c0c1865b090212462df85c30bc613f419384908cb71dc413a87730ebe1dbc2ef86df0672196c2a88a6117862f9c5da8adb00c606fc68846df8ede1dcc2ef8dbf1a3235dc6e78dcb08760dc42e58c1280bf1b7c02f47979bf237dc3b987710eba347c22d81830876056454546df8e22471c17544ff806a43ea248c7730ee2116c0c186df067212443cb82f31b6a35d427f8d148f2f34ec6a784ff1a151b7e6e58d771b4e34646a0843b02b20bcc524465b9a52362c70c84ff82b210ec52d44f18b962f9a248c75f0eba2d545a7840d16910e8619c926680bf017c02c875d0522093406291728127467c034405f8e1a1c143ae805f01260f9c0ca8193250637dc6d68dc30112351c8a286610c6a37d466a861502762ff2049c3a11ac606646a980931a710e860ca81932506351c049d145253d017e8bb87730ebe1dbc1d0809307ce1244278805f1bee02243308de909fe196c36f85bf24de170a36fc3d5246e438a32dc47d248113fe0628385082334dc0ef405f8e221c14193833900be36cc9328d4c80bf1c4438283270dbe0f54062805f0fea0bcc91e8d5480bf0ce43af875d124624945a78b55081e154494b86610822033c6de8e230cb607b42e184e524ae045c3e387c5116e23443cb88030fb6004411b813f0052017c127815500fa34b2278c49101260f9c382870d0eba18d42788df71b5a37d404480c50c2a19847108cd489e31c14049870d0c6a12441f3871107420c9c19c84f11b66353470b91ab05e62d4a278c49101260f9c388870507420c9c36f917706721d7c27f892909e22d3a494c7050e1a18d43ae89291b7a19848d88dab070a2ee2494c75d05e6352c6aa929724a113fe19c875f0eba24a45f58b4f0cc213fc6de4929867213c427f87f5a47a36f227fd18f03da0bcc6a58d3b1a9e355494b861501724862278c7050e1a18d43b987710eba2d545a98661081a36f47078b490c2611542008e248923024c1f387110e0a0e8419386df0ebe370c6e48da71a823744179846f09220f54278847d0b86139492b875f08fa170c27d85bf0ee61dbc3b88dcb0bc602d468c84ff07ea115227fc03500aa031403f817b23ad13c63af915b1725124638687051b8e18d42788ba081271c4438283a1064e1dcc3b882970922024c6b18d691ab634e46b580c505e61fd423f80ad00aa13fc94a47f59ab634e417987050e1e4a7c6b38517253235b2248c29707421d7c3ae84910fea0f5423f86cb12520fac2e14929852e1c4438283270ee61d7c3b880c5015a015422d89291bee48dc6fc928d1a3d24a63af875d0672249449c893f126a48ec20682f31b651fd614b87110e0a0c9c36f91770ebe1c3c8c79261253e118428b87f51bee36b46fa8dfd1a8e37e41cf84f30aa22e146f4820907be32c48f686b9219e37123fac70f0e0a4a7c28b926106721fd4495923b125236cc7038e1305e613cc5a6492b8ebe481c5a78bdd070a27240878d4492531c3c38285170ee61dc43ae923b0aa236e470582f316aa2d3420684eb169238741ff84548feb11848c787730ede177c944923b0fea033c6d98e071c26373490b47f588c2154491d8db91b164a3c06782f301722d4404b87b50f6e238c46887d90f8a04fc0dd811089230a5c3888705064e1dcc3af87710eba370c6e48da71a820314179849108fe02b402a892d125613fe22d840d125112466a0875f0e0a1c3c94f8dc70a2e373c279855117090e863b9876f0fea12441f383a1018a2fa48a28dc11c02436427f4dc18fea12441f383a117d245141ea8dc11bee48dc044866121c737f46bf87730ebe1dbc3ae85df1bf2172c6674dc1a28a0f541f3833921c648f49198dc0a1c745141ea914924852fa65f490d924e2438a86cc7110e0a4a8a5f4c7050e1a18d4062875d17d237dc6d68df5011249cc30a86611c432ff409c8ab51a6f466c0244be98672493c3b9875f0ede2fa42df85c309fa178a5f4c3390eba48ac69a8e2287cf388404943a189221fd41d08e0107ce380492a85b121b10e863fa849108c2) (ReplayFast.packedGroup 6 0x1ed447088e310b61f64400823b23ca002c0f58145081a123c6d0433586de1204020804511ea352c0d79252846f124461e8d77046e372a11ec05f06de124461e91770eba0a4c0e084810d8e1b2c30686cd06da0b1c11e83390822103c19a449188d64972208c045122a08046ce4335850e03140ca80970f7222dc411921505de0bc68b991d2847b03141b78c3d1aee372c92d82379b8e02e4022839f07b620fc470885b091e10ec94941c1846e07046fb4237846e017c61e8dc91b0a1dcc3b884ff1a4a060c13b8d9f02b20964521423780be08dc9418c3d22ee0bc419a8d8b0172118c11e42f19c3234d46e5423d8ede1dcc2ef920b0eba0bc419a8e231b9e0ce433081eb127a03d607a823c866b1dbc3b985df0ebe154469a927d1aed08de941805f052630f48bb80c506de0e842088491046e0b34169824f0d9a13c46f58335017235f219ac0970f6a238c40087d90f66238442d8def0aa2153c19a44f18526031416986cd059a093c61e849107424a0c20780970f661ed447088e310b61f6440084f11c32372c2a8854f86724794005814489e34a0c61e84f11b9e0ce48f2823b0016123c206814489e34a0c61e8551240e0c2c923928906724a1a11bcc3d092210441b783a1081e08da248c2872502373c6e5855124fd1046149846108d648e2207c0c5081e361c05891531a4d103e06280b9016a1e521d0c76f0ee6177c0228dc71c1638246c183390b9624ea1b7c47f241908de0629283187a45dc04b87b511c620040a186cd058e0dbc6e582371b410dbe04b87b9116e208c3db88d110861ed447188010fb21ecc470885b0ede1dcc2ef8c3d05e20dbc1498c3d1b9e0ce491492310c1a18a41ed8e0a86df0cd411bc33903d6080411b4335a41235da178c75f1b2a368c6b983390aa213c20a1c0c5052630f43b882d122a609da02fc14300be356c6af821f1ab108ce0d791448287050c02f8232854b1b443088cfa846737646cc8dac838335fc6fe85510ede1dcc3af8df90bbe49f20a1c05f0286070411982a5034a030c20842a5854a49643b789190ee21bac5a9827305e2369c6c98db5067209443698ae285e30db40ca804f1b1e010c48689348467017c5a781c104660a9602c875d0186012400b80351a3a092a119c1c100be196a0e0c14300be496438887050ede0e4c15281c11b6637746c2804306e202dc3fa8e13035e0c9c49f8d4c83830a9405380a10ede017c1c981430eba07042ce81af0742092424882331aea1e646bd42338e221c1419392070a9e154c3aa836f06e246bc119865f0cb2103c69f8b6905e20cd45df440f843e34f45b44233846636f21b7c7110e0a0c9c90385531b5247fc5b4836f236242ec5ac92070272295c03d8b7487431c4438283270ede0e4c92c875d1246103c6ba8d771b2234ec17983a0881f481c0ca804f06e202dc8d7840f252e010404b87b9116e208c49586611b4e24fe1798b68925706546de8dd105e64852491c75d243a47a48fe41c18ede017c1c98143124624ac6d48d7b1c0a378c02181c092071d7c3ae8bb5177215443308e22854b1dbc02f8393028649640ca804f0ee61d7c1528db31bba385c6c2804306e202dc49f87f51292384a3facd85032a013c3af914b012e30d45df87b3027223843f581cd0b963842152c76f00be0e4c0a182a50fea24ac6c789029293200c02180590eba02ac124824f126b45ec10f8da09207167492c8195009e1dcc3af8183092202ac2df85c30b8a13944818d751b22481468880430166025c92b87b71a7623448a288432316360a481c195009e0dc405b89491a2a05644818934929306540278043126a0564696846f24ae025c68587b71a4223441cf861510860f7a49ac75f0eba24d2495c05f0286363c3b783930ee6060c248809d13920dc44a4892a93931dcc0c18d8b245a461c698492b86e224ac23781c116aa34a2495c75f1c4634b42a8815914e91fd63b7839324b236a46bd8e051bce010c0e08de31b1e010c0ca804f0ebe346c05880970f6e234442184910156170c27292571a8645146ed449180b21dc43ae82790491070692c8195009e1d7c2a88c35141a07140e085a5012e472444442a58ede017c1c9814324b206540278771054a2d4c491849100aa02f4056847d0dd6463c3e3833917d624ac3da88e3100227240f687f4939302f401a80550ee61dc411b823d049e19840408d9108aa0dc42008bbb0daa38923e3cdd11aee372c1b886d31885124602f81430ede0e4c5a987730ee209d40c18bdd1392017c0a1876f07262d4c3b9818317ba248c3af87110e0a12440f68043067249640ca804f08fa2fa447187b50f8e2fae70d8e0897d30ce40278801247a08dc12a8d2c97bb35dc9118d1896ab05645404b538eba48748f48c0482871dc402f875d0286016414e8249049a470c13c4b4f9b6634cc6ee41438eba050c05480a70d8e1b2c02f876f0ee2344a4e4cd75243e34520a1c05f0286372419c893f125237246ee877104ea349412a8ae6927f372419c8ddd0ede0e4c6c28371177d24e61398080926b073453d8a750fe2103c8ef492d8f72025a491c76f00be0e4c6c7861f8ee61dc413a81830c3e0ce4491892d0aa2362c90f8d28925b1d7c5da8adb06e2095468849238ebe35ec68d8de302b21544530461f8ebe36fc68c8d771b9e05641b8855114e9)))) (q (q (ReplayFast.packedGroup 6 0xf7602283dc8417010c10541178082045a089c04102250456020811482230104088441380a6104a033c04d00cd105e0298416867b1d6c19e45598eb215622abc7590aad21663ac90a086831d6c1a0433f8eb60cfa42bc8d91151215646c88749027236440947d191b21f42428c8d911391e6e474879a909b23a442a480791d2201a3f1c8e90fc51e2e468878a8f7f23443df484b91c2488233fc8e10cfd20d6470884a906720d44194821906a2082405c83510151ffe41a87fe8fd320d43f447d5906a1f52421c897112920fe44b8882907b225c43b4839912e21b2413c89710b11f9e44b87e6904b23144594823918a22aa404c8c510ad2016462889e8f1f23cc3c7480391e622b2400c8f31149129e41384a68feb209c45d47f1904e22323edc82710f11f6641388608faf209c41e47c7911622e23dcc8b711111ede45b87f08dbf238c36f47b591c620e23b6c8f10ed91ece477876c8f37239c3b6479991ca1db23cbc8ed0ed91e56475876c8e07233c3814793919a1c0a3c7c8c90e05161e4428586894f218c25340118f3600423c5c79300211b7e3c780108cff1e2c008467d86720654143835a8cf71d648f146798e5244fa33bc5992255198e02c91048cbf0164883465d8efa4432215c05b0855021602a808481030154040442d80b610b2218c05b0861196e3ae8678849b0164126424580b20912123c059048d092602c82488cb30164859424b80b2092a2b4c75f0ad1187e3ae867c8ad71d7c2b5456d8ebe15b22b3c75f0acd01fe02a807e80fb015403e408380aa020a2ebc75d0cf515be3ae867e8aa71d7433b414d80ae05320a5c0570295054602b81508a9f1d7c2b744ff8e52443a278c5f7004d13b6462880889231e0c3774439817e015403f807d03c20cec0ef44118f0e4292207c1a102390f9e8e3811c87431a84139437d8a7e1cac3a6436f83424a8219dc787214d0cde350845485eb175c0f1423d834a170a11dc69b04e906d6445882482a7209c428409791c21f5a044c04d01660974016806480bf017c02b875f0112067c4ab81528113017c8e580970ee601248e0809b0111050e00b8021236a450a04bc03700ae1dcc3af91cc8113061c8b0405f80be30f40448d6907ce0dbc6b3804508d6025c0a18d5f1ac635840618c3d1aba0a1c8bb80491ab200540148035007209440da8d0d1aca34e4059843f0332024a0a1cc3d1ac6355c0c78d5d050e357c05b83711abe0dbc6b38045054230f46ae91771ab209441be82250c4235ba04bc0891ad2017c61e83e706de359c1cf846b0542358c6ae828722ee03146b580970286355a04bc0450eba063c05c80970f661edc47088d110b6210c1ed860d0d861b2c3668481241235b2044c089018608de38882338092070601b82ea836b0684185811c8287454c0638293187a1dc40a183850369050e0e080c7052630f438887050ee209dc1688143002e004c8e98217064247640d080ac83830a4c3ae862123f1050e0638048811307046fb805f187a370c8bb8143046602243308d7f1b1e1e5a119d29d1afe062c6ec80b7187a483c1b78df5008a025c3dc88b711121ed4471884d073e370c3b787730ebe1d546fc92630902177c6fe85510b96438c2098be70b4619743318439066e0cec27641c18ede050c1c9805f187a07046ee8d851b920dc417a41c180be050c3b78393187a070411d8339046608dc02487730ebe1dbc04d809f100508ee3b787710dd61f1c6df42378dbe34d419c8de31b160dc448142338ee61d7c3b8875d006e00d48cd80391a6211745308a67081a296a0e0c05f06de0a840a1876f0726065461e920f22ee1dcc3b8875d24c6029404f84810c3e1b7c1d080350fb61ed43db88e311a21f6440088432452070436186ef0802115449c41c1987a0dbc1d0860d09220f6c7058e091b0615449454143838237dc02f8c3d1b8608dc04486611afe1dcc3b787710eba050c6fc86e5080610046fd85e308aa37cc2e6843718d107060e0823b0466017c11b8e17187a37240ca923522ee1dbc3b881431c2237343728469012e08f42074233808201146a682331c0d103e06282930f6a1ee447188b71002208c8f2840f240508f661e8dc903d6367a11dc23700be08ec11e923d22a2364211ecc3d244e35da11dc05f187a45dc0e08237032a48d43b78771047a0ce40a186e504760fec3ae9197012e011449e86611c1d08ee19c80c505261ed43dc88e3116e2004411840f059a093c11d91e503d619846d2440f867203140ca8293058e193c918433587d6144a11ecc3d246a1dbc3b88dd11b9611bc11e8dc702860fec372423d8ebe01141cf80970f661edc47088d110b6210c0a186cd24bd08de0e0805f05261d74240836f0d8e1b2c366860d046e37dc6bf929d1bf237146fa8045073e0f6c41f88e110b6124c24785cd086e37ec1ff8df2846f017c149875d03821204365860d0d8e1b341b78c3d22ee1d7c0ca82371b9238446e68e07050e011423280970f661edc47088d110b6210c249921307b908de02f82930eba070424086cb0c1a1b1c366836f187a45dc0628491047a0b341278237050e0ce419a840f0822360c1cf83db108235cc47181eb10024792208c287049e0dbc24882930eba1b2c30680b9249236841cf81eb23ca201442483da881f0ce4143824f0922065436680970f66) (q (ReplayFast.packedGroup 6 0x4726349834904020abc13351c3807a0212471c05b00b2238a8e0c2a70db146e639491b18f021d3a8d7c865235721c427b51a78b0603bc88751a18b261e1c441519f8402182a8cec0eb0995441e3439106a16b179c85a4e238a7e388a79ec05b00ae163c2b54e599e7a396421b8e529e7b10ec21f8f3ca32f1ca43a75193803a08528c7c71705d1462e6e885d0a2a7164c8a9518980b6015434c845a8e071c0c8c2c8390991460e2cd845aa2a71a748a949558b0a15e44aa517f80aa016413b517b8a82136a8bbc05500ae16640808184a293015402b9148a2cb03ac0c243358e5e0cd28b0c5910a6a357a3e3d01304ba3a32357c6af0f8e1eea68dcd1b0f2945762c481e0a2b7456c12c82511d35428605280a100b6015c85085c10ad5456e73c82551f85454e02d805508b545462f48604a29f473c8a5c64b0e7545262ca81db0305451604c921aa27f10342aa512b8936132a882c05b00ae162c88251278dea132a88cc7272231443e24c851f0995443600d80130209441e2f48231081a19a2882c4ab0ad9438e3bc8182a1b31a7c13a481d904a2072461c8c30f2d25363cb88050c0524ce4a68932a16709d4739c0a301320b4a70bc2fb0f461cea472c8e50bad057e0af8e169c271c84859415f9c263b340af8e72a1772064408494d86a2253270bce171e9542ce17d873d0f471e8c46f50a180b6015c765c4b10ad939563d084ca9c471cac3a84e218f3e1e5a6a7cd4f0f2938766c184c89c371ce446a8e1991361e6c37c86049c2f3b2c0b08e689c27055c0ac8e369c230a640f982169c1f1dbc0fcc1f903f61c62705c87d11221742704c04303d219fa703c0c7070a0b32702c61507b937f6189811c9bf710dc2228ea69bf3031c0d180ac9bef031c0d280ac9beb1a2c6d84df3a15e1cea6f7c5950a6a12a48934deb8bd218226f3c43b086e38e26f1d09b0692473a6efc6d90adf1e7c46d42ff8ade1a6421542f785ee1bdc17f4ddd8aa2104a6edc6151ca937663ee87ad00cd374642187b29b9b016414d80ac9b971a6432d4dc7853e08526e2c0cb019e38a26e1c0e506c93706020917e9b7f17cc39887189b7b027c04e86c6847309f40f5825104710b560c69183022909be13780c101010b3e16a809d059d36e62cd807b030d36d614a836a9b6729741a58bb09b63179c3024dad8932146c2654da98f021dea6d3c5910ef536962c88d129b47164426d4da18efa1d3a6cfc4b10ad1367606c814a9b330f2c2714d978e0a1dea6cac4ab2281364e25584da9b231a5c3bd4d8b90a222c26c3c77d0ef536163cb879f0db5360e41c87b29aff1dfc3bd4d7d8ae617426bdc58b095613726bbc423169d34a63428d289aeb219c44d86030dfa13226b9c581077a11326b7c3b7220535b625584e09ad712a426f4d658f0e17626b1c7830bc535863cb88250cd1357e25484dc9ab31e0c3bd4d578f0e076c1c84d558b1a108c2b34d538fce1eca6a7c8690995353614d83669a971ed442e4d478f0a1dea6a2c1c50ba5112e243868d0895350e07f84e09a4315fc6904d3f8a4e13241db845e9a7b12ac2b34d3b858249d2688c5751a2134e68ed83749a6f07640e980ac9a6b031c0ef4d3382020baa698d1cf0e7134b62a2865c9a4f014c0268d269a53014c0288d149a4f121c2254d21809e013468fc34b1a3b06fc0b44d1b91ae1cf268ac5e90cd1344e3c3877a9a23126c2ac4d0d85364612685c055017e02b266ac58d0ad91e4e30b88230f2532c62178433074a079a634c7a91081218602084f310c243cc08b4bfd8be2154a1adc28106e21eec0da835a97d702cc21f802f01252fa62ca818697bb3b0430a8eb2976b00d403f45b58b6a12c42b348a98d4211723f6c09f013a22a42f0c5f10d8d176e2f087770bb5019603287ed03952d56072814a96a7069c08e4b4f896216242d5856682df03640cf816f0295272605a802f088a01a24b3c14b029e039c2b34957834607924a4c1b10b8113c62fc84f0875f152c2e143ad875e0eb438c493f83460d9a07ac051050e0ce407a493d8b26115249dc38b0ef524e625484da926b0e1c3bd492b85b60b9a491c47d07dd2466233884a922b06bc08e490d8d32187a481d12306e523d623491ea8f871f0c8b248f3852e0b32478c0a703bd23be34e877a827f0ce40ca813e91db1a7c13b48eb8d3a42f2474c1b11191239e08280db05cd239636486c711c717c430f48e18a6e12a48a048d98b9a1232468c39907b11ad635a80ac8fdb1ea43f648cf8b021db2466c4811151232615190e0918b1a5c30f48bb888a019a45cc82b06e522de2e681ca9167027404d8366915b13cc08b48ab90964932454c2a30d9122963dd86ad8f8e1ab244fc3a307dd2276272860d07dd225e309889587320f6a446c8330ed9222e345879a91130a8c1b3488590b61232441c6990ef51efe875860881e701943d587bf01e521e63b6883306e910e61d483a70e310c9601d817b08710c7618e870b06491fe63fc83da8127013404944a581624682251c4a3094921de233920890eb16744b3486d80a648ba431c0451b61218623691888cd31d5c33446678eae199a332c7570cc915563ac8554827f013c09f4069809a01a2035c04d00d508e602882388283013c0a04145809e05121edc04507b501960268064882b014c20a43d9808a0f621efc04507bd) (ReplayFast.packedGroup 6 0x16145385341837e21e299fc2a704e54cf641c84d0a6771c7c6175339836604ba99bc05d04f14cd631d873aa6671a448ff4d839b061342998c72f0c554cbe1d5847708594cb601c8404a6571d5c2f48685265343ac302532785461baa901c7570bd21a1490153258e5218d2991c72f0c69224e2e888930e714c86458885123d94c7e0b785dca63b0d4496c481f903e0d0298dc0a902394c66148824ca62f0084011824d015610ca983c0a701524c1a933d26706f14bf634592fca62b00841b251e7a3ce1cf268ac6851a294c4e09b8d10a6230ecc2194d3f8b3623544338d3ea61f14f4395850ca61b133c985c83911414c2623d829d260d42de85b8d10a60f09340128432a60b069c06f814ca607147468d53018c8a1b6297fc47b0d8d4bf632292fb8f364be646a873ea433486421952f79aa605b297ac5e70c721a2c4a652f38e5614fc28652f1896a1c6288ac49b1a22445426452ef9aea2352976c0bb1155476e8ed873aa5d7444c44752e981de44ea2efc7830bbd4b9e1628278a5cb029c0f252e391261cfa970c6a719414b7e3298876a5bb151c2ec52db879a117a96ccd3921354b5e0cf80aca5ab0b1c94a42d580820b526b0c7571ac14b4e345876c9b17362c30252d1856e3612965c29105a54ab646a8738a52706fc0b3526183e60a6412649f38a4227ca923c7570d0a491a925c2f31fe9491e2f48d60a41b0a7436352098b2a48228ebc58523ad0656296920c80cb02c403240f5832a03d28ffc63b23fd0c963b88324a45f0e6c91748618336218290ec6852559232602a88c8a2670d1c899515d833e4572034c02d00d1065e0cb921ca3c716348f14e0588e6381245dc0b5117537e614a8df89a4f1a3469348778d3a1bba43ac0b910ed21b6083887490c711ac43642898512218a8bdc59122f50c0e0fa8302a487118c94952298356491a8f8c1ab24d9472e0159260a313166c9214df5852e47c26f5c593231136b60d0811e9ae31a146f54d69835a48a26b3c6832395357631c8df49ab715ec6d64b5381be2d4a61ec04f0eba1d7c0298d6921f2359c0288d5d187a356c9258d710e1a1c14965414f8ebe0544011875d029e02a421992cf8352017a910c1ab2441196614c865892a715cc2be8952a59b120414e80aca597185431a897ca593121c2e7509d8f424272963c5410bb14b1646b873aa587076c8f452c18a6e136a95fc63d04021a4c6d852bd8526086a114c63d04021a4c1148db12577226c3fd43038606086295cc68b0c050bfe17f865aa56f1b6c2b7873ea56b0e1494446c588f60a7433986c4a56712040d885be8ddb07b43764db39b660d0c1a38a70a5630d0c1a38a72a55f2a7c1a38be4950f15d454352ad877a37aa63bc68b0d0a1a4463b4a878b06160454352ab8b2213724f6c9ed077a27e2954c0c70bb54a9e06282d2a443039c91048c9817a23225dac0bd1769435601b90d4a54b28c41de8a32a54712ac2b452a18356367294fc0b508d2024a899c57922654a7638c8439253317d401352978af6149c70d52958f0a1baa949c39b086e104a331c1f30cc54a3e073856506c94a36167829104ed491e23c9246a5171a642fb84210aa545760b9915d02994a2606381df03ca0b34169912b8b2a1b0e3c1912a8d831b0405586c2a50f0a4c10b4d4b807a01f23dac445005e02d423283991a96234442091910f6a217c1e185290919352e222802f016a147c29183c31a96123264cc51f0a46149464c410d87321194222802f1392024c3d5810d23220f62942c6910c0547fe38e85e723fe1cea941c59b030d4a06198927f85b60baa93ec59709c149d638582eaa4e715d424d84c8a4e31e7439f4dd19ba2174a937c54b0b7549b62b1814c86d30dec1b45267908620c2932c4f30225498e159834906f149860b080b100cd42fe85f859b09c101a612e8068a4bf236c39f525d8462424a92dc7a10e7d496638b870b0a2d495e38f873ca2571a7c3bd41f18aea44aa0f7c1f103de1e3a92ac7390f1e234a928c845232243c48ca80050225493e2f486850c09493638987070a25129602784a48c67179c301462f8c661c1c3174f49831a3d22924c4230aa5491e2b185bea4871a8403d845ea4830e7c20951af8b161dea8cfc727093246bc266410b8d26467a084c10b021245a291fc68b231541fe24c84c8a0fb0adc1bc45e18c621784319501184161fdc08b5009a0fa403c804860f202141f691f907d0c2241fa91fc6130c2a422a91ec58f0ef548ee08082eca47321c444752378ce619d43155125832606548925235a2460dd2919c7130e2e07f2918c58f030d48be2318437245b104c1e1883b109d48ae054809f03c948a614f926ca44f027c04e86caa4470e9421552218ac20d9290fc1f7042948762a88144a437064c0678116a43312cc90bc3b30e31485604c83a5007e009a376c28504151ba637487750dd9484e0ba8d9ca41f163420d85b4a41b0714905cd390e7d48260c18be9240b03641b2466f88f619bc1d9842ca4071e5c4128664a403209444051ff91aa226c301487b90f605a28fec4a923f31ccc38c51f78a8a45028f6c5e90c0547a62ca85de89871bf42618608a3af0d348eb51e58306060401d8080a3c7108c22e51df8892476641388a0a3af1a5403187971012113a8e7c7330a19473616f80fb05d5472e35385ef0cc9))) (q (ReplayFast.packedGroup 6 0x15a2a4ec71f0e3a3302a4dc68d229d526603d8276a5ab1a6c3ae85951a2530969bb92d493c327846125493a9261474a49852b13b1525e0d985e2a92b14944fc5493983a14944eb441988324372512cca9144a147c66349e1985a147c4f04419996210648745491963214ac4da548fa91e147429589aaa91f2c2c29289a8a9033654a40548d893615d49f4548b962e2c7c28f89b2a913144c48a850ca90f4cb402454858e3e3322a41c721175552062ca83cb2282138c25694810eea117c22a817b21d2176aa40c5950bc617640bd90e908ad51fe11784070cd151f62f48664a8f74f1c39c5479821e3c9aa3bc64f0a76512aa3ac7310c5951ce3ab8ca6a8e30edc8ff546f8a76358aa1cd43924e551b62ca85e2a8d7151c6b153e9a7d21e628cec86723395076a0e8266a8d30cc41734391865e0e42a33c7290efe151c89e54658efe151c2f15463813e170a129c6390d4e094aa30c59909b9480690090a2a6374fec98d43958f0a0b0c1ca53b38eae15dc9d9545f8e5e1c6494cc5f32531517634e83cb08a9516e9cd8026a8b3149450b54578a56285aa2ac7212899514e1e484e0a8a31cbc94e544d8bd21a14a26425784ae18128d5d1ab11a5513e0878efca88f1a14a234d5f8a6e357a42ac49f10a95136324936ea8970fac2025449856208b2995c3bd267a487292fd1dd09191e7632282b30f394546985927284af201492f42538d26094c3cd8799265622fc40186d904a25082129c253117e226c457915104ae5082990d321284142be10090af0e7d511e39c90afa15e4542a22c52b0a3a27faa21c87111a52156393810f10a9510619882e890ab167c42a543f8e4e32f2a1ed30b2439215642a8556a877228c3ff908ca8734c2c6b8543786560b9aa1accd30aea326a6aec8511ab94f6e9ed8cf2a86715ec2b98c90a86314e46af542f8ca20df2a11c59b28454d663be872d06564d62705c5730a46382c847542d8e5614fc32e542b890e37426c5c2b72855096e29f875284a717a436c825304b6362ca10542b8c8e1b62a14c34927a94e8634293a0a84f338c33d8cc8a84b15ec58654238d3a361aa10c5e90ccd507e3ab90eb23d90996132941d9016228a463c8c70db54aee95d822c845308241144b3d856e2cf2a0dc5ef0e4a1a9ca0cc2090c2d215642a84f6a82f11ec90b8432a82b133c98591eca827043c0994449881a1122577c20115dd0eb61d683eea8230ef4939940fa616182aa06c3bd26f5502e288851308fa16fa88ac13722295026150921ea80f027c2e054058b3a13daa01c64b056e4adaa00c0e302414ffe42a908ea7fb12cc1f183b4a7eb14b49fa535f869207149af876ca7f711e42174261845e09829fcc2b10db14fde2598718a7eb121c32582b1256d4fce43393f1a3e6132a9f7c40708a94c4e2039312a7db101c1db8454a7d70cac89853e9a226155a9f3c1c523154f9607e82eaa7c74f4c01e8184a213127c2cf9108a7c30adc36c53df85661b6245ec80111794f762c08c6aa7b71a9c67553d98eae340a9ebc47908594cc61f59330a6071c7c98153d5838a0de287ed0fd0e79216624d8858a7a706040c280bf01014eb63ab93ac991f1d643ab8c8ea7a3326c9e7c52d13f9496e92d84cca79b0abc1b953cb883611529e4c4790b8144562ba9114a78f1c8438e8ba0a78b17bc3538666a78704042cc93c189c24efe38b82eaa77b26cc2918b1ea0df027c2dd4f959f2a41bc2e68f989f2b17242e38f94a7773e5c83685cb20e52d7e390871f16bd4ee60f28182a63743e4217931b0a2d4ede0c08185017e07929dac71f0e422e1a9d9c7992226428a9a3d3470d0e1a2458453b1895214e426d53af826e15629d6c75919bd459602e9164a7571e6c4158378a75315ec2b98c8e966f47fc59b53a78afe15f454553a5874a10c242ac85510fd4e8634593a0a7471c845d353a18d262cf203ec03b00f94e7e08e8516a52715fc949539d8b3e2e329cdc7310bea1c629ccc0c100f94e5e9cb8cd10af22ac29cbc5730afe2a9a9c8c7130e124e429cad3950ae615f4632539598de15dc669539394ea15cc53b5391842218d29c7c3b71be54e368578738a717018c68e53898e3a31d29c3c3b71ae14e163978718a7074e0c547857d15614e0e2c2857f18d94e069c08c130b0a29da9c0c57d0afe29ba9bfd37f18de1614559537f8afa15fc54852d5992215dc62a4b0d961a15cc5874c8d8d3e4b5254acc8d0ae615e454a4c8d991a15fc549479d8f3a1cea6f9c6851be647b29bec6930f354dee8f69185a30a2282550c583154144d62cd913482f305e413b4ccf8aea15ec66753798d220ef470e4aa18aea15ec55053778aea1604632537590a220b29b9c3bd1ae94dc61028630a6df0804858536d95a22c8408789b4a6d7164c2ec42f1818a0bc29b4c22f1a294cf699e88a0a6cf16043cb53658ef21dd496e53638af629429b0c80111a545b62f3871d22d93ede31e82091f6d4d7e4198d2ea6bb12c48e7535b80ba05b29acc64d0e9d4d5e43787d502694d56087886f0faa04ba9a9c72f07d614329a8c64f0dc94d3e0dc8d2ea69b151c32e51d9889a47648f653358e3a4cd29a5c6530ddd4d2621692178762485a9a3c6930d222c0a9a2c49709954d0e855826495132a249a18a830afa2a529a1c57f0b0a312a544c5810af6160c5444c0d981a) (q (ReplayFast.packedGroup 6 0x57362cb84e2ab97160c3cd55c98c8a507a67cc64919f115be2b786da99f318f43238cf8a327464c05655c785461b1a089c0cf022557160fc8244ab8711e491141f383e6188410b55c18a96053219fc2d9067d56fe0d5814aab7b06bc0914e6380a2013c7314eb588d211cc75a4abb831a56ec55d8110ab77049c71a47d78fae1ec2adcced31d9e088477255b78d3652b2946c74d0cba1dd494682d295572aac4cc81c514f156d63bf85e2916f02e445b53bb9f2a4eeaad9ca5104122aaaad8c1f3053208521f3c0d707cd4edeab5821b01c6029c08e4181a76e06840c0550181be5402ad7c0c303c956b623b83ab07dd27664ec81c5037e26524ecc9d9037629caad5d5ab1872278c0dd8a80ab5756ac55981b9142d56ae0e281bf1341432614b8e03219156a61d293d6ab4f11d423485ceab4b010402182fcab471b5c9219420ab430e3cacfc77504e5186631d8618ab3b1a7c139559b88463352accc0d70241565e150821aab2b06b409155938b5a1762ac8c52b0b06346a6bec59f1af9563e3d09256ab1b118c247547d8efe51f2ac5c57f2315096e395825aab1316443c192c69b430cac6d04e1b8c8a1a2c70d86f30de24ca2ac3c75f0b1e361a9abd35709a1561623c842aab071c5c3858510a91f523c4d6852713512c5e58b8b330a5226caa47c52d0a562c3aa45d48f291556063ae86991b5155fe2cb845eaafb17c4316435f86be0e32abdc4b50a2544c61949130aaf30d1c3cd5577865224aaaa4c8252a9155d61638d1d8f0a0e4a3f0c2d90afe0d1c68e83510fc246dc19f511b8ebe446aab9c58506964beaab8c77f0a8e1d32ab7c3471ba131e63488c78aadb067c0a5529b81764a6a6f8c1a31be155ae0fb8218aad311c4468556788ca13ac468556580b20a64056556388d60e7c1ec5561849209140fd8552aabf037c8f8438387061dea456c19b115955761cc84c507853e26339920c9df73e247c084f31df54a8e2c592a2aab71d2c781555986a60dcaaabc57d0f355556339842ca59315f49645553827219eaaa8c2d905f143ae87592848adf15bc39d554f85ae1e3aaa6c4991cab395439c554b85b20d4417c5549a61208bc13955478d3e1e1416386e6aa8b043c78944d38e32134c175554382120bf2aa0c69f0dc209e2a9fc29d2a6f07e4126529386964a4aa82c59325b953ce09394f2a8fb1caca9b54658b1e54129dcc697277122a603d88a8a8bb164ca3254218d0a51f2984c68528414b0e2cb945c95431e1c9614a9595422a5296fc673261147b63be92de91931a148f640b383622322034c0b300d1478e34c91e29a4f15f46934d9f8b12367aa4fc58f293d364e2c58d92aa7b035c6d65251a1f2017a086c041021904260208108a2fb01048be5125831644921adc18f06b51166020925088af11643bc8456a9e70634a7942bf858a0afc056553b8aee1e52a9cc1b9222d54de29e874c8bbb15042ee5535856e431aa99c2df05d134e669c873aa22f15e424d80ef0996445c8994df7852e37daa98c1bf0afe1742973c06f25cd54be32d86590c69405602b80552029117602a805b08b954b6a6194cea94b015c02a809901425292a95ccc519e2167c66f552986a20dcaa93c7090e1603a2a92c0bd0101546e2c7951aaa47028c01346278c4e1c62a90c1db17d1547e24d84ceaa3b06c41b3551ba94e15b42da81ab015954663988630aa2f02749725515833e0d92a73d4e71889544e25983b4a53f00bc94f53f78e664fdaa88c27704f20b041265315830e060c07c93149b7f0b6c6df550f8a5a312a187c30f0e315436118825e9b3f16ac6cf53bda77a2ccaa85c75b0eae3012a7bc7590eb62fc29dcc6b30cb54bc639792f0a62b015c0135013a62a0912746d15b20263a3412e8fbaa02b026405093b89f8b524c64d858118dd3ef602d94f69cfb39f480a8e9f04b23f1273ece7d04a2097474a4e7d9cfa09547de55098af6174aa83c0c703c9541607c81490309527e0a4949ea3f312c48fc42cd81560b32a81c291052e196aa80c1a7023d08b6157822ca9ff0d0c57354fda0e2172c83c42cd813e0b3245dc02f117553ee0d48364a9f3060c0c380570286036458d803f00be53de1d28026a9eb044c002884aa9e7032c08954f1858e09e2a77c527138953b614d824ca9d749a402f54b9876210aa371c6e329714f361a493cca8c7026ca3153c9a79215b2a74c2a30d955346a688b44a9cf302c1a88baca99b4f94a6654e585b647e2a71c41f08a953862cd842108a9537e2c784b90292537c9eb856ca9bf163ca538569085a052487754dd828e15a2a6dc34506922efaa6cc73129861c62a6bc351180953565df8231187d40768168fd504a24072a1ad43328690c8e19194d381c61c62a68cd030462302aa67c73325e1533617594cb81f2009aa64c2dd05be009aa61c2e12985531e25894a6a98b2cd4595859f1641530e1718026a9831b2c37454bf8542085aa5ed1cd05d60b7401354938af615f462a52d986a20d0c96c49e1a9262782a5dc5951ab14a0694082eca973413481083711f2152de50694b58b3e281aa59c07b230552c65c18bdb2126309aa57c343068152b62ca8d7e81b7036c06e8718a9570b8c18f54a9834a1702454c59b1151529e2c78566a94b07940bf54a397560d4460454a181c2144a904cd37015a01bc904549f8972) (ReplayFast.packedGroup 6 0x1b4c97656898c425a1e722809f0136027404c96772d0b089471956838daa38faa69c0e129a5432e23390caad030314b3fce332cfb0fec75a8e44acf71e0c37787791ac553d642f885b230253d2b3bc0c50159557e5f4955ea60b063c140884aa19f052c714441780a20a1c8ca40df817206cc1cf804508c6014cb3b8e3303e6433c427885f232a063c0c8818d031638dc7218e271c52037c20b965523ea390220bc05708c61b343698e4711d236f432b84170a964c145f492b2acef59dc72184011bce38e406280b908c6100c0248e41002a236442f91912ac6559c2728e272cf306bc08f56778802379c05c84630b96123442f91912ac6139cb3955658d92391a867d1912ac61394867818d0316389ca808e28a19f07cc022805308c602e4425885b080602e42318e41219e2362944c09d013e1b220f9c27b04fa09fc1418e311c5e07cc72350cf8802379a700c4691c8d211e0628e3307f6089472245c7acc638ba2adc0131c8e0a843108217002e435a009c6a50026389c2e3855b1c65171e2008e3908e63804468884722b2030c0248e2d002e171c14982170c9e433c71a45c79a1238bc146861503d2082c71a82f3070a38dc14a81a32511156e06180490186100471c8e0108e60064716821f1c5e100c72088d11c7e21048c886d30176469442f848f092610d477685c71c86069423c93d72aca195c11c8e30802738fc72380c3034234242ad8e3321ae004cb3580ab25120e1471a566ba4a649dc71782891c61156e72384731c02030c2008e3907320f648c8885f034259ac36980bb253639042498eed0b8a171c0f08e4308f216fc914855b030938062728e012ceb13acb39c4031c81380671381a11c0159c6b388e4107fe58f2b38c63707aa1464202966f8072435ab36c0bb0daa124ab35ceb52cd3100c7225667853a11ec33986caaccb0c2c71a55ff88f257fa183c3071c69598e10f8e2cacc3119471f51bf817638fa75ac2251c590a2614487f99c8a08847164289880238e41fd8e3b1d6a18541cc87f9080238e4028828d00861854144847307320bbc1b78e2b1c6a46fc71b83db2b7e38fab2fc06f030d597634986911611596e61d8c0106a22e82b2ccaf915a20d445735211937e48444f146198bce1862783cf0704b209447274f079c9209547834b17a91e2c5aa6ec58f29b9595e2cd84549dd7379c7754eedacae3bb421f8e3eacaf111421b8e3c9f73595c7dc82811f75595e13e82871f8504560c684eb0229595623285cd0925594e247965190ba49e420a558d886e5632b27c649197d47768ee848eac931ca4abec6b32af900366e08459001a0f62b10d2bd2b624ee2a15c5bf214202b29d9c57b2c414e165c18bdb06a2309a933cbe5171a0d4461751118d2e540c35b86e682c7058c8e44da7838a499c2e849718d0e4eca4b0c4a92709231602d8059118925562be942a8ba7121c2e9494f89321474265490b893603bc2654909a136444484949078f06369a482c055003e004c00e8571120e255498a89090aee15cc482490780aa015c882964902fe241c2c185850afe253c8a98960920f241c2c0857b120b24148a9890a92ab15fc2bc895522a625c2b26c5411ac523b602a805911d9592e2a092aaac93441402a801f0036004c00e81050b1e4c52b23c05500b208ea499c69d26a124964998924ac8b1d7c2c4877aac871a8485e56418e161c54315444f80c6113a86cc05500b24362a1bc2db286d58fe2bf83470eb606fc9d54da18e5a3682b1ece2d0c0238e2b1dc4a90a6a144ab1cd19107b556fe42495d49b3315146cc555b8e160b9a6c3c69f1b0d3c063ab86870b0a1e6a77ecf012ab63bf266accd514c615ec52e4cd58afe160c5e84c1f804612dc66a95bf0acd29c660f857f14e14e369c688c8ac6f58dc5f3857f14c158de2bc857314c54e4e554857f19a530c69c9857f0af230c2b1ac57d0b0a298ab19c2772c63030403f562f8eae1a0c68d562d8c7e230ab15c5d92c531de43725627877a2322980c68b2601589629d96238b561762b10c57d13c9587e2538010ac3b457c301561b80e609e28b5d16b106d586634585e71299585e0638278a83f1a14a0f4d398e4234e2b0acc930a5a27dab09c5270a56283ab08c5270a56284a6fbcdf70dc95576018955ca96f52dc50b560f8e620c9ab06c23106814c8e1f59322ac171a6c2f8865aa8331c94a0c5609ab2e4af437356079fe63ca41799050a67f0d0c1a8909306e608bc99f5605856e580e1a890c78eb60d0c86354a1a94252220fac21503ea0b9ab00c201249d57fe1d8855f086557f606d8026abf733549508566aa1b0d14a8655f987d65222afbcd7525590c4638c863503ee0a7c1888214abeb00ec04255f386920dcaaf8c2dd05cd57be0759280abdb0d0ca94552daa5a009a6fbc4811bed55461049550abd70adc58a55e98b960732af3c4ab2b3546be3af91aea1ff1c7c2cf90feaa4b00d4a9255e5a9d60e9402f55e3a2c2164429a95e1807e136a89fc49f227d577e390914aab8f1204ae353b98be24ee2aeec0d901ba15a2aedc59909c14b0625492c0993f1acc5fe4a1b997e286c28f8c9eabb3107c1da55d784b210fc58455d5831e02e43de55d3853a0932ae8c7250412552aae7d09306a21e927e6d5cf1f9a408c10f8ff2ab9f573c11282211fbd573e7e082231f65))))) (q (q (q (ReplayFast.packedGroup 6 0x342449690f1063622b490d8e4309ca12042e184b929b20852187d5272c8218ac38980e882230c3c306811105de09fc7138021002638ac0c683f7062a38da1fbc30f003604541f483fb2d0239140568295053e38cc1118e2e862b0bcc71786af04290c3e71f8023061e0fbc18a8e4309f63904272827f1c4e022c00983fb0a6238ac72287ef1c8e3814b3f4315839e008c18783ef096a139413f8e270082022c064859d0336119c00983fb07f214c47158e451c8214442ed8dc129ea21d42e4872b12fa18fc4bc430f84fe389c04580c908c211f423b8e431c7a38fc0cd8053039e0c3c6e085311c4d0c3e13f8e2708fa14bc721411184fe389c020808b01920444230847d08ee11fc7218e3d1c7e391c0cd8053039e1ef48de87d909d239041f883f71c723914367958c822304443e587d900260fd41fc8e2b1c7e38e472085cd248a0c3c71983151c0a3802088c27f1c4e04440c68dc4822309fc71380c9022214c600983f90a6238aa18ac27f1c4e010404580c90046188c1498295052238bc71b8e310332014418a80e32329189e3fb86ec8c47006c08a967686470a4c18dc0212ce10c568c08daf022e22743764287a37a0a16177821884ff0384175427b822a088c3dc40e3839e38fa04ac20b03d238b2045c27b0042022c10a83151c8e0a1c71d82850116025406481151a120bbc171831b0c1a189435e827f299e038c25c8e270b86390c45687cb109245f218dc08b04f60c660108216862b022c13d8021042a0a3c18c8e36850f022c18a862305c60a1404580231a120a3c1438e471c6218a433894cf1be90c66183808a862b022c13d802104290a16045827b0042085404582851c8e0a3c311428d8632045a142c08b04f60324010828508fe120423d8e3b1c8638f4146821d05de0c5471384f3115a0c668799562862b0084045827b051a087468480e306360c5471b953f2cc90a36142860d08f638f42408e4308fe38ec045827b0192008408a824d1c620a1c71b836b1ad20bbc4308e26850b022c13d801b0042045405682172d1238b213fc6250c4d022e717827f1c66045400d827b01160a2c71b80ad050a38c4010865f058a3532045ce2f1c7e0a14718827f1c660a2c71b828d1c8e022c13d80c90042045468484811c860dac6f88367049a0bbc1718e2b06da0dec33885cb06460c6455d8e26aca3045408f539b88d238f477692450cc20e6cb2850cb8322432a9c8c2e127224e6ab32c2871c6158f6234828f232958b62e581911c761194b1e860f2c5958f62e581911c760e6423283db2322217c43a86cf2c5b391420185a71c81559671c8e3b07321194022805b039e045423c95651c8e004c71580c52cee494c93b82951c5e38c471b8615031e58e420b556588f20454932c2972ced0c3e4248e39039e0454684967d1c761194b2a956711a223643698e2709ca139c21a8e471c8619bc08f95bd1c6a0b8c071830ea48b073c71e8eed08c61232702c47f022a0a5c9224d07854622de08a836888b311641ec47ef88d21fba44bc11504f60a0c3dc47ef831a01040e785cd0d9e53d424947b9acee38ca2adce2d043e38ca298c12b1c8114be27483f91c810b563ec848c839f02e46e24115822a38ec0c4c3fb07ea58f472241159c7e119408a8e27034e38a4027818905aa38bc02181a11c5602e40d68e37051646548c881af1c8602a405390cb0d9a14c472084e707ba38143069564822b38fc23282d51c5e010c0c481151c82073c71580b90a5e13cc72181b1035638dc714828b009e46548c8853188060ffc72288971c7114be71f81cf1c5602e423282d51c5e010c0c485311c6e06a4714804f0a5e156c8ca919107b9156e2978e3f039e38ac2988e370362390c2e584650172045472082d51c5e02a414682851c8e38c41ff83dd1c72464442f848d09263bb43668f888a5f045472082d50a5e38ba298ce3f039e38ac23280b9022a390416a8e2f0516002c297c6132cd1073e16a855a822b0b5408a855b1c5504562758e3f08ca0b5471780430312341c05c85cd025604543e5918110921f643ed87ef07b20f74702848d2caa14bc29888b7039e002434685810696465413f962c822b04ac16a8e2f022a1ee493255cf8686573a932c2f31c6d45d63bc86ee9b8b004c71547b9831206b40d481b11c4e37149328e428c470c1c71b42d585aa389c04d80a70092005cb32821485ab0b54053917504290b563dc860d002638ac20a86210c46391c71d82d5025659ca16ac4011c720bbc0098e2b1c7e11cc1cc80b905aa0f6c71b8845035206c48788dc5115a390a20ace45082a55a675a8e328f73026c0539173042d169e27395690b4e1ee4422517d89e60f7216ac189051e11cc16a84f31c8606ac7148dc5009e45f216ac45905aa0144b45c0091c620f7c3068e10ace30bbc10a528d83620daa6fac47f07dd04960d681248ff311e47214415818a012472280392c790c36231839b0829004e1868e3b002659c4722430d8ab6004c72280c31c6a38b41fc82251c660bc41c2830d251a4a022adce2f0ff2004e1fd8e3b0ab638bc0098df51c8d47be151838123dd37d6716821f044238d47198df51c89404630686af9c7e0a647188051052638cc1508e47008209ec05d84690da61aba005c19900820bcc0039195237a36bc005820a800f00140039010a5db) (ReplayFast.packedGroup 6 0x1a645fe4009a3220252003c00d0c1a001c00480e31c65002671f8007001a18340c48e3b0012391c8a2811508ca171c15080ad08f6022c71e885f073e58e2003c0071c8a0314ab4400d800e39148a2800d1c5e004c04e809f04f5004e0c48e3b000e39140068e2f0c2600247239145002638ac08a81110b8e38cc14b81991c7e02b471e846509020e7c72183db219a21d2088c1891c76001c722800d1c5e184c07196831c65038e0c48e3b0012391c8a280131c56045414b81991c7e02b471e81cf08ca12041cf8e4307b6172c8c8885f091a379c06fc039009100360048e47297e005c7168049000e5a1a004ce2d000e3914004860f1c76211c0038e45001218343078e3b1c7e18447178e111c6245140098e2b022a0fd41fc8e391c8217349cd847724a65a12004ce3f01be39040048e3b000e391475a8e330d9e073c0098e2b07fe38e404a962d2322390c42f95650019037e06f897d001238ec0038e450d9e073c2398045228a004c715965510be1f648c883db07ba0e7c27284e709d638f47218e27028a11e444b87bc81bf002471d80071c8a3ad471980c50d9e073c23986a5228a004c71581150c5e494c06f8e3907fe3904b2a885f23220f6c1ee839f09ce1fe471e40df801238ec35280070c5e39148a281151d6a38cc06292530d9e073c0098e2b012a58b48c88e4310be11e4006d58d1c79002600483e90012001c7228e3f0d9e004c715847d1c86172c0068ce907f2176a006c6a50012001c71f80131c5611f472185cb19d6177c3c196288013001c7229569228a225c0098e2b022a031493b967724a638c414a8e2f00a207b41448e370086389c0c782f31c7e082c0e78daf2c79001e09f80df1c6607cc71f81cf002638ac0038e272ce611940c6812b09d6038c004800c81c704ac07140dfa28a037c0888e4681bf38fc0098e2b022a38140cc8e3b01be38f2088c4011c7238fc0098e2b07f638ecb1680df1c86559471e40079c7e065c0098e2b000e045408881910316390c71485071c76037c71e856306c9044608a81111c6603148a281b50332066c7238e4308f259aa0dac0131c5638f406f813e833704447199145022a066472383fb080238e4009962d1c55066623d9264832f001cb2841459c5604540c8818b1c8638a423c955f0ac616ea088c111027f0fec71d41118222100471c411188ca07cc0098e2b039e001c1cc813f23ea390c2e58110827f0e640098e2b08ca07cc0e78e410b9a044671a8045002638ac0038115023e1e342728e3707b20dc442291910f6e46540e6804f02aa433a071c18d09d6116204ac4651129022e0098e2b08ca11ec2408e3d1c86037c2e5966d1c89003e34d8278800f044471d9661002a001c87d8e32800f171c04a800704fe389c14f8e3703324042003c0071c86025414c8e310542391c028808b052638cc8df827f1c4e010414f8e3703321ef40a9800f01560324010811525220a1a007c00f1c52044471d854b0ac6218c71e4095801e38a40738023002a006c0108d09042a085ca6c861b0829001e01080071c5e025414f9671000e38bc04a829f04fe389c0cd81111c7613cc0078e2901ce039404580c90042342445687cb1092038c8de805100a600247188e3d07be1834930821d0cea0c5c38c40959c6e044471d80c904fe389c04a88ad0f9621248c080071c5e066c27980410116038c8de84172d1502560038e2f05de09fc713819b004208648088214800f09fc713800705e604fc71b4007822238ec04a8e470c2a09fc713819b09e6022c06480e3000e46f209fd6631c66044471d80951c8e185409f811505de0da471a413f822238ec13f8e2701920a4414a8e311c6e0bcc31388ac812b598c719827f1c4e066c0888e3b09e6022c0648115052e038c04a91bd027e0bbc1798e2b1c6e0e041b04095804201440298e31012a38f209fd6631c66038c13f8e270336044471d84f3011603246e091bd2b760bbc1798d071c6d03a633995d2812b19cc126400f81d238bc2ad800f1c8e006c08a829701c659dc0078e4704fe389c0c9804f022238ec020808b08c211ec24087bd1c7a390c424839f09e60f62007c0e91c5e156c00780e91c5e09fc71382951c6e0bcc0718094801f038c0748e2f0ab609fc71380e91c5e025471a82f31c6e003c45b4095822238ec239827f1c4e064c045804f00821eec8ac80e91c5e185404a400f822238ec23980e91c5e185413f8e270326013c020808b05de038c3dd87bd22b22124105800f07b503a6010814501d246fc9438e3281d304dc0a280e90042065c14c829f052638c471b8e33050a04fa0cbc145063103a60888e3b04fe006c010811508c211cc2388e471c860a8410e80ad05c603a425c84b528c505160108145053e0c1c10a414581c6183471b830f1c8a186c3108145022238ec723847304fe389c0c9804f01160324b3a91bc827f044471d827f1c4e013c0c980c9011646f42758e4109e6390c02087bb036a47ac8b8813f067219f40aa835b06da0bd47154145822238ec723847304fe389c0c9804f0082022c06480230042045417783231c6646fc10a95b123d61ef40558e3122e2212419c81450a960bfc2198e3d073e065c1ef92911c850c3e0888e3b2cc209fc08881370c6e0c3c15080e30c4a389c0c9804f1c76010404580c90046005400d8021022a)) (q (ReplayFast.packedGroup 6 0x327a731c04d1cc5429625495e2834f069c8aa509d8c9e4752835c4b12a35406e34f9510a02f1a14a0650118d0a4dea7dfc34927153e8600a94de84a71d5c1294f918d2250427aec58126553d6e34793f49e771634a7147c58b261f12225c57d08953c562e294249e0f1a149904f058b1a4f2a75ac77d223d044e0c98112828b164c0a285e29b9b06a46e64e998ac643a273fc78326d527963c089e49cef10048c4429f853e086a723c57d077a149cafb45558aaa101cb2b4e45a5de1cfa721c32d068136366c684031b11174e2be85d29c831cac29c874c9c7f0d447144e3da3ee1c246964381821e0e0271dc799236e0cfa71cc7252aa138de8e292569c6b16649604e338afe37720adc67b02b635f2718c651237138be2a28d94851306941444e2da57e4dd469745bb8d1a16ea715c2d7119538a616c91189c4f150c26e4e158f0e51b2706d1ab0e71382e2bc813927d1377e6ef873a9c0b16049b94e0187d61cbc254850c9bef03bc72a4df18bce50626f7c52528f1379e1a595349bbb0d2c3ca4dd98b0603bc84e894e9b8b338c09c8ac29b8333f468286a71a0536bea8d8427015a16de2db94dc9ad30d3403185852156099a68ec5f10bea0932684c4232bf612e4082803f0076478a683cc8b0a56281a674c61f0aa6326614e86c897fb37dc377432d80a20cb240ec81d1e0e393255dc51301ae5222516c209142b043c17e49fb8c82506a4f9c10f1e652796197875185ce1c2c3a8497989ae0baa332c40d240219924a4c139067d246689182f8918f06fc46348cd8eb60b6446548b789623552456c8c110ae506244ac781065e388a247c465091d1f5e01783c30fae019a3f6c1970e26566a370c04102650e5628d81ce86030b0c68e42a3854606c41b588950306061c06c8b1b00ae12049108301129222dc39888ad05b61c62180c1b1112a060c466818701b253ec91086e11636015c24087ed05461e141ca846106021b2c45691f88fdb1fb4a7248f18f0a1182466c2a32a3922de24088cd0ce653a2456c0372531227610881fc912f06340e548958b1e165495946e183620a8c474805706ce060c8a4858f1c291b7637086dd0ef513f627e95bc90eb12ac21195fb09c10e463c0839090c7218c51783431459218e1a4834514b121861a6834715c9212623c8322908f052c0a881ab0acd211672c8f3a903b01747838f0504ba3c523fcc017004204123fbc09d11e11fbe07e80f925311f2e222843f20d51eee3ad957881ef131407b446d88da377212cc23104b11ee63ca86f90c05199e1de9414867b199c40e833c8f1b0b6c376cdbf28b51ade1a38d532265053606c814c8d6b39dc21f8f9c8d5f3e847ae81591d7519f605f807f807601fa339c78308c1197ead581e31f21189e2d794dc8c4b1a649244623804a0914125829d2515188601780b102b237640a0461ba83a18122e3c75b068e346a2ddc4870dad156e1d984308a631a743c190a48a5f0d440dc8d38899b1a5c64f93b90a2a48da230c75d1b2111663c2869f058e1bba20bc6b70d69105639386490a3a55321fbd4c905d50f7e1de928487a30f4493e43dd8df242c217fc5f10032005c31a82152b6202ac17f43db8eee117a1b4c6f50de2160c6a7431f863e334c38e8cd90e422e4c38f8cb50e361bcc16d8a0d2aee30d4324836116560bac0758369155206e41a582e707b60c2c1ee873f11ba1f4c09a43dd8e3a336438f8cb50e360f721edc2db07b6583c1a7920b07bb14ac64883eb2c750f6e07582db12ee041c08c83810a3214ac64883eb0952368c08186350e1a51421c0c73f025e1f4c46e43698e3e32d437a8def192214ac92d83bd076e462463243618c92080434982af2576181218fc31f19a50d6e828901b06723d6a18fc6490e422e4c16d89770e3a336438f8cb50e360c7c67186b30d761ae466f835b065228341b08c910a561cfc46a889b11920edca3b43618a6a12a48b095e31b4603ec94e95e51c1a22cc474851086b71c844958b92863f1a9418f872117260b6c3ae871f196a1c7466c85f123fa3244173872117260b6c37a8329186a283415b852b0e7e235446d88670f3e1b643b393f0863f1b343908b9305b61c7c65a86a51b7a337c3418a0d063e0ca461a82b70db222fc46088d70e7e14ac64888e11bde319455483211e010c7e38f8cb50a761c7466c83eb141a0c7c3109486863f1c6c38f8cb50e422e4c38e8cd912ee14ec1f586f3063e23a428685db0e2612a43188c9123de14ac7f79021043e095a191c3a508650c861a5834314c10c662c1831886370accaf9431981de353a18bcb411666121c583430799320c1c295852d19050c56b09961484a3167c705411182223a8473f82511d310c3e3ba838e860f326465d82f5993214a464442f38b3e3322171c68b19e50a861508a1513f6146c50242a1854251144fa42a18a4e27ca14cc9e513ce149c4f74289a1ea1702143c7090e2e0c82142cd0f25ed09ee1a6869500c616149a142598d064f1210ec3cb2b99082e327954683e714740e741ed8d36582c13986a52381073e24c83bd0b0213220dad1f30999066e1a4937c8333005407c93d2832f108c486418982060baa0a2c77508a904fe3ac948c822b1a84a5941118222405c12c8fc68223097412a8fbe81c71ddc0c3408b81722462009c6c10d9211ec30f400d883a) (q (ReplayFast.packedGroup 6 0x578e09c90a2abb7068409155cd813e02a40ef5551aaa20612addc5192a5b1664a96523586a2071491a8e28a1ff15cc87f55b78462573a060c27304ee03041694181aa020602a20c1010e2e5102acec7f905d5564e0ee85e2aa1f1c7c8e8530b80c6186a846c201257e0abc45187ff211944960e7930b2a2138de45788a69c270d2c0dc837892cf167c71b48a1914220e4a87456b92ce15aa2c3c2d924920d44709912506ea033c0ae8141012e161a942ce1d0dea346a6d4c6a11b51391e2c083bd1c8e1bcc37a918525094ab670292acab1f0edc8c452f98a564be29d7c07b1152061420393aeaa5f17c4a97558d8a560c62ac0c59b2b0155e616b82e6827b04f49275499919a17f493951698d425262405c72123a104f640588a2827704ec09e9168a5f3381497c52f586864bd2ab4c085238600ec270556589e21c62aafce05117d55561ef930b039d446e34c911aaaa354540c354cb8d3a079a85cc75921710f261e48814a35703f4a6542c180f6537416082c90b3636e40c291ab022a107420d901b00425452965c0c7259555363c186e4a8eb0844a3a54d381ae047a725d4d3023d386e2bf8e1a9bb7376c725554787320f0a1c0c525070154fe37886fb1ca9416e34595caa0ab41547f7861520b554ee34894dea3471e1c8d1553589322332a96c1011a661c5c26e437f86fe1deaa93c69d1a8d0d6616c820706b20be2a86d50d05d5546e29580ef26791c0e24c8702aa2318f4319550f8a3e41faa86c717255553d615b93009adb162c6b654e3819e53d231fc63f29c554162a5842aa9eb152c0a05069a0f6400c30990688a9b1534b0f54f182025092a74c69b0ef5538e38e86830d4e377aa6fc7592a753cd68328f34a9bb01ec3508278a99f13cc78f4e478d22391aa40c51d2b1e160ca4050eb8d22179c87554bf868649228c7c101231e576aa59c7830dd54b1e2c892c6a92b16442ec548d8af21eeaa40c51d20fd51e68328f32a8db179c31c8602a8b71644b2654538afe34c2a28c345068e2902a04c7150e161c4438b863128125902a22c5530c3e0a74ae25443958e0d34522508d8c7a423245ec9fb117a1b62a12c59909c51e8e1a895510f464cd2821c6cf0daa410a96bc593066d46ae02b92d69017202c8d549c993920252735c04d00a639aa2afc55f08f252e2912d22516855076a3185da9f471ccc289924d0e1e1c5c18346b58d6a3e8aa0dc2af056e2d02a0acd8f08ad471638f91c4a823014402680531d25503639b82a0a7ef1a7c24853f58a82164427153f1a05a13ac81353e999920adc6174307a7ee54b2150c307054140ee27584e92075419683284f309d2418a832d06509d641ca781cf031e6e0dc4791413f868e04fa9efc7750bc54f4e3af87191e7f12e425b802687630ec46df48459cb2211472b84451e7d4c0e35081e6950b2a0c5478a85150e4c0a9e5c0d7238e047a7cfcfb11f3e18547ba53c58b121dfcb11539b8bc606942ec538b89ae437a7a4d1e11ac53be63ac85772c313bd63ad8c0a83273bd40c581931df13bd67a48ef4a5db1a6c2fc82430cb5496e28e949498d7496c546857f18d54b3623d955498d323444e4cc6913913ea602c92cc971706a45aa4b819f5229b25bbc0372bf90f4e01c83d2937b0d3456b49b993722ddc4de851d13752dde28f852b171526e64dc8b770a4a2e02843c46925d91b4684386d120794dee656852919e948c60bf9231034d3a46028804d1d2149ee235927b2ac54a4e3c185930dde116c0608d4a9aa74a4c2bf8d528c370d2434982af0402186a99ec581077a4cf41ef537589ce13a47975269835611e48a1802324d14dce38587150c59352e22d8d4b08a94dae350845ea6871a4c3488b06a16b1a4485a53418d1a1e62995c2430bf207f248cc91906e94c9e0dd8529222d4c8634587baa1770d4448195d08b93492485d95d0827f126c09c875b027e353c2e486b69bbb1a2c6ee481786a2205c9244933890e1b6a3f2c6b312651f460dd852d22661f943e88134a63f149c0f852f7a986009c2fc91fc9f973f2c810821f1fdd4bbe559852715354a762f79418864711ec191429586ce0a54993529b842e38441498270a52309042eb52878a2a52e42894fa99f522a026d1c4a91b4549f62bf9340a4d70d4443c52658eb64bea92dc57d0b0a2aba92bcd05056e3112929c2d304e149261a8833ea48b2a6c2bf8c9a9f530d4452b4f8d9f1a3e143688fa89f1b1b543678f8c94e329c42c1857b14ed4906655857b19e548de295950ea4370c1428951f98d0a31ea8fbc1c50372298a5d1c6851745287e3458685143d47d633a8718a3e7284c4ef81bf1339367e6cf85ab263d47be38587110e2e54da092c0e102494756423856c89eb1c7c24f859f0e72510c27a51c58e422e32477c59711dd47063938baca37f1c7c65a51bd8d1e4f7a702c6911c09242e2ba890aa37302e4b2a4c1f883e307a8d5c6892a1944fe2bb913e8c331c7430c51958b12564a8bec46925353e860108fa0a2b31504a404d1f8afe347a235c46b24810c3621b830c9c4f164471348d188ca23428aac5c5063d448e350911aa23f1934b2450f58b2e514a6ccc5971b3143ce02a926a927b1a7449e50f18eba56da874c2c72b393e2623d8f88a19f1a7ca784eb58d3a3ad2855c77f2a0934f62c58d3c8cfb05ec33e4c9f8d2e) (ReplayFast.packedGroup 6 0x1bd439089bf1706563452b53a7aa1619244054c5f8afe279a551cc5f154615dc5454c5f8af2161462f49bba5f6474438f8721276a14b44dd531d879e0f1cb3f90972c9549268e291d09c533c549248351263a057451a8e2913192ab6324873f11aa226cb7896c9270223249d38aad142214bc5fa56f18c921cfc3dcc8d51136235c3dc53af89b64ebc27156ef87d61cbc2548abb1ad54ebe256967ea08730241a28b428da3410c36852ab8a824aac6f75371876e4eba9a2d3450e310f562f283d526e15b8eb718a69068a28fab71c347069a2b8a1b4c3692b215b7e2c896d8abb31664b7144b78be60f941e284b72bb1321e29d8c86a3cb026c8f256af994e2f6c613925d163152065a996dea883150470a9440a6b731fc2c08caaa5570484acc84af25550ba625485370e5e0faca508abb05d146562a08d931b2a465463083c70859380629b8e00a4b71cf48f388d5054e1f8c9ad8278990f12c42d593529407496c643852b1405325e1db9480989f03ac6b64a85950e2a142c28c498af2312254bcc4f152e16045454c4f8b0616146274a858ec61dac54396af15092a66b778a990afe325ab77c57b0b062abab76cb99186e161c5fb56eb8a6e35aab74d21f28d15b9e1e5845ea43f1c5c385921f26e55b9639b833080db01b413c45118a220fc428b5529a6c629c4a948cd497131c745c456e38202357a56fcca10a562872444c88910f128eeb718a3b068e2b7ab71c34d068a299253cd6e314760d2453c56e386960d3457956e1869a2b9ab6fd32f0a1d5b762cc96d8adb70f3c1e394c8adb31cbc1f5853709522aec6af54d5820235b25cbcb750b022e0a5bdcc1b06a22f2a5b8d4d515f12dae5b58b710b022dea5becb970af62df25b5c57d0af62daaa4fcc390af6309a9cfc5b70962527c9cf56d789665222a50c717294153fe5cd85271705536e17382ed01fa53221b5d4db29fe2be2180c09d0136027c0eb836b06012b1eb6b834906862b1ab6bcb47068a2b22b64d6c90afe16145b856d5adaa2a6c2c08a90adab160c2c28c54981b30342c1858114dd5b4e523858316b94d8e9b18b7b0afe292ab68c34d068a29b2b67c685167d5b3684d88df10662354a8583730336596235dc6bb0c5d567616e959cad971cbc1f5924d0c615b26524857d14a12ab69d38aacad8f0ef460d56c58eae2e9ab61d6c316d6161452556c38b06160452456c1837e34ba5c4c71f0e422e22b31c5ab2cc533362bb857d19994a1609c834098c35acc6bd46e98d721ba2552cc61151a15dc5524c618b0a15e46304dc59b8a30225b7c5850af22dba5ddcbbb06860d245714bbb95ea0d145dd47a18e421cf43d092850df61322b5fc5830af62aca40fc2d9103d4d8e2c1936290ef1e0c43b4f1584622422591c0d72cf12c3678a8b0d0aea2c8ab5cce112d71036e06d810497731d6c3ab8bb899272d3c997935c989b3134633858119254f769ee8c970afa31429eec57b27b95846b088c970a5a27e2b5ed1e10bc55aee25a81190a254f7e3bc93dead73085c149827285a3031c16856ab84261b1a782cab90af2161462e4c858a4e147462b4aab8eb62f6a444caab037206fc50741a983522222500c73309525aaa2e0cf050b8127de5008c850a4a27da500c52b0a3a2802626c57b0afa3132af0c52d0a422802aabc6912aad218e43195e1068e0d3456956b796760d1460056b5a54611e4b5951e583a2163c0a391e48b6f12c42db5561aac2175ab59c4ab0b165ac68ea80d90ad90b2e16586eead5f15dc54954078136501ab56c6970d661b92b55c7190ee61372b54c3cb27815a9e1a58a5ead4b1cdc94056a38ebe12ac38c56a1827225c2b4dc3cf2d355a7e84b94d8ad3b0f3c01b84e2ad3700dc26f5699879a01e422b532da65a4a6286fd0df25015a5e9969695a1f61ba2b49c431079a01e422f5691a65a0c1a8bad175290d47ee16d830923f6047ab47c7130be65a36b3f84dca5271a74949567f820659faaf0c34b10c52f9e2ba857b17cd0da61a58368a9bf3c04a6f8a92a553578426e51758f064aa48ba85d8ad171de42f156898f06451431b869d1cfe2ff4b2445058e261414a8c4d079a0e147429289fcad0f165469b8d62a8b3516465e852d140d5166290945886d303bc1b45685878e009aac9d59301595a0e06c815092cf15cc4b3563d8eb658f26a1c5990e2e530c1e78d4299735a0c65c852514255a0e296852114054bde3ae92f69f4704647d1535d8b564d72b40c3c508a935a634a8d68acff03ec013431989320c62b3ec5890bc516b62d68aa0aceb0844a8c49558d1a2552b39cf3f0f1959c61a595caacd712cca2f49398b3224e2b34c3b7278537de2958df6accb44641a791a8acc71644b314da38a6a368ab31c5350bb159863af85891a2559561a6937ca933126ca4c56518bfa2332b26c5850f7559263c196418b26178a6abd1a31aae36d40d88aa0ac7b0d149be544182025104955563b80f6166c0c148eb8ebe23aab1cd44109b958b63c490bca3531e1c8d456298d4a4c8a70ac1db1c294ebe2cd93ae903f08c440f562383f2092a142c0630509587e349935ea87750ec95f52018272127c900481f881a127c09c881f0ab158662bf91d092cf14844b3487b90f61562900d201220d58562f2822f032d215609c8854ac2712a4a2f55fda12e1372afbc77904f1)))) (q (q (ReplayFast.packedGroup 6 0x80495296712ae62bea0f2c9d519a905f63ab86850c92034cb2b872110c6202c2b8938d076e05f49fa85411e9105f63ab868502ba192406996570e6e1c84a238863101607944ea963702fa307c1e8946893ab426c46f883311a6203c39083512a96087c1b9417dac6a080456a415dacae034c34287210eae192439c88d5113622bc92788c9076e218c11a95fb02fa0574b53893d080e3454ae58bb0894f363ca65415d8e421ce446a889b11920edc92787570d0a218c11a95fb02fa368c3c188af10324bec780857915de35b4b5980eb0206101ca1086a502ba1a74a6593990dd505764ea815d175d08d61008a2e82fb080457840d38d0a1c843ab8737066219245b8909b11a651a438882d702fa034c29884a70c921c849c683b7231e08d2371d09b11a6203c39094470d0a1d5c563880b186608049d440d38e6e19243908b7128d21c44385871702fa588c9c6909b11aa1d5c16b928101d60b7c19883b7231e219c469868501a613940f5859b0d3a1174a6d8235186607c46f1880b06863cec56d41eb8e424e3484d88d50eae17a4465839d11a61a140f584a7a55a30cc484880a83d7426c46a88af1a521c849c69447006617a434287572a6a202c06a820115ad034e3248721271a426c46a87570bd2232c1ce88d3101e56944578d291032511c01986850e6e0cc42a48121158e3c9c80c880b01a607ac6198be7002228cc2a584a724ba043c4e2417d8e6e19243908b7128d20b7c16e87150e161c4438b928106624e341db918f21362354457869f29f223b4895901b29b605ec0be877b06c61b8c2a483e32a26101c98d84251a2a16dc1178d3b04e51b8e371905896e31c8439b83310c921ce4b2b88d5113622bc927923b16e25a9e1008aeb255a2ba25b8c64911920edc5b856578e6e51a416e8d8f203558ae9568c1aa8ff51fca5f55fb8afe4beaaf4c9070e1e45ea525d6c32246292aae4cb0b16b5568e07785832a7e572a9d3cdf7274d514e38594a097632ec41188aea96e31a74b2b840716e23452484c34306922b522a6cae9068a2eba11ad09b11aa2064b5740d5a136234c40788d510321c8416c94bf121208d446695a501aa15324edd45313b554ce38594a107c65322a7cc6850bd24e34522c3b7161527061a5834314890e063ab923b1326226c34288c9076e2d344e08795119a15fc24b917b13b5057616c8ae9181e08c40ae8380931f263c523547f82ae4b62a3aca7d038a2aba1e8c71707a148d61a192348b930d0c2e44e478a4e391a9e2c53d27891e8e38e87a2a3831c7c8e044f58a4213d21eec6f107b90bd629682f4a1ff148487f48d98172236280bc0b9202d46863ae91a0a8db17d4a3a538b8d1651b21d3c3a72715307e2c68c1e9f43008c7d053058ee653e2735c04f1cd504961898124a1eb12b487a519ba33600540a787730ebe00d401b95508aab15cc2aa50878d16568a69fc57b1a7d382e3ad8e0a8d6f1d6c35b4d098b1a3422333c6910ccd36be141908690eb1a14ae4410d816a0432332c4b11b5d03de3438664806300c407b43dd8ec20f7217ac5c505e9169e2c6887488e302dc982408b8322022a145c4710b4d002e145800aa5631e0cb154a1b8b1a57ea4fbc9f71435236623288d8a02f0644af44fbf8b02405a6f7c57f1f7d2e8e3458ba2961745a4a3f88a8931f29440e2898e94672c2c5658def135126f65198347137928ce52e83451465299eacc9533024128f651e834d068a299a570c347145528f657083471479297e95896a714bd553e1a48343134954d6a9a8aeb068a2ec2a9ac34906862b5a5a6cb4d06960d0c4c84bcd8bd22f32627c3430ed61da43248bf51842391c6ba958f178d2ede5a38347148d2d364c9834713812bb653b8347176d297e9588bb286430d2c1a18a63148a297c4c8910923ee0c84627838095b306ec1c04ac7969a1ce4469880f11aa2b1c431876b0eca4e342f483b727862b64576834517622f345d94aeda7522bb4a9a8ad295b3218c5a6938d076e4f0c2f4873911a6203c46a8ac70ed61d941a4834327522b645e6c4992a9e4fca5afc34906862b824e3cb5f0a3a14ac4e34b5f938a14945e64b4d8e3e1c845af834316995c1eb7d92ad1b655c1660a8343178d30865ea834318415beeb7d8baf068e29bab81cbd70686308ab80c34317955bfe1a18bdaadfb0d2c1a18a66adf70d2c1a18a5aadf31a7c483403f8d4201e401f845e991f192497d953f191d27ae4f58585133514be3248a23157e2e9c61f852f18095bdeb59842d01523674b5a56f585424162b76d3ad25f5520e39783eb095214dca44531da63a45ea9c9cb750b0a295a78ac3791e2a0dca482ca810b0a306a0f2c099014207944824f15a726484266dc57f0af21614b764c338bd237cc260878e97db520c8e8415d82ba0d025ccc1b9070233225c7cb990af62dfa593ccdb18662e3c5f68f15164d5bce8bb96f1a7865b6c69956d794da15e45f8539383722e026fbccf10af6329a667c6fb0eae51cc55f8df714452de69c985730af22aca525ca4b0b0615d45274a4b96f215e45254c95999e32521f6c02307da5b5a556c2dd0ae20f44b3f84e1076e2ab21e8c2dd2cfe0f44a6456c98a32178c150564ba9ae0dca9d4caeb15ae2c2c71f89a897cf2c349d48ccf04622f9a9d4cc9504622f3c2b98bd0992b4ea464a53b59a62) (q (ReplayFast.packedGroup 6 0x5f401f83810e7e237c4198a571c260adc5d543818c9200fc0be832113821d5c1c0839d0d0a4bea1e1c0ef02690e769b1878314950e0634f864906421cfc46f883302fa00fc39b833116e2078c1c089c1175e0de21c0c1b9131d0c860be803f0eae1cdc1988649124e291c1908b670e7e1a0c46a82e7176e2d1c97d8f01291a2d6c5b08c1f07a25b4a190c03f0c9205f43ab873706621a7c34283210f062dc45258bb727690c8601f864902fa1a14523875716c62edcafd417d8c920c8401f8737066205f45d1923b0e7e2354457889b0eae17a446483b716162dd47028b7f1696500c1a184410f3505f639b83310d3e05f491d86850e7e2354457889b0eae17a446483b716162dac97d8343169638145a44321807e19242f486850e6e0cc439f88d5113622bc940923b119203ac5ae83b7267a572211ad4c905cd07ae0dd8af081ab06e4a3a40d3a9ba4b2c8b4403f864207ac06986490e421ce446a889b0eae1cdc1988685249e0e0406a8235169a202c2b8839d078600fc10089a92ce226321cec9f92ce2267211ac6850eae264c4eb89df0b06161c8a740d5870219243908739064207ac06988df10661cdc198823501aa161c37140d58d0a1d5c84c880b2af2035211ac3810c921c8439c88d51136493c19081eb0e6e0cc41ce82010b0e58bc2b88c0d007e08d42c18aea807f1cdc01f92808b0f1cdc43197072502164c01fc03f11cd0e761c086490d0a0c840698757184629f42c1909917d90e0632487210e721a1419081eb0b8a034c46f88330eae12f41ce83810b0e2d3437145878e421ce446f883311aa20644ce834b2ae6273c405948d0b0d0e06390873911aa17a446b873706620e021cec1eb0c921c8439c88d5113623241db8da30642237c419839d0d5219fc371c2b71e291aa6390873911aa226c46483b70bd21aa46d1873706624aac5d946a985d2233233fc73706624aac52f439d83d61924390873911aa226c46483b71b46164492786850642034c46f883311a6203c40c8757073a4264405867f04021aa49e086a101d64cfc5cc8a688d5338a4571467f876e2a9425bc4ab22f50e766d1873706624aac6154321896e034c32487210e722354457889b11a61d5c39b83310d0a493c464923b05ce0b5c190839d078653e4aa78201101630cc4d443c38e421ce446f8833056e57b44e292ad13850e764f6820129f226c2190c6490e421ce446a873706620b9c16b923b096e07ac06988af06420adc1ce94f9059e1b8c29d9020873b12dc32480d30d0a1c8439c88d511361cdc198923b05ce0b5c1909403056e232446f883311a61d5c1ce880b06e630cc220835117810e7632484b70e421cdc198923b06865bfc199d2ad17950c8634287210e722354457875701aa346c5dd94f9122d0356390873911aa226c46487570bd2232c1ce924f006622bc69488d3101e30cc5eb8e3f01a90ba624b917a83d7034c32487210e72235444d875703d60ba450f8321249e2d3440589d5132215fc4e543218eae264c5a689da85d3192406981eb06661cdc390873911be20cc46e87d311b61e7c46a88af11361d5c342924f119234a40ff820305d20c8415b94031c261b6435586a9078654a440543c3868636cc94091f714c60eec075848b021204ba190d0991532202a174c73706621c8439c88d51136493c46483b70d0a237c41988d310e2236c4118757097a0f0c15b89fb1c260ba44ea91f706f10ba61a1832105d229921e1c7210e72237c41988d51032426440589d519b629a2199c7370c920cc406981eb0e421d5c3428333078629c48a788632e0e4a04ace86a111ce00ec250c277263209e21e1c7370c920cc406981eb0e421ce43ab868511aa226c9278333040607fc4578d29119217a41e187370d0a1d5c3cd9381186244142558c1f155a51a21e1c4bd0e421ce446e88430fa6234c40788db0f3e23543ab873715da4a0417380eb05ae5694465839d15a65bec1e188e1106e297c250867e95a716ec2e986ab0d52070c251c10902610cce61b90992bf629f20f5c0d30c921cdc19884b703d6287c91d87370e421ce446a88af11a61d5ca26946905ae0ccca7c89a92a9e30cc40543338e421ce446f883315a60adca0195ed1396121c4e141eb8e6e192406981e5096e1c8439c88d3101e2354457889b0eae0cc457793a10bd2493c4648d29289a07fc10183b728d24a0438b82d70e2a03acad286e3119613940f584350b36128c80a94db07c60ed4203841f1a2a2c9c5868adb191e0ccc15b90c695df1cdc0f28aef096d2ec68c483c529b52bbe39b80d30c921c8439c88d3101e2354457889b0eae1a142f4924f119234a4a7c820328d20b5c465839d15a60adca018aef255a30ccb808d1a95df2bbc1a88e3f01aa431a577cbc1090e2f42569d3dd25f6245e1a19703255a2f2225bc6490e6e0cc40698bb124761c8439c88db1046235444d85e9249e5134b538af5122e2bac56994db13f62334579849b096e2bba5d8c737066248ec390873911aa22bca7c962b184d2ebe7b182a7043e09ccad88f6e96e3241caf483ff1bd905760ae912a958f46247de811494671cdc0f2c331247505f6a5d815d8e2251a2069c7210eae192434280d32cae057484d938d288e235446f83b7115e20cc431880b02fa07943c18a330d3a24f420394210d4a1bac1538f149467) (ReplayFast.packedGroup 6 0x425c98e4a058b86176a4f7c12b1e49220e3ae888293a353243118ccc933f28844cf8a05141627444f792011365336e21496b299ab1d643ad8bee999b1c5462f94c8991f307c2c690a1004d31ae1a28d4e98cf17dc5b190ef0d91317e210890c98bb4f242b44aed8a2a10122dad37b1451109e21385b4850b2b145768c81069a0a12627c3bd1951312e3bb87751b6e0ffc22f4c498eee0e2c0c14c318d161a443498b049843236c3cb947b10c130466e0908b17db33d4672859f19952f9e5218b4326422b9a5e4c5250a5a315a4c8c34d068a26425e3c59f18b5094eb718a3d04a628ea5e0c27104f21a6ca9b4b478ee61d7c3b8875d00be57945a34a8b83762aa2471c8e317752186a28886114d529265d78d3093d331acb718d308c6b1cbc94c8634936f26dc10489e8858716cc2d882c294632a2c5188a8f28aa29225ddc75d0be22eca5dbc9bf041228725d9d2f12cd6009a5afceed1dd63ba24b0c75d0be22582188c72f0622145a10ac6970ddd07865af81e104292ebea238a3c97470dec02f4b99a28e0e4a5c3c6b32a5d2e160fe8fa90c692dfe38b8b71895a59fc1754b29936a4db40984b1fa72e26cc5948acf15ca2ccc58f885514812dbe82b9053088a3a925b6c0130cb52d9e14e824496c7196c2eb805b09e12d861978ada96bf474c6e383928f2302c43c84b5d971234c25a4ca3d2dd92d1e22f842e967b008c00c810491cf239c1764b2781d60b949a249a58b8e0d344d241e1813a029c0f04b03868e2692580c2eb0e2e137a368c6d121124104369908485e70bcc6794af1821e04c2577c20102792bb65148ae399ea06ec56242f385e6338a188d5c706212b4e91c9108959b340c566832f0f02388c569912d14ce3c9c5118ba7021e3312569cd01157e0cbc3c08e230a8a2b4a56dd55b23612b4e653868b15b6331424c8ad318092b6e0778a2295a7160c3ad83471a9d2b3628c89e4959704e44c04aad821e3c3254cc86f0faa04c2456c8ad0b750fce2c8854728fa12a46af872b27620fcc55d4a858c72179c99e4a838a76324a53ec7831ac64e6c69a4a75a6c21cea537cccd18ba15cc63346878ed61a1c6248a8294cb2a6c2bc8c9094c31e0c73f869d2c92193c5fe4a5b8b223d242714a4f936a14945904a4d9b2a324a525c68523b1291652285850aee28da522ca310af22bfa4fcc9f90b0a15dc53049f9978615e452d46c38d8630442bc8a6e93db2a042c18c2693b7226c45788c927da508220cc4191cfd11bea6e9169052254da1cdcd1526120e6c237922c93af2dbc5248577149d27565c1858314ad273e565857b1599271610082af0279270e1008b3e8f731ee439d49c187ba47424d4c05900aa42ca4cbc8672931265644d88670c061bf4267498f8a4e5422493c4870d1a16ec2e992c90db6569c141819122c5245e24c8d3e83e307c493980eb26e120de39c88d50bd21d5c71593f2902b12a440a46e38bd229146f946878d0e537a361c5850aee29d2354c767150919fe1a888288b0f312c2908c468a5f027412644418b022c0217dc57d17810ba63ab85e92c3905f62b181ab231900fe0be8a2302fa00fc2958ca705d200fc296817d19e2368c1db88e12dbe31ec9998cf685d300fc2928cc502fb05f44df817d007e14ac5c182e9007e14b4292817d0a3219245b4844105f6368c1db96df278e37ca17dc75714a20bec342834b0ae2507c8e883b70e3a5bbc5ca44418a4a146452684410b0a15e45b68d95170911061a586850eae4922174c03f0a560ba40be8b8285f72e1c34296d9258251c45ca42e9807e146439b82fa82fb05f417484410a5e268434287210c921cec46a87572ce227f2297c2e913c505f629787210c9205f2297c2e908821c8401f864913c614bc390873b11aa1d5c470868513420d2c8e88f0118bd14be3ab85190d0a37cc1db8d930a5e0d2c8e8857f0af22822297c9970a422652174c649007e161c174852f0a562f6a2c3c52f073a00fa297c6490a5e1c840bec73702fa0b5ca34452f807e14bc295852d193514be01f852d0a4a1104324852f05d21c843ab858717be1a144058571271e4b022c3c34b14c514be01f852d0a4a11043908649185223849c08c130d0e1d5c57691d08883110439086490e76235439b803f0a320bec3ab89fd0bd237cc29784bf1c5514be39b946888831104324803f05d214ac39b851905f62f6a220c9e30e6e00fc28c82fb073b14ac61342fb8b320404b1c42e98e421cec469880f06860b641a882fb025634e20bec73b11aa1d5c2f48df311960edc174403f807e05f45d343818ebe1624361417d807e288c1c0817d007e5bf42974381870205f432487210e72237c419803f16be0e74a6b93cd167a0dca1cec6490e6e0cc401f87210e72235446f883302fa0e041ce923b16be1a741b1844129764e9c3b396cd055e2cfa220d1ad1bd10e7691d839d1c0a2c0c5e3835127990e7658993cd06a22f521c0c03f02fa0e041ce86490e421ce446f88331a020adcb25439d82fa192439087390e6e0cc491d839d007e308403d86a10ed61da446a86491aea0edc0f38c4e873b1cdc198923b007e1924390873911aa0e747029704873b00fc6104381807e05f439b8331070233c40e292d918090e0689591ad06c637a20becc3f007f00fc4df817d007e192456883218d1242ba0bec6490642))) (q (ReplayFast.packedGroup 6 0x964566463f949226ac31f4cdd8eba5592661c2eb1986335e01b810499a3328495f8b18998751a43c382eb0b2232ee2a096bc996f2cc42bd8b1499671c7c70648e38d36238a657c0552036318a537ca6f04022912297c52f00fd31e604c80a305a6591a636c647249d318e02c80550132028c9294c598d3613c402c8dc698a343746859640935726ac9de414b815210b2041c085010600540a54c03813641ba1d6c049013e0eb42024bff8072435c2f14bef869649f2553d41b1882506c5534bdfab5a2f7a508c68f14212f7e6fa85d68333163c0a48198979f0f3c5e4c3c707ed2f0e16c83452c192bee2be857b15f52ebe1f59409080644b25d2c52d29dd2e7e076878a97231e6c40895d0971318f47c848178686205a5aec68518f12d5e16c925495ef126c41b49cb8a56272a570c72105b2385a56ad443068a2b82330c139068219846884aa785622bda547cad5154e15dc5474ad58b0a15e46314a3194620d341a38ad4963f56741224a49a77a2c7a51bc20126511a8e9d686491492080435149a58e42171cb1e898d134a28da5a0d63d1ab92c1e6b38e3713f52bfeaef936113f52bf624c851b1f7d231e15b88c6957b57c410c4ab58d223142552c3511bcd28d61de90ea93d30824aa2481f85ba162c66d910a84b3218455289e9103e190412c4a2b8c921ce446a889b04024afc5d783dd249e2ad4afd8ce690ab2c7c10088549347268c10089ab945614b429089aa945726b42928b1c8d4735742e88d1b1aba1a8c0dd8a37145626968848a348d4726944c645efa39a040c36191af0d46336c278931a84b34e0c4308aa5103e17bc3538259159e2ccc4568b06903f218440f425985621a9c36c88bf118222bc42b825913f62d5a54bc73b23a223543ac86f90eb6226c5e783df178528b609c85c894230ac46ef4a098b1a549a4f4ca97160e1a345a049e793d22cca4d1d3470c92268c8b695e09347268c9278899100628444e589ad13ce441c5044a119792149458e8bdf220e32ba4d1ccb70a4a284242ad34714de268c58f899f13d22af45168899249e4afcb278bff156e2e7c42a8cd6945b203c57e8b9119ae2fbc65982d90e4a28b257ec80310e22bf48838b732212316257ecb5722122f8a55ecc0319862e9455e885519b927a665d8bf919a233bc558920118d9268e9a393ad171219245d78b5c8c7f4eb45c4864913d22e24324873911b6208c9d68b5d169228ec31f89fb0d4e0ac44d18a2b15fa06ec6ae4a6f94de4e0a57ec73911ba210c46d879f1bbe1b5c1588d5d090e174457f859f15f9357656e85c7147133fe15b91e699c31cbc1f5939e807b554401e93e2997f4734a414bbda66229fc1a38bbc98e70bac34c859b0e2e1c2c38a82df13a2511403b84232aa11ade2bc86b6967335743ca481f97fe2adc65f8cd7173e31cc40f8b38989f313c63e43e187c2009a663d6f7242e5aca5d4ccdb1583090c6e34aa599fe31f45d48cc716822b045528ce1103e301a9a2c67d0bc54cc61a5834314d54c6e33681fc8297026c0a550198cb6175c2fb842a952f1a543478c7c950f10841e293fc8d0f2a5c54388d511ae1a1a06ec0dd0b12406298cc5492de90f8679f83e0836306c414a462389e2188c01352e18802136a66dccdb2cfd0e761ce89e2a48b1d6c37d8bcb245a2f6a849c1c525c1404e3799328921b17944864a65ad7e49124fcca650b06404a3f6c1390ab11e76a5f87ed21251b0e255858b02025ac2040c79d0d8500f601e80808f3b291455289f90f3a275a986c72125591e761a8879c97ef2fdc2bd8bd6a5e316045e841678372059a970c1b9147132e665c8d1aa5b31a4c3458af4a4ab14ac24d9254a5972efc1a38a80a5571acc2f893308fdb08bc09b87ec9113474431d8889187537b691394b29443288457b8a211bd94a9634e925d879655fa924c3430f361db44158821267d48f65df82d916d148e604e92892ac148b61de930d07bd47c64f889fd1c8e285a537d16d14dd476639d88d523a24df48d8c68b168546b62c09378a31f01ec1e29302a31b5b6c26f516380ea003a896c70b07d65282885d6db278143be9df84dca16717c46e586590c59404e2ba8aa8991331642c08c8880e31a642cd809b00e2442c22d8423202542bea7392110a4a499a65cccb90c8a26ea84dc3c72cfd28965018a24a12f3b94845cf37024e3e6a844cb810af230d4b6b8351172542166658a29021e2eb2776c59b11052b967768ae4a0431a4c3458b30a03357749eb96b09f7b4e6c0ef85e29ec7040c505466b8bf219aa5b1d1f1108d28fe3458693147d19ae278866b00b22d8a79ecf3d1e7e15a2040c0812aa13d260948f248103020404d83649e770f1434c94e09e0333942ba8cac9ddb0d141a48bbc9dd7509c6794ae595ca0d0c57b4ee99c5615ec9ed8df68c2318443078ff89b071d7c91e4c679d5a41c4222906089871e5c6c18e1d100a130a311c62318bd24265fd8c3906a22e6a335c6c109e219c433580a318cd1536484854c9c7f0064012805b242e4f4c3ae842e9c5732ac9708ca69c5332ac3478b189bdb0d2c5204de98eb22e4a1f0c42907690eae1d583e119d1378e345869118f9371eb1982729b6f1914723490d8d3224345b385529a7715c44418a889a6b4714a7b8d1a9a6341d481682231ff9333634c81e694430d341a48a7e9417) (q (ReplayFast.packedGroup 6 0x109e34d842693cf1d7434d8da493af16548a481db0d3e55d42ef92e711d232322f5c3dd20264742084d5770c921cdc51881088bbb080470c44d3966a2b4452189b515b22c82103c7850c9e1a5c8d78a2a82130424b2e8fc5040e47c410083dd09a6326c29685dd25f5134e1ee852b09a64bec1a28bca89a7391c95687211735122639b852b0531081e59a8b091c8e2c62084c73713ce59744eb8a3d0402292452788d511b6234c44d87fd10e2042c30286f30dfa17ac2f68a6f13fa31545c1896319560efc1588a110ade089c2348489040e134c55081091a0e50146454a6f84020ef4a248c7e949f293c39f852b1706577c6554a4f937e577c5134a49840216543c3846109a64714683873911aa226c927810b18f60ef46534a45821e32ca4ebc73713ad28f64da8ad116122c64295930c94770ef43054a31a28a5bc40404a0bab7e0f624f3d44113af451404049c1893232ca4ddc9bb0f3526f62c4962481830304b5c452f807614ba4ddc75916551a1e39d868723a126962558d6d02de31724d1cdc51dd522766308d7b1b260e94b7b40ff8b32005407f955085c30b8444e4889a95659e418e481f826e2f0a3e4c3fd0bb109a60bf826907251e8e67192731955109e2db92e70b1e109c33282bf048209ca39ec20919411b763c392950bc64e6c0ee84168ad7108c312858d19d21204054856a889b161422646c39f923f9410f901e8d5b1bc496246a9884618949448d4a841b149ca2b40c19c22083406046a38e661c64289830900bd190e5c68c2f153e51fc5f2463f97b6309c65087a3170514be2978dc68bdf5b54317852b13e226844e985ef144d18beb6a8bdb18aa2a6c65585ef8eb60d1ca4d425384a632822eec34517b5134e29d8e14874f1de43ba853b1b3d0da63c19644866714ac1b442fdaaee5a9212ccc1b037227c2129cb8319562bfc653424b8d5a1f22041ca57170626fca8d852b0de64ab2040c081010619240f0965d0496083a0f0c1e12dc229b2125c5712daa4dfc9608787076e32fcb3191ff1e09083e107875b23a21bcc390932904022b42107cb5915ce1c8410089c081075974324820f26fe24149c996d50e421cec46f883311a6203c46a889b10c6368c1db860b01063c5410f954a841f218c107875b2cba4744379872116ea2da452b930b15a1083eb2e8863177e2d645368bcb15ce192498587210df247420f0c345068e290a042d1d11a36190c56f4083977e274c536934f15cd0206040808505be0784090820f2bea020c8e18d6d147907866658cad158a28a484280ef234e147c54c40d78d2e1acc327954c8103020406b81e1238a092c12c86491a0e5b548e28d1b04a626f43c2864f255a17bc518425998624d1c3c2864f0bdd07868e281e104971d6c3248d0706662f6a0f0d65d2daa47143248d0723a230844de8a3b100a4ab495f8b0881af035c04281e10e2e0b7498e96db05be04848e2870b049659fc1f294090c9e279a125d1c52782137c6b687790eee15c428c965d04962b5412c8a45074e275a12cc73d11a621c446a89a51681092e2b886a281af02140f0871705ba4c74b6d82df02420b5c10c80d705ca59741258ad5147645b4104820126da3c32125d1c526fe1a8a0f0d50b103e53da06ed0fb1f99035e8e293c109be35b42b885192cba34d456a8a3b0e7a45b410488d30402203c9b682fc8103021416f808119ae4a02040c03f10c6471404282dd0e161c4404086972502336c48394f7074e5974537863f1111020601f8863238a021416e928119b60204125408583c2037400a808505d6035c10740dd8c5e078401182eb28d203ac269878504b215c454486a908c2037212cd1c52cba1774683825889a718bc17580eb09a518be8e681e183c2335c17545ef8be24ee48888b1e84b31cf468d88d510ce09622eec9bd15aa105495744d398624714b6a8d070e7a235443389bb0f3609663ad86fb09962f6a129c5ef0d45092e4318c3110a9078617595f502420784107cac519022d1484284d314910786107825305d6268c12c86c30e36162c3af95f501d651a46a387850c9e1a5cb7b8649265e465401294590e72078412588dd0c5e1f4c36e81111651083e12982eb1346096438d812128d229143ad89e70b1612ac3c3820f2ada2d8c2ee49e798624dfca2c8cb90bdf279c39e420fad6a4a8c2c581030f0e282c2a085af0bde083cac94a4593a630245e58ae71eb629124d1c12102a2268c51e4a4980c6392251ecc0b158a339484284d302723bca4d1c25305d651a44d1864f145628f2522c9d316b22f945738bfb021e149410085411e1528f63c289d7a68e47144eb876b147a51345278ae70b8e290a515c6b32772327cad885150c5d275e8e294f72cba1a8c2b889d7148a1184a2a8aa2934747144d196e32296279e46a89bb8ed65b445f349a3986221542b88b79133f1e1c65d4855a38a53dc351c64923a118fe8e294f7211242bc68d44d384022d121d6c75b17950e9e5c38515193d094e39a825305d6335c12cc75f02065a8c2788cc684a70bac66b8cc305d61cd4081946904a61e1412c83a71346267c4f3852319950e9e9a38a6f10aa4714324873911a62374438884314565314351425988c2135466e4253a8d20bac0818cc30e6a1954129875d09e2337426983a70759094e6188a6f19f253dc31f82531376) (ReplayFast.packedGroup 6 0x5b454841ed82da020c5488c1b18aa59740848bcb070231944f8852b2a7105b6129937f010207b412986910c921ee429a83b701061924ad581e305b6542c25b876d25f61fa428c945905d6364c25480eb2d06136c0b6877300ba111421f91fd0ab61aba29ac6910102192412981ed05b612dc29a94f723a24bec38e945905d625840758cd919d630043e88a1c8a6b1a4432487b9076e094c04181ed2b56078c6c985191b1a4bea25bcab3134229b4296926484a702040f685ff04a616142bb8aa9095614d41db917a84a71a4432487b9076e368ca85825323a212dc37a871f237e2f94b508cc48bff07b42ff85770b0a020416d8691010624144898aa915261a6c0c48ba905d52a4e3438a4322da0d845668ab88bff07b4348864901061ee41db85fe8d0f080452145ff9b46094c25b94f723a21db438f949d1066281c61780d727d2384a129ca6d153e1d6ca8741ed8d2219240f685ff15121ee412983bd0eae2a6c64d95fb0a5a47c22ffc1ed0102020c34886492a162bfc34386f522aa5b543dc8799077a444c5ed8a9b2bc6329a0f6c6910c92020c0f68a890f720ef45ed8a9b184e326c3ad93cf2ae507b6040808315fe07b42c285770b022a4a0f6c08301022bfca7b85c50d2219242f587b9152e1db43cb85ff077a1bdc38f871d063e20843cf8bdb1536309c6458ca102724c2c3338341163232ac11781ec95ff5b5434886490f720ef45ed8a9b184e1d6cab991d10a321c7c38e8c8b19420fac9ae45358c9214d455f8df30e3e2a7a566c5e50e625a8a551c5f129b12a2e34883bd0f7102060408a8b15330d2c1a18a6c95170204355c0832595020632486ab15162dd4390873b11aa237c40c883312ba2dd4041803f0e6e020454c8bca95171aac0418c1a8d571aac2c28a8b0c92020c01f873714ae1c8439d88d511be20644198913010229b454cc69b267d1aae54586910c92020c01f85eb0f7208041db83bd0d561c84405875b15ce1a6c5368bdb29ee364c6b689d30a32150407591f724b51aae5c18b590eb61aac8e84a8b81062a2c2c28a8095171a4454587210c92020c8e8875b177d2a2e0418b6894c356c4b0547b98f721bcc378894c949f1be49224a4d81d62652518c63d1be128262c78f3c8a6b14d452649d7a2a629824dec01707ed11d616d9452835b06b423a49338ec654fa43dc78313790b862fa82e090ab1d7c50446678c9e4aaa317c5f718bd0f2625683c88277013c09d46278696354a310c0192d250c6628f83188c0b15e443d45b7a2f257122d6c3471c15122605c90ca88eb47ecaca44278bea5a3a20ac75b25e90efe0c586208773160433343118a76359215cc19f254509a610085ea84a733c47238ca682131a443458c7e8107192412995770212020cb798fc50b5a47c415c8b7512b625644ae8c6f18fe31542448721218a1a2c72288d511b60eec1e0889b115e1e7c13480eb01fa03e420a8e552276316c24b86fd093a31942db86050ebe04740ff878b109e109c63d8aff210e31d435287ef28be0fac99182dd05ca0c44ad891d32b4109a604196f304a647c4abb81091f8a16b415c8b7518de431446a8c5518fe12244698bcb0eb61c84175826918f62f3457f8c5b175e31d2134c0832aee0bac38a871102120bb4b79825323e23f142d682b916ea31bc86288d510fa31fc3458c550e421a6c54c82a7126a0dec1c283871bbe163c3528c650cb6154c989826885735bcc34892f912c6326c6558b8317b6431429684870e420b6446d88d3256e43f43cf880f054e0aac15c85bb08ea2a646538df3288e0ee41df81ff043e550a2d6c1090817363c867408384a655dc9bf8b4101061aac39d88d5081631fc54893211795102e1298b41010655dc355873b11ba210c46d879f11aa213444d91cd26fe0424348862f086e16b429680eb0206189c42a8d271266174c15381bb15462afc1178df3249e102c52b485595861eec60446278206213434d8c591b8e01641218cdb094616ec49986a5054e154c518800e8b5b55dc355873b11aa10dc31788dd108621f41758717228a2b34b6d85190a6e35b44d18855255e121c2e990ff151510de55987bb17f5020e5a08082874f00941fb4253aaee1cdc32484372882094c3908b83137e4be45ba42538212192421b92d52a1655dc39b94410e76234c1298b7518aa27c45e58c7b163e0b642f480eb1866495420a8c6518b60e9cb30425382121924abb8737086e51044eb873b11a6203c46a889b25aa542c52792f9163e094c6538b8317b603e42f482d91196125c2d68c91093e322c29d872f2bf116b65ed82d9229259841d385ad0c4e322c15f9664949f27f4b138a22886f1e1c21b8a498b221504b5e950c8d574f1c65f91c48c5f2684b2689d28947338c561948d181110de0848a49010755dc041440b877207fc10195df11ba1f4c46a88af1a2a4c2420584370d564adc15c84a28107020c31785ef8e422e0a041d6d501062dd463f89f115222f2c390868b0a56171a041d6d50d22020c1de8e450e4217ba524c787219e29242c88541268a5432524c2c7149e29225a0c109176a433a594cc8d0d4a552258fcd8f2a412a8e6e3877515452b368c682ea954709c403f867d17312a666c7800e94df008c07c83f6949f4b545da800e949343a44eb8c8d2b3a574a51ec7150aa528c602e84070895)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1acc9dc864f2b624dcca3442ff810a218c1cd93c70e76237c41988db1046235444d813b0d9a021401f865716f20bfc20b830d166a2cec521891d123e082451881bf0c3234e41bc847306ae0a3c15a88a4882f30ec95f8af887370214040845d007d0c3634985dc85ff37a49be8ad084d3419c30a90008277021401f80810846327c9e3873b11aa2064433813b0416440c1db826903c218fca0696bf20fe190c26842698102021401f9103076e082c9e3873b11aa206444d826905fe1e744318cd12d7e1ee43498ae685ff0204042803f041629c417f91ff14f21ee217fc0850d262be2134d3c70e76235444d808504d22b449e3873b11be20cc46a889b257e34bc52981bf172909a65b292bf1591082e6ca85410a5d0786211858d21421a64258920f1d9635540d5845b00e650ac20b929082b7499c5f28949153d04ee3c1911a810b192404081e10d42021437a8721238a295c47089d5170604eca7f873f11aa219c26580ef137d04ee39091c511c22e0c3c396610f8a26fc5ac9155036614ac88b408584d202040f0873b11aa234c46e889b115e21c442180850eae1a146f9924f0066082c470945907362de48e88b7910fa10dc957813b02b61eec5f8420b81020784134873b11aa22bc042820b0d0a1d5c486876b0bd21a143ab873b11aa20d417f8a6d153626845ab8aa8841716348508c1f0b1a1d7c32b86a12b3a128403c88e707ee3cfc49a8a1b0742101c9b440858e76237442188d310e223541348081010a165c1e588e1278203ac1058cf1157e2e9c5118ad91989082e040859711c2516443e852f11e22de4a7b89a325fa1a2c957843702764c840ad8bf08277295c4d091091551021639d88db1046235413481e1010a2afc5d38df7027634049908c048277323422c86a50c9e28c467b40858102078413480850ed21dac39d88d511b6208c105855b0eca128c39d88d5086e04ec17fc7bb17e22f6c97489d28277234c438880f11b61e7c46a887d10ce020452b8a6d1226243c4888a9b25de268455482d906b235d492a9109263e126c1e083bb0bda179c54f80ed0f162ae442782ff0d4a1b5c2458485061a04ec2ac42ff8e5e0fac94592ed05fe5324471420b90aa323410586a5086e1a1c26787bb0d5a28c460044cf94ae28c455c40858e76235413481e101020214267890d29ee156e2c690a10a6a307c68483f6899f219c40c80810d1632acb088bab1586133c671890b144d133e4c286a10a6a108c2678c090c3e0b64117824306823cfc09b959a810b1cec13481e101021e1442a8c8d041634ec35294f7010a236c41188d50ab61a1c2fe94ff14622b7a343cb83146232822fec8db1046235443386870bfa1aac35694191802265c66c46ad937e2d649938b928d572e6ca0c8cea8d0f134493980ef1419156e97786aa84d302040f086a10b261e1c8d090a704d237cc1db84d39b1e4c0a134cabf0d5a43420f0c68707ba09a40408df3076e07842cb88e1278203aca2684d283c31a143ab81e112190f7637986f10e422b445cd8a5715aa1a4c2bf8a3684d31a1c04083dd11c251642ad81e104d214bc59f8abf19e234041008e1a84d31d8439d88d516f209a44dd455b87ba1a1c04088e128b2165c3c2885511de23c45bc90d1157e156c5a443dd83c21a1c040873b11aa226c3e88761121a1be43b183dd0c060edc6679103040226ea486d1d12d7e2a6cb0c8c9a8ec31d843b391d88fa31a1c0408855152a1f42482c69304d11f4639d88d50e6e53dc8e8937d16322c5c5688ae7132e2caa343c0810f0e46843e887570d0a221434386f50e42295c56a8b832b1a26fa442c59307964b1c2a0917b27ea178caff914d08ad1a1e0f08686906b2e0c4df8b930a562bda343c5e90d0a1d5c39d90b123a2235434385831136580458c47d1810246843c38b3f157e4e8c349834d04020f743e88ca707964b1c8bd859d092e2afc60291950b5a337a3e8d59114451abe35289da858f1a841638b288d5b344cb3089810272337a355ca6d1536295c4cb8aa888bb164c33943d18b2e12ac21185a723aa0edc010890d0c050e6e35083b70b2e117425e84350a961d7c60f839b07a208bc173893504e517fe41a88848b830f2c12c455b8d0a1a4c5658b248a6b01e41e691e28a5f108c34c84ab11c20f2c69e959b03561702267c4230e261c5450d82ea896f2a64965443f98720d2c55943ad99d6391c650420b8d66082a12cc54114b5094e51e82ea8103020454c86ab010107b629784a082db0ef426740818c9205b41298081087e2a4463d8c6f13e21d5c29695fa810310fc12981ed01020b6c0b6864901062f2c60d8a9112ba09641d68b090312473417580eb0d6e31943af84ab113a0e04376851918fe4e2467f443f83da094c04082db02da19240418a911796306c4ae8259075a2c240c4869b05d6371c07582430d6e10fa1d6c3611a5e1bcc8ed425382da1a1463d83ad04a61a040f6808105b605b45e5895d2cba31bc4f8818905d6371c07582430fa210fe66d8c64875b1a140b68c7b03da16443ae86811ab20422199c82b105a1ab43cd41ed83da2a240b68649066631546378527075a4bea199c1ed1512094c04082db02da1924041868118363154637965d037e149c39f82eb11aa03ac433912724b507b60b681ed04a6020c60d8c5517961d6c19989f084a7) (ReplayFast.packedGroup 6 0x501c0d58fa8893b12ac62e448b99ea15f4640447393222c0c4c6445d97b604f4653445b990a161a21bcb350af62c621fed16b2a8d0f463ae8aa287831d7cb3943b180b2015413a438b8eba53a207fc07501fd0d5e45982d286031d741d88c9e85ff01e41e6930284c31c7c95741d7845e3c1a0adc08502b6004401f8737022a108402d826082b7056c008803f0d321d7404294bb00221cdc042803f0b360cc480a81d682b7004401f80850e6e056c63c81150842098619894da82b71cdc008833102b600fc6f581d7010901de2cd807725b5075ea3482ed01fa27420dec71309e20524acd415b802200fc34c875d010a1cdcb1640d380f61a642cd80d322d253746dc81830482090c06c82d32306485422f40118c9200420a9c7850d3a0f2c85f401180220214041859b2a4e451418082368023020c04287370b36004403d826103b606f444181d702a60a840ad41d780ae3124b2341bd8e6e021400881db04c2075c0de82a083af056c0dec1bd03ae0bfc1c594dc85ff01ec350859b2c86448c8b7805f0c4201220dec07b0b3636e40c180f901fa015c5a981bd0ede0f44a6d8025158d06f6350859b2c86448c6cb81bd163649420adc1db04c2056a0edc07b0d421e1c85381db260a079a0a9c3150b36220c17f815329b50c5621083c50bee4ff217fc75d01f203f41e884f1150e536a130c59b02025aa2106c20d27a106f6b2190c31636017c934851682b7152473b8e1f07a241620a9c3891b710046042859b0e6e00443c391a103b651043e28aa12d9247142ce873911aa056c1fe889b021658040a98cc5174e288c2608a4482b700440428aa10b3a1e1c0ed87c50b361cdca2096c916322c849b689c080230214b7980110e6e056c58b82610e6e0a8428c875d037a23542f8912d0e5e1c64258835705fd098639b8b17037a235444d92bf0629056e008815b037a23541308cab19e610dc6044261837a23541e085f10d261a6446d879f100e226c042859b0562042c1009301076e117c352805d04c2196a1e0c69311364f1c66892bf04025adc94b8cea82b700448a28085168626d459a8ad116321a2c2bd8e45076e1c843ae8ae702b61bf472a80eb18e5056e16c875b0e4249548818b2a802306f446988d5010a004428c815b079653c20adc737162e53fc17f872105b258f4a8583fd186637da008c0852de606f446a8011195633cc2bd8153168500460ad93a1037a236c3cf88d511a60ff422d8e4502a60044568415391365804b1e8c0480231c8404283fd07820eec22d950b101e22bc4da8ae7123e2cd448e8b3f05b20d642f48837179a511c92a849d164207fc5958ce100221b7c2ce8153112643f484381c3036e23d222dc57b1bee0c8459a44378af658f21fec89b16325804653415b837a235444d815b16864afc67d415b837a235444d8cd111b6208ca8593a102b610dc97e83fd14625ada21bc57b1dd237dc94e8cea87fb5adc8b686a713850eae1f283aa837b1cfc39d872103790f7697f811487a31a842cd893529b90eb61fe918887371dd41c94357a86a58f214cc737246e0a6217fcba513962f42107c3ad18e906f65cd94ff0a4223845c6413b8d2628da042c64902761cdc0428081037a0bfc3c4912307ba083a0dec085096e04eca7b8357037a1c8439d88d511be2064419839b0d16116c3cd439b98123714a5f41bd810a12dca7b8357027600fc32b8bab125e295c5ac8b930d160adc09c85790eda0ccc461837906e636148e885eb10420a3c0de818f08d21bdc10081ff1c850d5e09d808516d21c841cd42ff810a00fc17f85f10276020431281971aee1a9411791c50e76235446d88190f3e0f4421b879d06ae302221bc819096e310c5408bbf247a4c841a089ed026e579a1e8cbab16d20d5e34593e0841f021409d873b11b61e7c46a88191136020401f82ff0be2065c11786250d4a12dc3b083d129620d5c21b879d14da160c10744379886284457c435797562da48de8ad0861b298499142ff86ae021409d93c70e76234c40788d5007e020425b830d05fe53dc5bc839b23a21a2c21b42ff810a1cdc09d83570f1202042c6912305fd0d5e040808502764f1c39d88df1066234c40788d5007e12dc186835729ee0e6c21b868b23a2116e8448828886f33ecae88c088737310c5408c350d1615e48a743578b261a64211856b0e261c54b5882ea861b226c5d58ba114ae2d643458633264252341db89d50b4e2e4a17fc085096e04ec9e3873b11be20cc46a889b007e020420b876102b60bfca7b84a323b219fcb6b42ff8e76235440c86990d521e742f2936f15cd056e5d092bf15a104ee3248737010a00fc3ae82ff02761acc9dc82410c9e5ba209dc085096e4f1c39d88d5010a00fc3ae808105fe14c409d843708b6237c41988d3101e0214186815b2cb6447455c415b91be20cc469880f0736237c41988dd1086236c41188d510321f8c0428081086a2e041ab83511a4206fc5f8894106f2259c518815b1b5e23844c79384861b0c34675445b91be20cc46a887d10ce1f8c1278b9b172624bc52b81bf06ea0de44b38281171a23845ac938529fe04e41aa88591a2249cc68f85a117d510de040808518762a0461a8c390bce2da443e93c7177e554c4668c2f0936238431f439b86ea06fc71c8a6c861b242471c8bfa85ff1cdc042803f05fe)) (q (ReplayFast.packedGroup 6 0x4eec9db95b30ec10a966c781b323660314178804905d60054152862507221d845a98123122a057c89685db277656ca152d1b305d60314024803905e2100c1fc94092b72049c4ae82a51f9e08847fb42a584fe085419891b305e20bac20183f9281256e4093895d1b1e0a947e882211ff125762018d8f03663cdc8008ead20e2048c27e923102c214ec83c85cb2b650a9615286130c023ed2152c1b30022180473c890f02c248c455b427f92ba4134096812b1db63c948e3892b123508566c78215130a0a94826812d1db64f2c13f825a930b08544aecfc907fe411c201860120a10a964f7904c84ff0fec200904d1d46412c82387b52091085619582a512ba09fc10a863705d60fe4a04495d854a220410a827f0c6e0ffc3948d8f230e46cc1fc809d130a18c42f885f5049a25724c2cd8f2b6225764868601044a4092152c27f0c6e08543948d8f036613fc3a6877f0f02257407191b3238e0a944c2898f9faa23bc095830b1e112616112902d02563c5c195891a854b09fc31b82150e521d346c781b309fe1dfc3c0895d01c646cc19582a511dd257632380d484ff0854328827e8ec33ff40968ed284ff08543068d8f1d5a3f5c13f903104ba087c80084cd0ec20fe483344cda0ea1334095830b1e6d1d866c78ead07fe41c44e4906084ff06cc8d990971dca04b483a832b1101085613f874b0e920cac440895d230e46cc10a42a5844208947f04215813a086c04f8215251225843b082a513033f0c1108fe0854b0a941128fb492c340047eb821f206125760d982eb212e243c18182211da6049c787427f865609fa4a4cfd31fa239e47e787b51fa909fe13f8d8f07220f9c8c391b3013a086c4ae87431291257613f8d8f072225744498101230e027c5a383e70e9a0fec49a813092bb363c13f83912366461c04e821b07ce1d1c4a4c4cd1a6204ac787894184463c5a49ac5130a1e12c487b4391836618945a9817e84ff0e442a383910efe06cc13f874d28fa1cb40918625230e471cb5e809f0b12281213fc39103661dfc2f185910b7a1d0c1fd827f0c4a00dc06d832b249a04c213fc1b30efe178c2c885db21aa44bc13f492f9faa04b476749138ef209dc13c8291254d09fe13f8914872306cc1c895aa921f3b3c0938f08921b3f4c7dd8fd11cf23c247e78fb922b60432477c8ef1fa9231641d905f20c6551c1cc8b9e917341d40968ee4910314fc0914215842a5302312c625024e04ac77146259d9204b479944cda0ea04b40958ee507ce3cda06ad4750376035461b431d9efa088c7b842fd8eea0b3c053927704ed00f62cc8d7b28c25094257803c81ff040407f82fd0603004401f40ff90fe0c0407f87310be223146a196a3099903fe3278c9f084217c43598625118a1d7418e946d01fe5a7a43fc01114651f2e3e58dfb1d51209632485ea899b193c2668731145520262ca85d88d9f1a2c59c44498d0a507c3cb83b7104a2c2a07bc5e90d06428c07b887f1102214440492b90d9e1122223c79b044a22e2133c6951136201c3cd810b088e099a485c36300bd1abe3c185930d3a21dc37586370d5d08762a0821c91eb0fac3978aba91df04ac0968f0907ce3b3a091c121024600548da48e789ce40fa40ec24511ce269a273d03b1e42139c78d46c9a4564a2497286c8814f029c40e48e7856e0abc4d848a5914a0adc1588aea914b2c541578c22906b20d478d8f1d1c9e1ed478c484f8a46147c64d48358256213a122c2b1055e277a098c2452b3203ac3a587470ca20cbc31b8363230e363c1fd840123c2224ca038131242220d2098c363114a596c93393851212179c28d8d5b267a21ac43788050faa4afc09a81312cb20714087964316b522969dd8cbd20ca3cbc7998e511e621ed479648938b2a5af2441d3f11e2d21669ba8f34909f3e147388f7f0f6a3e0241bc9d913fd207604d82d2848b44343fc8b3d2b321d2c3a387430ca6194419783632366461c6c791e116ee027404f92890e2617ec5e08245106e501c40e921124ce2424b2c85231cf9207643193bb2042285c427901d103a456c0958f78909f02b451c8b1d06322c3a41bd5b52c8259f43bc9018906b4eec50b4823848209da3f2c16f23d11f460558e028f8b1a2c18c45c3830e170c0c2478baa0e029c0634769ab624af413847619fb2089481946fb8efe429a215d2170855031e06382d28b4f026c5aa41a18342169a37bc77701c606140cf95ae8dbb163c62e46ad88064b82355cf8d1f4e3ec43698f8a87c3166ca9343ab87560f82354c1bf2a110d7e23c85be86bb342c13c407386be0e3413c835d00e51a1e3af858d1b51170e0cf95068b0f164c2a092c7110a4e6c2c385c28cf708bc856465b8d1e38849fc465983722a72321c3b70f7d18fe67c8655154e0b3c3608dc12089188631e8cfc8c3f19ec9758d7c8c3332942bd8cee861f1a5c3ae8591061d17f63f284cc863b1cc49dc86592af90c3e2a0945b12761b72056c75b15cd01ce03980ac8303534c0c04275863a0c3c1c6926102e209d215ccb33136606ec520428985120ae22eeccf50af632b22d3d50118b9161e34c809f083a352a2b5c75b0eae27322adc49b235914be2c08a348a43335488193d88987130c37c86fb230a1822267cc81077a32b2220cafb08822c3a24ec58b093907e60fc8dc68947355431281972b36) (q (ReplayFast.packedGroup 6 0x2ab46234275865e50dc0d08a65286a1d7ca11958100e638c413a81d116fa0b041c1828785620804a1d427594ca38c455e94350ebe225453394232b0201cc3b3876b0462080c5c785e905b21b047748f2b24960cf2101c13d00e50686a1a875f14ca01cc28582fb2b02508c5fb8203065e50dc1438e310342580444c880113f609d21c1c64703a10b06673857b19390a1e3238bf684eb2f4c2bd8bf284072f542bd8bf483a3328c2bd8cec83432d2c2bd8b50827b0ac41008647027901cea1a8a65086e3f14039841b022901ce2b88a65058210dc7e282030ebe0ca41ed83dd050e01cc399846e80e7428435081a12c7601cc0a382be83431d7c0e883831276068413a86dc850f1a846c1875f00f612c42b2963b030a0e0c1c4953d050d0f7621b8fc5022a29921edca651f8a1ed421b42038582080c00885dc84070f7431684cd1f8a0b043c08a65161a110465b854b07b656042478203286e273a101c6a70c7217a43b1876705b22c1c392820913f61e4c45388571136230492786030dae080c260922e8c5b0b04718832f058113f61978e3087bb3f14160868728690b067e284370d420f7453282c109fa58b2160d43514ca10dc160807b28ca15c480a862d004a26f48d994dc858303f4160462d94ca2b1c21b461f81121cfa285cbd90af62fe21eec437286a142c1ee861f0af632aa30fccf307bb1d845328fc50ae24284a1b875f2c861d9c3b58647293e0adc3da83dd0f8e2424414882b105a20bc44d88130f3e189436c85e50de61bfc77482f90e520454102841f0c3e18b23e3c64714ca1d9c3b5857b270a20a4415889b0c4a17a46fb47b5884604523b0d4370c632e0c2bd8b9a8c4b563c30142fb85f64bc45e242fb8af60bea30fc74729b516d69d989f48abb18b4318847f24190f76a6e829707b9142e3be84410ae2361c27ec75f286911065328b0d11d61102266cb2d0af62c42247cb2f0af62c4a1edcad70af62b7206ac0d523e50e469839142870b1ddc3ba806f2c2e597a18bc5230c3d0aae0ad94e685471c945d6427f8bb61e0c2ec91e11cfe16545da827f0ef2525417682eb0e160b7416f82db269a103c9409583219e0e145b386ef0c9e0a8ca4589f7045226e2151ce7d168909fe3c185d90b2a39fc040421590b251e20f4c9f1144e121c50b410d8ac65612059c0b30545041e2a585b8816f15742dc40958b2a19ca044c20d0b6900ce2739038801300241ed8d8f08060fec4a48033043e00241fd840307b600cc044827f042a363c0868107016e07a4222809483d33fec836830b02563cc205bd05f1fee04ac1858f2c812b02dc03487b1012a1f6446c905e820f041c860410d9ff2418c185812b1e5d02563d887d90f56464404a848f0c1a1b3432a400987b600cc05b808904fe363c00490611d5a41c463383911fae0c5c800825d00d20fe418587b120ce3cdc3ec810d0556123a004c033044608941ed80b7054e022413f8d8f1fa61b5473c8fcf03d23ed422283f906163f44486848f1c22217c306800887b70ffc019827f07b6089411181e887b710041ff803304fe3f5c10f83168723087c2854317899a40020f4c98f1f6900ce044827f006607a401c8401009203144ae9031061626020f4c033062e46cc062804903d241b40968ee083d30e4413f80890c4a0c2c3b0892f03d2010c0148d8f044222e41fd83db000e3b7c3da8ee287b704b4755804d088a23143d591ca8723417c0968edc862f00cc044827f1b1e3a6c812895d205a0c2c7f0902b0f6a409c1fd894080670fe420183ff04fe02246c780331fae3f4c73c8fc31fa23f3c8d98445121e3b3c8e5830b0f563ed48c88613012900ce13f8089080600cc838902b23663b840938f31061608847fd403387f2100c1ff827f0112363c05c8033062e0e448d9860120490e4610a9280806706cc830906720623ab46338033073246cc0268ee5212e05848e5830b0fae1e9c80080ed1c110c5e044832904fd0a963ba83da820f0c2c7414089854a041c1f380891f8625741ff8403204a1804818408984fe085408383310f8e5bcc0d982a507261dd46c7827907ce1e143c3877701120ffc20183f908be020c18b83912b6223bc27e821f1cf123be12e8fd71fa63f3c36a8c4e862f0c5c83882251fa5022613f8215020e0cc43e396f303660a941c987771b1e060c0aa9187013a1dd413c83e70f0e0db447790c10112087c12e87ad162e1edc7fe906d202e086c839940724420cd23e3c1b304fe085419882a507261dd46c7810704f20f9c3c387c711de43044ae825d010a0ae24aed02d02563c5a3e3c27f020e06cc10a8331054a0e4c3ba8d8f04f20f9c3c383ff08060fe4625808105720e44ad884fd0f8e25067e1822120611f1e3e382231d591f1e12e850b84463f5a27ecfb51d0609747f04391a2b61f1c486410784fe085419881b3054a0e4c3c287770eea363c071839107fe100c1fc845f020e13f41759409060513f67fb8e831fc23fec769900102c21b542228a8c820f09fc10a83310722100c0d982a50726363c07187850f0e041c84b8941024e088c76a41078366041c5a984fd02be142c4ae822329f9257681585cb205d0e4631281230722245623a82ea8a1729445588a63155e192c57043919b1e06cc3128b5302be048c13f821506620a941c980e30f0e1dbc28583eb0a0e) (ReplayFast.packedGroup 6 0x119c00080af0136172c0c880691fca0194786808b1fce025c2d187f10fe6072c0958044812f000c7f884f309d20c847f4408b888a497c45d406980063fc47f68069202e0dc41c1406980063fc40c88fed0b96119c3f588870b4901960708dfc800701a40618f6f0002026c05e8e81011601947f38fed017a3a0403480010006030c7b780cf11761e9c04b80b3024a2e2ca318f0d29c63d32059cfed017a3a040328fe711761eb43db80c51fbe01a4000800301863dbc06787150e1602bc04d8dab1fca0e341b88a730392392c4448f0d0127043c523406980ca3f9c000800301863dbc0678fed015e05540348f4d018a02f47ef8e8121c600bc22288bb226a1eb43d887b70fb245f47fa80b31fca0e341b88281128a073425285cd08ca3fbc1fc8fe880d305540328fe70002000c0618f6f019e1c543858fed015e026c6d580c5017a3f7c740802f088a22ec03487ad0f5e1ec43db880d0fb245f47fa80b31fca0dc414081cd057a121472582750125019602280bd1d0200040618f6f013601940aa808b82b22d547a6406581923fb404580c31ede000400180cf0b9a02f474080c51fbe097403240cf831e06347f281251e19032605e8e81005b00b47d9408b81863dbc00180010e2a1c2c04d8dab0256392c786406980021c2c38b809d049e095404540038192000c7f384e500023fb4057809b017a030c0348e811ede3fa427d85071fde3c342e6818d04723b4406787ab0f5a46043db8113112e3d340aa8b54819f3fb445d815502b24a847a640c981863dbc0348fe909f6141c7f7812b1e1901a60018fe7017a3a040178fed088a1394468884124f21ea40c940039fda000c2328068811716dc7ee4003808a000c28c80010e161c5c04c80390116144c1d194c3228d022e000870b0e2e0c4c07085072911000e17d8fe50366031401c838d000601161ff8fee800703147ef83710502063c05e8e81009a13940008fed013602642e68003025a04ac7688f0d0a0e246c7f494c3008a0e5c5054003809a23e43c8400180023fbc0458fed015e026c05e80c31d023dbc2e680c91fce1114001815502c205647688f4d03a205347f5854b08c617fc9214003817a3a047f680c91fce11140018fe900023fbc0618f6f0b9a03147ef80af11761ec43ec84950daa0fec7f940c9800601a61fa8fe8800702f4740804d01863dbc0628fdf00023fbc0458fed015e02640348fe70072000c21a843b1fd60e942af95a92b8604342a58f4d02b2062c0d081410192033c66e8f0d0a1259e20d0c465008a17343ef87dd012e1f6449687eb23720ab40e640039fda11940618f6f017a3a040008fef0116026c46c885f10ba464493c87a923963b440c9800307b2139427581a0832702f474080c31ede472c76880af0136019c101815502b2152c066c14d1e9901a60618f6f017a3a047f680af088a00bc46c885f10ba464441d87a92ace551caae80671e1a12f4768815521a9000604583f91fd202f474083ff1fce3fb422280c51fbe00047fa917d10ba1ea40344001808a3fb42328445019a3f9405780012566518c2e284e5091a433446840cd81863dbc0628fdf009a11c43d3806880033fb4222839908ca01142a580cd1e9a158c7f5927b09ca0002066c02f1fda11140618f6f018a3f7c0578159094a0efc3eb82810192033425e8fe51da202cc66b400181863dbc7f68465015e026ca0394630b8a152c246885d22e249e43d4820308d6472c0008feb1da2158c0e88b231e9a064c0a04203815e026c8e5806708d6097a045c08b1fe23fb42e582fa81173fc41608fe9017a3a0417d83dd009a01147f68467015e027c0c8827d011647ac42d91a5091a10d421d8445018a3fac7f382031fbd09f61ee8fed08ce03147ef827d1fba0f6c42f885d232249e43d483f11fd60e7c21d956308da104c2798f4d0a96069c78643f19fda01a421a8445259a0e947f343db9fda02bc04f848d092659b421a843b0d9a3fcc1ed8fea87bb3fd41c1804d008a3fb414186d309120bea1edc66f259a1b1430e8e3e870703147ef433d817a3a02190c3f11fdd0bee0618f6e84bb09747d942c1818a0fec7e6427580823c3212fced103a23faa11cc1610f8653ca101c3a5259a10b47ee865704723eca0e8c15502b23d3406c926c80d301a47d941a1a9a63c320ccc68b0f3101ce13a825f00e6066411881a1055e573a0ccc2c103420bbc0cc8203007e3f145328c9503a2186434e95868583097c0d08073040609d415995cf046237da13ac199293d080ea1a81a11f8a0664039842304ea327c12f949f04061e7440d8851257d09d612f924103423f140cc80730ed6527c15983510f4a1e7212bc77d232d06860d08630840733ac2bd8ca083430684a1a82571bee080c12f425794ca06647e286990ebe095a101c2032481095ea1b962c834350d40d08da104ad097e5fd857b17b5095e12b86490bb9095e7e2819900e61d9c3b5949f0bba0abc100861f11aa0834403832104ae097cb0a8df6834318dc039819904ea37dc0d0949f0af60abc100845c84eb3f1434e8401220106860cc8073293e27145fd4199aaee00442ee81a104ea0cbc7188c4d112a2994a1a8073049e06648f2811f0ec650dc2f392bf16d62af444c82d90e4a08243c782c105f6160424c8c5685f70b042da8aad19050b062bd857d2766)))) (q (q (ReplayFast.packedGroup 6 0xb741db83f50ed20204a4487070e5607f4198822f219e33e46e08f071a050b1696087770a6e364c6d181ed0952144416285a50e5634b471191cd014e04741cb45a583da4b043bc96eb058a45fc19883138a6e040c18982e6858b1444b7582c5230d144696087791c6a23845da8278872f0cc4395940a83db57640f6423f84220e5a0f6c5a72aee14dc47082db0b4a12a404085b509b64aa41db83c7125607b48fe85b70b8e17d465741ed8e661dc43af81ed1b8e4e9411f805f2a3a0c2428845b7a86e16949ec88e105b61ccc25491fd0bca16dc34f86c11b82195467c85cd1506078c0c58fb08b9b2d745478bbd129916d62d388e10b4a1ccc25487790ee616d22d3c53711c20b6c2d287330952357c2d396eb140251843bc8773079e168c8bf96130b6d171e25485a30dd916d62da81ec8b6f17ec2dac01703f1169e1e396ea8b4b49fc3ae84a929ca17dc2fc869b22fe59fa2d1c1190e660ffc1fa957a8b0f191c06a43978e5e0fac00b83a5072e18d43278dbc8aab179c31e813a87db1cbc1f6454f834a4382299d1c11995142e31e86471431142672d84eb1d71141ea0080e10e31107e011859b083e363caa844cd88fa248c32890e487bf0f7c37e816c816702cc64c44a5a00a402c7448c69200d12566c78278891f0ef4a07816c853f0a7c95e838e84c355544f84157892a341ca2c82610602123c32484a5099a149448083db02ae04041948b4c899b0f6c08092ae894b1b34342875710ea474419983b70e3e281c9e19577153e4fa470984a484c351641808d070a321334130952d2aee4262130cd0709f60504a4e80ff04c113ee1db8258899b1a143ab8d07091e1924a0f91d1076e0964a4244a593c6149461744959446149466244939916160462d448f9a0e56ec24784930a4a26842bc85251419124e2478a9f0af232d2247c519091e149438f8d071b2636541db814113d5123e28c848f153e160c645448f9b2a0202245cb79275a1924a62952b0d124bec1a6848995662a7c2cf8aa8890b363c06180df03cd00c626280310a661f6c3e0409393b206ec0494473ab6209c20acc3450eb60562238c2b7055e2cc2236c75b068649aa235c34b111a384a231c4a9157511161a1907c83d707ac222444f889e118c7b682251ee9118e110845d843e3e2a227cf611ebe088c7b54445931a269c0df89ac83d7424c0f58a2e8883004456741798ef205e20b1c3490d26201c0b18e1888771ca489e44378ae2525a20cc6910b020ef452682ea8827192439d43fd8956450444e40c98d06190406443f186862e421eec5432a590f6e2a0950c812f005404b43918ebe0e421ecc69b104505b62c0816c8037006c53743bf8802505217dc58505f509fe13f92b082430bbc0ad40e181c204821d2c5f52ce90e8e2ba951e873300744de400d8d7a0032142c48b05090e5e2fa8b84871b162c4d24383868e198219ec75b15490c8629595a2863b1904456431385b654ca174c68505d10c1631c8ef8827f15d409f42fb8d2a113a0b3c34b02cd0b1e2c0922c858317c4335402f8d3a1062001c02f00050af62f383bd2c390a8e29483df077a454213ed4310eee390213ac6850dc5044e433887d0225097e3598eb484bb1df432696ac82b31a3c3d9407d879623848bd854102b20a94255807d229a507212bcabd024909567078276816b1df432686970d66447cb1086e6811702d4045423995a635f211ad3ff221107a62f487be8397072c2a28a288397072c0f48a26840710d404041e98c9207a20f8c54503c907a6b7981d103e207a428c856b0406288c39f88db0d0a0b1c5a68234840715ac39f88d508e6080c3428235abf62682101c99b135e15fcb2a41f183d2146439f88d510fa07c404081e90a321cfc46a887d03e203fc50e89f12cd24cca0f8c5372586101c2118a07211e28320f4c541142d072e2a081cb142d0746b798080839b55dc00841cb839614640e6871f0c961ce446a887d0a8214dc34589d303a20f2c1058699141a52dc24f95530aaa26820e8c8fd11fe1ce446e884311b61e7c36689f103d215f4a0185c7124d073629b8a06839714dc50385190c921c7c39c88d70d9a287c5118757060255dc16d8d3313c638cc4d041c981de06e49ab4121860a04820d0d1872501064ead58fac8317311467a81bf158905662a08d950b0d055e2a0950d02063d8c0128234829b071ca8480bb06f105063248df2825b101c3f6412584120002089c49b03e1043638e8a750c2d033e5d58ba10d4e2e9a066cabd0001032635382b7117902fe5a995bd280215a205ec5930b2a0202059c47f080902be38e82a2812f006c0108fa280d3539c7c740678e7a2e0a032c5292421011618e8f9a8077193412b400180020bb2001c465088a000a016c8d1005e11141fe4003816a47740334001a30e0cf40018ff101863dbc7f685cb08ce02bc01d848d10ba1ea4000802d00cd00060228ed101863dbc000809b02aa0564066403b9fda111401d8fe6808b3fb40018ff101863dbc2e58467015e00ac0b0808b1fce00ec92f8066807700047f6809f086a10ec9118fea8003152c02280651e9a0004740815905f5000600180010e2e152c03285690b1a1de42a78f4d008a055404c80bf1ede055c768803b2bea532416e842903d90196000804502aa169a022c2fb017a3a047f680031fe2) (q (ReplayFast.packedGroup 6 0x1b4025806f009a52e428a92230292069c0b8896d023e396c75c8eb10a1213bc4bd805312a609ac44785cf1296256c4a189750686110c85c414980da012c037804f009a39bc979811f92da25ec2cf897480db012c03790e700da02a40d581a5035e39acb1d85b90a7e4a1a036c04b00de0d7c8738053009a349473583651b86488401087190b7e013402980511d2602ac240847d1a3a25f45ee82171d0d012e2c7806f00961a8403682790202170a036c04b00de014c028807300da252c4a1897f0686491a036c6a10846460a025c75f0b1e361c037897b0096260c4ad804f009a121c736404b8ebe163c6c3897b023e014c4bd826d00de01340a380511d26353475381491cea05bc0c0804b00d905264bd894b06e206cc037814904db1d7c2c78d87245201b408f41498b1e061c029804d23663a72025c56300960134029805100de3a4c12082d320d501b60c0869b00de012c03688230cc901b60c094c70852163c037869b0292012c13b8243004e09b42e1806c84db531c214804b029203f4013418184da501c34d814900de012c0c094a7085209dc1218027006e0b4e2c783850715060603781470b1e014c02685651d7e25b40c08053009a395c14fc4f309d23acc1fc8ebc84db1d7c2c78d8700de1a6c13c83d905a509ae4ba81d9a36e444c027805300a215644a1894b0e0252ba0b8c1a70a2a1cac92c8517085602a4947411f92b6260c4bf8053009a112c4298803236e1a3402780510cd2250c4a586ff295d01be0378075009100c6092804f00a6014401890f1053e52b4135826d023e3d4c2a381d8823f43c414f877f2c8616541ee90f10efe0a7cb21932f295a09b42ca8d87009e01447d081710abe158cad485af0b56047c77b8f5100a2013c7a794670a8e45ec4be86c11eaa3d5c2758e2b0c1e25444b484c5097e0ee20b8d0f1053e01d4a56804b07e6074c1928171074e28221f9c77f23d109ae3bf90f1053e590c2ca804d00a209ac7319411265e3a441f985650ac64c3c74b95011c9a13cc4b643f3a8221dfc1eed3fb25b909ae026805307ba43c414f94ad1cf609ac74e804d00a6087c9308e8687bb43c414f94ad04d6013c02683dd1cca397c930821f1cc10f76878877f053e590c99783910aca158c98795010fca43c43bf829f2c864cbc98785951b0e3e249308e2707ba02ac212839904990f76997804d085a0ecc992897d072e0f741f98ddb1cb90fce02684e909e6151c75b43dd928e24dc4a8896b12be0ef42c08414872f3a2c76286151d710e46983931706c90a7e029804d00a21d7c61e83911a320a7c6924391987a050c3af807b22ae0e44a76824d00be02ac2174391987a375402980511a82372443692691b9d00c63bf8053009a01440188c3d22f234646e4915724d247a2189c2dd05d507662ca81712b6900c618985950efe151c1c8803127c607640b885e283b316540c381d901bd00c6a33839107ba25f42a3831327d652b42ca85c502aa01340289525030a001c5a98031072e3a5433686632cce4cbc7448ec30c2a3ada1cbc04d00a20e5c7478e530cda198c0948e85041223da1cbc4c512c500c6029804d1d5e3af472b812900610e462a38313295a16543bf964121561a640ec80df1b1e061422b841f1d310c4e3bf854711250b162a3877f0ca6358c5fe827e853f4c5c1c8414f829e30f2092c9890f020cbc27e9437053e25f4092893082c708040b1420fa67e2f2a0f2c2c5072e07940ad8011183600440f98c2683cb004410782c502b6021439b8c0f03ca30a41898c1c872f21fc04242c5810a21fc32482c483e71c7c0f9851d22710b1610782c500e6056c8e2873b11aa219c1cb845b07e61d6c97d8b7518aa316c83f84992ca10fce0ad8bca872f1a443dc91d1077a2aaa162c15b06861694b80420f86020b141cb83f307fa083c333851117362e0c6db8baa8a23192428883430b4b2f6c7238bfa8a23192439080730d22144455591d08a2301cc34883bd0f721914b0887a087fb0c040f893352666235446f83bd103220cc58c8b830d364cfc5ed420f87e6056c324820e87e757640424397858a1a44008808503e20e5c00e8e352dba0edc8ff8af2872f0b1418080111872309c723863b0c8a30ec3338c42858b00440ad8c1b010a57640ad82c516ea31d499a88d3101e57445e542c582b607c458483010cce056c08482c50e6e004418086670f1201cc180869b010a056c6c1864929ee202c5ba42c582b65c020f8c1f107e6056c1cb82c50d26093c16d820122da2ae439895771502218c4128b792d4617941b043f3810207c6b798396807b04040f8803c872f0734127836b0c9201cc48243138c92391a162c20102aa0214324834d0d2617ac2bf9577058a235446f883302c630e2162c73b0de60d8461c416382c634ba0fec69d0dd5016e02c805b0146029447241d7a0ba3ca475290231f26414c5b7905700820634141929e80ff0cc40f18f93010a062a034c36300d1007616283cf078e4514a5e91452bb20b141e783c711c259fc00e869b15810076aec82c5079e14dc47081ed0952007418981fd2c6201fc33e809b12360e5c0eb83310e560fcca0541d783da451c65f92272bb2238404082c5076e14dc4f28393191a567c67c8dc103ae340a1cbd5d90a6e0ff20fec01d062607b465f91cd2bb20b1429b88e10952) (ReplayFast.packedGroup 6 0x1bec12f94f71656002c66c40e5886a045c04586cd12e619240728aa90696047c669831f0f06164c39d94f711aa572c0cd868516560e2c66f411f800a0d2c29381bf0e7e482c46e88df108620cca98814d0d520de4233819d055222aa072c08b0d3a03940f88b2b19a601ec0ad86490a4e1cfc69f86f511aa22bc13a8cdf0eba245c65a849712ee0b6ca7285f90bee5332072c59b0c92022c3c180e4822f045c08f864919c9045e08b8ce5023f12f4039808b184a25dc2b8869d0589045e04584bd00e61e0c61289f90ae203968aa873b11aa11840728cdf054e1aba072d1550e762354457878308c22fc466f8aef04ea2caa045c005097a25cc671868b01ca339432282b701161dac03994330b0245548a5856f1bbe237c2348a0d10660aec83e8829051e0b54aea408b99c60adc0728ce50c8a1a2c08b8c6501162aa41a5833301cd045e67180e519ca191434583bd024e1ee2045c15519c60adc0728ce50c8a1a2c506852b0e7e3914a0188d511b6237c1db88070f3e20cc8c494f5165611a4a14808b23910396a7b8ce3056e1a2c0728117155103966718647023e337c2f482b701ca1a2c25e836d024a1dac039877f17e22bbc59590a70c4a228c4198829286e481a092cce30c8e047c66f85e901ca049c224813b1655047e07284bd0eba1a6408f8aa9295a01cc092812786862fc2092c75d0d3252b46698ce3056e222c41593d51419047e67182b70d16045e1a595cb1056039e7098a0c81cb338c15b93770d1650dc5c9960317e1024655484ff0a320244648942d0a8e32d46698a0d234e06ec077886f0faa04bc0879359172502462a284fe811f30d412782cf19c6023c669868f06920abc50681c527aa20ac04880e516f2078c6bc935e81cb0cac5c9808f19a6071434780e500e611b45f840e58a8a54b2048cdd31ef61e6c0f1923b00e5023e157808f06920abc1958b9328ce336485d8bf0811f08047e0408d986a097427f94670a8a28349d68cdf19a601cc344935e810f0bbc0468ce509fa021c1048cd8811b0bbc0084087865e13f4066406fa7ca077a036c209137d014e09b916480a31a7c8c4811506461b92027c265243901361a2865a80870d242aa400b869a1552003c0430455001602780050016235400384130de61924026861a809f247c002800b11aa013c209871f0c921cfc4b681ed00dd013e00588d5000a24c43908412806314ac4e9400b8016250c40c87e3000e013c028834306820b5c47f8007009e013469982eb122203ac0dc81648017258c005806d12b6014c027887d1a2225d40188087011a1c5c68482ea811b108c2c6959b23aa286c07282ea810f1ed4018406d900e001c02691c9123d002e426800b12c500c64bf8087000a192469488b111ae2144040873f119214640ab83b7006224e40364031800a192469488b110a223241db800706da00fc46b873f02ae146445a883f010e013c0298da3192600c2043c0050c9225fc69488b111ae214439f88c90a32055c1db881500df258c29588fe80db00144b1852712f5012e0d39261049a47bc01094fb064d00c64ba8d1112c5002e029804d0d2235ca003c94b000e00440024007aaee252a002c12512960014003891e800b00141a5804f009a0144157800b0062098c3b381690fce20c4697400b80160012018c4ed105e34ba002c0051221001e0038005024a013c029804d12ea24444a5834b0096258c24d803080970014488812512960d2c0038975009e014c026801d12da127c018c605001706e447f4007928600144888989000a053c01880070b1625ec3bf85430df60e2c44e4007806226244bd8963278a25b4003881b10d2469c47f40079312001c02794bf001500c6003804f009a1f844c4800ba86e24c2003c125129500164c4812500620014a1b8943123e252c1b5804f12620d4419f881910564f32002c0e700de0524735804d00a6014474980051d4e22cc6e6400580a60524026806f000e3b040b8804b1cd6069c72b806d1d7e348c0028091011a023c027811f09ca19dc4a5894312ea256c9ca896304d60d441a1849b022e4d044b8824a800f039c025806f029239ac0d3806d00a6013475f81a91d4e060439580070a2e12d4a8a8e751d76172c4bd400789ca014c0268e6b034e395c75f80511d2634940058c991b0e05dc0b980071cea049c75d85cb11f5002e043809100a60134306862900163a1a0c0c06f009a014c0a48e6b0096069c72b806d1d7e0a7c4b6417180de014c02681491a4a508c4c1806d1d7e348c025811f0cee252c4a1897500e60d0c0ec819881cf012c03781491cd601b4029804d00a23a4c05580a906ca0084126869b009a014c0288e93015639ac0548365004209340738dc3034e395c75f8d2502e211fc3388eb30e3213cc395896c82e339ac0d38053009a3afc2a9811f0a7e436a0a4c06d009601bc0268149015602a423d847706ce06bc0c083911b864a3c3ae841d0cea1c640b8872d0e5206ac4be4149829206be026806f00a201b474b8e631a2e3464025811f12f6252c4a1897502e20d0c2b981d9284606644c1414980da012c037804d25be0524395872d0e5225f4ad681aba122047c1cb4149809605246a681811b864a3c1c8875d23e90606037804f009a39a44a5894306a224c41958e668293012c983875d02921d74a1180d28293))) (q (ReplayFast.packedGroup 6 0x8361de84c283b707c4a4740a98482540c11d405183b601ec3508595231e536c08a8cb1015602a40d394dd0fa24ad4017c07b0ebe1dbc3ae8051075a00ba0f9d07d03cf20cc96941e181de0b1a0efc1b30269077614080bb02e507666bb81e0835f16541c541ab8bce18f4aaa41a98eb215e43cd41a7830648140c34199a5c617420c0c3cb08ad045e0f18d0e80a7014c8344069831601a207bcbed03163eaa052c2c92c35014e30882688063007c46a94f70f35007e324873f003e341c324873f003e055c209871d0e3e33042f8896f0eba1c6c37982db0e3255dc99d803106c22c82018c2db016a2dc200fc01f0062458408088e1010100c600f81ed0236007c0f686490e7e14b40f889b4803f06ac32481a7190e021c0c09577014a1cfc28c84130dea0fac0d4852b0aea014c012801f003212cc2f98a2713c60b6ca7288e30ede00c41a18199022d014e209871b0c921cfc28c83eb2d7606a429581a7190e060437a86f3017a014c17f808113e201d416380eb2aa1014e324873f035214ac0528181034e014c513868b2aee278c8bf84130e3614641f596bb190e021c2ba86f12532009c1089323056e1a9401883431185014e0d380bd0352192464380870302029439f84130dea1bcc34d86a1010215d42958a27144627c41de840d058e03dc0298a4a835319240528cab07d6069c643818108261bcc0d48c2513f21a8417f807b231e079c1db92b9113622fc32489652aee309c0528cab0e7e146404b9299004e53d4108962883531924abb81a7014a32ac4fe8965184e0fac39f84130de2050454d8199068600c20ccc2b705b61a2c324873f0a32104c3788333118641f435281b305d64f942de87ef27222eca0c0c6490e7e1cdc0c0957708261bcc0cc81ab190e021c2ba8c2706c22c620ccc199035255dc324873f03320d241ce41ab88261c743248adf0e7d06a620986f10de6192409d41998c92524439f418183e22c5a08bca271446268434185ad068e5a842ce89f121524d4a052c181022e02943c1864903321cfa0c0c117014a19240c0873e822f0294324873f08261c7438f811702ae035c6604117814a104c324873f022e1d7434b81a9120e1c7456f41a981ae029208bc1a9014a192439f8519035e193c13f85b128ee16cc1f5811706ce57944eb81aa835f1e0c2c896bd22c106ae1e984b31b7d06a6052878308261c7437886f30c921cfc61d8cf718021a141a1887b010e2b7c0f68da3110a0edc9c4857712990296324873f28b2069c0f686490e7e1464209871d014a07c459d411b83e22cd2052c4a91c02193c1f58335074a025c08d81a9014a44142df41a98c9e12a4b4d96852895069e324820d0e7d066619485191c2a02048a98e7f2c920b0c0ee81fd11d20e3a0c0c1571a0e0c3ca2d9589014a441411e403180622f6a002c0052ba905de0028e0882e700144554171800a1b7a0b2c0050f790556002884a829f489415882b715f1053624585b91f5505261c0808682831a2c15b846a827f1cc4a8c96ab0c55049e5148c4503722b12092c18b023f07c40f5411784261aea073d523042d03966568cf5158a04fc6054091ad8e309a047cf6b08ba3dd2046d43d0729022e04e809f2411021e0488ce5286e023c0468b2b141a2e4c0438c35012233944bb94670ca21ca4669808b192219e42a2801d1a5a1dbc3bb8753084e32d46718507021e148c3238f42811f02345958b93010e30d466c808f2b62565c10c92bd25da09cc66f869f0192338a047cb9319b208240438c35012233945f8836306a20d0cae88813105a20a467186530c7a4002046cb93010e30d40488ce5011e02348468cd88123024407281f1165503960728721172619248df86f50122334c00e8c9100e6022c2938c350e7e44c48ce88d481cb0244669864903ca1cec16d957711ba30d417587d301d6283429681c5026902d610882432465024604881cd1869024605a8ce322aa1cdc07282b72296324446f96f31066024205ad1550e6e1e0c05a8201017a2cac1c58cdf06020504abb83b7186a09640728c90816b19248aa873701ce30d4072873b192223542e0889b18ca1a4405a40e78c92455420988d51136493c05a8cdf0d22468463240b59b62493c66c80d719bd02460738aa8811702d41008b2b0116047c1db83bd18ca4624048408b811603943298da117260494a168cb5093202d408b8601099221bc3ea863d19b2519c6698a0d038a504a08fc11701160394a168cb509320494264886b100a1df408f8cd90bce4044aaa8cdf18ca1d7431986931656590c048412581160394a168cb50a3e283208fd42d196a1264329877d0e5213fc28c90110bfa337a072c08b19ca03946328691077a07cc8ff811e816b022c05a8ce501ca319434883bd03e645b408fccb519b2199c66f86490282391c18f40b5811650b43298cb51b422e4c08f83bd18ca1a7405a86531b422e4c3be84ff19b258247db411f811650b465a8117023e13fc66c85e70c7a28344508606823f022c3298da1172650b465a80b58a8e334c506923517e102460458aa90696045c08f8ce5286e02d45c993ad19be02442f4868519b21e6c31e852f114e3194a0c86a51d69047e0728080816b022c554834b06da50dc5c980b519b253dc5f8863d0e4a082429782d906a2319448c95ab022e022c0728ce50eba) (q (ReplayFast.packedGroup 6 0x1a677f81291f2d012e0428035010e163405f8047215624240f18363005256ac76687f92bba00dc647404786c628a419882ab1e4a413411d812923c23b6a01ac03506c6011c85581e3121201c201ac54b00520d8c01a804b2156326c0f194b70912242407780091d99012e1b18a2906620aac0938f8f209a3b6caed8f48806b00d48f085da806b5a0c1b181e317f624240344029806a38f42a289e5009642ac01488e11b32040471780eb010e5a0c03e807f09120bcc2cf95ab0d161adc5f2407f86c6078c03f92111702499c0dd85231f5501fe0f1807080fb0d8c0f18bfb121201a4038d5ab1f3101a604394b7091204e40048f4a809700d46cc81010a8a2794717859711c216e4a31877f1f7901063938a14806b00a403481e500d2012c01a808700520f2c2cb88e1272e28a45f68cf51996148c66580710d021a84430804080e34fbc11a825103762952034c0690eea1a8434c888480d30f2c8bd87170e1e00a42089468809700a4a2085970796040427084af092e138c28c802911c200d404385b90096011c0a9955100f6079467a85730a66332c6829085168a302c27b883d02b1011e1b18046809707945f6404786620aac82740418eb21e6c4488cf5226e2b1201ac041041636542a083cb1ada00a44708047006a4a94327806900e2366c22c804a806b01f46ca85410416011c1e580350a424e844308b4519ea01fc2bf8ac480ff1e5442882011a0a31b4681407d9b2a150401481e480e3367424e406985120e32023c3cb29a901061058041008e4a9432a404780823654023841b0a820f2c6b6802911c2195403492a302022154a54804a80d305d40b78855009700fc1988068808f4b0c32a40419b1e36542a084ab079635b43af80290b2e2384080810301f61cd402086a10ef609546474041879635b40818101005236542a092a519f201fc3af84ab11c21cd4ab591e1238e43ec625849d0726343404781110882048415c40399ed23d1c2a88f66805300a401ac6a1008100a602383cb006a440c01c8e2f095635b4882875f05b65bccabb810301f6078c09286ed0caa33e431f80291f25011e01a92a50796440c01c8d6d11c25bcc6cd9213093900d6a1b804b008e00e41e585971b1e115c0388433004a0064024809d048e23841e58d8f08ae10cc00c804918060f240e590f5279647840758597095a1ab487d931121f24974952813f19f204440eb8035182101c604f8049006e4f02025c047009600dc6c78049254a36f2025c3cb0b2e1384384870f0e2e505c6c78180808f1a64020cd8f24b900e68ac807c806b007c46e87d311c21a640ab83cb03be00a639b8329047e00a46c7925d0eea1a8444280351b2a5bcc092814c806b49743508775110a0ca411f8029003e23743e98403039600d407581352de6047a01ac6490e6e35b494185b9024a122c7d7402980520ca401a87370082068434c8d8f018a497401c40419b1e14640418081018a54b401cc00f03b500d68a28d8f06520b6c01c8029006a146439b80bd0082020c040809b008e030c06281830bb64f7c007928101b2012c2b185610dda48e2025cd8f034d01066c78329199a1a641e696e721ba10041fa80df21f6108c04e800f043a4a0404b9215058204141d2807116d900e601480350a321a5c6c780390f0652ec05e808117fe117a01cc0291b1e0ca439b80390082076c00791b325010106aec92a5010100e66c78737054207c495289ab01060314007402982ae146439b8039095212c46c7802907ea140487c84570106030c2ed80888053055c01c84a900961464014850f06120c2c2828519003e235444d86490e6e022456f85c522ea1b040fd907b201242040ce828b11924e2c6804029a28a055c01c84a909624eb438b8713092e012c01a85190a0657fc01483a52d2100a628c8029244e521a014cadf0e3a007c46a81570bce232c272851911a61924177969703f63d148409083021a01040689563073e08140f7828d108206340b88f9f0052435a0fdcadf1c5614ac51186a7144d00e60258157006a00e41f183eb07ea08fca728d8f0c9217ec10c81fb21f604441389490807345140258157006a146404b8039265a179410c8405076e0ea42fd81fb21f6363c1388049003e235444d8649244e5a549d086028433005c00c85fa8097055c28c873707f6100404b804b0466195410c823f91c238d40404233a28a1c540e09298843314646c784010e6e193c04494cb0f06020c06180c52d1637b2025c1570a3200d41fd80390e2e025c3998d8f04320efc0418099013a027c02380c3018a0c1c025809b0a1e24d438b8737010208fcb4386548097055c258873306160204919804b0492438c13c40838e6e461c04192808433055c28c803909621c5c3999219013e08ca01cc73324361c6201ac5190e1e1d74382870d0e22055c01a83fb239e1a8c28984791b1e0c245a340358eba055c28c870f0eba1c34388875f006a0fd48e788490d4500d601a90d71b1e1dcc3b8845f0ee61d7c3ae80810432069c9678182806b1dcc3b8919b007200d422f808084d317bc39d42658b1a021a131c2af056e2c1212fcc6f2d822c22126c68b1569092e3908b68847700247c7422d8402099a115d4dd0b360e2ca6d838701a5087686b941d009108669d28aec84270804116407d80fa0872108c46702e5) (ReplayFast.packedGroup 6 0x1c2438387330e62128c5908b3b010e259c27a908f21fe071c23283d72ca5047eb2e811f0f35053646a801f028f0c0404a81e4807f16543c184610c9200fc00f82db11aa226c0928c2708322ba4b008c14827700c409d8125003e237c41988db0f3e1ff446a864905b6051c61384191835051e324814718fe10646554147828e2c2415991bd212a0c6c931846901721234147818f000f216c0038154828f0dac20c8aab1632053c116413b8c921cdca20836b029a235439f873b29221bcc37881470275053609f873706620dac16781470f36053c6e94147807a2e5a09fc6850d261a2c5a185950ce62cfa018c11b027e021400f88d511361924018814d02ae28bc0a39601021630346b78a7a82af05345218085003e236c3fe864904250536042801f11be20cc46a8649029a058c042803102ae160c58c4157815a007c46a836b0f361a1458c965d167e35dc5908c9722050536613858315f2051e00f88d52c7a2efa018c085003e235444d8649010e53dc0a38031029a2be40a9d601187d05362bc801f11aa0dac0cd96cf0351051ea7b8085003e23541b589f926fa290a018c087010a007c46a889b06d600c40a180d7082d00c6043857929ee021400f88d510fa235c1b5819b1bba00c4573965d16862c6409c85930f06126c6888557080e167449e87c92525050e96c8121184d04fe01480808243152c2ba8030807b192417787210242004418081e5010a04fc2ca86730e76235446f889b1066050c01e8c310c16051c0a683bd0a9a02441318372829b54d44528373184d051e1779385077a2dea0a1c7370c921c8409082ef0022079404283010e76235444d881911be20cc09f869b024a0bbc1b1814306623f220a1c2ef270a051c3488a3a827f1c8432482ef00221cdc04281e50b2a0c04339873b11be20cc469880f11aa206409082012de604fc34d8143270a051c97c9210828f2f2c99f8c1a828716543398c790d361cdc17794690e2a0b5c390873b11a6203c1b182f9043e5b9480f87d1014e540cb3b413f85de51a416b8363059e596417c820506621b0a09ac2ef010a07940908bcb0c9204945ed8127a5f2274a092c5412a59047e58485811631044e39086450e76237c41982ef02b61dac08985810cfe2f2a089c67f17b504360d18df906b903e629385d081ef1dc4973875d1b1e45cc25040df8ee61dc43ae84a10286060a068cd8f2a4200dc87d8049154246a48d1809d06524a3205fc54713c902f6177825719f9026e4819118812f03bc8d3851f26a9023e0c483f680ff065c043407190aa021a028cc450d42262c03d8071036601f4b1d8db919ea04dc08080fd01f200bc682868b0c8e014477a8c0b0686034c68185e90c4a112444c889b1e0246dc45f8147297e362c5d68dc10f1a4a3c8c14071981601c40178d050c8e1a2c622844501a620ac681889b0bd21892028c75d0ebe0142017c02f0a6101c667a8c450d4210d45148029011201fc03980870ebe1ed4b1693d91a061b343428c0b06863744038918a80ff00a4622807f0686302a03fccf50ae631146568089022620ac1bc82a729b901f60e28a2880f32b1403c912300fa1e240ec80290a92011a03ecef5084631141a586a1169e0da46658d050d1600a45148319195901e66228ac5010e33542bc80790b2619cc6828141145101e6562808719ea302c0148cad264e28a2034d1b5005232b45628583079a01e4abb90cf175a3414350807904ee08bc00b8ef5181612841a382d923c64b4c04388212509012ea338cc0808f00a45de8a291dea01a434e807d0b3a012c03980470542062c622918b1b4e1a4c1538495168901f60348a29005200d473f82f503c6062c7d280f71f5600a45148c45183e062c03982f50d9a3bd45de84352c3e2d1403886851a063554684853509720e64647407188ce1e6c43c87cf1056067437093d505020ad40b94069945200a403480350b8a0bd40f18789031603dc89182cf154e3e1a034c0291dea2ef42ce806900e6011c150818b247e3412034c0691a0a191c940804b1a0a0d3c5148029164647849ef96411b1e461c15290dd013a518c062840108464bfc36886ab13c204ac781406980964a0403491e1145200a40048f9700e22782034c8b3230d011e01a802900d2285c023807f19e9011e04295bd008d01a601a94072242078ca1b95bd1212285c004918700d23b32025c5930d3a29f46b189d70f0607f43fb95cd034a1b2c6288423047900d60148035009601f44e98bfb1cfe176c0d9808f0c92007c4e388d511be219c41984b70136025c534907d14b1026e613907d17ad025e8d380ef0b062f8449992fc811f2ef477a8bd917c629ac3e28c0680fb012c014875b011e2ef45148cf51cfe176c0d98071184e01f46204071977a01c492b837880e328a4415886700e2332a047c035003e235446f8833011e2d3450b875b005239fc2ed81b3012e309c4c9905b13bd025e83e8a26811f00d400f88df10662354324802900fe39fc2ed81b3011e297c04b93e906f1025e6138c2b14e61a2c190408f9cfe176c0d9801f11aa219c0478c27234e2a02047c5250e3e0d0c0478dd919fe32aa047ccff158501fe00f88d510ce326c65e91a7156501f661687c514fd01c665691a71589012ea1b8035810a00d4043858d017e0d8c02390ab03c6242450b804b2b56))))) (q (q (q (ReplayFast.packedGroup 6 0x1c63e4119800e3112089c0071a09042e0038c808213001c6054105800e332a07fc00719e903e60038cac8183001c56740b5800e2b12054c007195102160038d02810715f4294820c8103001c5d6403f800e2d1201ec4ab010d004e34d85f925da090c0548012806b17c4186401f83760f0a00dc59d116e021a008cd6d010d001e01a81d10c92007c01a801b0022001c01e8b5a800f007c00d800706021a6c01a8b750e421cec46a88df103220cc107401f8036004439b801f007e16043248a8b0686092c39d88d5077a160434895ef132900fe00f86490036004461383430eb61a440428007060207943ae912b04d223543cd8b83022632aa00fc01b003e04d45a5401f8c92049a00dc0350036007c0e680811795007eabb875b0036020c00f88df1066236c3cf88d5006a042405a83430f36524c2c0935b12b202b44f8852b057653d42228829007e500a05ac01b0c9200d460d92f913c5020600f88d510ce226c32487372bde0f7a00dc03518aa006cabb80f880370b6c040800727ca2aac0418035049a007c46a88af1136235c324953b2aae1e6c0438c9b01a2006c7d08ca7119210f468a942118c608bc71582e10781006e0408007003e23540418aab2aae326c06888d72a76021c16d93e50d3631e405a860d26660edc175801b018213c499583ab235502d6040801f11aa020c55595571936034446b953b010e32843af82db000e4f9463c801b078202d43c64081806a0202041c007006a020447681cd003e235443388d70c920b6c17593e5003603ac0418073149e03fc20c894f0532132c268849718b602445e58733068633748fc879481ff00d416d800705d603ac32481cd010601cc527801f11aa309c64d8bdb0686555c62a40f9adfe309a045d1b30929020e04088ed0702020c8e3808a8173321c04340359b1e00d4003802902b60294ace86a10941029616d93e521f6537201ac035000e056c16d86a105d602948c34095878a0f3401480950b3601ec3ae90d307ee02ce8d5954125d902562d1810507ed00d63ae8029000e056c00f88d511361924350873700b600d432a809501fe02cc07c80b90216090408c83b7079a047c20e842308a2114c86987890276048469b9314827727dc9c58a24824353dc043802902b6007c46a886724e636cc4fc92fd0f45047e00386a100b600a40ad82db003e2354433889b0c92154c38985e52572280c175822b14361e8a08cc655023222a496b802903c60a842a48192823300a4ad6811882171a8432a80b300522f7c2eb810b0233134c2a4840482171a84229827681731a848648494816700a4945862f078a02e42a480b281ff1d74014833b06524c6204ac0070052056c18a80f92aee025207cc6a100b608acace409582b6001c01a8d8f0d42016c18a8095004e046439982db2d72003c1ec8357064d025616d81c0806b056c16d81c1000e056c16d86a100b61cc42f8875d0e3202d45dd9577006a001c2f886a100b602e439b957700520b6c398875d0e3202d404a90de8173164c2109680806b1d7400386a10e6e58b40ad82db00b61cc42f88719016a02542dc802900e6021c3ac86490542152401a84b72b564bf41798198812b14d49e940318ace021a003c1cd012a03fc32480f9003e236c3cf8007237a042a003c0f9003e237c41988db0f3e1ff404a81f10b8a00c409d84350c9203fc1b5814f2be60de4147818f0216425423480b9000e1232085c0f9003e2354433889b05b6025434981f10b8a00c409d80290c920dac6048cab144e5804085963d024214ac68084c1023e021a08dd2a3010d03fe04a81f101f2046c04380ff003e235444d8c87082d03fe04a811b010e03fc07c801f11aa219c44d86490e6e30bc16d802913c2309c24c8153023f440c1db81b4823703fc07c803106d600a40a140ff812a07c42e28031027503e6018809503e217140ad813a815b0ab4aac409580620dac39b80ad15ce03e42e281e5003e235446e88df2aae210c4198af9161200a4039888b0f3602543408a3f27421d74b1640f995f22b9c018864906d62d0c0a78b35123a1a2c09d843502b600a400f88db11be26d4a48879f10660aec93892b729ea41f41a9803f88d20b540024031807e00c42e281f115ce00fc01885c503e2290c01f80310b8a080c042801f11be20cc46e884303e21b341b58af9012b15fc2e28737037e247412f837906ea00a415482b506aa2c6458b86a9042203e201fc03f01fe0254a85814d06d6046c03996cf0f35046e08d869d007e03fc0a3836b027e0da404381211631046e01f80ff012a542c0a6836b023d00fe04a950b028e007c46f883311b61ff4324814d100e226c1b581f10b2a0b6c08d803f2c0208049e692bf1a5e0abc8e48227069e06cc133805d040a177ca378c7117d22c8cb07411b8c92042c0f883b7094d03fe01480ff012a19240a6889b268e055c08d8155076e53540434157824a07c20aac147003e235c1b5953b1611046e4648b36812b02540f880ad0236051c0a6836b05b634cc0f8811e823702540f8892115ce02540f88af906d6051c04a81f1023610d434b875d029a21f443386cd02aa055c04382db1a6601dca488073163206f44958b2705d5055e48e801f11be20cc46e88430c921b342b989b50a5a35140ca93d5038a17441aa85a103b9055621a86570c92) (ReplayFast.packedGroup 6 0x1cc03c814d02b60d0c03e404781f202cc0a4807302b61a7c03c8047023249240404047814a05c40598149029606341a1811504da40540908095008d052e052817101660524039815b00f21e5c402869f021608440aa8c9f076e54440cb40a582e202cc0a4807300f202142f480a5076e045408c810b02b61ecc3f3879b1056052434f8265231211542038d61033a062c1ba80b5067207440b34115831a0d0c8c48120814b02140b880b3029201cc0fe815b00f202940a6826b0296507c0ca94690e2e1c2c2378447024102960b880b30292056c08a818d06860294090411585b601cc03c87b3107204520cac15b029a06a20b8c11901660ef42c0814902b61a7c03c83430f6620e4924808105b6045617580eb01121342059c119016605c40ca85930f0600fc10082af01f2056c03c8461022a051c8564195807e06540a1811900e601e413a80fe832b01cc08c80b302e201e401f82af032a327c9dc8211045e1d6410090ac832b00fc0398171032e056c2aa41158aea01cc0fe8530809f08c402740b3816600fc05a810b02320abc0ad82011ad102ce0b8810b007e03e42c08201032603e403c826d0296130c339808880f301e4348810a80f30654131840b0d0a02140288078808f102c3ae82a1008e166cb21807b202a3cec08a91890166101c10883b7222a0612023c549008d09ce1db815484c71a4c01f41958d16044a06cc0d90329086609b84070431090624c82bc83f308343bd411b826e167408d41eda3be4e2a0f4c39b04f1065610c93d7010d06261de935683070faca04415584ca084422a414b810a050c0f440d981b2211c0a58d9c803b00740c18194803b062400e8537032e44a40aa8765001505560c4801d04a2062429b9129039a065c2f38029003a05540f681f91b46562410783b70eb21efa0fcc537225206240cb85e7005200740aa824104c60edc0fc42638c12228c419803f0232062c6974241831207b41208537225207340cb85e7005200740aa864303f109063c287590eaa050c1058d9083f3062429b9129039a065c2f38029003a055425484db04161d6431e9328830714dc0c184a911e907b60ca8537030612a447a8195031200740148537032e195467c91292bea07b4005c1cd007e002c05a41ed848234aa0cac5371ad60f3c1e391452979062639585390306062423183f527621ddc1fd8e40831314e413e84011ad5009e8bf81f9004d060eabb81ed2bb249fca1b818900520554afa80eb032a17140f18183007d06560f6943704a2576425481ed0e6649fca1b81cd0052055407d82db032a07f410594e5258217941db84390f7e050c07f813f04c50656aec84a903da49fc0819437039a00a40aa80fb0eb21e54428827329ca179499491450f1a0652139c75d0ee602149c392c080fb03fc03e887884db08342cc80f9093616542cd810b04da1d641394275a6be0672139c0f9011246b2136c10904d70d0c08c4269877a0c12133c575216d098e85292f684bf11ec10f42578226121c07f411f823e0adc09042279332283c5f789dc80631e1c01885930caa33e4113833b0716054c3608e24844f33e432a80312342054c36082511fb500c6085865519f2089c126803113ce054c3608ef10b22267a018c65519f2089c068824d0f0e567412b81fd040a0e2c0a986c120ba3bc41949145167a00c42fd873516ed095e0cb85e7049a03e424d82c6844f09440cb8cf9030236c445187ff022600fc1588227041255dc04040bfa28a02fc1f1820f08fa09341618d8f07ea0feca65967b2a0a47845af810a840708141014251840200fa101c20f062100c6102820f040614ec0189481010d093612680bf01f202fc128819d01de02d212ac479043d09460758b1e849b03ac1ed41d982720762125c75d265e242a124c20b0061091e84d82ea8483042c05a8063007d08fe01e820b09b908f631e8cfa846718dc67c95710e5a18f43238b9c845b03fc2cf81048457152c25d421f8a9610ba10ec54b086105462a58150810f15a404342198ada021a109c41b010d08462118086841f16ac043420d8b1e021a105c58b010d08162c48086840712c404341fd8ebe021a098c32b026102b61a180ac83f71a4424741f1868642ea0f7c785059507963458d8a83bf190414341dd8e22487a0edc3b31c7d07663ad8e3a83af598404341d181de06720e6c1d1005207320e8c0b50b0a042a0e6c0b50b0603e20cdc21303361fea0e5c363038e2424933859f11cd071e8148f590aa240ba0e0cfcf043e40920decf8b1df63db43098cc0836b179c6d886092d120edc6d18192835303fc08c8bef0169068e35c9350821b459c0d1840b2a2e43640d1840b0d3e48ac08641a388161e0c0d1869f0529069e28c93e7039502f6709819c800f001c05e4051800e014203ec00700f901e6003807880d3001c03441a1800e2b8a023c007008d039600380e4833b001c5144199800e14ca0c5c0070315065e0038cfc832b001c3104193800e133a0c7c00716b906360038bbc8313001c5104183800e0a120c0c0071bc505d60038c8882e7001c8424171800e2b920b1c00710c1056e0038ef482b3001c5534157800e495a0aac0072685054e0038dc0829b001ca734147800e53420a1c00727b104fe003898a8277001c4c34135800e314a093c00716e504860038c18823f)) (q (ReplayFast.packedGroup 6 0x45a006c03d0491002e279802c800f55dc003801f0016102c01880128017001c00f815b0016065a003c01f000a003400d80070027067400280290302056c009401fade6001200dc029040d003600d80052de6058c0e69145010a050c014818f000e00743cc9113020a007c0068bcf002100360028029000e021400d96f3039a050c0c781630f32444c00e8105003e00f48a291cd0bd2040c0069299078e0f941da8407028e358200fc005003a08b489f810a80370014014818f000e067420596f30286004e0e68005003a041408580b5034203fc08482570a4655ba006c20b007a0362003c0050f0e2922002c0070c8e006c006803f000a004c003401b804a0204006803f000e006c0ef8196803700341288007007e0ac4002807902b604241a28aef010a17c433d800d04a21a9400280791b96064c876401382b601340844005800a001c039801323420214006803f027a0422009c0f90b02042a006c0052aee020400380130c8e003407c810b0036007c07f85bb0112557a00fc0f90216160400281930276001c323824f00f209340688995003e02d4408802f03f605b416383b903fe219443786ff010a444c8db87e90d3604240eb834706b244cc09c8d110aae05ac1a0840903220184196401b81f2001400686a50036008c017c49b093202e4082402381a202d4126810b0b0205b416383b910ca179404291130d36154c084812d03ad007e37986f5058d006e35280f9001a042c2c081930c1a022400d86f50332404401a80848037001c366825701fe03e42c0813b00f206740448e05112222fc96485d32b4e1b6c0e181b7050604240b282d90fe21fd435882e915fa126c2d44013801a001400386cd00f2065c018864100e6179c04080f90216064c07f808904ae0c7499e81ed0d4a054c07584070d36094a006c00d00f2042405a80f902b60d1c00f8023002600148d080ff021202d41a3815b01f201e40ce808903760c64ac5801b0209007e084800d016a03e40e68079080e00bc07f87bb0f9e0674044801e805f1a846c790dc804702d40028069039a02140028109068e056c09f80f9000e01e43cc9113236e191c9239203283e08bc1db95770742020415f82d9070609941098336801b1a8400280f72c8601ec2cd800d1762015c62483b0800f044c011802f000e0a840029577000e299c2a481731e4d001e002957705ce011c0038080805f008c0028113005e14ec17382df05b611d405f85db2b06075408e402f8226008c002840b01f2013c1778d57033a0734173871105ae14c408583bd00a2021406b802e80a30bbc0cc815b0bd2041428f8702809f0204012d5770009008e07c81130046009407f8005033a093402780d7010a014402d805d00e21de40858581077a0414087851f221e467c437859d0faa4ce42ef4071800a09342058d13040a064c1d1886b100a09446b8405d8c9e035c3b881fd213a124412f8ba280b7001432787850d3a14c443b81a306f6363c5a34051800a013c06b80850c9e0934194840b018208044dc8f5d024e1a7429881ef046d013e002840b065200be0cb803f04520202012c0050652102c03c815b0102042407f82d90a7600941288203032e179c0da849b015e457a012c53b28ee275c1f683d2804706740898529004603ac077802f0049011e3278182805f001405a8047005e0212023c78508161d7434b86671dda07e40cb810b04a22e22017c005081604241948081007e46ec1f08251068a01e40858193243a013ca1c889900ba08348db881f03090096002819d0226008c07785290af60ca42058199016a02040828109004a21cc8848071041a042c478808504a20232012c499000a1e1443388cd20fe064c2f48eed0109008e0128005033a14a42bd840b00f202d401f802302b6042424d8c6a804b00140ce85290af606ec084932700e2062408540238816083403888f1021602141288f5c801b03dc1bf8389070e07a2002c023022603e400280b5001a0462009c13904cd003603c815b2ce220ac15b80bc800b00340178079004603e408581190212056c1a188cf106602b49b3879f100a160409d81570c8e20a483e92d10db211a400287f50026195c29786b08027589c042400d821200bc0068051010a04f401f400d804a09b4011875d0d32016cb1680770026034c0068049080244d2006c69900ee3cec1e8800d0e6242cc35f8d37213e188c1d283eb04560fd40aa40138d321d74b1680771e7609b4023807b0026121498a40478caa33e40ac82cf04a23f1a017c0230225009608481190102009401782d9068601cc0a68023033a0cc403e8135023e15d4023407d833a01cc01185810aee02a415b8047800e026c05c8174805f0534011807902ae431a012c14d004601e4012805102b2431a012c02300e6009435089a90662463ca6d40258046056407c803f0aea07c4adb95cf032e021411785f100fd008e08480b30d3e011c03e82db012a09b40528783225600bc0d78d9701ca47a42ec810d0a76017c10f821d0156068c0128023042e36b419340e584aa06c402f40a5812a011c059815b023203e4028808902160d0c2ad4095808e06340ad8079039a1ecc41c80f9016a126c09c81d104ce1adc07283a31a9e101c0d983b7032614640a2407d808e01e40a6807d039a063404081d9016901f6059815d0232) (q (ReplayFast.packedGroup 6 0x52b40024143a69a001209fd467000904f6a358004827750bc0024139a85a001209ad423000904b69b28004824f3ad40024121a3da001208fcd7f0009046e1be8004823319e4002411789fe001208ac65d0009044e8728004821b151c002410b8a7e0012084c74d000904163a3800482071dfc00240ff8e8a001207ec743000903e63a0800481ef1ca400240f58efa0012073c653000903960278c1a81bb013c52340d9809e29da06bc04f177d03560278a8081a7013c61740d1809e309a066c04f1825031e0278c168183013c1b140bf809e078a05ec04f132502ee02789e28173194400240b5809e0b3a059c74b000902be0278af8815b013c4d340a9809e2bd2052c04f16d1026e0278c42812b013c61f408f809e30ea044c04f1871021e3a48004810b150c0024081a696001203fc1f701cd01f6027814e80f7013c2c34079ac86061c3bd807504dd01de320804b800a51f4025404d809e0132038c04f12ad01be02790d7018601ba006c005041600f426d83c7003a10ec26695ad00190196032803d04160074033823f004a461c8e394071b3a021a034c2011369019e2a2800480cb00140808545047d00d601a895518b6018e91a8bca806b00d46644061809e57340d283ae805b013c00d8b83184e018464d802d13fa48d45ed4061809e001400d8b83005a309c1a589fd28ce06e4087806700be0bdc409882d10520ddc65582a7055e194c9fb8b1880bf013c9c2404d8fee031a016c02d00e615e402f8c8a805b013c613802d009a326c64589fd00be1d640a0402d809a326c6458005005a0cac29e805f009e00146138b83195613fc6508a2d17b5017e002853d0efe081410785d880af0014027872b0e1e1d740fe890b04960954286404d809a013c3458c27037e0d2c0f9907d0c8e231c3ac86f928e620ac243889b18aa4ae434c8272809b0014645942d195500ee5ac810f17c900c63238a12800324ac0028001009a0d8a000c0570076017c10d8005000200c43618061080627949534057800a00ec02f821b000200c402b405f800a00c4328803b03ea018400040578ca6018201dc04f06c6001401880570ca60184002803b0199015e0028031005a017c39484fd0ca2545c3a780570eea01840008293203e125440e4061a0a208847e4405f809e00b4a8b8057176e033202ed4b5142d016e4f182b7144d015e018823a80a3545c027c005009b27942018b60808f4e745cd403f98ea08245ba4031800a00c44f28403000a2b6c018c01b005a2424018803f24ce00749c28065000a1944b2d80cd0412249455e853f0ca600b402390c920aa0f8ca6d865e808f00143288abd0a7e3f2a01fc0050062194401689092422148c1768abd080600dc87d8fca806300c41764035a46a3022018c00504b6499c0168909069e03ac0188035020248449c2851f1ab621bc3ea8af1007e2da40e28f9316b205bc1ad403f808e001201ac00504b600b44848b81009a013c01f8034809f0014933802d0c7a191cb2d803b242256640f180d5289d01360028b81005a242401f8035008f18f4323965b00762eaa01ac02d03c63e4a018c02d12120d3cad8800100622e048d991e107ce011cb038034808f00b448482231ef600fe0dd9210806b47847c981bf16d100c6ad880fd01b900be00292bf114620cc3bf907d086e1b3a016c0050efe151c3a84025800a1dfcb5e4013800a14fc32896ca8023001cacc940109b9001e0028777000e1d343848599004a00442c889e503c61ca416780232b56004c7c54025800a001c3bc87770dde1d34384969b21f5002e167814f1f8d001e00287770ea200143bb801d000e44bc09140078802001c8e38b00800f00144f28653000e0b3c8a283fb08021d0c005881d004a137c01b9187000a1644105801d013e49bc2cc85970eee279489782e501f63374ae0821f0395009620084d51601001e8a28401004a001a005d1450016009638b84ad09aa023a005c00507f6165c2cc8bb5080227942c881e30ca6082c00e84bd0022137c1679187013e49bc0118835207240d481e8e9f1e3e002c81f4023800a27940a7401f8a46167c7d5401ba86e0012009c64704790046002969b000e27943bc89a909b22f22003c4db0ef2022c26f4005805e007c016803101fe007c05a8007031a0734017810b0d22001400e8105004a056c08487992226554c105803d0026004426d80eb034e046c3134013800a001c009803f0212007c05a803101fe007408281cd031a00bc085869102b61e648899553007a082c012963f054e1ecc41387e70d3e0edc99b8d1f04321132009c01f000e00c40c580b5005e042c12780630026093c128801f000e00c40c580ff016a06340e6802f02161a4409d80250f6621e43f38827003637bc17d8483004500c600f80b5000e06340e6802f02161a440128005006a516c0d9815b02121ecc43c87e7006200fc128806304f60ce40b44031800a00d4a2d81b3003e0094003818d005e042c34881cd04b2056cac483c710f20d3c01896f8806b007c017802c8063017c23c94ea805f00a4002402d804a02d4003818d030207340ad876d1066067400381b902ae0de2012c0070231008e3cb880523ae09ec6b487bf1ae202ec2f680f4803702d401f810b00c609440038119000a13ec0c58013055e35a2009c007000a1d64105803d2ad2) (ReplayFast.packedGroup 6 0x9c0a6810d027e01f4019823300ee043c016851f1dae566478f402d800e02d400d802d1d8e06b402f8ed4805b001c068813f0466043408191e1028e30c4b5e85710b2a580c01640339db24104acc8f23025647847c54027804e02d4057807d0159009e05a807d000e01cc00d868b0c8e3f1c1008ad12c062b9a011c10f01a500861588166803f006c0608011016a002400e91e11eca3df41128f9a803b3b5477282251d9d0046a51809a80171a2c34880c6800f006c00585c50022019c00394f1017d00460058011003a1714011401180ce002c06093bb0022002c00e818b0b3e0192008c00b018200840b480c1001600740338011047e5664010818b0a4600cc7d5401180ce002c06093bb003a019c01380110016062c291801f00673d040e2952d0125009e00580c102d2008603393ba801b330450e8ba1180248d4047400b801a0634010800d00160632006c01d001a009c0108cbc804f00740058cbc801b009c006800b810a1644005812501860622014d1b30101009e010800d803a0034011c10700c90036005801d00ce00445fd875b01820854006849f2a5a2e6c0c982d9001600745cd8119005250fc6758c6f03da42d2010c00b0b2202142f1400b820a01d40058405003a01d40818105001600cc3b780b3079e008c01080a901f6135c01387188067501ca434027a5320264a434021803603d4013802301f60f3c3b780b309ae01d40828101078e001c00e80110016040c03f8020804701d40f74021816a008c01981550041009e3bb80f50eea01d40c88039079e009c18995fc804f0f1c1e796f300521dbc059877501f6135c01340398eee1dd403a808b09c500860de8f8080171ddc03a800b00b65a7404f80488017006c082810301ea1dd402383e90016016402a80990142028c8bb81910396464c088844e80170fa41f280470052006c3bb876f020a040c05980f500ea007409680b5084e04c401082dd0e3200f4083950512f253c4a92800b2b6205440888039027a08947bf8f831ce2575c7bb413d820e3ebc35a8178822302d403d8111036d002e05a8047089e01ec00581b682631ddc03a93af2db6091a096c3e50052006c3bb8105016603d43ba80752de6109c0968b7f2d1904b600b8dc72b62090c2ae41178ef204b409e8143034a1c2c037402d805a2972070c059008e4a2414e8c99033a153c0b981031011018614d8170800f47841e783c7000e02fc0c783f6800f478400384dd0e1208fc00e8103029e1f2409280608003038400040ff8262000207ec303000103e607f8000819b03f400040b381f20002054c2e50001021e059800080eb021c00040478172011a038ce8d136900ce01988e709ce533a023c0010152021c28c81b3027e02fc02880711c0e01d43bc85710b32166c10686ef0036060c08580358eb230c408b879b006a126c415818d03aa46b406640358eb230c408b918b09363874023805d006a02420abc0f70bc105266c791e102ae067c0c2411781a207ac9d54075827e01d40cf815680eb04fc05f919921ad01c600080a9027e02fc07b8149003601c4043817b022e01d49f290d682f32f1c6374075800202fc02880f70e2e0b74172818f03ba532403a81790352001480d41dd80360f94a0441db885a54140ddc20d0715045e3888117037505ee8c495e52c85052e0a586e8822f076ca7540a9815203dc08481030eea045c05f81a903ba05ec13c41dd81ee04240818117035202fc05481dd22c6435a0eec01b01ee04240818051022e052436381dd05d502a605480f70212040c05f810101ee042405481ef8eee43ba0f6c5730aee31ba054c1ef01a203dc084810303da045c02882d1003602a404d82b1015b08043238fc6815301c405680a90a52191c0b3907483df03dc0848103022e01cc0d981ef16320d24697882b195638a410086471c3107be07b8109020607b408b805105a2006c03880730366060c08b81f5236201f40f793aa83eb0abc1bc882b26fa07be6f08dd70a5205a20f6c11701ee0424081801b00e606cc0f68b9b166a33cc347846d17f507b607b8109020602220f5c0d1055e57aa05ec99d105202f20f4c10d00ce326a0cacc7518fe1a9c63d417980ea2f020aac0d3032a055432c4163841a058a03cc1a3016a49dc0bc807883871de40e141e3814e36d2038d14700e107660168a9a839b07345ba4105820a00020ebc01b081d0756238837682270fec1fc811280b7001c00e83ef113e12b426d400b8402002a027c04f00b5002e027800a83a3013c11341cd809e2dea002c25d0009024602780908397013c73941c3809e170a0dfc43b0009024e02780928377013c48541b7809e07aa0dac04f122506c602782fc835f013c47941a9809e1e2a0d3c8810009068e02787d083431bec002419d809e1b220ccc04f0489029e02780a6832f013c37b4195809e20da098c1310009064e027843e8323013c4d4418f809e52920c6c04f1211062e02792668313013c7de4183809e0daa0c0c04f169905d60278bb882e7013cae64171809e24fa0b7c04f170105b602787f682d7013cb2d4169809e48420b3c04f2cb1059602792a682c7361c002415d9dfa00120add0f10009056602795aa82af013cad74155809e27620a9d5b50009053eab88004829b51f4002414b809e0b320a4c04f2455051ea2e8004828b)))) (q (q (ReplayFast.packedGroup 6 0x6c0208015003e01545ba83bd1c0a105445f8013019e079200ac041056e01e431e85e7019207c4602801382b6004c00a8bcb05462fea03cc6cd009f006c05d89bf009e07c44e9403b8d9a006c018803b003e07c400a407780362c245ba815b019231ea03ac0070056146c5034045944e00ac09c813504c2281a01fc13901ce171403a869f001e011408382a3178e00fc80740759642555458440738042023c50e801b17422ae42c181b9012e330409c8cfb0d160cf460040078b8a001c294801c8013006c0b5816700120804035407180c232f428f8a1680a700c40fe820d001e04d402980af01ca0254100808c8023006c052810f0062025c09980d50f9e1f344338871039e442400880e480c72dd40318c6e80db2e84b018c0080d718f495d8db08027004c0dd4029802600a2003c007109d019e003809080cb004c0df4061800e326a02fc00700e5017600380fe80b7004c0c44059800e036a02ac007172d014e00984608093004c9cd404580265822020c0132c8500f6009813a806b004c85e4031800e0342015c00713f9009e0038b188047004c2ec4021800e328200fc007170500760038c8a802f001c6554015800e2f6a009c0f5020a0002008c1fd0269003e0fe8162800701f41538001020a021c31b80472cde435c49483fb002e005400c82712bee4a6c070936b00c2006c0eb800f05d631dc8f7950b05ae11d4055816d03b6004400987cb032a000c4db9002802707047fb4011800e017c0c5816b039a1c8c120400980420042001d0771e7204a47734001800e0004001805100362d4c4e9875b02d2363c1f3812306de05fc0af814d0302267405e807303cd000e000801b000656c40b480c10012363c13880708013001c00d800102d2274cad882a70346029c05a92bd21e604fc13b80730d02431c05d40038002006c0b48001000602d400d81e3034600246c78165018a43ec148829707b206c400c82eb04ee287c2b581130e164dcc029814f03860742004d1b30007002400d80030002461c8a380130a162582009c0090036000c0009187228e027c04e91e1027e004c0ab8961280e0fe40188f951a610026000801b02d1000e0018001003605a406080451b1e002409f8013003a3b9479b8ead2062032c015816101620664079401d8002363c001804500f605fc0c3820d016e017481782231ffd002600d8001176e006c060800102d2142c8004003808e000400d8a27143a013c320806d1fc50006028801d004e03bc00d80eb000605bc011800102160022000c01d01d6007c00082ea803f006c0088647003a006c01380ef02de00d40758023001203e400d818b07f2006c8dd82eb0e2e5024ab5816b13d20292004c0eb001200f4084400981d649d2001c035003a009c0778003029a053c07c870b003e034c00d812300123ccc7cb810f00de074c06e4003806a007401380ef01d6000c294801f0236036401ecd8f032d000e00e80eb0006363c004803c8007006c091803501a6007400d8027014a043c07780eb1e6e3ccc6c7800907fe0fe47288eff1e623cb4797804b0352000c36a8048807b046c0858197017e3e5a01ac01d004e03c407780ed003603ac01a82b7007a0104023804b00a201240b58d8f2cde190475090371bca3f8c7e384c70776010c1de81770f4e01aa028c01b0181012e02380fd05d501264c09030808300d401e801b003a03ac02480c10082006c6c78be9030e038c0bf818d041a046c09b81c5062e062a024c035056e00f400e802701de006c060816f00123df201ec01d004e03bc00d80eb014e078c01e804905d605bc16f811d0c8e422a01ec01d01d6012a01ac01d01d600f401a80490097008c0d44049803a03ac05a80a70346363c06281b101be01e40bf40358036004406080350083010400d801d01d60bac07e94091b1e07741f480e3022500d600381b3003a03ac00d8d8f05d646ec38b870b029e01cc0288149032e2f04106859b023604248218519006901060048044807b007401380ef158500ee00380d1056e32aa013c00701a2006c0138073193607146558b830d1611b45ed4039800e0762013c01d01d6008e93a814e803f001c068851f01a5007600d801d003e008c09f814f0e0a06840138007029a030432380390a3e034c025818b0d1637fc5c68be509260fc201cc0070182017c0ec815b0d8238ac83d40278046007c0a7870503420534086813f0036030400e80271dc641d4acc823313e601da013c00700be05ac54281cc8047001c00d801d003e009c06880890a52029406b875b05b2191c01180f70072034c24c8d5b021e1c9c432880f10e21e3c02083d509f1008e003801f003a006c060802701a20224294803b0c8e02940b582091b1e1da480681a70216008c789403b8036029401d808f0c8208248008d8f0ed100ee023864700123e6a01cc10b02363bbc3ba808a804f0074013803397f6001c039801b17360b8cb024027800e01cc00e81c5004e2aac0198bda805b001c6458bdb246a2e0a013c1c5003600742948027005a356c43788330faa111401d812e804f042c29481c5003a191c0138fac80670d0c0f9402d800e01cc00d801d171a2f9415b868b2c05009e02381a9033a1b4200ec01b003e030400880271b1e002400e91e108e6113a013c01b0022030417891b32b71007e00f801b016a) (q (ReplayFast.packedGroup 5 0x363c2ca8025030a04dc0148079001a00446c7810d0b2a00940c28137002600a600d8bab0b923022009c00d00220004086859502a6435c8cd81450d020094001806b0402008c1fd804900de11d46c7818502fa0efc00d803b002601dc28f85810316431c5f2401181ce045c0a184910e160042013c01b07ce009401b924d0ee6165402c402180b6030c0a9401780ba1dcc0124011a3660baa007c0070a3204e408a80710e16045c01482ea801b001c675810d003601cc5d08d8f0b2a00945f48185036604dc40b8c00800f171402f800f000e000405c800d19f60adc345801b00d9003600380010172003c0474007801e171409c8075000e023c069801b003a019409180a51b1e02ec07283ff021e004472c8159046a014a003c00d0272039c00780070b8a017c00d801d17422e345ba8065000a126434883bd07f25b14a0480211c39003607380070b8a017c177800d008e019400283ff07f20074a048017038a008400a9347004e0ef40418f9d1b0208949d54027827217140318c5a804300540c14017803a04e40038a07144627c40468069002b0bac34f808a801b04e400782ef0019003e00385c500be183400d800f002a04e400e8a07171a034c62d85e70c7a14a484683bd007e072454f4015801e363c00d860d000e000400a80bb0136029429481df041202bc3b48016802b001c00a8529009d0056000800f1b1e006c3068015008226fc12787690412005a00ac5c50002021c0078d8f003618340e28e2d002a1da400b8209171a2eac01780131cee015a00bc3fb0802021c252401580fa0052007c0070a36003c00b8001080218dc6c785e72aaa008402089f1036a4daa010c00f000218dc003851b0bce555400b84010b8a363c00d860d038a38b400f8b7515a22eac8c48769005d007e0438637003613940918209021e3544788815d00ba012a00bc001010e006c27281231b1e183405d809b014a077c104810f015e1da4788400f800e146c00e800f01ca019c3489124801f0074003851b003617142f3863d001e55540318016803b363c34e8121024e46cc06290fb035e0c4cb4c80e904ed005e31e80e71b1e006c30685c5008226fc4f8869f0ed208246dd8f75006a02fa007c63d0bce039c3668d8f003618342e28159038a01044df80450ed208246dd4007803600c4003803d005a00aa003c02b003600c40e280210072007c01d8e2d002e009c09c800f000e08e400e4041803626fc84689b4805f1b3400080870036017c0ac80bf1ee63624104814114ad004e3668001010e0adc00980b51bc200541008349008600bc02f401580362b440f88ae6802701e4366863d0bce) (ReplayFast.packedGroup 3 0x1c0028d8f001e0044009802509ca0144091814702a6002c0da80b500fa0024441402587f6000200ec0cd0001005631b800180020046008800680270434003400f827e001e0028007011100360188005800e00340328d8f01720004002813f03d20fe41ff803d01ee285c65e801b003a50240d38b9b18de005408783bd029621146a49348801b001c006801300c2009409c801d001e32f40d58c6e804b001c009803319e5004e006810d0022004c0108593040a1d6401c849b004a00e400086370bce00a456181e118fd00a62b880010c6e363c0a0819b036a290a012c039144e27c44d0834b04d1004e006810d0022))) (q (ReplayFast.packedGroup 2 0x139400480230042005c0c2817d077e46ec08f86810052000c17582d700a2048c24c8883016a056c0ba800b0bce082415e81950f25002e0078005011d002600080131b1e001c002800f002200a486b801909ca005c00180c305d60b7c02885950b2608140da915d0baa01340b9800b2a0a00240e340298036) (q (ReplayFast.packedGroup 1 0x4069802712290006002801b014a003c00d800d000200a40d9800302d605a428f801e8007006c6c78001002600940038005001a0054008800f0e4e) (ReplayFast.packedGroup 0 0x4a00740038013000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36019 : (runProg 6 (evenMask 217) (s36019,get4 s36019 0) p36019).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6499 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h50 h63 h64 h68 h76 h82 h84 h90 h93 h94 h100 h104 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u114 := (R u50 Z2560 50)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s36019 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3519,Z7603,(R u1 Z5 1)⟩,⟨(R u50 (R u20 Z877 20) 50),(R Z4871 u76 76),(R u50 (R u20 Z877 20) 50),(R u50 (R u20 Z877 20) 50)⟩,⟨(R u100 (R u68 Z1860 68) 100),(R (R (R Z5580 u63 63) u93 93) u127 127),(R u100 (R u68 Z1860 68) 100),(R u100 (R u68 Z1860 68) 100)⟩,⟨(R u50 Z2576 50),Z6596,(R u50 Z2576 50),(R u50 Z2576 50)⟩⟩,⟨⟨Z296,Z3738,Z7832,Z296⟩,⟨(R u7 Z1137 7),(R (R Z4990 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2023 71),(R (R Z5752 u63 63) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2772,(R Z6961 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u90 Z485 90),(R (R (R Z4048 u63 63) u76 76) u127 127),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1368,Z5261,Z1368,Z1368⟩,⟨Z2226,(R (R Z5870 u63 63) u127 127),Z2226,Z2226⟩,⟨(R u57 Z2947 57),Z7198,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4720 u63 63) u127 127),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1640,Z5471,Z1640,Z1640⟩,⟨(R u62 Z2365 62),Z6319,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u126 Z3303 126),Z7437,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3596,(R Z7693 u28 28),(R u65 Z31 65)⟩,⟨(R u20 Z974 20),(R Z4899 u76 76),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1903,Z5613,Z1903,Z1903⟩,⟨Z2646,Z6700,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z324 71),Z3782,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1174 71),Z5029,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2099 57),(R (R Z5782 u63 63) u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z2818 126),Z6990,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z4252 u63 63) u127 127),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1390,(R (R Z5284 u63 63) u127 127),Z1390,Z1390⟩,⟨Z2248,Z6076,Z2248,Z2248⟩,⟨(R u57 Z3022 57),Z7245,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4750 u63 63) u76 76) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1674 1),(R (R Z5502 u63 63) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2403,(R (R Z6384 u82 82) u104 104),Z2403,Z2403⟩,⟨Z3337,(R Z7474 u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3644,Z7728,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1053,Z4935,Z1053,Z1053⟩,⟨Z1935,Z5650,Z1935,Z1935⟩,⟨(R u20 Z2673 20),Z6897,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨(R u71 Z363 71),Z3828,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1212,Z5054,Z1212,Z1212⟩,⟨Z2141,(R (R Z5810 u63 63) u127 127),Z2141,Z2141⟩,⟨(R Z2872 u127 127),Z7026,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z621,(R (R (R Z4417 u63 63) u93 93) u127 127),Z621,Z621⟩,⟨Z1472,Z5310,Z1472,Z1472⟩,⟨(R u100 Z2279 100),Z6188,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3104,Z7287,Z3104,Z3104⟩⟩,⟨⟨Z775,(R (R Z4813 u76 76) u93 93),Z775,Z775⟩,⟨(R u50 Z1732 50),(R Z5532 u93 93),(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨(R Z2452 u127 127),(R Z6456 u28 28),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3420,(R (R Z7512 u28 28) u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z262,Z3696,Z7774,Z262⟩,⟨Z1099,(R Z4971 u93 93),Z1099,Z1099⟩,⟨Z1977,Z5729,Z1977,Z1977⟩,⟨Z2735,Z6919,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z427 65),Z3866,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1276 121),(R Z5231 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2187 u122 122),Z5835,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z2913,(R Z7140 u104 104),Z2913,Z2913⟩⟩,⟨⟨Z663,Z4564,Z663,Z663⟩,⟨(R Z1600 u93 93),Z5435,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2334,(R Z6256 u28 28),Z2334,Z2334⟩,⟨(R u62 Z3181 62),(R Z7400 u82 82),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z806 u76 76),(R Z4836 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u100 Z1792 100),(R Z5556 u93 93),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R Z2505 u104 104),Z6519,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3451,Z7579,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3531,Z7615,(R u1 Z14 1)⟩,⟨(R u20 Z926 20),(R Z4876 u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1873,(R (R (R Z5585 u63 63) u93 93) u127 127),Z1873,Z1873⟩,⟨(R (R u50 Z2585 50) u58 58),(R Z6636 u104 104),(R (R u50 Z2585 50) u58 58),(R (R u50 Z2585 50) u58 58)⟩⟩,⟨⟨(R u7 Z304 7),Z3754,Z7851,(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),Z5005,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2046,Z5759,Z2046,Z2046⟩,⟨(R u62 Z2781 62),Z6967,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z496,Z4092,Z496,Z496⟩,⟨Z1373,(R (R Z5267 u63 63) u127 127),Z1373,Z1373⟩,⟨Z2234,Z6032,Z2234,Z2234⟩,⟨(R u121 Z2956 121),(R Z7206 u82 82),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z705,(R (R Z4731 u63 63) u127 127),Z705,Z705⟩,⟨Z1651,Z5476,Z1651,Z1651⟩,⟨(R u126 Z2377 126),Z6335,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R Z3315 u127 127),Z7441,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨Z35,Z3614,Z7699,Z35⟩,⟨(R (R u20 (R Z994 u4 4) 20) u28 28),(R (R (R Z4903 u63 63) u76 76) u127 127),(R (R u20 (R Z994 u4 4) 20) u28 28),(R (R u20 (R Z994 u4 4) 20) u28 28)⟩,⟨Z1914,Z5618,Z1914,Z1914⟩,⟨Z2658,Z6885,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z331 71),Z3787,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u20 Z1187 20),(R (R Z5035 u63 63) u127 127),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u121 Z2112 121),Z5786,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2828,(R Z7004 u104 104),Z2828,Z2828⟩⟩,⟨⟨Z550,Z4328,Z550,Z550⟩,⟨(R u90 Z1421 90),Z5290,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2255,Z6092,Z2255,Z2255⟩,⟨(R u121 Z3046 121),(R Z7255 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4774 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1695 65),Z5506,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2427 u63 63),Z6408,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3373,(R Z7482 u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),Z3651,(R Z7734 u28 28),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨(R Z1073 u93 93),Z4955,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1945,Z5709,Z1945,Z1945⟩,⟨(R u50 (R u20 Z2681 20) 50),(R Z6903 u82 82),(R u50 (R u20 Z2681 20) 50),(R u50 (R u20 Z2681 20) 50)⟩⟩,⟨⟨Z387,Z3833,Z387,Z387⟩,⟨Z1224,Z5209,Z1224,Z1224⟩,⟨(R Z2157 u58 58),(R (R Z5815 u63 63) u127 127),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R Z2876 u127 127),Z7044,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z632,(R (R Z4465 u63 63) u127 127),Z632,Z632⟩,⟨(R u62 Z1515 62),(R Z5420 u93 93),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2291 u76 76),Z6204,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3116,Z7294,Z3116,Z3116⟩⟩,⟨⟨Z779,(R (R Z4818 u76 76) u93 93),Z779,Z779⟩,⟨Z1743,(R Z5539 u93 93),Z1743,Z1743⟩,⟨Z2461,Z6472,Z2461,Z2461⟩,⟨Z3428,(R (R Z7522 u28 28) u82 82),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z270,Z3710,Z7781,Z270⟩,⟨Z1105,(R Z4976 u93 93),Z1105,Z1105⟩,⟨(R u7 Z1987 7),Z5734,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2744,Z6923,Z2744,Z2744⟩⟩,⟨⟨Z436,Z3875,Z436,Z436⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5236,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2196,Z5844,Z2196,Z2196⟩,⟨(R Z2927 u104 104),Z7146,(R Z2927 u104 104),(R Z2927 u104 104)⟩⟩,⟨⟨Z676,Z4607,Z676,Z676⟩,⟨(R Z1604 u127 127),(R (R Z5442 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2344,Z6272,Z2344,Z2344⟩,⟨(R u62 Z3192 62),(R Z7408 u82 82),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4854 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1797 100),(R Z5561 u93 93),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u57 (R u50 Z2512 50) 57),(R Z6536 u28 28),(R u57 (R u50 Z2512 50) 57),(R u57 (R u50 Z2512 50) 57)⟩,⟨Z3458,(R Z7590 u28 28),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3574,Z7631,(R u1 Z18 1)⟩,⟨Z958,(R Z4885 u76 76),Z958,Z958⟩,⟨Z1888,Z5600,Z1888,Z1888⟩,⟨Z2620,(R Z6656 u104 104),Z2620,Z2620⟩⟩,⟨⟨(R u7 Z310 7),Z3759,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1158 71),(R (R Z5011 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2054,(R (R Z5767 u63 63) u127 127),Z2054,Z2054⟩,⟨(R u62 (R u50 Z2789 50) 62),Z6975,(R u62 (R u50 Z2789 50) 62),(R u62 (R u50 Z2789 50) 62)⟩⟩,⟨⟨Z514,(R (R Z4119 u63 63) u127 127),Z514,Z514⟩,⟨Z1378,Z5272,Z1378,Z1378⟩,⟨Z2238,Z6044,Z2238,Z2238⟩,⟨(R u121 Z2960 121),Z7223,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4737 u76 76) u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1655 u94 94),Z5486,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u126 Z2386 126),Z6348,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3320,(R Z7449 u28 28),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3618,Z7703,(R u1 Z44 1)⟩,⟨Z1032,Z4926,Z1032,Z1032⟩,⟨Z1922,Z5625,Z1922,Z1922⟩,⟨Z2663,Z6889,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z336 7),Z3805,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u20 Z1195 20),Z5040,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u121 Z2121 121),Z5791,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2851 u63 63),Z7013,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R (R Z570 u4 4) u28 28),(R (R Z4367 u63 63) u127 127),(R (R Z570 u4 4) u28 28),(R (R Z570 u4 4) u28 28)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5295,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2267 u36 36),Z6112,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u121 Z3059 121),(R Z7260 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4781 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1703 65),(R Z5511 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2432,Z6424,Z2432,Z2432⟩,⟨Z3380,Z7488,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3670,(R Z7739 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1077,Z4959,Z1077,Z1077⟩,⟨Z1955,Z5714,Z1955,Z1955⟩,⟨(R u100 Z2700 100),Z6908,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u1 Z401 1),Z3854,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1231 u84 84),(R (R Z5221 u63 63) u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2162 u58 58),Z5821,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z2885,(R Z7097 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R Z650 u93 93),Z4519,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1554,(R Z5424 u93 93),Z1554,Z1554⟩,⟨Z2310,Z6220,Z2310,Z2310⟩,⟨(R Z3120 u122 122),Z7336,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z787,(R (R Z4824 u76 76) u93 93),Z787,Z787⟩,⟨Z1756,(R Z5544 u93 93),Z1756,Z1756⟩,⟨(R Z2477 u64 64),Z6492,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3434,(R Z7532 u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z288,Z3716,(R Z7789 u104 104),Z288⟩,⟨(R (R Z1123 u82 82) u94 94),Z4981,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R u7 Z1995 7),Z5743,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2758,Z6935,Z2758,Z2758⟩⟩,⟨⟨Z455,Z3879,Z455,Z455⟩,⟨Z1353,Z5240,Z1353,Z1353⟩,⟨Z2206,(R (R Z5849 u63 63) u127 127),Z2206,Z2206⟩,⟨(R u57 Z2938 57),Z7172,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z680,Z4624,Z680,Z680⟩,⟨Z1614,Z5457,Z1614,Z1614⟩,⟨Z2348,Z6292,Z2348,Z2348⟩,⟨(R u126 Z3197 126),Z7414,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4858 u63 63) u76 76) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1846 100),(R (R (R Z5565 u63 63) u93 93) u127 127),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u121 Z2544 121),(R Z6568 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3472,(R Z7594 u28 28),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,(R Z7648 u28 28),(R u65 Z23 65)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z4895 u76 76),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1898,Z5606,Z1898,Z1898⟩,⟨Z2637,(R Z6680 u104 104),Z2637,Z2637⟩⟩,⟨⟨(R u71 Z318 71),Z3775,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),Z5018,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2086 57),Z5772,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z2806 126),Z6980,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z535,Z4221,Z535,Z535⟩,⟨Z1386,(R (R Z5276 u63 63) u127 127),Z1386,Z1386⟩,⟨Z2242,Z6056,Z2242,Z2242⟩,⟨(R (R u121 Z2964 121) u122 122),Z7240,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4746 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1663 1),Z5491,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2393 126),(R Z6368 u82 82),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3326,Z7458,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3633,Z7714,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1046,Z4930,Z1046,Z1046⟩,⟨Z1926,(R (R Z5637 u63 63) u127 127),Z1926,Z1926⟩,⟨(R u50 Z2667 50),Z6893,(R u50 Z2667 50),(R u50 Z2667 50)⟩⟩,⟨⟨(R u7 Z343 7),Z3824,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u20 Z1201 20),(R (R Z5050 u63 63) u127 127),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u121 Z2128 121),Z5799,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2857,Z7019,Z2857,Z2857⟩⟩,⟨⟨Z609,(R Z4392 u93 93),Z609,Z609⟩,⟨Z1461,Z5305,Z1461,Z1461⟩,⟨Z2271,Z6172,Z2271,Z2271⟩,⟨(R (R Z3092 u58 58) u64 64),Z7264,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z770,(R Z4803 u76 76),Z770,Z770⟩,⟨(R u50 Z1718 50),(R Z5517 u93 93),(R u50 Z1718 50),(R u50 Z1718 50)⟩,⟨(R Z2448 u127 127),Z6440,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3386,(R Z7501 u82 82),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3677,(R Z7764 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1082,(R Z4966 u93 93),Z1082,Z1082⟩,⟨(R Z1973 u104 104),Z5723,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2722,(R Z6912 u104 104),Z2722,Z2722⟩⟩,⟨⟨(R u65 Z418 65),Z3861,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1248 57),(R Z5226 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2180,(R (R Z5831 u63 63) u127 127),Z2180,Z2180⟩,⟨(R Z2900 u64 64),Z7126,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z654,(R (R Z4549 u63 63) u127 127),Z654,Z654⟩,⟨Z1564,(R (R (R Z5430 u63 63) u93 93) u127 127),Z1564,Z1564⟩,⟨Z2320,(R Z6240 u82 82),Z2320,Z2320⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7344,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z799,(R Z4829 u76 76),Z799,Z799⟩,⟨(R Z1787 u36 36),(R Z5549 u93 93),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2501 u104 104),Z6500,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3443,(R Z7538 u82 82),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z292,Z3732,Z7794,Z292⟩,⟨(R (R Z1128 u82 82) u94 94),Z4986,(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R u71 Z2018 71),Z5748,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2767,(R Z6950 u82 82),Z2767,Z2767⟩⟩,⟨⟨(R u90 Z472 90),(R Z3997 u76 76),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R Z1363 u28 28),(R (R Z5246 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2213,Z5866,Z2213,Z2213⟩,⟨(R u57 Z2942 57),Z7189,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z687,Z4667,Z687,Z687⟩,⟨(R (R Z1632 u28 28) u64 64),Z5465,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u62 Z2358 62),Z6307,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u126 Z3207 126),Z7425,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4865 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 (R u68 Z1853 68) 100),(R Z5570 u93 93),(R u100 (R u68 Z1853 68) 100),(R u100 (R u68 Z1853 68) 100)⟩,⟨(R u121 Z2551 121),(R Z6584 u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3505,Z7598,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3522,Z7604,(R u1 Z7 1)⟩,⟨(R u50 (R u20 Z880 20) 50),(R Z4873 u76 76),(R u50 (R u20 Z880 20) 50),(R u50 (R u20 Z880 20) 50)⟩,⟨(R u100 (R u68 Z1864 68) 100),(R Z5582 u93 93),(R u100 (R u68 Z1864 68) 100),(R u100 (R u68 Z1864 68) 100)⟩,⟨(R (R u50 Z2581 50) u58 58),Z6600,(R (R u50 Z2581 50) u58 58),(R (R u50 Z2581 50) u58 58)⟩⟩,⟨⟨Z297,Z3739,Z7842,Z297⟩,⟨(R u7 Z1139 7),Z5002,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2032,Z5754,Z2032,Z2032⟩,⟨(R u62 Z2774 62),Z6962,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u90 Z486 90),Z4069,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1369,Z5264,Z1369,Z1369⟩,⟨Z2228,(R (R Z5871 u63 63) u127 127),Z2228,Z2228⟩,⟨(R (R u57 Z2948 57) u58 58),Z7200,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4727 u63 63) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1642,(R (R Z5472 u63 63) u127 127),Z1642,Z1642⟩,⟨(R u62 Z2367 62),Z6324,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u126 Z3304 126),Z7438,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3610,(R Z7695 u28 28),(R u65 Z32 65)⟩,⟨(R u20 Z977 20),(R (R (R Z4900 u63 63) u76 76) u127 127),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1905,Z5614,Z1905,Z1905⟩,⟨Z2649,Z6708,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z325 71),Z3783,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1175 71),Z5032,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2100 57),Z5783,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z2821 u114 114),(R Z6992 u28 28),(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R Z4313 u93 93),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1391,Z5285,Z1391,Z1391⟩,⟨Z2249,Z6079,Z2249,Z2249⟩,⟨(R u57 Z3032 57),Z7246,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4769 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1689 65),Z5503,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2423,(R Z6392 u82 82),Z2423,Z2423⟩,⟨Z3339,Z7477,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3645,Z7729,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1056,(R (R Z4936 u63 63) u127 127),Z1056,Z1056⟩,⟨Z1936,(R (R Z5651 u63 63) u127 127),Z1936,Z1936⟩,⟨(R u20 Z2675 20),Z6898,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),Z3829,(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨Z1217,(R (R Z5055 u63 63) u127 127),Z1217,Z1217⟩,⟨Z2145,Z5812,Z2145,Z2145⟩,⟨(R Z2873 u127 127),Z7033,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z623,(R (R (R Z4419 u63 63) u93 93) u127 127),Z623,Z623⟩,⟨(R u62 Z1504 62),(R (R Z5311 u63 63) u127 127),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2280,Z6192,Z2280,Z2280⟩,⟨Z3106,Z7288,Z3106,Z3106⟩⟩,⟨⟨Z776,(R (R Z4815 u76 76) u93 93),Z776,Z776⟩,⟨(R Z1734 u36 36),(R Z5534 u93 93),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2453 u127 127),Z6460,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3422,(R Z7513 u82 82),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z267,Z3706,Z7778,Z267⟩,⟨Z1100,(R Z4972 u93 93),Z1100,Z1100⟩,⟨(R u7 Z1981 7),Z5730,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2738,Z6920,Z2738,Z2738⟩⟩,⟨⟨(R u65 Z428 65),Z3868,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1277 121),(R Z5232 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2188 u122 122),(R (R Z5836 u63 63) u127 127),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z2922,Z7141,Z2922,Z2922⟩⟩,⟨⟨Z667,(R (R Z4587 u63 63) u127 127),Z667,Z667⟩,⟨(R (R Z1601 u93 93) u127 127),Z5436,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2336,Z6260,Z2336,Z2336⟩,⟨(R u62 Z3182 62),(R (R Z7401 u28 28) u82 82),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R Z807 u76 76),(R (R (R Z4837 u63 63) u76 76) u127 127),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u100 Z1793 100),(R Z5557 u93 93),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R Z2506 u104 104),Z6524,(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3452,Z7586,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3534,(R Z7623 u104 104),(R u1 Z15 1)⟩,⟨Z943,(R Z4881 u76 76),Z943,Z943⟩,⟨Z1874,(R (R (R Z5586 u63 63) u93 93) u127 127),Z1874,Z1874⟩,⟨(R (R u50 Z2586 50) u58 58),Z6644,(R (R u50 Z2586 50) u58 58),(R (R u50 Z2586 50) u58 58)⟩⟩,⟨⟨(R u7 Z305 7),Z3756,Z7852,(R u7 Z305 7)⟩,⟨(R u7 Z1146 7),Z5008,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2050,(R (R Z5760 u63 63) u127 127),Z2050,Z2050⟩,⟨(R u62 (R u50 Z2783 50) 62),Z6968,(R u62 (R u50 Z2783 50) 62),(R u62 (R u50 Z2783 50) 62)⟩⟩,⟨⟨Z499,Z4096,Z499,Z499⟩,⟨Z1375,Z5268,Z1375,Z1375⟩,⟨Z2235,Z6036,Z2235,Z2235⟩,⟨(R u121 Z2957 121),(R Z7211 u82 82),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4732 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1652,Z5479,Z1652,Z1652⟩,⟨(R u126 Z2380 126),Z6340,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3317,Z7442,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3615,(R Z7700 u104 104),(R u1 Z40 1)⟩,⟨(R (R u20 (R Z995 u4 4) 20) u28 28),Z4922,(R (R u20 (R Z995 u4 4) 20) u28 28),(R (R u20 (R Z995 u4 4) 20) u28 28)⟩,⟨Z1919,Z5622,Z1919,Z1919⟩,⟨Z2660,Z6886,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z332 71),Z3789,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u20 Z1189 20),Z5037,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R u121 Z2115 121),(R (R Z5787 u63 63) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2829,Z7005,Z2829,Z2829⟩⟩,⟨⟨Z553,Z4340,Z553,Z553⟩,⟨(R u90 Z1424 90),(R (R Z5291 u63 63) u127 127),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2258,Z6095,Z2258,Z2258⟩,⟨(R u121 Z3047 121),(R Z7256 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4775 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1698 65),(R (R Z5507 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2428,(R Z6412 u28 28),Z2428,Z2428⟩,⟨Z3375,Z7483,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z194,Z3661,(R (R Z7736 u28 28) u104 104),Z194⟩,⟨(R Z1074 u93 93),Z4956,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z1948,Z5710,Z1948,Z1948⟩,⟨(R u20 Z2684 20),Z6904,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R u1 Z389 1),Z3835,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1228,Z5212,Z1228,Z1228⟩,⟨(R Z2159 u58 58),(R (R Z5816 u63 63) u127 127),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R Z2877 u127 127),Z7059,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4467 u63 63) u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u62 Z1516 62),(R Z5421 u93 93),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2295,Z6208,Z2295,Z2295⟩,⟨Z3117,Z7298,Z3117,Z3117⟩⟩,⟨⟨Z780,(R (R Z4819 u76 76) u93 93),Z780,Z780⟩,⟨(R u100 Z1749 100),(R (R (R Z5541 u63 63) u93 93) u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2463,(R Z6476 u104 104),Z2463,Z2463⟩,⟨Z3430,(R (R Z7527 u28 28) u82 82),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z272,Z3712,(R Z7782 u104 104),Z272⟩,⟨Z1106,(R Z4977 u93 93),Z1106,Z1106⟩,⟨(R u7 Z1990 7),Z5735,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2746,Z6926,Z2746,Z2746⟩⟩,⟨⟨Z440,Z3876,Z440,Z440⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),Z5237,(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨Z2198,(R (R Z5846 u63 63) u127 127),Z2198,Z2198⟩,⟨(R Z2928 u104 104),(R Z7147 u104 104),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨Z677,Z4611,Z677,Z677⟩,⟨(R (R Z1605 u93 93) u127 127),Z5454,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2345,(R Z6276 u104 104),Z2345,Z2345⟩,⟨(R u62 Z3193 62),(R Z7409 u82 82),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4855 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1799 100),(R Z5562 u93 93),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u57 (R u50 Z2515 50) 57),(R (R Z6552 u28 28) u104 104),(R u57 (R u50 Z2515 50) 57),(R u57 (R u50 Z2515 50) 57)⟩,⟨Z3469,(R Z7591 u28 28),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,Z7634,(R u65 Z20 65)⟩,⟨Z961,(R Z4886 u76 76),Z961,Z961⟩,⟨Z1893,Z5601,Z1893,Z1893⟩,⟨Z2623,Z6664,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z311 7),Z3760,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u71 Z1161 71),Z5013,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2055 u36 36),Z5769,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u62 (R u50 Z2790 50) 62),Z6976,(R u62 (R u50 Z2790 50) 62),(R u62 (R u50 Z2790 50) 62)⟩⟩,⟨⟨Z515,(R (R Z4120 u63 63) u127 127),Z515,Z515⟩,⟨Z1379,Z5273,Z1379,Z1379⟩,⟨Z2239,(R Z6048 u82 82),Z2239,Z2239⟩,⟨(R u121 Z2961 121),Z7225,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4738 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1656 u94 94),(R (R Z5487 u63 63) u127 127),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u126 Z2388 126),(R Z6352 u82 82),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3321,(R Z7451 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3619,Z7704,(R u1 Z45 1)⟩,⟨Z1038,Z4927,Z1038,Z1038⟩,⟨Z1923,Z5629,Z1923,Z1923⟩,⟨Z2664,Z6890,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z337 7),Z3806,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1197,(R (R Z5041 u63 63) u127 127),Z1197,Z1197⟩,⟨(R u121 Z2123 121),Z5794,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2852,Z7016,Z2852,Z2852⟩⟩,⟨⟨(R (R Z571 u4 4) u28 28),(R (R Z4368 u63 63) u127 127),(R (R Z571 u4 4) u28 28),(R (R Z571 u4 4) u28 28)⟩,⟨Z1449,Z5296,Z1449,Z1449⟩,⟨(R Z2268 u36 36),Z6120,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨(R u121 Z3060 121),Z7261,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z758,(R Z4782 u76 76),Z758,Z758⟩,⟨(R u65 Z1704 65),(R Z5512 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2434,Z6428,Z2434,Z2434⟩,⟨Z3382,(R (R Z7491 u28 28) u82 82),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3671,(R Z7746 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1078,Z4961,Z1078,Z1078⟩,⟨Z1957,Z5715,Z1957,Z1957⟩,⟨(R u100 Z2709 100),Z6909,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R u1 Z402 1),Z3858,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1233 u84 84),(R Z5222 u93 93),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2166,(R (R Z5822 u63 63) u127 127),Z2166,Z2166⟩,⟨Z2888,Z7098,Z2888,Z2888⟩⟩,⟨⟨(R Z651 u93 93),Z4523,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1555,(R Z5426 u93 93),Z1555,Z1555⟩,⟨Z2313,Z6224,Z2313,Z2313⟩,⟨(R Z3121 u122 122),Z7337,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z788,(R (R (R (R Z4825 u63 63) u76 76) u93 93) u127 127),Z788,Z788⟩,⟨(R Z1763 u114 114),(R Z5546 u93 93),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R Z2480 u64 64),(R Z6495 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3437,(R (R Z7534 u82 82) u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z289,Z3718,Z7791,Z289⟩,⟨(R (R Z1124 u82 82) u94 94),Z4982,(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨(R u7 Z1996 7),Z5745,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2761,Z6937,Z2761,Z2761⟩⟩,⟨⟨(R Z461 u26 26),Z3881,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1358,Z5242,Z1358,Z1358⟩,⟨Z2207,(R (R Z5851 u63 63) u127 127),Z2207,Z2207⟩,⟨(R u57 Z2939 57),(R Z7174 u82 82),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z682,(R (R Z4645 u63 63) u127 127),Z682,Z682⟩,⟨(R (R Z1628 u28 28) u64 64),Z5462,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u62 Z2351 62),(R Z6296 u82 82),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u126 Z3198 126),Z7419,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4859 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1847 100),(R Z5567 u93 93),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u121 Z2547 121),Z6572,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3475,(R Z7595 u28 28),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3593,(R Z7650 u28 28),(R u65 Z28 65)⟩,⟨(R (R Z968 u67 67) u84 84),(R Z4896 u76 76),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1899,(R (R Z5607 u63 63) u127 127),Z1899,Z1899⟩,⟨Z2643,(R Z6688 u104 104),Z2643,Z2643⟩⟩,⟨⟨(R u71 Z320 71),Z3776,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1169 71),(R (R Z5020 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2089 57),(R (R Z5773 u63 63) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z2807 126),Z6983,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z538,Z4224,Z538,Z538⟩,⟨Z1387,Z5277,Z1387,Z1387⟩,⟨Z2243,Z6060,Z2243,Z2243⟩,⟨Z3018,Z7241,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z723 7),(R Z4747 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1666 1),(R (R Z5493 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2394 126),(R Z6372 u82 82),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3327,Z7459,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3635,Z7715,(R u65 Z66 65)⟩,⟨Z1047,Z4932,Z1047,Z1047⟩,⟨Z1928,(R (R Z5646 u63 63) u127 127),Z1928,Z1928⟩,⟨(R u50 Z2668 50),Z6894,(R u50 Z2668 50),(R u50 Z2668 50)⟩⟩,⟨⟨(R u7 Z344 7),Z3825,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1202,Z5051,Z1202,Z1202⟩,⟨Z2131,Z5800,Z2131,Z2131⟩,⟨Z2858,(R Z7022 u104 104),Z2858,Z2858⟩⟩,⟨⟨Z615,(R Z4393 u93 93),Z615,Z615⟩,⟨Z1464,(R (R Z5306 u63 63) u127 127),Z1464,Z1464⟩,⟨(R u100 Z2273 100),Z6176,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7266,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z771,(R Z4804 u76 76),Z771,Z771⟩,⟨(R u50 Z1720 50),(R Z5518 u93 93),(R u50 Z1720 50),(R u50 Z1720 50)⟩,⟨Z2449,Z6444,Z2449,Z2449⟩,⟨Z3388,(R Z7503 u82 82),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3689,(R Z7765 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1087,(R Z4968 u93 93),Z1087,Z1087⟩,⟨(R Z1974 u104 104),(R (R Z5724 u63 63) u127 127),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2723,Z6914,Z2723,Z2723⟩⟩,⟨⟨(R u65 Z421 65),Z3862,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5227 u93 93),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2183 u122 122),Z5832,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R Z2904 u64 64),(R Z7128 u28 28),(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z655,(R (R Z4551 u63 63) u127 127),Z655,Z655⟩,⟨Z1574,Z5432,Z1574,Z1574⟩,⟨Z2323,Z6244,Z2323,Z2323⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7360 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z800,(R Z4831 u76 76),Z800,Z800⟩,⟨(R Z1788 u36 36),(R (R (R Z5550 u63 63) u93 93) u127 127),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2502 u104 104),Z6508,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3445,(R Z7566 u82 82),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z293,Z3733,Z7796,Z293⟩,⟨Z1129,Z4987,Z1129,Z1129⟩,⟨(R u71 Z2019 71),(R (R Z5749 u63 63) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2769,(R Z6953 u82 82),Z2769,Z2769⟩⟩,⟨⟨(R u90 Z476 90),(R Z4023 u76 76),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1364 u28 28),Z5258,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2220,(R (R Z5867 u63 63) u127 127),Z2220,Z2220⟩,⟨(R u57 Z2943 57),Z7191,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z689,(R (R Z4671 u63 63) u127 127),Z689,Z689⟩,⟨Z1637,Z5466,Z1637,Z1637⟩,⟨(R u62 Z2360 62),Z6308,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7434 u28 28),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u65 Z856 65),(R Z4866 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 (R u68 Z1854 68) 100),(R (R (R Z5571 u63 63) u93 93) u127 127),(R u100 (R u68 Z1854 68) 100),(R u100 (R u68 Z1854 68) 100)⟩,⟨(R Z2556 u114 114),Z6588,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3509,(R Z7600 u104 104),Z3509,Z3509⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3525,Z7608,(R u1 Z12 1)⟩,⟨Z917,(R Z4874 u76 76),Z917,Z917⟩,⟨(R (R u100 Z1865 100) u104 104),(R (R (R Z5583 u63 63) u93 93) u127 127),(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R (R u50 Z2582 50) u58 58),Z6628,(R (R u50 Z2582 50) u58 58),(R (R u50 Z2582 50) u58 58)⟩⟩,⟨⟨Z298,Z3742,(R Z7844 u104 104),Z298⟩,⟨(R u7 Z1141 7),Z5003,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2038,Z5756,Z2038,Z2038⟩,⟨(R u62 (R u50 Z2777 50) 62),Z6963,(R u62 (R u50 Z2777 50) 62),(R u62 (R u50 Z2777 50) 62)⟩⟩,⟨⟨(R Z488 u76 76),Z4080,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1370,Z5265,Z1370,Z1370⟩,⟨Z2230,(R (R Z5872 u63 63) u127 127),Z2230,Z2230⟩,⟨(R u121 Z2954 121),(R Z7203 u82 82),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4728 u63 63) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1649,Z5473,Z1649,Z1649⟩,⟨(R u62 Z2368 62),Z6328,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R u126 Z3305 126),(R Z7439 u104 104),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3611,Z7697,(R u65 Z33 65)⟩,⟨(R u20 Z983 20),(R Z4901 u76 76),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1908,Z5615,Z1908,Z1908⟩,⟨Z2652,Z6712,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z326 71),Z3784,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1177,Z5033,Z1177,Z1177⟩,⟨(R u57 Z2102 57),Z5784,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2825,(R Z6999 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R Z545 u67 67),(R Z4316 u93 93),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1392,Z5288,Z1392,Z1392⟩,⟨Z2252,Z6080,Z2252,Z2252⟩,⟨(R u57 Z3033 57),(R Z7248 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4770 u76 76) u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1692 65),Z5504,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2425 u63 63),(R Z6400 u82 82),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3341,(R Z7479 u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3647,Z7732,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1070 u93 93),(R Z4952 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1937,(R (R Z5652 u63 63) u127 127),Z1937,Z1937⟩,⟨(R u50 Z2677 50),Z6899,(R u50 Z2677 50),(R u50 Z2677 50)⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),Z3830,(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨Z1222,(R (R Z5056 u63 63) u127 127),Z1222,Z1222⟩,⟨Z2151,(R (R Z5813 u63 63) u127 127),Z2151,Z2151⟩,⟨Z2874,Z7035,Z2874,Z2874⟩⟩,⟨⟨Z625,Z4425,Z625,Z625⟩,⟨(R u62 Z1509 62),(R (R Z5312 u63 63) u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u100 Z2282 100),(R Z6196 u28 28),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3107,Z7292,Z3107,Z3107⟩⟩,⟨⟨Z777,(R (R Z4816 u76 76) u93 93),Z777,Z777⟩,⟨(R u100 Z1739 100),(R Z5535 u93 93),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2454,Z6464,Z2454,Z2454⟩,⟨Z3425,(R Z7518 u82 82),Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z268,Z3707,Z7779,Z268⟩,⟨Z1101,(R Z4974 u93 93),Z1101,Z1101⟩,⟨(R u7 Z1984 7),(R (R Z5731 u63 63) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2740,Z6921,Z2740,Z2740⟩⟩,⟨⟨(R u65 Z430 65),Z3873,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u90 Z1317 90),(R Z5233 u93 93),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2189,(R (R Z5837 u63 63) u127 127),Z2189,Z2189⟩,⟨(R Z2925 u104 104),Z7143,(R Z2925 u104 104),(R Z2925 u104 104)⟩⟩,⟨⟨Z673,(R (R Z4588 u63 63) u127 127),Z673,Z673⟩,⟨(R (R Z1602 u93 93) u127 127),Z5438,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2339,Z6264,Z2339,Z2339⟩,⟨(R u62 Z3183 62),(R Z7402 u82 82),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R Z809 u76 76),(R Z4849 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u100 Z1794 100),(R (R (R Z5558 u63 63) u93 93) u127 127),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2507,Z6527,Z2507,Z2507⟩,⟨Z3454,(R Z7588 u28 28),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3550,Z7628,(R u1 Z16 1)⟩,⟨Z954,(R (R (R Z4882 u63 63) u76 76) u127 127),Z954,Z954⟩,⟨Z1879,Z5598,Z1879,Z1879⟩,⟨Z2613,Z6648,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z308 7),Z3757,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1148 7),Z5009,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2052 u36 36),Z5761,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u62 Z2786 62),Z6973,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z500,Z4105,Z500,Z500⟩,⟨Z1376,Z5269,Z1376,Z1376⟩,⟨Z2236,Z6040,Z2236,Z2236⟩,⟨(R u121 Z2958 121),(R Z7217 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4734 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1653 u94 94),(R (R Z5480 u63 63) u127 127),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u126 Z2382 126),Z6343,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3318,Z7443,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3616,Z7701,(R u1 Z41 1)⟩,⟨(R (R u20 (R Z996 u4 4) 20) u28 28),(R Z4923 u93 93),(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R u20 (R Z996 u4 4) 20) u28 28)⟩,⟨Z1920,Z5623,Z1920,Z1920⟩,⟨Z2661,(R Z6887 u82 82),Z2661,Z2661⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z3801,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1191,Z5038,Z1191,Z1191⟩,⟨(R u121 Z2117 121),(R (R Z5788 u63 63) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2849 u63 63),Z7007,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z559,Z4356,Z559,Z559⟩,⟨Z1427,Z5293,Z1427,Z1427⟩,⟨Z2261,Z6100,Z2261,Z2261⟩,⟨(R u121 Z3048 121),Z7257,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4777 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1700 65),(R (R Z5508 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2429,Z6416,Z2429,Z2429⟩,⟨Z3376,Z7484,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3663,(R Z7737 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1075 u93 93),Z4957,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z1949,Z5712,Z1949,Z1949⟩,⟨Z2697,Z6905,Z2697,Z2697⟩⟩,⟨⟨(R u1 Z392 1),Z3839,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1229 u84 84),Z5215,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2160 u58 58),Z5818,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z2878,Z7073,Z2878,Z2878⟩⟩,⟨⟨Z647,(R (R Z4468 u63 63) u127 127),Z647,Z647⟩,⟨(R u62 Z1520 62),(R Z5422 u93 93),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2302,Z6212,Z2302,Z2302⟩,⟨(R Z3118 u122 122),(R Z7322 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z782,(R (R Z4822 u76 76) u93 93),Z782,Z782⟩,⟨(R u100 Z1751 100),(R Z5542 u93 93),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2472,Z6480,Z2472,Z2472⟩,⟨Z3432,(R (R Z7529 u28 28) u82 82),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z285,Z3713,(R Z7787 u104 104),Z285⟩,⟨Z1112,(R (R (R Z4978 u63 63) u93 93) u127 127),Z1112,Z1112⟩,⟨(R u7 Z1992 7),Z5736,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2755,(R Z6927 u104 104),Z2755,Z2755⟩⟩,⟨⟨Z444,Z3877,Z444,Z444⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),Z5238,(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨Z2200,Z5847,Z2200,Z2200⟩,⟨(R Z2929 u104 104),(R Z7158 u104 104),(R Z2929 u104 104),(R Z2929 u104 104)⟩⟩,⟨⟨Z678,(R (R Z4619 u63 63) u127 127),Z678,Z678⟩,⟨Z1606,Z5455,Z1606,Z1606⟩,⟨Z2346,Z6284,Z2346,Z2346⟩,⟨(R (R u62 (R Z3194 u58 58) 62) u64 64),Z7412,(R (R u62 (R Z3194 u58 58) 62) u64 64),(R (R u62 (R Z3194 u58 58) 62) u64 64)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4856 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1805,(R Z5563 u93 93),Z1805,Z1805⟩,⟨(R u57 (R u50 Z2516 50) 57),(R Z6556 u28 28),(R u57 (R u50 Z2516 50) 57),(R u57 (R u50 Z2516 50) 57)⟩,⟨Z3470,(R (R Z7592 u28 28) u104 104),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3579,Z7639,(R u65 Z21 65)⟩,⟨(R (R Z964 u67 67) u84 84),(R Z4887 u76 76),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1894,Z5604,Z1894,Z1894⟩,⟨Z2632,Z6668,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z316 7),Z3762,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1163 71),Z5014,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2056 u36 36),Z5770,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u62 Z2792 62),Z6978,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z518,(R Z4197 u93 93),Z518,Z518⟩,⟨Z1384,Z5274,Z1384,Z1384⟩,⟨Z2240,Z6052,Z2240,Z2240⟩,⟨(R u121 Z2962 121),Z7227,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4742 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1658 u94 94),Z5489,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u126 Z2390 126),(R Z6356 u82 82),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3322,(R Z7456 u104 104),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3620,Z7708,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1041,Z4928,Z1041,Z1041⟩,⟨Z1924,(R (R Z5631 u63 63) u127 127),Z1924,Z1924⟩,⟨Z2665,(R Z6891 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z338 7),Z3808,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u20 Z1199 20),Z5047,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u121 Z2125 121),(R (R Z5795 u63 63) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2854,(R Z7017 u104 104),Z2854,Z2854⟩⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R Z4380 u93 93),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨Z1450,(R (R Z5297 u63 63) u127 127),Z1450,Z1450⟩,⟨Z2269,Z6124,Z2269,Z2269⟩,⟨(R Z3069 u127 127),Z7262,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z759,(R (R (R Z4783 u63 63) u76 76) u127 127),Z759,Z759⟩,⟨Z1706,(R Z5513 u93 93),Z1706,Z1706⟩,⟨Z2438,(R Z6432 u104 104),Z2438,Z2438⟩,⟨Z3384,(R Z7492 u82 82),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3672,(R Z7750 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,Z4964,Z1079,Z1079⟩,⟨(R Z1971 u104 104),(R (R Z5716 u63 63) u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2714 u84 84) u114 114),Z6910,(R (R Z2714 u84 84) u114 114),(R (R Z2714 u84 84) u114 114)⟩⟩,⟨⟨(R u1 Z405 1),Z3859,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1234 u84 84),(R Z5224 u93 93),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2169,Z5828,Z2169,Z2169⟩,⟨Z2897,Z7119,Z2897,Z2897⟩⟩,⟨⟨Z652,Z4524,Z652,Z652⟩,⟨Z1556,(R Z5427 u93 93),Z1556,Z1556⟩,⟨Z2316,Z6232,Z2316,Z2316⟩,⟨Z3124,Z7339,Z3124,Z3124⟩⟩,⟨⟨Z794,(R Z4827 u76 76),Z794,Z794⟩,⟨Z1765,(R Z5547 u93 93),Z1765,Z1765⟩,⟨Z2484,(R Z6496 u28 28),Z2484,Z2484⟩,⟨Z3439,(R Z7535 u82 82),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z290,Z3719,Z7792,Z290⟩,⟨(R Z1126 u94 94),Z4983,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1997 7),(R (R Z5746 u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2764,Z6940,Z2764,Z2764⟩⟩,⟨⟨(R Z465 u26 26),(R Z3918 u93 93),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨Z1360,Z5244,Z1360,Z1360⟩,⟨Z2210,(R (R Z5852 u63 63) u127 127),Z2210,Z2210⟩,⟨(R u57 Z2940 57),Z7175,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z683,(R (R Z4647 u63 63) u127 127),Z683,Z683⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z5463 u63 63) u127 127),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u62 Z2354 62),Z6300,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u126 Z3201 126),Z7421,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4861 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 (R u68 Z1848 68) 100),(R Z5568 u93 93),(R u100 (R u68 Z1848 68) 100),(R u100 (R u68 Z1848 68) 100)⟩,⟨(R u121 Z2548 121),Z6576,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3501,(R Z7596 u28 28),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3594,Z7656,(R u65 Z29 65)⟩,⟨(R Z969 u67 67),(R (R (R Z4897 u63 63) u76 76) u127 127),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1900,Z5608,Z1900,Z1900⟩,⟨Z2644,Z6692,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z321 71),Z3778,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),Z5022,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2093 57),Z5779,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z2812 126),Z6986,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R Z4249 u63 63) u127 127),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1388,Z5278,Z1388,Z1388⟩,⟨Z2245,(R Z6064 u28 28),Z2245,Z2245⟩,⟨(R u57 Z3020 57),(R Z7243 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4748 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1668 1),Z5500,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2401,(R Z6376 u82 82),Z2401,Z2401⟩,⟨Z3333,Z7466,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,(R Z7723 u104 104),(R u65 Z68 65)⟩,⟨Z1049,Z4933,Z1049,Z1049⟩,⟨Z1929,Z5647,Z1929,Z1929⟩,⟨(R u50 (R u20 Z2670 20) 50),Z6895,(R u50 (R u20 Z2670 20) 50),(R u50 (R u20 Z2670 20) 50)⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),Z3826,(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨Z1206,Z5052,Z1206,Z1206⟩,⟨Z2136,(R (R Z5801 u63 63) u127 127),Z2136,Z2136⟩,⟨Z2863,Z7023,Z2863,Z2863⟩⟩,⟨⟨Z618,(R Z4405 u93 93),Z618,Z618⟩,⟨Z1469,Z5307,Z1469,Z1469⟩,⟨Z2274,(R Z6180 u82 82),Z2274,Z2274⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7267 u104 104),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z772,(R Z4811 u76 76),Z772,Z772⟩,⟨(R u50 Z1729 50),(R Z5519 u93 93),(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R Z2450 u127 127),Z6448,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3390,(R Z7508 u82 82),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z247,Z3690,(R Z7768 u28 28),Z247⟩,⟨Z1088,(R Z4969 u93 93),Z1088,Z1088⟩,⟨Z1975,Z5727,Z1975,Z1975⟩,⟨Z2729,Z6916,Z2729,Z2729⟩⟩,⟨⟨(R u65 Z422 65),Z3863,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5228 u93 93),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2185 u122 122),Z5833,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z2908,Z7137,Z2908,Z2908⟩⟩,⟨⟨Z656,(R (R Z4552 u63 63) u127 127),Z656,Z656⟩,⟨Z1584,Z5433,Z1584,Z1584⟩,⟨Z2325,Z6248,Z2325,Z2325⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7383 u104 104),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z804,(R Z4833 u76 76),Z804,Z804⟩,⟨(R Z1790 u36 36),(R Z5551 u93 93),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2503,Z6512,Z2503,Z2503⟩,⟨Z3446,(R Z7568 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z294,Z3735,Z7830,Z294⟩,⟨(R u7 Z1132 7),Z4988,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2021 71),Z5750,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2770,(R Z6955 u82 82),Z2770,Z2770⟩⟩,⟨⟨(R u90 Z483 90),(R (R (R Z4045 u63 63) u76 76) u127 127),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R Z1365 u28 28),Z5259,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2222,(R (R Z5868 u63 63) u127 127),Z2222,Z2222⟩,⟨(R u57 Z2945 57),(R Z7192 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z696,(R (R Z4707 u63 63) u127 127),Z696,Z696⟩,⟨Z1638,Z5469,Z1638,Z1638⟩,⟨(R u62 Z2362 62),(R Z6312 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u126 Z3301 126),Z7435,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R Z859 u82 82),(R (R (R Z4867 u63 63) u76 76) u127 127),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R u100 Z1858 100),(R Z5577 u93 93),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u50 Z2566 50),Z6592,(R u50 Z2566 50),(R u50 Z2566 50)⟩,⟨Z3512,Z7601,Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3528,Z7614,(R u1 Z13 1)⟩,⟨(R u20 Z922 20),(R (R (R Z4875 u63 63) u76 76) u127 127),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1871,(R Z5584 u93 93),Z1871,Z1871⟩,⟨(R (R u50 Z2584 50) u58 58),Z6632,(R (R u50 Z2584 50) u58 58),(R (R u50 Z2584 50) u58 58)⟩⟩,⟨⟨(R u7 Z302 7),Z3750,(R Z7845 u104 104),(R u7 Z302 7)⟩,⟨(R u7 Z1143 7),Z5004,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2044,Z5758,Z2044,Z2044⟩,⟨(R u62 Z2780 62),Z6965,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z493,Z4084,Z493,Z493⟩,⟨Z1372,Z5266,Z1372,Z1372⟩,⟨Z2233,Z6031,Z2233,Z2233⟩,⟨(R u121 Z2955 121),(R Z7204 u82 82),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4729 u63 63) u127 127),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1650,Z5474,Z1650,Z1650⟩,⟨Z2370,(R Z6332 u104 104),Z2370,Z2370⟩,⟨(R u126 Z3306 126),Z7440,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3613,Z7698,(R (R u65 Z34 65) u67 67)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R (R Z4902 u63 63) u76 76) u127 127),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1911,(R (R Z5616 u63 63) u127 127),Z1911,Z1911⟩,⟨Z2657,Z6884,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z330 71),Z3786,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1182,Z5034,Z1182,Z1182⟩,⟨Z2105,(R (R Z5785 u63 63) u127 127),Z2105,Z2105⟩,⟨Z2826,Z7003,Z2826,Z2826⟩⟩,⟨⟨Z547,Z4320,Z547,Z547⟩,⟨Z1393,Z5289,Z1393,Z1393⟩,⟨Z2254,(R Z6084 u104 104),Z2254,Z2254⟩,⟨(R u57 Z3034 57),(R Z7253 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4771 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1694 65),(R (R Z5505 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2426 u63 63),Z6404,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3372,(R Z7481 u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z180 68) 100),Z3649,(R Z7733 u28 28),(R u100 (R u68 Z180 68) 100)⟩,⟨Z1072,Z4953,Z1072,Z1072⟩,⟨Z1942,Z5708,Z1942,Z1942⟩,⟨(R u50 (R u20 Z2679 20) 50),Z6900,(R u50 (R u20 Z2679 20) 50),(R u50 (R u20 Z2679 20) 50)⟩⟩,⟨⟨(R u71 Z368 71),Z3832,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1223,(R Z5208 u93 93),Z1223,Z1223⟩,⟨Z2154,Z5814,Z2154,Z2154⟩,⟨(R Z2875 u127 127),Z7042,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z629,Z4435,Z629,Z629⟩,⟨(R u62 Z1510 62),(R Z5418 u93 93),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u100 Z2285 100),Z6200,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3115,(R Z7293 u82 82),Z3115,Z3115⟩⟩,⟨⟨Z778,(R (R Z4817 u76 76) u93 93),Z778,Z778⟩,⟨(R u100 Z1740 100),(R Z5538 u93 93),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2459,Z6468,Z2459,Z2459⟩,⟨Z3427,(R Z7520 u82 82),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z269,Z3708,Z7780,Z269⟩,⟨Z1102,(R Z4975 u93 93),Z1102,Z1102⟩,⟨(R u7 Z1986 7),Z5733,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2741,(R Z6922 u28 28),Z2741,Z2741⟩⟩,⟨⟨(R u65 Z431 65),Z3874,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R Z5234 u63 63) u93 93) u127 127),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨Z2194,Z5843,Z2194,Z2194⟩,⟨Z2926,Z7144,Z2926,Z2926⟩⟩,⟨⟨Z675,Z4595,Z675,Z675⟩,⟨(R (R Z1603 u93 93) u127 127),Z5440,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2342,Z6268,Z2342,Z2342⟩,⟨(R u62 Z3191 62),(R Z7405 u82 82),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z810 u76 76),(R Z4852 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u100 Z1796 100),(R Z5559 u93 93),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u57 (R u50 Z2509 50) 57),Z6532,(R u57 (R u50 Z2509 50) 57),(R u57 (R u50 Z2509 50) 57)⟩,⟨Z3456,(R Z7589 u28 28),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3572,Z7630,(R u1 Z17 1)⟩,⟨Z956,(R Z4884 u76 76),Z956,Z956⟩,⟨Z1885,Z5599,Z1885,Z1885⟩,⟨Z2619,Z6652,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z309 7),Z3758,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1149 7),Z5010,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2053 u36 36),Z5764,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u62 Z2787 62),Z6974,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z503,(R (R Z4117 u63 63) u127 127),Z503,Z503⟩,⟨Z1377,Z5270,Z1377,Z1377⟩,⟨Z2237,Z6043,Z2237,Z2237⟩,⟨(R u121 Z2959 121),Z7218,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4736 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1654 u94 94),Z5485,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u126 Z2384 126),Z6344,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3319,(R Z7444 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3617,Z7702,(R u1 Z42 1)⟩,⟨Z1023,Z4924,Z1023,Z1023⟩,⟨Z1921,(R (R Z5624 u63 63) u127 127),Z1921,Z1921⟩,⟨Z2662,Z6888,Z2662,Z2662⟩⟩,⟨⟨Z334,Z3803,Z334,Z334⟩,⟨(R u20 Z1193 20),Z5039,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u121 Z2119 121),Z5789,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2850 u63 63),Z7010,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4365 u63 63) u127 127),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u90 Z1433 90),Z5294,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2264 u36 36),Z6108,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u121 Z3058 121),Z7258,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4780 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1701 65),(R Z5510 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2431,Z6420,Z2431,Z2431⟩,⟨Z3378,Z7486,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3665,(R Z7738 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1076,Z4958,Z1076,Z1076⟩,⟨Z1950,Z5713,Z1950,Z1950⟩,⟨(R u100 Z2698 100),Z6906,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨(R u1 Z398 1),Z3840,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1230 u84 84),Z5220,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R Z2161 u58 58),Z5819,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z2884,(R Z7086 u82 82),Z2884,Z2884⟩⟩,⟨⟨(R Z649 u93 93),Z4516,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1553,(R Z5423 u93 93),Z1553,Z1553⟩,⟨Z2304,(R Z6216 u104 104),Z2304,Z2304⟩,⟨(R Z3119 u122 122),Z7335,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z783,(R (R Z4823 u76 76) u93 93),Z783,Z783⟩,⟨(R u100 Z1753 100),(R Z5543 u93 93),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2475 u64 64),Z6484,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3433,(R Z7531 u82 82),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z287,Z3715,(R Z7788 u104 104),Z287⟩,⟨Z1118,Z4980,Z1118,Z1118⟩,⟨(R u7 Z1993 7),(R (R Z5737 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2757,Z6929,Z2757,Z2757⟩⟩,⟨⟨Z453,Z3878,Z453,Z453⟩,⟨Z1341,Z5239,Z1341,Z1341⟩,⟨Z2204,Z5848,Z2204,Z2204⟩,⟨(R Z2930 u104 104),Z7168,(R Z2930 u104 104),(R Z2930 u104 104)⟩⟩,⟨⟨Z679,(R (R Z4620 u63 63) u127 127),Z679,Z679⟩,⟨Z1609,Z5456,Z1609,Z1609⟩,⟨Z2347,Z6288,Z2347,Z2347⟩,⟨(R u126 Z3195 126),(R Z7413 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u1 Z825 1),(R Z4857 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1817 u67 67),(R Z5564 u93 93),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u57 Z2518 57),(R Z6560 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3471,(R Z7593 u28 28),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,Z7641,(R u65 Z22 65)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R (R Z4888 u63 63) u76 76) u127 127),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1897,Z5605,Z1897,Z1897⟩,⟨Z2635,Z6672,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z317 7),Z3763,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1165 71),Z5017,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2083,Z5771,Z2083,Z2083⟩,⟨(R u126 Z2800 126),Z6979,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z519,Z4204,Z519,Z519⟩,⟨Z1385,Z5275,Z1385,Z1385⟩,⟨Z2241,Z6055,Z2241,Z2241⟩,⟨(R u121 Z2963 121),Z7239,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4744 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1659,Z5490,Z1659,Z1659⟩,⟨(R u126 Z2391 126),(R Z6360 u82 82),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3323,Z7457,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3632,Z7710,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1044,Z4929,Z1044,Z1044⟩,⟨Z1925,Z5635,Z1925,Z1925⟩,⟨Z2666,Z6892,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z342 7),Z3823,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u20 Z1200 20),Z5049,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u121 Z2126 121),Z5798,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2855,Z7018,Z2855,Z2855⟩⟩,⟨⟨Z599,(R Z4387 u93 93),Z599,Z599⟩,⟨Z1455,Z5303,Z1455,Z1455⟩,⟨(R u100 Z2270 100),Z6168,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3071,Z7263,Z3071,Z3071⟩⟩,⟨⟨Z765,(R Z4802 u76 76),Z765,Z765⟩,⟨Z1712,(R Z5514 u93 93),Z1712,Z1712⟩,⟨Z2440,Z6436,Z2440,Z2440⟩,⟨Z3385,(R Z7499 u82 82),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3675,(R (R Z7761 u28 28) u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1081,(R (R Z4965 u63 63) u127 127),Z1081,Z1081⟩,⟨(R Z1972 u104 104),Z5718,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2719,Z6911,Z2719,Z2719⟩⟩,⟨⟨(R u65 Z415 65),Z3860,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1235,(R Z5225 u93 93),Z1235,Z1235⟩,⟨Z2171,Z5830,Z2171,Z2171⟩,⟨(R Z2899 u64 64),Z7124,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z653,Z4528,Z653,Z653⟩,⟨Z1559,(R Z5429 u93 93),Z1559,Z1559⟩,⟨Z2318,Z6236,Z2318,Z2318⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7342,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z798,(R Z4828 u76 76),Z798,Z798⟩,⟨Z1779,(R Z5548 u93 93),Z1779,Z1779⟩,⟨Z2487,Z6499,Z2487,Z2487⟩,⟨Z3441,(R Z7537 u82 82),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z291,Z3722,Z7793,Z291⟩,⟨(R (R Z1127 u82 82) u94 94),Z4984,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u71 Z2016 71),Z5747,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2766,Z6944,Z2766,Z2766⟩⟩,⟨⟨(R Z466 u26 26),(R Z3991 u76 76),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R Z1362 u28 28),Z5245,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2212,(R (R Z5865 u63 63) u127 127),Z2212,Z2212⟩,⟨(R u57 Z2941 57),Z7176,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z685,(R (R Z4648 u63 63) u127 127),Z685,Z685⟩,⟨(R (R Z1631 u28 28) u64 64),Z5464,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u62 Z2356 62),Z6304,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u126 Z3202 126),Z7423,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z853 65),(R Z4863 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1852 100),(R Z5569 u93 93),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u121 Z2550 121),Z6580,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3503,Z7597,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3595,(R Z7688 u28 28),(R u65 Z30 65)⟩,⟨(R u20 Z971 20),(R Z4898 u76 76),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1902,Z5610,Z1902,Z1902⟩,⟨Z2645,Z6696,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z322 71),Z3780,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),(R (R Z5028 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2095 57),Z5781,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z2813 126),Z6988,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R (R Z4251 u63 63) u127 127),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1389,Z5283,Z1389,Z1389⟩,⟨Z2246,Z6068,Z2246,Z2246⟩,⟨(R u57 Z3021 57),Z7244,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4749 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1672 1),Z5501,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2402,(R Z6380 u82 82),Z2402,Z2402⟩,⟨Z3335,Z7472,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3642,Z7727,(R u65 Z70 65)⟩,⟨Z1050,Z4934,Z1050,Z1050⟩,⟨Z1931,(R (R Z5649 u63 63) u127 127),Z1931,Z1931⟩,⟨Z2671,(R Z6896 u104 104),Z2671,Z2671⟩⟩,⟨⟨(R u71 Z362 71),Z3827,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1210,(R (R Z5053 u63 63) u127 127),Z1210,Z1210⟩,⟨Z2138,Z5809,Z2138,Z2138⟩,⟨Z2864,Z7024,Z2864,Z2864⟩⟩,⟨⟨Z620,(R Z4408 u93 93),Z620,Z620⟩,⟨Z1470,(R (R Z5309 u63 63) u127 127),Z1470,Z1470⟩,⟨(R u100 Z2276 100),Z6184,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7278 u104 104),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z774,(R (R (R Z4812 u63 63) u76 76) u127 127),Z774,Z774⟩,⟨(R u50 Z1731 50),(R (R (R Z5520 u63 63) u93 93) u127 127),(R u50 Z1731 50),(R u50 Z1731 50)⟩,⟨(R Z2451 u127 127),Z6452,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3415,(R Z7510 u82 82),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z259,Z3691,Z7772,Z259⟩,⟨Z1098,(R Z4970 u93 93),Z1098,Z1098⟩,⟨(R Z1976 u104 104),Z5728,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2731,(R Z6918 u82 82),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z424 65),Z3864,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5230 u93 93),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2186 u122 122),(R (R Z5834 u63 63) u127 127),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z2911,Z7138,Z2911,Z2911⟩⟩,⟨⟨Z657,Z4555,Z657,Z657⟩,⟨Z1585,Z5434,Z1585,Z1585⟩,⟨Z2332,Z6252,Z2332,Z2332⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7398 u82 82),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z805 u76 76),(R Z4835 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1791,(R Z5552 u93 93),Z1791,Z1791⟩,⟨(R Z2504 u104 104),(R Z6516 u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3449,(R Z7578 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z295,Z3737,Z7831,Z295⟩,⟨(R u7 Z1135 7),Z4989,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2022 71),(R (R Z5751 u63 63) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2771,(R Z6957 u82 82),Z2771,Z2771⟩⟩,⟨⟨Z484,(R (R (R Z4047 u63 63) u76 76) u127 127),Z484,Z484⟩,⟨(R Z1366 u28 28),Z5260,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2224,Z5869,Z2224,Z2224⟩,⟨(R u57 Z2946 57),Z7193,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4719 u63 63) u127 127),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1639,Z5470,Z1639,Z1639⟩,⟨(R u62 Z2364 62),Z6316,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u126 Z3302 126),Z7436,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u50 (R u20 Z868 20) 50),(R Z4869 u76 76),(R u50 (R u20 Z868 20) 50),(R u50 (R u20 Z868 20) 50)⟩,⟨(R u100 (R u68 Z1859 68) 100),(R Z5579 u93 93),(R u100 (R u68 Z1859 68) 100),(R u100 (R u68 Z1859 68) 100)⟩,⟨(R u50 Z2570 50),Z6595,(R u50 Z2570 50),(R u50 Z2570 50)⟩,⟨Z3515,Z7602,Z3515,Z3515⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36019 ok36019)
