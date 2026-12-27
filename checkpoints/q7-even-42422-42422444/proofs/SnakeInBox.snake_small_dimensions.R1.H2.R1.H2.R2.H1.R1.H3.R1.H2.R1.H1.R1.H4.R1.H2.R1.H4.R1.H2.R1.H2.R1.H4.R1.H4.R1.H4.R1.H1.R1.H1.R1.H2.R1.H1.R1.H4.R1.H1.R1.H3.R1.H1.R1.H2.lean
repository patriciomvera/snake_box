import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s30402 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 15704342535) (lf 90117) (lf 90117)) (node (lf 1450033) (lf 128658296356966) (lf 1450033) (lf 1450033)) (node (lf 66526426865737) (lf 8634058128869695373398) (lf 66526426865737) (lf 66526426865737)) (node (lf 958565) (lf 7453250302382673575962) (lf 958565) (lf 958565))) (node (node (lf 94568470126724) (lf 1053959967663112203) (lf 94568470126724) (lf 94568470126724)) (node (lf 4094124061) (lf 1116992771199549494) (lf 4094124061) (lf 4094124061)) (node (lf 1008927827197329564) (lf 1130500273828397082) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3547567) (lf 104465416372272) (lf 3547567) (lf 3547567))) (node (node (lf 118209782145171) (lf 1035913683047907356) (lf 118209782145171) (lf 118209782145171)) (node (lf 48933166964745) (lf 1117015860944044090) (lf 48933166964745) (lf 48933166964745)) (node (lf 125909316706469) (lf 5460866824533992112136) (lf 125909316706469) (lf 125909316706469)) (lf 3391803)) (node (node (lf 2885984291) (lf 15435874362) (lf 2885984291) (lf 2885984291)) (node (lf 16107839688) (lf 8265123239698251857992) (lf 16107839688) (lf 16107839688)) (node (lf 16175177963) (lf 104465953816588) (lf 16175177963) (lf 16175177963)) (lf 3309929))) (node (node (node (lf 1597603) (lf 100059450884107) (lf 1597603) (lf 1597603)) (node (lf 1466515) (lf 7379562415175108132908) (lf 1466515) (lf 1466515)) (node (lf 15101272277) (lf 8634103167064992415834) (lf 15101272277) (lf 15101272277)) (node (lf 16577781943) (lf 101166210138144) (lf 16577781943) (lf 16577781943))) (node (node (lf 5436088337) (lf 109961632350236) (lf 5436088337) (lf 5436088337)) (node (lf 140750441873584) (lf 9150485880549023481910) (lf 140750441873584) (lf 140750441873584)) (node (lf 15034212566) (lf 111058526748704) (lf 15034212566) (lf 15034212566)) (node (lf 3326223) (lf 130854635896942) (lf 3326223) (lf 3326223))) (node (node (lf 118759605059720) (lf 8412697168098940895260) (lf 118759605059720) (lf 118759605059720)) (node (lf 118761216090308) (lf 981890277923455040) (lf 118761216090308) (lf 118761216090308)) (node (lf 130857387704486) (lf 936853185225162760) (lf 130857387704486) (lf 130857387704486)) (lf 3211591)) (node (node (lf 11611185285) (lf 116561655005256) (lf 11611185285) (lf 11611185285)) (node (lf 14430134419) (lf 963886874261880908) (lf 14430134419) (lf 14430134419)) (node (lf 16175194343) (lf 7231799298206673846292) (lf 16175194343) (lf 16175194343)) (lf 3359091))) (node (node (node (lf 11074117765) (lf 105558217064459) (lf 11074117765) (lf 11074117765)) (node (lf 1396180759362191382) (lf 981879282807177260) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 12765561280206010400794) (lf 9150666050922397696102) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 892989) (lf 114361960628256) (lf 892989) (lf 892989))) (node (node (lf 14161240211) (lf 8412490002516081475612) (lf 14161240211) (lf 14161240211)) (node (lf 55531042021381) (lf 8412724203990356328502) (lf 55531042021381) (lf 55531042021381)) (node (lf 123710025179345) (lf 1130514568553513002) (lf 123710025179345) (lf 123710025179345)) (node (lf 3391773) (lf 122058542137414) (lf 3391773) (lf 3391773))) (node (node (lf 18143888236565) (lf 109962706092076) (lf 18143888236565) (lf 18143888236565)) (node (lf 44535388921925) (lf 9150566950839874437184) (lf 44535388921925) (lf 44535388921925)) (node (lf 1621361844068073544) (lf 6493920523659648335884) (lf 1621361844068073544) (lf 1621361844068073544)) (lf 3375445)) (node (node (lf 129204227498147) (lf 16107044940) (lf 129204227498147) (lf 129204227498147)) (node (lf 972894631594852500) (lf 1053965465221333068) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 141303419363537) (lf 882787994900365334) (lf 141303419363537) (lf 141303419363537)) (lf 3441021))) (node (node (node (lf 13422895236) (lf 116553870311435) (lf 13422895236) (lf 13422895236)) (node (lf 16711622839) (lf 8634085127377715462188) (lf 16711622839) (lf 16711622839)) (node (lf 6510321755) (lf 104463000838156) (lf 6510321755) (lf 6510321755)) (node (lf 17249018049) (lf 104464745283622) (lf 17249018049) (lf 17249018049))) (node (node (lf 14295408773) (lf 8265006121918684200988) (lf 14295408773) (lf 14295408773)) (node (lf 56630687899719) (lf 1080973869248479290) (lf 56630687899719) (lf 56630687899719)) (node (lf 15504023779) (lf 16845881414) (lf 15504023779) (lf 15504023779)) (lf 3162411)) (node (node (lf 120956816359564) (lf 117659958689846) (lf 120956816359564) (lf 120956816359564)) (node (lf 7449731147) (lf 1026930672914759752) (lf 7449731147) (lf 7449731147)) (node (lf 9224444023324234498250) (lf 6272586616372495335436) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3211615)) (node (node (lf 130303739076749) (lf 136353804124246) (lf 130303739076749) (lf 130303739076749)) (node (lf 135804653068439) (lf 8634040113371674230868) (lf 135804653068439) (lf 135804653068439)) (node (lf 811091) (lf 882809990636142614) (lf 811091) (lf 811091)) (lf 981870486713761803)))) (node (node (node (node (lf 155659) (lf 16643981319) (lf 155659) (lf 155659)) (node (lf 1369155863667154960) (lf 136355146301546) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 123709622509781) (lf 8855446079352376918102) (lf 123709622509781) (lf 123709622509781)) (node (lf 8121147495) (lf 8781415875692177211418) (lf 8121147495) (lf 8121147495))) (node (node (lf 253963) (lf 1053962166686400523) (lf 253963) (lf 253963)) (node (lf 12953575607) (lf 8265006136212335362102) (lf 12953575607) (lf 12953575607)) (node (lf 6510338135) (lf 137999044624410) (lf 6510338135) (lf 6510338135)) (node (lf 3227913) (lf 999903582692818992) (lf 3227913) (lf 3227913))) (node (node (lf 14563860629) (lf 8043735265026314502172) (lf 14563860629) (lf 14563860629)) (node (lf 44535120437257) (lf 1053968763756265530) (lf 44535120437257) (lf 44535120437257)) (node (lf 125909249589412) (lf 104462731706376) (lf 125909249589412) (lf 125909249589412)) (lf 3522875)) (node (node (lf 11208532131) (lf 109964048269376) (lf 11208532131) (lf 11208532131)) (node (lf 5839167571) (lf 8412724213885960978504) (lf 5839167571) (lf 5839167571)) (node (lf 16175177901) (lf 999900281742016524) (lf 16175177901) (lf 16175177901)) (lf 3441003))) (node (node (node (lf 2483101701) (lf 981884780365135883) (lf 2483101701) (lf 2483101701)) (node (lf 12013838485) (lf 8412580083304722071596) (lf 12013838485) (lf 12013838485)) (node (lf 136904298930377) (lf 8855473103149164445786) (lf 136904298930377) (lf 136904298930377)) (node (lf 8121147481) (lf 101166881308704) (lf 8121147481) (lf 8121147481))) (node (node (lf 1812111379) (lf 119857237147676) (lf 1812111379) (lf 1812111379)) (node (lf 5033746499) (lf 1116992771199696950) (lf 5033746499) (lf 5033746499)) (node (lf 53332690051105) (lf 1130496976098770982) (lf 53332690051105) (lf 53332690051105)) (node (lf 3277077) (lf 114361557975110) (lf 3277077) (lf 3277077))) (node (node (lf 50031738724379) (lf 8486511165991677591580) (lf 50031738724379) (lf 50031738724379)) (node (lf 118761216090248) (lf 1053947873035124800) (lf 118761216090248) (lf 118761216090248)) (node (lf 7584145509) (lf 7674728314962298044424) (lf 7584145509) (lf 7584145509)) (lf 3342663)) (node (node (lf 1026915284114751620) (lf 125357748158536) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1744981) (lf 1035944469373550668) (lf 1744981) (lf 1744981)) (node (lf 7584211053) (lf 101165002129428) (lf 7584211053) (lf 7584211053)) (lf 3252619))) (node (node (node (lf 13221798021) (lf 1008911876090232843) (lf 13221798021) (lf 13221798021)) (node (lf 135802102669463) (lf 1053936877918847020) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510733439179) (lf 1130488177992351752) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056429) (lf 828753601907441700) (lf 2056429) (lf 2056429))) (node (node (lf 10182981046450943836164) (lf 7379517370382741323804) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 117111478853827) (lf 8855464076158700388406) (lf 117111478853827) (lf 117111478853827)) (node (lf 141302345441489) (lf 138001461411888) (lf 141302345441489) (lf 141302345441489)) (node (lf 3178785) (lf 972891881472720976) (lf 3178785) (lf 3178785))) (node (node (lf 18143888187405) (lf 119858310889516) (lf 18143888187405) (lf 18143888187405)) (node (lf 51132727140365) (lf 8486529200181396406336) (lf 51132727140365) (lf 51132727140365)) (node (lf 61030211084331) (lf 666609715362562060) (lf 61030211084331) (lf 61030211084331)) (lf 3359063)) (node (node (lf 26941055131685) (lf 123159530176596) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232775721031) (lf 1053967664244621388) (lf 52232775721031) (lf 52232775721031)) (node (lf 1153054011731837104) (lf 855775198732140566) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 3359103))) (node (node (node (lf 614411) (lf 123151745384459) (lf 614411) (lf 614411)) (node (lf 1581241) (lf 8634103141776224976940) (lf 1581241) (lf 1581241)) (node (lf 6510321749) (lf 1130496974890811412) (lf 6510321749) (lf 6510321749)) (node (lf 1157561459784024256) (lf 8781587019075087368230) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 14295474325) (lf 7822320292945868685340) (lf 14295474325) (lf 14295474325)) (node (lf 98531217821732469624815622) (lf 125351037075514) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15772475619) (lf 138003206357080) (lf 15772475619) (lf 15772475619)) (lf 3309867)) (node (node (lf 2080595991) (lf 126456051843126) (lf 2080595991) (lf 2080595991)) (node (lf 1712209) (lf 7896161336625625464904) (lf 1712209) (lf 1712209)) (node (lf 9224444022773874507946) (lf 101164465258508) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3342687)) (node (node (lf 1062944631225090188) (lf 128657491050586) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1108004270019068054) (lf 8855419056655101018196) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2056439) (lf 972881983183716374) (lf 2056439) (lf 2056439)) (lf 1116978477548142599)))) (node (node (node (node (lf 548883) (lf 864785690750451723) (lf 548883) (lf 548883)) (node (lf 132504104607917) (lf 7379517379178834346028) (lf 132504104607917) (lf 132504104607917)) (node (lf 123709622509769) (lf 8855464093750886432854) (lf 123709622509769) (lf 123709622509769)) (node (lf 974935) (lf 909828290133966874) (lf 974935) (lf 974935))) (node (node (lf 1140957193) (lf 1080987063388209163) (lf 1140957193) (lf 1140957193)) (node (lf 175926223011888) (lf 7822320307239519846454) (lf 175926223011888) (lf 175926223011888)) (node (lf 6376087639) (lf 999883787524096026) (lf 6376087639) (lf 6376087639)) (node (lf 3195149) (lf 7969930285327948841008) (lf 3195149) (lf 3195149))) (node (node (lf 12416360585) (lf 8855392004271011168284) (lf 12416360585) (lf 12416360585)) (node (lf 5973352521) (lf 7822320312737077985344) (lf 5973352521) (lf 5973352521)) (node (lf 6913024071) (lf 104465953783816) (lf 6913024071) (lf 6913024071)) (lf 3440961)) (node (node (lf 12013854883) (lf 119859653066816) (lf 12013854883) (lf 12013854883)) (node (lf 6107619411) (lf 8486529204579442917448) (lf 6107619411) (lf 6107619411)) (node (lf 7584211051) (lf 972881982512627724) (lf 7584211051) (lf 7584211051)) (lf 3162479))) (node (node (node (lf 2483200005) (lf 105557411708939) (lf 2483200005) (lf 2483200005)) (node (lf 101167016476820) (lf 7822320301741961707564) (lf 101167016476820) (lf 101167016476820)) (node (lf 9150593986187843240136) (lf 9150612004428334268512) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 141303956054201) (lf 12752191520) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 5570224147) (lf 128653330300956) (lf 5570224147) (lf 5570224147)) (node (lf 14161633475) (lf 8486457137089800208438) (lf 14161633475) (lf 14161633475)) (node (lf 53332555800609) (lf 138001461329958) (lf 53332555800609) (lf 53332555800609)) (node (lf 3277079) (lf 1071971072872398928) (lf 3277079) (lf 3277079))) (node (node (lf 85232590957989897410068490) (lf 8855464061865049227292) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 99740291233317385788735498) (lf 8412670166292385923136) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584145481) (lf 1071931485487415304) (lf 7584145481) (lf 7584145481)) (lf 3391821)) (node (node (lf 1324114369164140550) (lf 136352864600136) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 102762974726248130400632852) (lf 1008923970718318668) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584210993) (lf 936849887495585812) (lf 7584210993) (lf 7584210993)) (lf 3449251))) (node (node (node (lf 581639) (lf 109956263641095) (lf 581639) (lf 581639)) (node (lf 7010591510958326464662) (lf 8265096202707324796972) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245001371) (lf 138001058430984) (lf 122610245001371) (lf 122610245001371)) (node (lf 1941725) (lf 104465954029606) (lf 1941725) (lf 1941725))) (node (node (lf 14295408787) (lf 900805692213379100) (lf 14295408787) (lf 14295408787)) (node (lf 117111478853765) (lf 1008911876090232890) (lf 117111478853765) (lf 117111478853765)) (node (lf 1153045214564942032) (lf 1130534360165761072) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326241) (lf 936856480001867844) (lf 3326241) (lf 3326241))) (node (node (lf 85837127663781805736280076) (lf 128654404042796) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 100344827939107644646129676) (lf 8855473088855513284672) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13355938164705535475786) (lf 8191020978444014092300) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3227993)) (node (node (lf 90673421238059478307651596) (lf 131955623329876) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 47834326425623) (lf 1080990361923141708) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153054011597390000) (lf 7231916392896497319958) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 3473791))) (node (node (node (lf 80999653353768227677749252) (lf 981901273039798283) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 32439015923739) (lf 8855473077860397006892) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241820701) (lf 1130525562193559572) (lf 6241820701) (lf 6241820701)) (node (lf 3219847) (lf 909831589742592042) (lf 3219847) (lf 3219847))) (node (node (lf 47832447049751) (lf 8412616103305648078876) (lf 47832447049751) (lf 47832447049751)) (node (lf 44535120453701) (lf 1008922871206674490) (lf 44535120453701) (lf 44535120453701)) (node (lf 15772442787) (lf 138002668585030) (lf 15772442787) (lf 15772442787)) (lf 3178801)) (node (node (lf 35736342732817) (lf 12885426234) (lf 35736342732817) (lf 35736342732817)) (node (lf 62128917192781) (lf 8486457146985404858440) (lf 62128917192781) (lf 62128917192781)) (node (lf 7315742797) (lf 855775198061051916) (lf 7315742797) (lf 7315742797)) (lf 3490145)) (node (node (lf 1564849) (lf 126458870415456) (lf 1564849) (lf 1564849)) (node (lf 53332287348821) (lf 9150593983432754987092) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056419) (lf 765696601867157530) (lf 2056419) (lf 2056419)) (lf 14227767307)))) (node (node (node (node (lf 1335429) (lf 981879282806915083) (lf 1335429) (lf 1335429)) (node (lf 3691405347) (lf 900814488306401324) (lf 3691405347) (lf 3691405347)) (node (lf 14564384969) (lf 8412724223781565628506) (lf 14564384969) (lf 14564384969)) (node (lf 16712130791) (lf 936853186433122330) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214731785) (lf 94568469331996) (lf 2214731785) (lf 2214731785)) (node (lf 106115691389105) (lf 8412616117599299239990) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025195735) (lf 138000118136864) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211535) (lf 111063426596938) (lf 3211535) (lf 3211535))) (node (node (lf 101165137297544) (lf 8412679153700431380508) (lf 101165137297544) (lf 101165137297544)) (node (lf 119311039013061) (lf 8412616123096857378880) (lf 119311039013061) (lf 119311039013061)) (node (lf 61029808365639) (lf 972878683709308936) (lf 61029808365639) (lf 61029808365639)) (lf 3195205)) (node (node (lf 10773348923200854310916) (lf 128655746220096) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14295916739) (lf 9150620998433449492552) (lf 14295916739) (lf 14295916739)) (node (lf 7449927759) (lf 8781587004781436207116) (lf 7449927759) (lf 7449927759)) (lf 3342703))) (node (node (node (lf 10000343173) (lf 119852807700491) (lf 10000343173) (lf 10000343173)) (node (lf 1396146124410372118) (lf 8633977040986658373676) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 50033349713947) (lf 9150639028225121796196) (lf 50033349713947) (lf 50033349713947)) (node (lf 136905708208312) (lf 122058139484192) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 10403111059) (lf 7084324429206577840156) (lf 10403111059) (lf 10403111059)) (node (lf 46734412161093) (lf 8412679167994082541622) (lf 46734412161093) (lf 46734412161093)) (node (lf 12986944728738600452128) (lf 1130522264866586662) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3195163) (lf 107764890779716) (lf 3195163) (lf 3195163))) (node (node (lf 14631010459) (lf 9150638988642703196188) (lf 14631010459) (lf 14631010459)) (node (lf 15705137346) (lf 8412679173491640680512) (lf 15705137346) (lf 15705137346)) (node (lf 8121000009) (lf 666609712812425228) (lf 8121000009) (lf 8121000009)) (lf 3211601)) (node (node (lf 1400875) (lf 15033172044) (lf 1400875) (lf 1400875)) (node (lf 119311307415701) (lf 1080983764853276748) (lf 119311307415701) (lf 119311307415701)) (node (lf 7583965233) (lf 8781343815899115896854) (lf 7583965233) (lf 7583965233)) (lf 3219847))) (node (node (node (lf 9740205138888510980100) (lf 1026930672914726923) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 9076653869361651826838) (lf 8265123224305089069100) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029609626) (lf 666609718516678668) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 25636552798) (lf 936849888703545382) (lf 25636552798) (lf 25636552798))) (node (node (lf 10537312389) (lf 1116978477548388380) (lf 10537312389) (lf 10537312389)) (node (lf 954873085387358340) (lf 954873077803057210) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 6913040483) (lf 114361558278224) (lf 6913040483) (lf 6913040483)) (node (lf 3227943) (lf 972891874627551302) (lf 3227943) (lf 3227943))) (node (node (lf 121506572181645) (lf 105565330604086) (lf 121506572181645) (lf 121506572181645)) (node (lf 6376005711) (lf 954873077803089992) (lf 6376005711) (lf 6376005711)) (node (lf 13355938164155175485482) (lf 6493929530858903093260) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3440987)) (node (node (lf 95119232770189) (lf 125358687682646) (lf 95119232770189) (lf 95119232770189)) (node (lf 103367511432038939215151174) (lf 8043744303011894837332) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 958515) (lf 8781442895090918227990) (lf 958515) (lf 958515)) (lf 85765799510027))) (node (node (node (lf 94568470126724) (lf 1080980466318344203) (lf 94568470126724) (lf 94568470126724)) (node (lf 11584825526706189451290) (lf 864791188308705334) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 14832853149) (lf 909809595953266710) (lf 14832853149) (lf 14832853149)) (node (lf 3318163) (lf 972870983906541610) (lf 3318163) (lf 3318163))) (node (node (lf 84023517546408279781031942) (lf 954848888547278876) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 48933703852103) (lf 1117010363385823290) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315693637) (lf 1130525565817438282) (lf 7315693637) (lf 7315693637)) (lf 3408183)) (node (node (lf 10625756950164884652048) (lf 14362001466) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 101553901350691461298454544) (lf 8412679177889687191624) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7584194605) (lf 765688907164893196) (lf 7584194605) (lf 7584194605)) (lf 3457381)) (node (node (lf 1958059) (lf 126459138850916) (lf 1958059) (lf 1958059)) (node (lf 66526963769431) (lf 9150639019429028773972) (lf 66526963769431) (lf 66526963769431)) (node (lf 1859763) (lf 6494019610548032061466) (lf 1859763) (lf 1859763)) (lf 15033171979))))) (node (node (node (node (node (lf 155653) (lf 15704342539) (lf 155653) (lf 155653)) (node (lf 35737416605713) (lf 131956831289446) (lf 35737416605713) (lf 35737416605713)) (node (lf 66526963769417) (lf 9150566962934502342742) (lf 66526963769417) (lf 66526963769417)) (node (lf 958549) (lf 7674611231267590848538) (lf 958549) (lf 958549))) (node (node (lf 139275) (lf 1080981565829988363) (lf 139275) (lf 139275)) (node (lf 4362575917) (lf 7379562420672666271798) (lf 4362575917) (lf 4362575917)) (node (lf 1826911) (lf 138001058578458) (lf 1826911) (lf 1826911)) (node (lf 3383707) (lf 909831590145245232) (lf 3383707) (lf 3383707))) (node (node (lf 117659959222418) (lf 1080949679992700956) (lf 117659959222418) (lf 117659959222418)) (node (lf 4899528713) (lf 1035953265466703930) (lf 4899528713) (lf 4899528713)) (node (lf 130307497435301) (lf 630578716770140168) (lf 130307497435301) (lf 130307497435301)) (lf 3440955)) (node (node (lf 2886000675) (lf 15704342586) (lf 2886000675) (lf 2886000675)) (node (lf 16107962577) (lf 8412697192288196706376) (lf 16107962577) (lf 16107962577)) (node (lf 15906726117) (lf 882806691430170636) (lf 15906726117) (lf 15906726117)) (lf 3342697))) (node (node (node (lf 106663500726404) (lf 864791188308672523) (lf 106663500726404) (lf 106663500726404)) (node (lf 12282388643) (lf 864785691555921964) (lf 12282388643) (lf 12282388643)) (node (lf 136903762026697) (lf 8855464095949909688410) (lf 136903762026697) (lf 136903762026697)) (node (lf 16577650871) (lf 104464745021472) (lf 16577650871) (lf 16577650871))) (node (node (lf 5436219409) (lf 10469605404) (lf 5436219409) (lf 5436219409)) (node (lf 1597507) (lf 981884780365316150) (lf 1597507) (lf 1597507)) (node (lf 14967062742) (lf 138002265882656) (lf 14967062742) (lf 14967062742)) (node (lf 3178773) (lf 107764488126532) (lf 3178773) (lf 3178773))) (node (node (lf 118759605043336) (lf 8855419025868775440412) (lf 118759605043336) (lf 118759605043336)) (node (lf 972891882211803272) (lf 1008911876090331200) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 135255434215590) (lf 972881982244192264) (lf 135255434215590) (lf 135255434215590)) (lf 3227975)) (node (node (lf 15369347237) (lf 117661166649416) (lf 15369347237) (lf 15369347237)) (node (lf 14698569923) (lf 981901273039798348) (lf 14698569923) (lf 14698569923)) (node (lf 16040943847) (lf 8781325800401094754324) (lf 16040943847) (lf 16040943847)) (lf 3391859))) (node (node (node (lf 13221601413) (lf 954868679756480523) (lf 13221601413) (lf 13221601413)) (node (lf 101717107957927) (lf 1008900880974053420) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765570287405265141786) (lf 9150666053121420951658) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 761917) (lf 118760007204896) (lf 761917) (lf 761917))) (node (node (lf 7748434236364146507923) (lf 8486276978811053899804) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97926090784102505085681668) (lf 8486511180285328752694) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 141302345490649) (lf 1130525563669954602) (lf 141302345490649) (lf 141302345490649)) (node (lf 3473693) (lf 130854635290694) (lf 3473693) (lf 3473693))) (node (node (lf 18143888236557) (lf 11543347244) (lf 18143888236557) (lf 18143888236557)) (node (lf 44535388921869) (lf 8412724209487914467392) (lf 44535388921869) (lf 44535388921869)) (node (lf 1621361844068057160) (lf 828743704692031500) (lf 1621361844068057160) (lf 1621361844068057160)) (lf 3391829)) (node (node (lf 15771984035) (lf 16643981388) (lf 15771984035) (lf 15771984035)) (node (lf 990909030104334484) (lf 1080987063388209228) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 141303419363505) (lf 82468069965846) (lf 141303419363505) (lf 141303419363505)) (lf 3473789))) (node (node (node (lf 106507) (lf 117653516156939) (lf 106507) (lf 106507)) (node (lf 12953526455) (lf 8855446056262632734764) (lf 12953526455) (lf 12953526455)) (node (lf 6241869909) (lf 1071933684980760588) (lf 6241869909) (lf 6241869909)) (node (lf 17248952545) (lf 909818389160575014) (lf 17248952545) (lf 17248952545))) (node (node (lf 1745045) (lf 8412580074508629049372) (lf 1745045) (lf 1745045)) (node (lf 56630687883331) (lf 1117002666804314170) (lf 56630687883331) (lf 56630687883331)) (node (lf 15772459235) (lf 111063426048074) (lf 15772459235) (lf 15772459235)) (lf 3195179)) (node (node (lf 2214846491) (lf 119858981978166) (lf 2214846491) (lf 2214846491)) (node (lf 6375989319) (lf 1035937872303718472) (lf 6375989319) (lf 6375989319)) (node (lf 9224444023324234498218) (lf 6493947545257412608012) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3244383)) (node (node (lf 792728653582860428) (lf 123159932829786) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1108007568621101266) (lf 8855401042256591503444) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 811059) (lf 104463671541782) (lf 811059) (lf 811059)) (lf 1008892084880637963)))) (node (node (node (node (lf 286731) (lf 16643981323) (lf 286731) (lf 286731)) (node (lf 12953460909) (lf 136355548954736) (lf 12953460909) (lf 12953460909)) (node (lf 119311441764553) (lf 9150593984532266614870) (lf 119311441764553) (lf 119311441764553)) (node (lf 8121147479) (lf 7674638252865355120666) (lf 8121147479) (lf 8121147479))) (node (node (lf 647179) (lf 1080983764853276683) (lf 647179) (lf 647179)) (node (lf 12886466742) (lf 8412580088802280210486) (lf 12886466742) (lf 12886466742)) (node (lf 53332690001951) (lf 909811794976522266) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260681) (lf 1071961176730878000) (lf 3260681) (lf 3260681))) (node (node (lf 12416376969) (lf 8265096193911231774748) (lf 12416376969) (lf 12416376969)) (node (lf 5973286981) (lf 1080990361923141690) (lf 5973286981) (lf 5973286981)) (node (lf 1062975421309026468) (lf 828753600028393480) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3350935)) (node (node (lf 11476967587) (lf 12885524544) (lf 11476967587) (lf 11476967587)) (node (lf 6107603027) (lf 8486511190180933402696) (lf 6107603027) (lf 6107603027)) (node (lf 15906676909) (lf 104463000453132) (lf 15906676909) (lf 15906676909)) (lf 3457387))) (node (node (node (lf 4630585349) (lf 1008906378532012043) (lf 4630585349) (lf 4630585349)) (node (lf 12416491669) (lf 8633941012189639344172) (lf 12416491669) (lf 12416491669)) (node (lf 15101272265) (lf 8855491117547673960538) (lf 15101272265) (lf 15101272265)) (node (lf 1693419988264583256) (lf 104465416192032) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 3422724115) (lf 123155772080156) (lf 3422724115) (lf 3422724115)) (node (lf 13624713411) (lf 7896161326730020814902) (lf 13624713411) (lf 13624713411)) (node (lf 53332690018385) (lf 1130500274633703462) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162391) (lf 118759604551750) (lf 3162391) (lf 3162391))) (node (node (lf 50031738740763) (lf 8855446047466539712540) (lf 50031738740763) (lf 50031738740763)) (node (lf 1663051) (lf 1116998268757835840) (lf 1663051) (lf 1663051)) (node (lf 8121016421) (lf 7969876220142187741192) (lf 8121016421) (lf 8121016421)) (lf 3162443)) (node (node (lf 1368103) (lf 126457259802696) (lf 1368103) (lf 1368103)) (node (lf 46734814781461) (lf 1053958868151468108) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129856946257) (lf 104463537012756) (lf 62129856946257) (lf 62129856946257)) (lf 3375481))) (node (node (node (lf 73735) (lf 1026926274868150283) (lf 73735) (lf 73735)) (node (lf 105015642841239) (lf 1080958476085723180) (lf 105015642841239) (lf 105015642841239)) (node (lf 121510733373595) (lf 137997836353544) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056413) (lf 828755801064947750) (lf 2056413) (lf 2056413))) (node (node (lf 1243039678052057092) (lf 8412535038512355262492) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 125907571876035) (lf 9150611981338590085174) (lf 125907571876035) (lf 125907571876035)) (node (lf 9445746397716005191888) (lf 138000521019440) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3211553) (lf 1071971073275052112) (lf 3211553) (lf 3211553))) (node (node (lf 33537319477261) (lf 123156845821996) (lf 33537319477261) (lf 33537319477261)) (node (lf 59928820162573) (lf 8855464081656258527296) (lf 59928820162573) (lf 59928820162573)) (node (lf 61030076801099) (lf 7453151215494289850380) (lf 61030076801099) (lf 61030076801099)) (lf 3424599)) (node (node (lf 26941055131661) (lf 125358553464916) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232775720983) (lf 1080989262411497548) (lf 52232775720983) (lf 52232775720983)) (node (lf 1085498367919390896) (lf 855777397755428886) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 3383707))) (node (node (node (lf 1155085) (lf 125351037075467) (lf 1155085) (lf 1155085)) (node (lf 16711688377) (lf 8855464070661142249516) (lf 16711688377) (lf 16711688377)) (node (lf 6510321741) (lf 138001461182484) (lf 6510321741) (lf 6510321741)) (node (lf 3162371) (lf 8781650069469870669862) (lf 3162371) (lf 3162371))) (node (node (lf 14295408773) (lf 7896107269240841109532) (lf 14295408773) (lf 14295408773)) (node (lf 98531217821735768226848774) (lf 126450682921018) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15504007363) (lf 138003609010270) (lf 15504007363) (lf 15504007363)) (lf 3326251)) (node (node (lf 6375596059) (lf 128655075131446) (lf 6375596059) (lf 6375596059)) (node (lf 62128917192783) (lf 8043735289215570313288) (lf 62128917192783) (lf 62128917192783)) (node (lf 1941613) (lf 104463000141836) (lf 1941613) (lf 1941613)) (lf 3375457)) (node (node (lf 1062946280693858444) (lf 131956025983066) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1108007568621101206) (lf 9150566961834990714964) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 2023651) (lf 999903580947988502) (lf 2023651) (lf 2023651)) (lf 475147)))) (node (node (node (node (lf 548899) (lf 94563100622859) (lf 548899) (lf 548899)) (node (lf 131954281685164) (lf 8412535047308448284716) (lf 131954281685164) (lf 131954281685164)) (node (lf 136904298930391) (lf 9150611998930776129622) (lf 136904298930391) (lf 136904298930391)) (node (lf 974903) (lf 936849887898239002) (lf 974903) (lf 974903))) (node (node (lf 2214731789) (lf 1053967664244621323) (lf 2214731789) (lf 2214731789)) (node (lf 175926223011872) (lf 7896107283534492270646) (lf 175926223011872) (lf 175926223011872)) (node (lf 6376087631) (lf 1130525562596212762) (lf 6376087631) (lf 6376087631)) (node (lf 3244301) (lf 8781623053369664536624) (lf 3244301) (lf 3244301))) (node (node (lf 14563844233) (lf 9150539909450900865052) (lf 14563844233) (lf 14563844233)) (node (lf 48933703852041) (lf 7896107289032050409536) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449927751) (lf 882806691161735176) (lf 7449927751) (lf 7449927751)) (lf 3506497)) (node (node (lf 12013887651) (lf 123158187999296) (lf 12013887651) (lf 12013887651)) (node (lf 5839151123) (lf 8634103157169387765832) (lf 5839151123) (lf 5839151123)) (node (lf 7584211047) (lf 999903580276899852) (lf 7584211047) (lf 7584211047)) (lf 3244399))) (node (node (node (lf 4630683653) (lf 109955995090955) (lf 4630683653) (lf 4630683653)) (node (lf 11946721428) (lf 7896107278036934131756) (lf 11946721428) (lf 11946721428)) (node (lf 1794139) (lf 8855473106447699329120) (lf 1794139) (lf 1794139)) (node (lf 140754200477912) (lf 12348604448) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 10134659219) (lf 131951865233436) (lf 10134659219) (lf 10134659219)) (node (lf 15235375299) (lf 8855392018564662329398) (lf 15235375299) (lf 15235375299)) (node (lf 53332287299617) (lf 137999849930790) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293463) (lf 999917876880851032) (lf 3293463) (lf 3293463))) (node (node (lf 120407060603027) (lf 9150611967044938924060) (lf 120407060603027) (lf 120407060603027)) (node (lf 129207314768067) (lf 9150539929242110165056) (lf 129207314768067) (lf 129207314768067)) (node (lf 8121016393) (lf 7969930263337716285448) (lf 8121016393) (lf 8121016393)) (lf 3457357)) (node (node (lf 127005875298467) (lf 14227767372) (lf 127005875298467) (lf 127005875298467)) (node (lf 102762974726246480931749908) (lf 1117010363385823308) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129856716849) (lf 909831588266197012) (lf 62129856716849) (lf 62129856716849)) (lf 3506553))) (node (node (node (lf 1122313) (lf 109956263641099) (lf 1122313) (lf 1122313)) (node (lf 9076653869361651925158) (lf 8634031084182186917932) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410684874907) (lf 138001461084168) (lf 120410684874907) (lf 120410684874907)) (node (lf 140754267504860) (lf 882806693175001126) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 10537312403) (lf 1008892084880883740) (lf 10537312403) (lf 10537312403)) (node (lf 125907571875973) (lf 1026926274868150330) (lf 125907571875973) (lf 125907571875973)) (node (lf 1153045214564909264) (lf 16845881528) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3227941) (lf 972885277557702724) (lf 3227941) (lf 3227941))) (node (node (lf 85837127663780156267462668) (lf 131952938975276) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 100344827939109294114897932) (lf 8855491103254022799424) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13355938164705535475754) (lf 8781316788803793485836) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3277145)) (node (node (lf 90673421238057828838834188) (lf 136353669906516) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 52232641372183) (lf 1080992560946430028) (lf 52232641372183) (lf 52232641372183)) (node (lf 974965) (lf 792716002487304214) (lf 974965) (lf 974965)) (lf 3506559))) (node (node (node (lf 81000833945388945089052676) (lf 1026937269984591883) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1414163272303001642) (lf 8855491092258906521644) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 6241755165) (lf 1130494776001740822) (lf 6241755165) (lf 6241755165)) (node (lf 3252619) (lf 936853187506864170) (lf 3252619) (lf 3252619))) (node (node (lf 10256632915856606773254) (lf 8486403079600620503068) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 48933166964805) (lf 1080980466318344250) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876069) (lf 138004682096710) (lf 1876069) (lf 1876069)) (lf 3244337)) (node (node (lf 53330676293661) (lf 13422362682) (lf 53330676293661) (lf 53330676293661)) (node (lf 62128917192777) (lf 8634031099575349706824) (lf 62128917192777) (lf 62128917192777)) (node (lf 7315742765) (lf 8781397853597086302220) (lf 7315742765) (lf 7315742765)) (lf 3514795)) (node (node (lf 1958065) (lf 128657893703776) (lf 1958065) (lf 1958065)) (node (lf 48934106603593) (lf 8855464092651374805076) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056403) (lf 101165404782618) (lf 2056403) (lf 2056403)) (lf 14362001419)))) (node (node (node (node (lf 1597573) (lf 1008900880973791243) (lf 1597573) (lf 1597573)) (node (lf 3691405331) (lf 1008900880973905964) (lf 3691405331) (lf 3691405331)) (node (lf 16711885015) (lf 8855446081551400173658) (lf 16711885015) (lf 16711885015)) (node (lf 16712130775) (lf 8191291202118238208026) (lf 16712130775) (lf 16712130775))) (node (node (lf 3288473609) (lf 100066027552796) (lf 3288473609) (lf 3288473609)) (node (lf 106115624272048) (lf 8486403093894271664182) (lf 106115624272048) (lf 106115624272048)) (node (lf 123160269373654) (lf 138000520839200) (lf 123160269373654) (lf 123160269373654)) (node (lf 3244303) (lf 114361961480272) (lf 3244303) (lf 3244303))) (node (node (lf 118757323341960) (lf 8855401011470265925660) (lf 118757323341960) (lf 118757323341960)) (node (lf 114912455598217) (lf 8486403099391829803072) (lf 114912455598217) (lf 114912455598217)) (node (lf 61029808136231) (lf 1071957875511640072) (lf 61029808136231) (lf 61029808136231)) (lf 3260741)) (node (node (lf 11611185315) (lf 131954281152576) (lf 11611185315) (lf 11611185315)) (node (lf 14295916691) (lf 8855491107652069310536) (lf 14295916691) (lf 14295916691)) (node (lf 13503521126143666995278) (lf 8781623033578455236620) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3375473))) (node (node (node (lf 11074084997) (lf 125351036928011) (lf 11074084997) (lf 11074084997)) (node (lf 1396180759362289702) (lf 8855337969871575646252) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 12765570287955625001034) (lf 9150666049822886068324) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 140754200232120) (lf 130854232637472) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 12013723795) (lf 7379472334386467536924) (lf 12013723795) (lf 12013723795)) (node (lf 55530505183301) (lf 8855401025763917086774) (lf 55530505183301) (lf 55530505183301)) (node (lf 12986944727638820388896) (lf 1130525563401519142) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3244315) (lf 972885284402954308) (lf 3244315) (lf 3244315))) (node (node (lf 119857237680274) (lf 100067101294636) (lf 119857237680274) (lf 119857237680274)) (node (lf 15705260235) (lf 9150548936441364922432) (lf 15705260235) (lf 15705260235)) (node (lf 8121098313) (lf 6051198665889813790732) (lf 8121098313) (lf 8121098313)) (lf 3244369)) (node (node (lf 58827831877675) (lf 15301640268) (lf 58827831877675) (lf 58827831877675)) (node (lf 121510330671253) (lf 1117012562409111628) (lf 121510330671253) (lf 121510330671253)) (node (lf 13577312605488510795824) (lf 765694402843901974) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3375485))) (node (node (node (lf 1188989884648439812) (lf 1053952271081603083) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 9076653868811560468630) (lf 8412697176895033917484) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224362949183415074970) (lf 76973665943564) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 25636487262) (lf 972878685722574886) (lf 25636487262) (lf 25636487262))) (node (node (lf 1286293) (lf 7379562406379015110684) (lf 1286293) (lf 1286293)) (node (lf 1026930679425286276) (lf 963880277192015930) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7181475939) (lf 130854232694894) (lf 7181475939) (lf 7181475939)) (node (lf 3260711) (lf 1071971067906097222) (lf 3260711) (lf 3260711))) (node (node (lf 86321998758028) (lf 109963377180726) (lf 86321998758028) (lf 86321998758028)) (node (lf 7449747535) (lf 963880277192048712) (lf 7449747535) (lf 7449747535)) (node (lf 130307900137643) (lf 855766401967898636) (lf 130307900137643) (lf 130307900137643)) (lf 3473755)) (node (node (lf 130303739125901) (lf 126458199326806) (lf 130303739125901) (lf 130303739125901)) (node (lf 103367511432038939215151126) (lf 8265105231896812109908) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974947) (lf 104465953898518) (lf 974947) (lf 974947)) (lf 864776894657298443))) (node (node (node (lf 10470137988) (lf 981902372551442443) (lf 10470137988) (lf 10470137988)) (node (lf 1414162721943142426) (lf 900819985864540214) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101305045) (lf 1130514567211335702) (lf 15101305045) (lf 15101305045)) (node (lf 3350935) (lf 104465954111536) (lf 3350935) (lf 3350935))) (node (node (lf 12282159251) (lf 981870486714155036) (lf 12282159251) (lf 12282159251)) (node (lf 5436416071) (lf 1035947767908483130) (lf 5436416071) (lf 5436416071)) (node (lf 7315693605) (lf 1130534361910591562) (lf 7315693605) (lf 7315693605)) (lf 3424567)) (node (node (lf 10625756967207516225552) (lf 14630469690) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 132506252353737) (lf 8634040106774604464200) (lf 132506252353737) (lf 132506252353737)) (node (lf 7315693645) (lf 7453250294686092181516) (lf 7315693645) (lf 7315693645)) (lf 3506533)) (node (node (lf 1564839) (lf 128658162139236) (lf 1564839) (lf 1564839)) (node (lf 66526426882121) (lf 9150666041026793046100) (lf 66526426882121) (lf 66526426882121)) (node (lf 1728691) (lf 828755800259641370) (lf 1728691) (lf 1728691)) (lf 15301640199))))) (node (node (node (node (node (lf 286725) (lf 16107044871) (lf 286725) (lf 286725)) (node (lf 62126769446957) (lf 136354877866086) (lf 62126769446957) (lf 62126769446957)) (node (lf 12691792317210438565960) (lf 8412724221582542372950) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2023543) (lf 7969759136447480545306) (lf 2023543) (lf 2023543))) (node (node (lf 647185) (lf 1008926169741606923) (lf 647185) (lf 647185)) (node (lf 4362575901) (lf 864791189114060854) (lf 4362575901) (lf 4362575901)) (node (lf 53332690034775) (lf 138001461231642) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178761) (lf 936853187909517360) (lf 3178761) (lf 3178761))) (node (node (lf 10134659209) (lf 1116978477548535836) (lf 10134659209) (lf 10134659209)) (node (lf 48933703852101) (lf 1080989262411497530) (lf 48933703852101) (lf 48933703852101)) (node (lf 129757741859012) (lf 855766401699463176) (lf 129757741859012) (lf 129757741859012)) (lf 3473723)) (node (node (lf 3422871587) (lf 16107044922) (lf 3422871587) (lf 3422871587)) (node (lf 131956429430984) (lf 8855419050058031251528) (lf 131956429430984) (lf 131956429430984)) (node (lf 15906726061) (lf 909828289194442764) (lf 15906726061) (lf 15906726061)) (lf 3359083))) (node (node (node (lf 872488965) (lf 100060658843659) (lf 872488965) (lf 872488965)) (node (lf 12282388627) (lf 7822284272944942678060) (lf 12282388627) (lf 12282388627)) (node (lf 14564368585) (lf 9150612001129799385178) (lf 14564368585) (lf 14564368585)) (node (lf 1117028512710705334) (lf 936839987327189024) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1204243) (lf 116558702215196) (lf 1204243) (lf 1204243)) (node (lf 4765294659) (lf 1026920777310109750) (lf 4765294659) (lf 4765294659)) (node (lf 1843297) (lf 138003608223776) (lf 1843297) (lf 1843297)) (node (lf 3195157) (lf 936856486981271620) (lf 3195157) (lf 3195157))) (node (node (lf 1269787) (lf 9150566931048665137180) (lf 1269787) (lf 1269787)) (node (lf 114362699776136) (lf 1026926274868248640) (lf 114362699776136) (lf 114362699776136)) (node (lf 135255904018598) (lf 1071961174046523400) (lf 135255904018598) (lf 135255904018598)) (lf 3260743)) (node (node (lf 125905692565637) (lf 119860189937736) (lf 125905692565637) (lf 125905692565637)) (node (lf 14698569875) (lf 1008922871206674508) (lf 14698569875) (lf 14698569875)) (node (lf 131957436268774) (lf 828747003763834900) (lf 131957436268774) (lf 131957436268774)) (lf 3424627))) (node (node (node (lf 11074183301) (lf 963875879145439243) (lf 11074183301) (lf 11074183301)) (node (lf 105015777091735) (lf 1026915279751970860) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610379350219) (lf 16845881461) (lf 122610379350219) (lf 122610379350219)) (node (lf 1711431637323710524) (lf 130854635290656) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1220629) (lf 8633850931400998748188) (lf 1220629) (lf 1220629)) (node (lf 97926681079912863791333380) (lf 9150593966940080570422) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345490641) (lf 138001058758704) (lf 141302345490641) (lf 141302345490641)) (node (lf 3490077) (lf 972888582937837642) (lf 3490077) (lf 3490077))) (node (node (lf 51129505521691) (lf 116559775957036) (lf 51129505521691) (lf 51129505521691)) (node (lf 42336231399437) (lf 8634085138372831739968) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925227) (lf 855765302456254476) (lf 1925227) (lf 1925227)) (lf 3424597)) (node (node (lf 128654404575394) (lf 117661971955796) (lf 128654404575394) (lf 128654404575394)) (node (lf 990910679573102740) (lf 1117015860944044108) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 132507191877809) (lf 1071939182068498454) (lf 132507191877809) (lf 132507191877809)) (lf 3506557))) (node (node (node (lf 221195) (lf 119852807847943) (lf 221195) (lf 221195)) (node (lf 136902151184567) (lf 9150593961442522431532) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241869901) (lf 1130488178797658132) (lf 6241869901) (lf 6241869901)) (node (lf 17248952513) (lf 999890383050162214) (lf 17248952513) (lf 17248952513))) (node (node (lf 10537312389) (lf 9150449837458353291292) (lf 10537312389) (lf 10537312389)) (node (lf 98530627489893313900199942) (lf 119852807847994) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15369789635) (lf 138002266832970) (lf 15369789635) (lf 15369789635)) (lf 3244331)) (node (node (lf 2214846487) (lf 123157516910646) (lf 2214846487) (lf 2214846487)) (node (lf 7449731143) (lf 1053952271081635912) (lf 7449731143) (lf 7449731143)) (node (lf 9224444023324234301610) (lf 828747003226963980) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3277151)) (node (node (lf 1062946280693907620) (lf 125358956118106) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 999917878962176150) (lf 9150548947436481200212) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 679987) (lf 909831588400414742) (lf 679987) (lf 679987)) (lf 1026906483658555403)))) (node (node (node (node (lf 548875) (lf 819749693805658123) (lf 548875) (lf 548875)) (node (lf 16174686381) (lf 819749694074175532) (lf 16174686381) (lf 16174686381)) (node (lf 136903762043093) (lf 8486529212276024311894) (lf 136903762043093) (lf 136903762043093)) (node (lf 8121147447) (lf 8191147086930162090010) (lf 8121147447) (lf 8121147447))) (node (node (lf 647199) (lf 1026943867054456843) (lf 647199) (lf 647199)) (node (lf 1581121) (lf 9150449851752004452406) (lf 1581121) (lf 1581121)) (node (lf 6510338127) (lf 1130514567479771162) (lf 6510338127) (lf 6510338127)) (node (lf 3326217) (lf 1071953475719970864) (lf 3326217) (lf 3326217))) (node (node (lf 14563860617) (lf 8412670146501176623132) (lf 14563860617) (lf 14563860617)) (node (lf 48933166948361) (lf 1080992560946430010) (lf 48933166948361) (lf 48933166948361)) (node (lf 129757741613220) (lf 747672309632122888) (lf 129757741613220) (lf 129757741613220)) (lf 3375425)) (node (node (lf 12013838499) (lf 116561118134336) (lf 12013838499) (lf 12013838499)) (node (lf 5704933443) (lf 8855446071655795523656) (lf 5704933443) (lf 5704933443)) (node (lf 1957999) (lf 909831587729326092) (lf 1957999) (lf 1957999)) (lf 3506539))) (node (node (node (lf 1409392645) (lf 1026920777309929483) (lf 1409392645) (lf 1409392645)) (node (lf 12349489316) (lf 9150449846254446313516) (lf 12349489316) (lf 12349489316)) (node (lf 16711950553) (lf 8486529217773582450784) (lf 16711950553) (lf 16711950553)) (node (lf 141303956299993) (lf 936845484885409824) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 5570207763) (lf 125354795368476) (lf 5570207763) (lf 5570207763)) (node (lf 14161584323) (lf 8265096208204882935862) (lf 14161584323) (lf 14161584323)) (node (lf 53332690018337) (lf 101166210785318) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211543) (lf 130854232637510) (lf 3211543) (lf 3211543))) (node (node (lf 85231410240267290920763402) (lf 9150593952646429409308) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 58829979623499) (lf 7896161332227578953792) (lf 58829979623499) (lf 58829979623499)) (node (lf 6913040457) (lf 936823494653034504) (lf 6913040457) (lf 6913040457)) (lf 3195211)) (node (node (lf 1324087979878400006) (lf 128656283091016) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 48933972254741) (lf 1080980466318344268) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856946225) (lf 828753600833699860) (lf 62129856946225) (lf 62129856946225)) (lf 3408249))) (node (node (node (lf 188423) (lf 1053947873035026443) (lf 188423) (lf 188423)) (node (lf 100617327796375) (lf 1116987273641558060) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245066955) (lf 1130496974085505032) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105581) (lf 828759099599880230) (lf 2105581) (lf 2105581))) (node (node (lf 1243039678521843716) (lf 8855256896282189807644) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 125908377182403) (lf 8855491097756464660534) (lf 125908377182403) (lf 125908377182403)) (node (lf 1013431976714764496) (lf 1130514568956166192) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3244321) (lf 999917877283504216) (lf 3244321) (lf 3244321))) (node (node (lf 85835946946058649289785356) (lf 125355869110316) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 59928551661581) (lf 9150611986836148224064) (lf 59928551661581) (lf 59928551661581)) (node (lf 61030076801067) (lf 7674512144379207122956) (lf 61030076801067) (lf 61030076801067)) (lf 3490135)) (node (node (lf 59926672416811) (lf 126458065109076) (lf 59926672416811) (lf 59926672416811)) (node (lf 48934106488855) (lf 1117018059967332428) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445818464107209818288) (lf 8781415873493153955862) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3408255))) (node (node (node (lf 15944059559941) (lf 128649974611979) (lf 15944059559941) (lf 15944059559941)) (node (lf 2039993) (lf 9150611975841031946284) (lf 2039993) (lf 2039993)) (node (lf 6510321693) (lf 909808496441638932) (lf 6510321693) (lf 6510321693)) (node (lf 3187075) (lf 104465954062378) (lf 3187075) (lf 3187075))) (node (node (lf 1237015) (lf 8043681221830785957916) (lf 1237015) (lf 1237015)) (node (lf 98531217821735768159698950) (lf 131948912148538) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15504007331) (lf 138004682752110) (lf 15504007331) (lf 15504007331)) (lf 3391789)) (node (node (lf 6375596055) (lf 131953610063926) (lf 6375596055) (lf 6375596055)) (node (lf 53331750395977) (lf 8265096218100487585864) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584194667) (lf 1071933684510359564) (lf 7584194667) (lf 7584194667)) (lf 3408225)) (node (node (lf 1450155) (lf 136354072559706) (lf 1450155) (lf 1450155)) (node (lf 1108007568553951382) (lf 8412724220483030745172) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023635) (lf 1071961174986047510) (lf 2023635) (lf 2023635)) (lf 12885426187)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954857684640038923) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466419) (lf 8855256905078282829868) (lf 1466419) (lf 1466419)) (node (lf 15101272279) (lf 9150639020528540401750) (lf 15101272279) (lf 15101272279)) (node (lf 7986798679) (lf 999900282681540634) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288473613) (lf 1080989262411497483) (lf 3288473613) (lf 3288473613)) (node (lf 1441187618913386528) (lf 8043681236124437119030) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6376087583) (lf 1130534358689366042) (lf 6376087583) (lf 6376087583)) (node (lf 3326221) (lf 107764891713604) (lf 3326221) (lf 3326221))) (node (node (lf 14564139157) (lf 8043744272225569259548) (lf 14564139157) (lf 14564139157)) (node (lf 5436416009) (lf 8043681241621995257920) (lf 5436416009) (lf 5436416009)) (node (lf 7449927719) (lf 101164197134344) (lf 7449927719) (lf 7449927719)) (lf 3522881)) (node (node (lf 15235113123) (lf 125357211287616) (lf 15235113123) (lf 15235113123)) (node (lf 14430150867) (lf 9150611991234194735176) (lf 14430150867) (lf 14430150867)) (node (lf 7449960551) (lf 1071961174314958860) (lf 7449960551) (lf 7449960551)) (lf 3285391))) (node (node (node (lf 4630814725) (lf 5100748811) (lf 4630814725) (lf 4630814725)) (node (lf 12349374612) (lf 8265042159511796252716) (lf 12349374612) (lf 12349374612)) (node (lf 51133398212635) (lf 9150666047623862812768) (lf 51133398212635) (lf 51133398212635)) (node (lf 140754200477880) (lf 114361557975072) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10403094675) (lf 136349911810076) (lf 10403094675) (lf 10403094675)) (node (lf 1017928978064244931) (lf 9150539923744552026166) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 12986944728738600517712) (lf 1130514568285077542) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326231) (lf 1071975470918910040) (lf 3326231) (lf 3326231))) (node (node (lf 10470252690) (lf 8634112140179386712092) (lf 10470252690) (lf 10470252690)) (node (lf 128657491845314) (lf 8043744292016778559552) (lf 128657491845314) (lf 128657491845314)) (node (lf 8121098341) (lf 5534689831825006821388) (lf 8121098341) (lf 8121098341)) (lf 3490125)) (node (node (lf 15503646887) (lf 14362001484) (lf 15503646887) (lf 15503646887)) (node (lf 102762974726248130400518164) (lf 1008926169741606988) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7584194641) (lf 936853186030469140) (lf 7584194641) (lf 7584194641)) (lf 3539321))) (node (node (node (lf 1188959098322862084) (lf 954873077803057163) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 9076653869361651925142) (lf 9150539918246993887276) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675210) (lf 1130511267736879112) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 210014640652382) (lf 101166210400294) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 117108525670547) (lf 1026906483658801180) (lf 117108525670547) (lf 117108525670547)) (node (lf 125908377182341) (lf 1116998268757737530) (lf 125908377182341) (lf 125908377182341)) (node (lf 1153045214430691536) (lf 16845832262) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3162407) (lf 972888576092618822) (lf 3162407) (lf 3162407))) (node (node (lf 86322065875085) (lf 136350985551916) (lf 86322065875085) (lf 86322065875085)) (node (lf 5436465227) (lf 9150639008433912496192) (lf 5436465227) (lf 5436465227)) (node (lf 13355938164705535279146) (lf 675616912067182604) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3359067)) (node (node (lf 90673421238059478307602444) (lf 119861129461846) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 65427317907479) (lf 1117021358502264908) (lf 65427317907479) (lf 65427317907479)) (node (lf 958563) (lf 7969786155846221561878) (lf 958563) (lf 958563)) (lf 3539327))) (node (node (node (lf 81000834017446539126980612) (lf 1053958868151468043) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1414163272303001626) (lf 9150638997438796218412) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 15101305051) (lf 1130496975025029142) (lf 15101305051) (lf 15101305051)) (node (lf 3260675) (lf 972881984525893674) (lf 3260675) (lf 3260675))) (node (node (lf 10256777031044682629126) (lf 8855337961075482624028) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4899528773) (lf 1117009263874179130) (lf 4899528773) (lf 4899528773)) (node (lf 7315693667) (lf 1130517869235929162) (lf 7315693667) (lf 7315693667)) (lf 3309873)) (node (node (lf 53330676293649) (lf 622650) (lf 53330676293649) (lf 53330676293649)) (node (lf 101553310987325458780586000) (lf 9150539933640156676168) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7584194661) (lf 828755799320117260) (lf 7584194661) (lf 7584194661)) (lf 3391845)) (node (node (lf 1400999) (lf 131956428636256) (lf 1400999) (lf 1400999)) (node (lf 66526426882133) (lf 9150611997831264501844) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056371) (lf 104463939665946) (lf 2056371) (lf 2056371)) (lf 14630469643)))) (node (node (node (node (lf 1335443) (lf 1026915279751708683) (lf 1335443) (lf 1335443)) (node (lf 1499315) (lf 1026915279751823404) (lf 1499315) (lf 1499315)) (node (lf 123709622493385) (lf 9150593986731289870426) (lf 123709622493385) (lf 123709622493385)) (node (lf 16712130743) (lf 8781587012478017601562) (lf 16712130743) (lf 16712130743))) (node (node (lf 5435957257) (lf 10469457948) (lf 5435957257) (lf 5435957257)) (node (lf 140750441922744) (lf 8633977046484216512566) (lf 140750441922744) (lf 140750441922744)) (node (lf 123160269373654) (lf 16845881376) (lf 123160269373654) (lf 123160269373654)) (node (lf 3260687) (lf 118760007991384) (lf 3260687) (lf 3260687))) (node (node (lf 118759605059732) (lf 9150548916650155622428) (lf 118759605059732) (lf 118759605059732)) (node (lf 119310502109321) (lf 9150485886046581620800) (lf 119310502109321) (lf 119310502109321)) (node (lf 135255904018658) (lf 882809989696618504) (lf 135255904018658) (lf 135255904018658)) (lf 3342661)) (node (node (lf 125905692565667) (lf 136352327729216) (lf 125905692565667) (lf 125905692565667)) (node (lf 14698602707) (lf 9150639012831959007304) (lf 14698602707) (lf 14698602707)) (node (lf 132507192090855) (lf 6493929535256949604372) (lf 132507192090855) (lf 132507192090855)) (lf 3457393))) (node (node (node (lf 13221568645) (lf 128649974464523) (lf 13221568645) (lf 13221568645)) (node (lf 1396180759362289686) (lf 9150485875051465343020) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 12765570287955625000986) (lf 8855491124144743727206) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 2056427) (lf 12751257632) (lf 2056427) (lf 2056427))) (node (node (lf 14161207443) (lf 774704902915325980) (lf 14161207443) (lf 14161207443)) (node (lf 55531042054213) (lf 9150548930943806783542) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025212121) (lf 1130500274902138922) (lf 123710025212121) (lf 123710025212121)) (node (lf 3277083) (lf 114361960628294) (lf 3277083) (lf 3277083))) (node (node (lf 14631002258) (lf 11543199788) (lf 14631002258) (lf 14631002258)) (node (lf 128657491845314) (lf 8265123235300205346880) (lf 128657491845314) (lf 128657491845314)) (node (lf 13282196226605658701896) (lf 6124985642184786214924) (lf 13282196226605658701896) (lf 13282196226605658701896)) (lf 3260753)) (node (node (lf 10994736873683535806474) (lf 15435874380) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 990910679573217476) (lf 1026943867054456908) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 132507192107217) (lf 792716001010778134) (lf 132507192107217) (lf 132507192107217)) (lf 3391869))) (node (node (node (lf 1188989885118226438) (lf 1117002666804314119) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 12953526455) (lf 8486484153190006341676) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956382669815962) (lf 1130496974353940492) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249018097) (lf 999900283486847014) (lf 17249018097) (lf 17249018097))) (node (node (lf 14295474325) (lf 7822284264148849655836) (lf 14295474325) (lf 14295474325)) (node (lf 1026937276495052932) (lf 1008916274136809530) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6778806307) (lf 138004682702958) (lf 6778806307) (lf 6778806307)) (node (lf 3309863) (lf 1071978764487606342) (lf 3309863) (lf 3309863))) (node (node (lf 120956816408724) (lf 12214435894) (lf 120956816408724) (lf 120956816408724)) (node (lf 5302214727) (lf 981894675969966152) (lf 5302214727) (lf 5302214727)) (node (lf 131407411765419) (lf 7231799293808627335180) (lf 131407411765419) (lf 131407411765419)) (lf 3490139)) (node (node (lf 97318390243469) (lf 128657222615126) (lf 97318390243469) (lf 97318390243469)) (node (lf 135804653084887) (lf 8412679184486756958292) (lf 135804653084887) (lf 135804653084887)) (node (lf 974931) (lf 936849887629803542) (lf 974931) (lf 974931)) (lf 954848888546885643))) (node (node (node (lf 11543879812) (lf 1008923970718318603) (lf 11543879812) (lf 11543879812)) (node (lf 4362575931) (lf 1026920777309962294) (lf 4362575931) (lf 4362575931)) (node (lf 15101304989) (lf 1130494776270176282) (lf 15101304989) (lf 15101304989)) (node (lf 3449251) (lf 101166881488944) (lf 3449251) (lf 3449251))) (node (node (lf 14429642899) (lf 1008892084881031196) (lf 14429642899) (lf 14429642899)) (node (lf 44535120453641) (lf 1026943867054456890) (lf 44535120453641) (lf 44535120453641)) (node (lf 6778560549) (lf 999913474338046032) (lf 6778560549) (lf 6778560549)) (lf 3522871)) (node (node (lf 1335331) (lf 15033172026) (lf 1335331) (lf 1335331)) (node (lf 131956429430984) (lf 8855401035659521736776) (lf 131956429430984) (lf 131956429430984)) (node (lf 7315693613) (lf 855780695619272716) (lf 7315693613) (lf 7315693613)) (lf 3178857)) (node (node (lf 1958055) (lf 131956697071716) (lf 1958055) (lf 1958055)) (node (lf 53332287332425) (lf 8265123247394833252438) (lf 53332287332425) (lf 53332287332425)) (node (lf 1126035161941164210) (lf 855777398023864346) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 15301640203))))) (node (node (node (node (node (lf 548869) (lf 16107044875) (lf 548869) (lf 548869)) (node (lf 1369155862660481040) (lf 131957099724906) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 12691900407449987498056) (lf 8486511197877514797142) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 991351) (lf 8191120065332397817882) (lf 991351) (lf 991351))) (node (node (lf 90119) (lf 1026940568519524363) (lf 90119) (lf 90119)) (node (lf 4094009373) (lf 7896071254737473241142) (lf 4094009373) (lf 4094009373)) (node (lf 6510338139) (lf 1130511268944838682) (lf 6510338139) (lf 6510338139)) (node (lf 3211529) (lf 972881984928546864) (lf 3211529) (lf 3211529))) (node (node (lf 12416376981) (lf 7896161312436369653788) (lf 12416376981) (lf 12416376981)) (node (lf 5436416069) (lf 1117018059967332410) (lf 5436416069) (lf 5436416069)) (node (lf 129757741858980) (lf 101164196823048) (lf 129757741858980) (lf 129757741858980)) (lf 3506491)) (node (node (lf 3422904355) (lf 16643981370) (lf 3422904355) (lf 3422904355)) (node (lf 1728595) (lf 9150566955237920948296) (lf 1728595) (lf 1728595)) (node (lf 16175177957) (lf 936849886958714892) (lf 16175177957) (lf 16175177957)) (lf 3391851))) (node (node (node (lf 1409359877) (lf 963870381587218443) (lf 1409359877) (lf 1409359877)) (node (lf 12416606373) (lf 8265006130714777223212) (lf 12416606373) (lf 12416606373)) (node (lf 16711885013) (lf 8634112174264247173210) (lf 16711885013) (lf 16711885013)) (node (lf 2039929) (lf 1071947978161569824) (lf 2039929) (lf 2039929))) (node (node (lf 1543675923) (lf 117658213859356) (lf 1543675923) (lf 1543675923)) (node (lf 5033730115) (lf 1035927976699068470) (lf 5033730115) (lf 5033730115)) (node (lf 53332690051161) (lf 138001461313572) (lf 53332690051161) (lf 53332690051161)) (node (lf 3227925) (lf 972885284000301124) (lf 3227925) (lf 3227925))) (node (node (lf 32437539397651) (lf 8412724189696705167388) (lf 32437539397651) (lf 32437539397651)) (node (lf 118760746287240) (lf 1035933474257207360) (lf 118760746287240) (lf 118760746287240)) (node (lf 1108016365720846502) (lf 882780298453483528) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3293511)) (node (node (lf 15369281669) (lf 123158724870216) (lf 15369281669) (lf 15369281669)) (node (lf 8043744303020015894674) (lf 1026937269984591948) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1974385) (lf 855768601528057876) (lf 1974385) (lf 1974385)) (lf 3506547))) (node (node (node (lf 13221666949) (lf 981890277923356683) (lf 13221666949) (lf 13221666949)) (node (lf 101717107859607) (lf 1035922479140929580) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610379350171) (lf 1130480481410842632) (lf 122610379350171) (lf 122610379350171)) (node (lf 2105595) (lf 1071971067906097184) (lf 2105595) (lf 2105595))) (node (node (lf 1243008891726479364) (lf 9150359765465805717532) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 97926681115941660810297348) (lf 8486529194683838267446) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709890961617) (lf 104465416757296) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522845) (lf 999910180702109770) (lf 3522845) (lf 3522845))) (node (node (lf 15944730714125) (lf 117659287601196) (lf 15944730714125) (lf 15944730714125)) (node (lf 44535388872717) (lf 9150593972437638709312) (lf 44535388872717) (lf 44535388872717)) (node (lf 61030211084363) (lf 7231790286609372577804) (lf 61030211084363) (lf 61030211084363)) (lf 3490133)) (node (node (lf 1417261) (lf 119860995244116) (lf 1417261) (lf 1417261)) (node (lf 1761367) (lf 1035953265466703948) (lf 1761367) (lf 1761367)) (node (lf 1153054011731837136) (lf 828753600967917590) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3539325))) (node (node (node (lf 352267) (lf 119852807847947) (lf 352267) (lf 352267)) (node (lf 16711622839) (lf 8486529189186280128556) (lf 16711622839) (lf 16711622839)) (node (lf 6241869853) (lf 137998641659924) (lf 6241869853) (lf 6241869853)) (node (lf 17248821441) (lf 8781559997477323096102) (lf 17248821441) (lf 17248821441))) (node (node (lf 117108525670533) (lf 900805692481929244) (lf 117108525670533) (lf 117108525670533)) (node (lf 98531217785703672605851654) (lf 123151745384506) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369789603) (lf 138002669486160) (lf 15369789603) (lf 15369789603)) (lf 3260715)) (node (node (lf 6375612447) (lf 125356540198966) (lf 6375612447) (lf 6375612447)) (node (lf 7449862223) (lf 1117002666804346952) (lf 7449862223) (lf 7449862223)) (node (lf 9224435015574619766954) (lf 855768600991186956) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3318163)) (node (node (lf 1062946280693907596) (lf 126458467762266) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9076798002144061571222) (lf 8265123246295321624660) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13651122103079349665842) (lf 936853186164686870) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 1053928081825431563)))) (node (node (node (node (lf 286739) (lf 94561892663307) (lf 286739) (lf 286739)) (node (lf 16174817457) (lf 7084369473998944649260) (lf 16174817457) (lf 16174817457)) (node (lf 14564384981) (lf 8634103164865969160278) (lf 14564384981) (lf 14564384981)) (node (lf 974951) (lf 104465953931290) (lf 974951) (lf 974951))) (node (node (lf 9961593097067841011718) (lf 1053965465221333003) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 35738221944865) (lf 900819986133090358) (lf 35738221944865) (lf 35738221944865)) (node (lf 6510338079) (lf 936833392740794394) (lf 6510338079) (lf 6510338079)) (node (lf 3178765) (lf 8781560002974881234992) (lf 3178765) (lf 3178765))) (node (node (lf 14564139159) (lf 8486457122796149047324) (lf 14564139159) (lf 14564139159)) (node (lf 4899512329) (lf 900825483691229248) (lf 4899512329) (lf 4899512329)) (node (lf 1892455) (lf 8781397851398063046664) (lf 1892455) (lf 1892455)) (lf 3408193)) (node (node (lf 15235063971) (lf 117660629778496) (lf 15235063971) (lf 15235063971)) (node (lf 5704933395) (lf 9150593976835685220424) (lf 5704933395) (lf 5704933395)) (node (lf 62129856929895) (lf 936853185493598220) (lf 62129856929895) (lf 62129856929895)) (lf 3539307))) (node (node (node (lf 4630618117) (lf 1080963973643681803) (lf 4630618117) (lf 4630618117)) (node (lf 12349489300) (lf 900814488574951468) (lf 12349489300) (lf 12349489300)) (node (lf 16711885001) (lf 8855464099248444571744) (lf 16711885001) (lf 16711885001)) (node (lf 141303956299961) (lf 1071953475719790624) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1812127763) (lf 126454307012636) (lf 1812127763) (lf 1812127763)) (node (lf 15235326147) (lf 8412670160794827784246) (lf 15235326147) (lf 15235326147)) (node (lf 53332689952801) (lf 138001058676774) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227927) (lf 972891881070067792) (lf 3227927) (lf 3227927))) (node (node (lf 85232590831888008332066826) (lf 8634103132980131954716) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 99739700883462732043010058) (lf 8265096213702441074752) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121098343) (lf 972852292208869384) (lf 8121098343) (lf 8121098343)) (lf 3375437)) (node (node (lf 1324114368157466630) (lf 131954818023496) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 102762974726248130400632900) (lf 1117009263874179148) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584211025) (lf 104465953882132) (lf 7584211025) (lf 7584211025)) (lf 3424633))) (node (node (node (lf 319495) (lf 1080969471201902603) (lf 319495) (lf 319495)) (node (lf 135802505322647) (lf 7896161321232462676012) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245066907) (lf 1130500272620437512) (lf 122610245066907) (lf 122610245066907)) (node (lf 2105565) (lf 8781442903887011250214) (lf 2105565) (lf 2105565))) (node (node (lf 1220755) (lf 864776894657544220) (lf 1220755) (lf 1220755)) (node (lf 125908377215173) (lf 900825483422728250) (lf 125908377215173) (lf 125908377215173)) (node (lf 1153045214564942040) (lf 1130525564072607792) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3277089) (lf 1071975471321563224) (lf 3277089) (lf 3277089))) (node (node (lf 85837127663781805736280084) (lf 126455380754476) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 100344827939109294114947084) (lf 8634112159970596012096) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 61030076604459) (lf 7969660049559096819724) (lf 61030076604459) (lf 61030076604459)) (lf 3178841)) (node (node (lf 24741897609229) (lf 128657088397396) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232641470487) (lf 1053968763756265548) (lf 52232641470487) (lf 52232641470487)) (node (lf 1153054011731607728) (lf 855780696290361366) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3441023))) (node (node (node (lf 42334217805837) (lf 131948912148491) (lf 42334217805837) (lf 42334217805837)) (node (lf 16711688377) (lf 8634112148975479734316) (lf 16711688377) (lf 16711688377)) (node (lf 6241820749) (lf 1130522263658627092) (lf 6241820749) (lf 6241820749)) (node (lf 3195139) (lf 936849888971980842) (lf 3195139) (lf 3195139))) (node (node (lf 47832446984211) (lf 8265042150715703230492) (lf 47832446984211) (lf 47832446984211)) (node (lf 1646665) (lf 136347495530554) (lf 1646665) (lf 1646665)) (node (lf 15772442819) (lf 138002265882694) (lf 15772442819) (lf 15772442819)) (lf 3457325)) (node (node (lf 35736342749213) (lf 136351656640566) (lf 35736342749213) (lf 35736342749213)) (node (lf 62127843418185) (lf 8412670170690432434248) (lf 62127843418185) (lf 62127843418185)) (node (lf 7315742821) (lf 828753600296828940) (lf 7315742821) (lf 7315742821)) (lf 3440993)) (node (node (lf 1450151) (lf 125359358771296) (lf 1450151) (lf 1450151)) (node (lf 1777753) (lf 8855446078252865290324) (lf 1777753) (lf 1777753)) (node (lf 2023603) (lf 8191237156723686408214) (lf 2023603) (lf 2023603)) (lf 622603)))) (node (node (node (node (lf 1204357) (lf 963864884028997643) (lf 1204357) (lf 1204357)) (node (lf 3959873587) (lf 864785690750566444) (lf 3959873587) (lf 3959873587)) (node (lf 136903762043081) (lf 9150666042126304673878) (lf 136903762043081) (lf 136903762043081)) (node (lf 7986667575) (lf 909831588668850202) (lf 7986667575) (lf 7986667575))) (node (node (lf 5435957261) (lf 1080992560946429963) (lf 5435957261) (lf 5435957261)) (node (lf 1441187618913386528) (lf 8265042165009354391606) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 105784551419033653416149022) (lf 137999849668640) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162383) (lf 12752191558) (lf 3162383) (lf 3162383))) (node (node (lf 14564139145) (lf 8265105201110486532124) (lf 14564139145) (lf 14564139145)) (node (lf 5973286921) (lf 8265042170506912530496) (lf 5973286921) (lf 5973286921)) (node (lf 6912794663) (lf 936849886690279432) (lf 6912794663) (lf 6912794663)) (lf 3547567)) (node (node (lf 1351717) (lf 126456722931776) (lf 1351717) (lf 1351717)) (node (lf 14698586323) (lf 8634112164368642523208) (lf 14698586323) (lf 14698586323)) (node (lf 7449960527) (lf 1071933684510670860) (lf 7449960527) (lf 7449960527)) (lf 3309935))) (node (node (node (lf 9463472261) (lf 116553870163979) (lf 9463472261) (lf 9463472261)) (node (lf 1499191) (lf 8412616112101741101100) (lf 1499191) (lf 1499191)) (node (lf 52232909840411) (lf 8855491123045232099428) (lf 52232909840411) (lf 52232909840411)) (node (lf 1153058410315055288) (lf 118759604551712) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14161191059) (lf 774704901707366428) (lf 14161191059) (lf 14161191059)) (node (lf 1613893) (lf 8265105215404137693238) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517664) (lf 1130517866820010022) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3162395) (lf 1071978769453793374) (lf 3162395) (lf 3162395))) (node (node (lf 119857237680274) (lf 8855473069064303984668) (lf 119857237680274) (lf 119857237680274)) (node (lf 14631395522) (lf 8265105220901695832128) (lf 14631395522) (lf 14631395522)) (node (lf 7584129097) (lf 5682263784414951669772) (lf 7584129097) (lf 7584129097)) (lf 3178833)) (node (node (lf 126456052375714) (lf 14630469708) (lf 126456052375714) (lf 126456052375714)) (node (lf 121510599237829) (lf 1026940568519524428) (lf 121510599237829) (lf 121510599237829)) (node (lf 7584194609) (lf 855768601662275606) (lf 7584194609) (lf 7584194609)) (lf 3187075))) (node (node (node (lf 9740205138888510980100) (lf 1008916274136809483) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 9076626847213796245654) (lf 9150548925446248644652) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956933029675162) (lf 1130522262853320712) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 25636552814) (lf 909828290939273254) (lf 25636552814) (lf 25636552814))) (node (node (lf 14295408787) (lf 1080949679992553500) (lf 14295408787) (lf 14295408787)) (node (lf 1026937276696404162) (lf 109956263641146) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1859683) (lf 138002266783818) (lf 1859683) (lf 1859683)) (node (lf 3211559) (lf 1071967769371164742) (lf 3211559) (lf 3211559))) (node (node (lf 121506572230797) (lf 12214288438) (lf 121506572230797) (lf 121506572230797)) (node (lf 5436465223) (lf 9150666030031676768320) (lf 5436465223) (lf 5436465223)) (node (lf 13355929156955920744490) (lf 6272568601973985820684) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3391835)) (node (node (lf 97318390292621) (lf 123159664394326) (lf 97318390292621) (lf 97318390292621)) (node (lf 65426780905495) (lf 1117024657037197388) (lf 65426780905495) (lf 65426780905495)) (node (lf 958547) (lf 8191147084731138834454) (lf 958547) (lf 958547)) (lf 10469212171))) (node (node (node (lf 95118293049477) (lf 1080980466318344199) (lf 95118293049477) (lf 95118293049477)) (node (lf 1414163272302936090) (lf 9150666019036560490540) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 14832853205) (lf 138001461198870) (lf 14832853205) (lf 14832853205)) (node (lf 3293443) (lf 1071961176328224810) (lf 3293443) (lf 3293443))) (node (node (lf 10256777044239291965446) (lf 9150485866255372320796) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 40136939708425) (lf 1008923970718318650) (lf 40136939708425) (lf 40136939708425)) (node (lf 6778806341) (lf 1130522267282505802) (lf 6778806341) (lf 6778806341)) (lf 3359031)) (node (node (lf 10625612834976808796176) (lf 14227767354) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 101553901283135817486237712) (lf 8265105225299742343240) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7584194637) (lf 855777397084340236) (lf 7584194637) (lf 7584194637)) (lf 3424613)) (node (node (lf 1564843) (lf 136354475212896) (lf 1564843) (lf 1564843)) (node (lf 53332287348809) (lf 8855491114249139077204) (lf 53332287348809) (lf 53332287348809)) (node (lf 1859795) (lf 828753601236353050) (lf 1859795) (lf 1859795)) (lf 15033171975)))) (node (node (node (node (lf 1597587) (lf 1053936877918584843) (lf 1597587) (lf 1597587)) (node (lf 1466531) (lf 1116987273641410604) (lf 1466531) (lf 1466531)) (node (lf 136904298930389) (lf 8486529214475047567450) (lf 136904298930389) (lf 136904298930389)) (node (lf 16577781975) (lf 8781650062872800903194) (lf 16577781975) (lf 16577781975))) (node (node (lf 3288604689) (lf 105563585773596) (lf 3288604689) (lf 3288604689)) (node (lf 140750441922736) (lf 8855337975369133785142) (lf 140750441922736) (lf 140750441922736)) (node (lf 15034212570) (lf 16844898336) (lf 15034212570) (lf 15034212570)) (node (lf 3293455) (lf 122058542874718) (lf 3293455) (lf 3293455))) (node (node (lf 972878684649324680) (lf 8265123215508996046876) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 119311039013001) (lf 954868679756578880) (lf 119311039013001) (lf 119311039013001)) (node (lf 1108016365720846502) (lf 104462732017672) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3162439)) (node (node (lf 15369281699) (lf 13422395464) (lf 15369281699) (lf 15369281699)) (node (lf 14430134467) (lf 9150666034429723279432) (lf 14430134467) (lf 14430134467)) (node (lf 16175194347) (lf 855766402504769556) (lf 16175194347) (lf 16175194347)) (lf 3482023))) (node (node (node (lf 10000375941) (lf 131948912001035) (lf 10000375941) (lf 10000375941)) (node (lf 11437512780695877238806) (lf 954857684640301100) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12765570287955624935450) (lf 9150639029324633423974) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 2056411) (lf 111063425695776) (lf 2056411) (lf 2056411))) (node (node (lf 12013756563) (lf 7822194192156302082076) (lf 12013756563) (lf 12013756563)) (node (lf 55531042086981) (lf 8412697182392592056374) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025212113) (lf 138001461362730) (lf 123710025212113) (lf 123710025212113)) (node (lf 3375389) (lf 118760007204934) (lf 3375389) (lf 3375389))) (node (node (lf 1286173) (lf 105564659515436) (lf 1286173) (lf 1286173)) (node (lf 128657491845314) (lf 8412697187890150195264) (lf 128657491845314) (lf 128657491845314)) (node (lf 1621357445350457416) (lf 6272559594774731063308) (lf 1621357445350457416) (lf 1621357445350457416)) (lf 3342673)) (node (node (lf 15772000427) (lf 15704342604) (lf 15772000427) (lf 15772000427)) (node (lf 990910679573217428) (lf 1035951066443415628) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 132507192107185) (lf 104463671230486) (lf 132507192107185) (lf 132507192107185)) (lf 3416479))) (node (node (node (lf 13490004101) (lf 1117002666804314123) (lf 13490004101) (lf 13490004101)) (node (lf 1515703) (lf 8412724198492798189612) (lf 1515703) (lf 1515703)) (node (lf 1810525) (lf 792710508083281932) (lf 1810525) (lf 1810525)) (node (lf 17249018081) (lf 1071957877524906022) (lf 17249018081) (lf 17249018081))) (node (node (lf 1220741) (lf 7896071240443822080028) (lf 1220741) (lf 1220741)) (node (lf 1026937276696404100) (lf 1026930672914726970) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7181492323) (lf 138001864179780) (lf 7181492323) (lf 7181492323)) (node (lf 3326247) (lf 8781623070961850581072) (lf 3326247) (lf 3326247))) (node (node (lf 120956816408716) (lf 116560447045686) (lf 120956816408716) (lf 120956816408716)) (node (lf 6375989323) (lf 1008916274136842312) (lf 6375989323) (lf 6375989323)) (node (lf 129207851638955) (lf 8781325796003048243212) (lf 129207851638955) (lf 129207851638955)) (lf 3539291)) (node (node (lf 130304007577741) (lf 131955757547606) (lf 130304007577741) (lf 130304007577741)) (node (lf 122610110881943) (lf 8486466160781729382484) (lf 122610110881943) (lf 122610110881943)) (node (lf 974899) (lf 1071957876451164182) (lf 974899) (lf 974899)) (lf 963856087935844363))) (node (node (node (lf 11544002701) (lf 1026938369496236043) (lf 11544002701) (lf 11544002701)) (node (lf 4094124077) (lf 1080963973643714614) (lf 4094124077) (lf 4094124077)) (node (lf 14832803997) (lf 1130496975293464602) (lf 14832803997) (lf 14832803997)) (node (lf 3482023) (lf 936849889374634032) (lf 3482023) (lf 3482023))) (node (node (lf 14429905047) (lf 1026906483658948636) (lf 14429905047) (lf 14429905047)) (node (lf 5973286983) (lf 1080987063388209210) (lf 5973286983) (lf 5973286983)) (node (lf 107598678076771388835266596) (lf 1130534363252768862) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3359035)) (node (node (lf 2617548835) (lf 15301640250) (lf 2617548835) (lf 2617548835)) (node (lf 15034097864) (lf 9150548940839411433544) (lf 15034097864) (lf 15034097864)) (node (lf 7315497005) (lf 8781442889593360089100) (lf 7315497005) (lf 7315497005)) (lf 3228009)) (node (node (lf 1958079) (lf 136354743648356) (lf 1958079) (lf 1958079)) (node (lf 66526963769429) (lf 8412697199984778100822) (lf 66526963769429) (lf 66526963769429)) (node (lf 991349) (lf 765696603746287642) (lf 991349) (lf 991349)) (lf 15435874315))))))
set_option maxRecDepth 524288 in
private def p30402 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5b47b682751fc31f34380c7bf0e013f6635786cc8dcf1e543734fad8c7e128a7cfc73f0e161a527cac1dd00f13e263d787108cef1d9c33b4f738c8a1eb43df87bc9e73005c01b81610275320e79c84b698f709a41164c778f9a1d5e3df875698cb1abc37246ff98ea1bfc3e58f728f5f1ec43d7469f8d3e023a400cc851f0231da3a1c74d0ee61f4a1eac7bf0e8503e607c866d07a916b606d822e87ab17d41178c65190503e631e864701f208041ea899904d20a721eacc851f0218f44c185f50bd209f42d68c7512d60f5412a45ad8c7a260c13e868281f332746428c450c7a260c31f89e90c8e0a7c6648999051e334c07c81c7192632fc0e683d50dfe1f2c3dd8f8881f33324669828f013e32147c08c7702ca18fc31e89e9100619244a8880103ce31ec63580a707aa1c242d687170faa03e21eac63d130631d412f896a81f3195c32d861307aa124c07c48018c7a260c0dc82770b5a07e467645ad8e121c5c3ea875f0dfe1f2c3dd863f0c7a27a42d6836706c219642ee84428b5b18f462289830c7e27a440188011ef616b47c4cf8908ca26fa341c2910d061bfa7c9c6110912196264ccce506c233b2649c63d038a007437e4c8d861e00ac02c4c7b8c7e02d40aa813a98eb085c13a47c98f961f247b646a58d4a1ee43434c718be217a40ff8cdd03f6147c7d64c6f98fe153c6464c67825612546494c65816a1bf2624cca302ca31ea371cc9902c6059463f8f8118e91b860de808f1f3e1b8a339c7b70dc119b612f8f92835b013c047869b0ce61b6434b866d0de23ef40d6823705160a342c98208848b1ea436c417b848a0a2c14681f702f6042c7ec417b9f023ecc6248c991f0231fc0858107021e3134634817b1faa312e36686898f521a22624cf811896042c0838c491fc231947ca8fd49897042c083810f1fc219b434286c902f6312c7ea8c6682f718fc0bb817b02821294637849f095a31c27f0c04f0d2e1b5404785991f793f560278fd481f301340478fb901f13f7e051808e9fbb1f2c37f4fdb8a2630f27ecc09f0136312a7ebc5b10a2a30f27eac02700a933be65a851b19dd1a463dc86909ef73dec1034f038bce191478187a09fa73f3c32c4fd18bfe3db47e7c6451e061f2203cc04100f11b5e033804f03063ef40de86d70f721b8a7dbcfb70db13f360278fbc8d1f058c0a1808f00e61a5c3db868e9f9718f42c88b089f93192c082815c94e316445384fb586c20d94677467b8e52023c33d86a08cf31b5436e866d0cf21a143938fb49f8f1a6c0474fc5811e1a5c34d866d0ce61a143918fb59f6a01627e1c08f05ce1a6c7e0c7a90e453efe36e87670e4d3ef60c181ae9f7718fc31e833a96a7281c0dd89848d5f1ea43574b518c7a2d4c2ca8b509f731abc7dbc7a90d351bd633c86f49f6b001c1734fb380ca019c63f4fb18f6e1aaa338c04d0ce13ebe539859314dd3eb631e89510b2a253a7d5cfa10d913ea60b480f29f4f07ec12b4fa58f6e1b5235cc7b90d713e8e32481f703cd3e863db871e9f3f1ee434c4f9d8cda3e6e36481789f3318fc09c46db83e20a82338c0af011e1a5c34c869b0cda19c433986c90d721abc0bc812f090a03d2358c6b10f2a1b6a7cbc6ab1f2b1edc3424f9384d20a2a7c8c177018e3e3e3658f8d8f721a9266ecf8d04d233727c6c28b04be33727c5c6790db93e2613e86449f0f1f347c2c7bf0f0d3e0e36e808f0cf21a7a7c0c63f1ef93dfe34986730d4e031a0d6c18303593df605c813c9ef7023c37887b70d2d3de61b18cf28f3b098431a467f8cfe1e727bbc03d1e191bf631f813c8d031a0437e4f75881a18da7b9c70d05253dc607f82569edf04a40a74f6d8c0e196279fcf3f0dfd3dae30a82e107b13da610e822e9ecf187413086369ecb187433082650c6d3d8e32e86329ec303fc1f44f5f9e4a008a341c6830e193d760c58f5b808206a27acc6130cb13d5e1ca8f469eab0a4c11e8f538e1a1bde3e586f69ea309b41174f4f896a3d363a187bf0ed93d2e06e815c9e930e542078f4788fe03741df4f4584d2038c117462b8bfe18aa7a1c61b0836198413586368f4b1e942f347458f621d127a0c75d0ee61c1a3aac7cb0ea93cfe3e587aa8cfb19f437d823c8e931f2c3a44f3d883e197c319479b8f921f2c3cd4f3b896a3ce63d787b10edd3cde282865107793cd6309823a9e67180c1f98389075d3cbe00b801f05b134ce7978d3305f634ba798c65f0c753cbe18882ff1a593cb610386d50f6e1bc2795c7251e531e543584f278c8a1ddc3d887c09e4b06340c785fc9e47171c0f985d09e4317ac2fb83e69e3f198431d4f1d8c3218e278dc2ad055e08a42fe4f19885218ea78bc71f1e2b1edc39b4f13819e3c460cd802287d70fac2f683e4898b131425f86529e1f0aac19b4f0d86360182785c64505221ef43df870e9e13069c0cf80229e0f119419685711e0b10ec32287551e071f2c3dd47758f7e1dd2780c6450dde1e7c3e14eff88ca0cb42204efd88c210f277dc6571df31eac77bc7cb0f913bd632f82671de710b431b4ef18bee17b42918bef83fa14725f1cbe317de0fd46044be387f20ffc5f14eef8bfe18343154eed87320e6c0114eeb9dd615cc5034eeb8346254a774c2171dcf09f41394ee59dca0fe41fd8b169dcb2c4c2018b369dc72cec5a383f716393b861b783731789) (ReplayFast.packedGroup 6 0x16466e83650a3607dc7d941ad86c207ec1b081ad03e231a20d6c1ad06c204ac07c8a5d0b2e337252ec1ff06c106b61b081f7035a019c0348cc0835b04ac07c86fd06c21cb40fb81ff193e3374025808f0d2e1edc3428c670a9e06b465a472d86c207dc0ff872c8dfb07c41b0c12b0c7e18f4642813d003e297409580f906c232c40fa8cbf0a9e07f467646ab86ba33821b0c12b10020d840b28c9c86c30d840958801190a18fc09e80b518d631a47ea86850f6e1aac34b8069014a012c04780f506be0f1c2518cea8dab16cc1bb40598256012c0fc8ccf003e0aac37e8c871902322463e8c7f00560bdc04d80590d0a1edc36a8c96993f333465e854f19a1326e1bd85d098d3026404d8c9a98cf18fc09e80b518d23f546544c27865a26921b0c12b01f218fc31e81f3190a33b409e801f06c2153c52ec33f19c91cb60958c6e8d333e84342412b8256026404d8a5d193519b66588ced0c7e17c42f4863d0a4e338428d8c26825719b40ff8ce1025618fc31e835d1fed19b6633812b8cda1a640fd8cdd025618fc2f885e90c7a27a42ca8ca48d3307fc336cce10cda327c65980650096023c34c87b90e5a04ac31f863d19da0cc47fb466da00e19b264fc1fd0cdb338465980650096327c047869b0f521b643368cb119da146c7de466d8bd2327c2f88527196619b40958065009618fc31e8cb1197e33b428d8c271f0605f42c881c5038e3dea64fccb3193e3382659c1631939327e64f80650096023c658869b0f521b640258c978a2e3ef2336ca5d192e19b46624ca58a4e279a64fc1f9197d325e52e8cc898571ca41724c298c7e18f46158595185129760f78a5c86630aa41984a5d83e2297257dcfb7011d297609581f319c233b4658863f0be217a431e851b0a4e309c57d859103da30a465f820d03762972633c63f0c7a0cec6794b0b8e421c8e3dc872c86c307b465f433580962c2a095c12b02f7026404d8c9d03e2326a095cc67066a04ac31f8361093e128c64b8723194a33c426085e90be632cc64f8ccb07d2058c0bd8cd4994b07c43914c978e4607fc6764335866a319e0fd8722866b04ac19a8ced0e4607c41b486470c9217342f885e90c7a330c66547238256338238fc08f1f7203d219ac12b03fe3382095c3610c7e128c1e3849f00ca012c19a812b03fa33b40fd8365194a32741808163161904ae19a836100ca012c2f885e90e3e33b4293836518ce1c8c3d4869b011e058c0958c970a36260238fc71f06ba18fc31e900e8e3f0cd41b0863f093e1c7c18081ff194b339c2608ce88e3f0d8431f84a3078e0194025871f161b023c34b869b0f6e1ea434287231617402c172471f82c607fc64e4335961618fc1b0849f094a128c1e3806500960d5c17e833503fa33b40fd8cc90b660de439d873f0f521c2c39186a105d6023c0958b0c866b0bf41ab8b0b0c7e0d8424f84a509460f1c032804b0e3e33b465b812b011e329419a4cb78bd217c42938cbb19e91c7e17e8357009607fc0fc8cbf1962060c38f82e505460aa46678ce48e3f18f438f87270f6e1d9c39b86dd06f206bc2d3850f0b492c2e0f7836100ca012c0f98ced06ca2c2c63387230f521a6c047816303e23272633c3650c7e128c1e3849f0096319c15182a9199e33bc65b82ea999f18fc31e833e98cf0d9431f84a3078e127c02582e505da0c0428d8c66961707cc67683650c7e0d8425183c700ca012c17e8b0b066a333c28d808f02c6325a667c04b06c218fc25183c7093e12940f98ced05fa2c2c19a83650bd217c42938065199e33d61b28fcb05d63c5c1bc433586ca18fc31e869b0f521c8c17282eb05460cd46774b0b85fa07cc67683650bd217c4293863f06c2127c25284a3078e019402582a905ca1c7c39187b70f521cdc34d83791616333e095808e9617169c2c98b0a998716cc2938cab940616545034ca58d361ea439186970f6e1cdc17e804b0c7e0aa480982e50a360f1c655849d0b66329265dc51b161a32aa585cfcb161532e61848374996f0c0417e8cf7098233d2652c4a506f11e1e3c387bf19471f3432a4c679972130465b43619f760d82586c6470c9218f41b485b30b9a1654586436199460d8404c8ca486c340346518cff19f20d8467581f71986153c63381fb1975319e8068ca319fe07dc6618065024a18f40f88ccf035a319c4c14ca39f76328a7bcc4f3035133ee0128074994710dc8068f7902d6019467d9011198233940fd81f119464052808c4372021328e04c8ca2a02b32d40d68ccca02307dc672500da0224032809c35500960aa417e82e6a02318fc31e8437201f07fc7fb500d83fe33aa805c00700ad4026350808ea00f07d465f5005809603d2637c0f918de3252198c54f066133b666e8cec9e2b12bc78a4fc58d121cea7dac04b1f8933ce7da8cf306ba33ea801c697011d329e7bd8cbf0392329a7d9cfb318fe060c7c1cf83035d1e8e3df87a30bcd3ffe0258ffea003026402ec04b00b93ffe01480549ffb019c0348fbb19813fee12f8254991b012c6464ff9895e0de27bcc3671ef13ede7db81b09fef0cec6724ff58d5e1aea374c7670dd11ca638587289fe71a640474f15811e0de478a86969fe307cc2e34fef804e012c04c814100ae3fb635280c69fd7012c048807100ae3fa634486929fcf11841c8848508793f9613e82909fc7)) (q (ReplayFast.packedGroup 6 0x3b8e7f387598eb233fe3d7862a99f7136c2ab4cf98cce194a67bc21704f533d61c5844099e7013c3938fc11f163f1c00581ae99e3010c03d4cef82da373a676c14900e133ae274856099d311f40b04ce785ce339634c805699bf02e409a428f8b5e0a3a66ec447097e127a269c42b099b134c32784cc992f01c464b817899af02fc09a4cd5873a11d424c845499a706a410f822e98df160c6374cd1826a04e40608454999b194426746a189e21a82665c47f0ca5332615782d883bf077c03e4cc5871610ea661c21d04593306332829c997f0d643b94cbd804a0c241a38cbb80ae32e67f48072996f00fc03e4cb589c61412659c03700f532a60208ca8996300fc03d4ca983ba01f2653c4b306e9329615282e4993f1c2c36f4c9d8166040a64cc04905b1325e34886ca990f11bc3224c85835e004c1734c81849e092c2fe4c738a2a16c42cd4c6f89c6159a635c313096601746258178989331240634c69868e01ca633c4b302f1315e0f0865298ab3f743d04c5380420b6a628cf250351313e25683cb02f23f6407a4c4d8a2a16c479681ae98933ec43514c478ee63e6a0ccc4fd033131161d680c8985703d47fa812e84e309c47814c298b0a07925efc7150c892d462ba879096131cdc1ba4afb808201f252ecf2709fd24d63a685e690031a8c06347cb9efe01c23e3c68900b91f16322871505250abe15782ad0bf91f0e32e863a84b31eec3b884b484a309442f782588f833efc173467182d619c23dfc04f1f051ef60278afa8d1f024c34747b982d23f8a33cc0510cf11ede06f8f128f63027465c47a986b23fe2198c06906611e9e0548fee8f4b018c7f5479f9dca3b8a079c16501e51e660b290048f2f018c67d40558096015202dc04b00b5015e025805689ff180427f412d80ca04b203ac06300e906f603381bc825f0194097413180ca04c2174c05105d10b9e02882e680e3018c03842e580a20b92176c05105d90bae02882ea835f013c0d741b1809e06c207ac04d01e903de02680f6865f01a4197407380c601ca1dac60307690ece30183b28763180c1d843af8c060eba3cac7b10f491d2e3d8874a8df71ec437d47778f621dda3c8c7bf0f4d1cc63df87308ddb1efc37646c18f7e1b023bfc7a90efd1d463d487508da71ea436946a78f521a9a3b9c7b7200519ae3db866a8e571edc3c847178f6e1caa38ac7170e291c2638b87088d8f1c5c36347718ee61dc23aec7730eb91d363b9874c8e8f1dcc3a347358ee61cd2362c7730d891e2e3cf878a8e671e7c39947798f3e1de233ac7cb0ce91e163e587848e171c2c3cc47838e161e0a3b4c70b0ed11cfe385873e8e3b1c2c38e47678ece1e5a3c0c7670f011d963ca87648ea71e543a946cf8f2a1b3a337c7b90cdd1c663dc87188c8b1f1c32247bb8f8a19123d3c7bd0c891e863dd86448e5b1f0c32246fd8f8219122f3c7a70bcd19d63d085e6802b19d400a466f8cde0052335c66b00291bbe057804d1f511b9e30d8f748ac718f42b144578c7e115a2b3c63d0acd116631f845888b718fc22d44558c7e11522b2c63d0ac915a631e85688ac318f42b0445d8c7e117202cc05918ad1b8e02c8c548dbb016462746bd80b2313235bc059188d1aae36681768d4313bc01146978f3e1bba33bc09b1fa919b630d86328a9716140f345478dce1af21b0c7b70d6d023e0478cd2830b005433b86dc811f01641b08c53022e33a40c28125100232742a58cc9013e3394034805918a6151c0b2804d1f3204fc3368ce700c23c34177869719be338404782a7079a30ac350469783fa33ca1b0c54b030a3e0409280591002314c6728cc90a8e044408b8f990c9617cc1df8ce9193a31ac658805918a605941b085f10bd204fc3368ce71e1a337c670852307d20eb428b83cd17bd19b604f80690cda12cc7ce869681e7029c079469b803e0b722cbc05918a1152e0c28ce503da049407c8cbf0a9e07cc67645478072192c31f8f3886c301340278c72830b06140fa836119ca32fc0fe8ced0a9e33b466485f10bd2191c324863d0b92147467085b11fb510e607d80c2886b06240d4436183de0612147c5130b3506b617d8fc2830b32140d68ce50c8e0a7c64e8361193233b4664809f02c632c40278c4500ca17c42f486470c9218f42e4851f0b2e16c428a8fd7087210d45a88f8315f6152c2a3828f030a184c781459799da33242f885e90c8e19242e4851f0b6230a21b0ccc9193a32c437e83610b2e1aac0fc8cbf013e058c0278065011e1a6c37145978c7e165c24f46e3813e013c02c8c53194e1b6601d80608d371a6c3d486d90dc50d86325863f0c8e0d8237ecc9d02c60194675835f03f2332404f804f011e1a6c3d486d9197e3ef428b8ce08dc7013c31e85a70b4a143c7de46a985de0de22cbc5f10bd218f41bd85968d3b1a74047466d86aa3f7a2cbc5230b490d8624f84a3082a13520d6c1ed197e07cc63785e9035a01642f98c5319ca33b42a7866d086e33ac669811707d23eb20d6c1f318de05ec0d6810b19ad06b62f481f30be232fc0bd85270c7a32c46708ced0a36153c3368b0902523f2449a417b98a601667dd836103ee1cb47c0836114ba016466e412b8f2a1aa202cc059025603e4371854f189101661b0817b03f606b431f863d00b20cfe09e801f067d01660d686fd06c204ac0258c7d1912) (ReplayFast.packedGroup 6 0xd0419751658182114c09e51638cba09b431a516188fa457e331912ea2bb146c0d7515b81ea1ab47c680caa2b3118c1c583aea2af195477c862aa0ef41dc25d51558b3a14828a9c451026d454626084a0a29f059404f871ea29b0f541d7514b874e17f28a4c4c9098e194a8a3c16d07a603d28a2c0c5023d450e787902705b145061028283052d3b4618783151da144fe1d482d8a27b0ea40644d29829234a2696c067030619ba694c09300e5349e1a28072860f34a469383071a5944ee0318095201134a617d8d28a27306ec7744ea38bf617bc1f64d15a27234541868ea2a2730c041798d12a26f182c315513585fe0c2c6934ed3861e0c5c769513383061efa898c1b91dd144be2c486529db30c5418b8ed8a25b0f541da512b8e4a3f047948fc7001203d2694c2f51a5144a627085068d1f17dc2f583e88a4b019434745218a4a17ac290512785ee3a92892c3151a29448e3038654a2430f1c250511f88a2127a88ec40f05b1446e154832ea23311dc32951178b020ce288ad10b1a293d3623484b699cf3d341da40058026001467351138b0e1412888c02b00ae0b1438c8686a21f0844150510d88c23f4a885c2fd06123a8a132c61d04ca433a76ec58b0ca539ae1c483ae9ccb3b7473285131cd53b7628b85151db944267ac91078522441638a87d4a20711e432951018b16068c816822ca1ff162c28650fd89c2148a7b5c615126a3daa19ac68b0e4a0bf419a50fb8aba157c28e46798cf206ba87cc47902c143de15282f305c9246648c83f9124d43d60bf81ae889f113c09e50f3856617f22e7c04705b60b741dc83288b97172c32685cea16742cc2cd50f185660ce2877c78b0eb543b60928274a1d7188c2fe50e987320b6a873c25f1ed11e1e3c38550875717841d584fea0b711a482d50e1850e438265bc65102be32dc0ae50e589c214123bdc7350ef540be2838505009240ba871c4e3037e158a870c57f00de437e396873306a5437611080d7046510ee23084870875436e2c784df0aa1436616582d300451a6e00b869aa1af108481350d580860202869cd0b1ca60bdc72a50d18c32433e3308634a19b19842138636a19717fc201846d216142f623486032179432628385f90459431e30c8634a18b17ec11750c3882642622f3c5e70e8e0eba860c46f216142fe2c38652a17b085c8464da98b1a195a6d2cda91b4a050c6a150a3a146191285dc41d077942e632881e6a16f187c1f450b588f6102480650b38ece1a7a858ccff0df93f5623485ff07fe1eec37e87471fa942be196843aa15b03b411e50ab8b12079a854c573037609e42a990a78f161c12852c1bb1f7b3ef42a950a19f9e195a846c27f211919fe396867f0b7536ae2fc82329b4f36ac6d350958c1a42826d5d0951b56051c6b5467d8cfa1f3a6d3cda71be9428e3848c74a14308f431586810f69427e3a387b31ddd4276243843c9fd30e7422d4797804a015c7f487969eab09f47aa509b865a3b127aac60d042e3d5284cc61b0c6d425e3ca87ce9fbf3f7c37e502ba0560eba6d3cda70292359a84ac14102863512849c04300f942464e589b305762682847c5730b2a1e443e69084a11b15cc0dd87a11fba09ca0c9c193032a17f2845c0670d3d4226034835f0ee5340e04a809f1a05421e06f823483af075c03e50858c1e195a3e4c7c90f55420e1418292a103136c27f507f8bfe41f677782831ee541ee14182051e15339667282e4848331dc21e42398472177c1205079804a0d0c039470b8e161baa83bc7710f7531160198c448d4b0c341d680570d4a032205fc0bf02793fd633786868e3f013438f412d82d204b47fa80f4a0eb0124011507389d641c631085fca0df0d9428982e6841316cc104506d8172040a835c40908220b62834ceef1df21962833c38907e20ec2832c64320b5418e2168f30a0b70e2482d506189123e4c82fc4b720bb1dc43e9505b87e23e4c1d890598e8a1f3a82bc42d08fa133a82ac26d0b59414e330826b0c75414623d8652a09f11ec67c504d88f60ef2825c61d0cba18d2824c39d08ad411e05a8134a08b164432b50438bde3d42812c57b204941061de85f70a0940fe1cb83bca07b107c813503b84fa09da81cc5810ca540de15081f1053940d632e8652a06740ac1da50318b0e174216fcff706a10b5e16b801b05bd40be15582d8a05b17e4285502b8e8e1eea814c65f0ca5409e23b8397077d3c9e2b78f26a04b0afc1a850238922110a2aac56d0aa940861cb83c2a03f068c119501d84d208d280dc1a30a0d40663118254a02f0e541e05015859e0f12809c66306f61352808c72d0f16155a807c5f70a0e141402482ad05b140361ca83bea017087411850078906115a2aac5910aa940163318652a007138c2b04ff98cce0a727fbc7850e5d3fbe1ea84890eda12d279bc2cf1e6d3fae243843e9fc71d1c3d9862a9fbf1d141d84fdb8c0e18aa7ecc6650ca53f5e3b6876f07aa3f563d783b10bba18aa7e5c3711f9315dc1a74fbf89ce13940114f1388da3c4a7dec7850f4133d62318cf49f733e241494fb7832e3ece07482329f5b08140e84fa98d2e1c127cec26905413e6e22f86529f0708442e84f818eba11027bac11502b93ce636386449e5b138c2834f1780d2018c78b4f2780d2019c67d4f1786e20d3a789c06500c63c36142817302a1))) (q (q (ReplayFast.packedGroup 6 0x49be27091eea4db04940ae526b89c214228e4c60b239149a62c39128a13b161c2864f3ba44642725d5cf3b0c55294e5d5857f0ae2294a5d5cbab0ae628fa933c01900420b6284ed09d08d611845d1509d974a11945f3507189c241c25e0c32d0eb129861c5909c948729842b88573148529865e0857f14c149964e6853313412ac630686091561498e56283fd1541498659784031621497e5568401152d49768c78118a3730e248155199a4be46648dc925ca35711a48d5525fa4c6498492f526397b62fc41fd8b6ca4c30fd42008b76a4bf2e3c1f98c0aa4bb2f941fb8b74a4b7137c2c78552a16317fc8584a878c5618343058a869f1f03247c78178a4b31e843aa8efea4af0aac19c4a49949215c42b9856d14952e161b8836d170929d653a85710ae6293253aca750afe2f5292ac48907f2478c891525388fe037421283c4a20f441c32b52518b2215442ed865697a710bc78e42b385661412539c36d21c129265248bd30afe29ca927c2ab067929262bb8579149149362c685c8829f11b40a748c5925e15f446251e1890e4782925c1ef0b91492631084ed0bf9491e24884871815491629c8988a4873d245bc4c83990618aa920c3fb180948fe23b8397077a409c155804705b548f62c390e4a477187c2fe52398ade15cc4605237a46e2414235892ca46f11cc2368bc4896310941df44a7a46612c42539235852644147ac52339dde3ee43d584a92361481e903846b08da23fa918c4731155481e5de8473124d3e1e2ca92071f0e4212917d22f08c2119c485522f97ce11b448451dba3b60f8a916c57d0f21489e2389226a4571d9c39344f789ee3c0a914c57b057e40aa913c46308d2247a912c38b2055488e231846f08d22ed2910c37b09a518ee217863aa1b711bc14190daa43f07bc290521d8912195290dc46f0e5946de88391d68e9b1dc43a687470c2246da90cc3ff11dd46de1c48489236d485e31082568cdb106c336502b8c0640aa90ac4011ddd1dee1a8877b09fd484e1b4858d0b9948461b4920f8402172a8c9c58d23ad436e15f85710c061eec37e91930e6a1ddc1a881cf21b543ce15890f2a41b1cb43c59206a41714840f785caa4130fd41ff8c04a40315bc900520789be16542a852059b52171a901c37b0b8d2f263bb90da94d329a42be857b149129a6534857f179148062b98571148947fe78081d2a3fb01bc3dd873506a123e68fd91fd11f211ac48551fd88da11cc5d251fb88de11a423888fca3f3010403d51f7922611cc5d751f582e61f128f9c20103c947c62b8856f17990eae1d583aea3df187c28e51ed864200f4194491787ea245a8f5c6111fa535fe6cc85b91afd47a629989f8a3cf04a447851e58c2212447e951e3a0ba12d28f0c48917fd33fe3038cfea3bf3d0413c51778c1645da8eec595183d476e2fb851ca3b30e7c0114cfb8ade33ea8ebc6130cad475630f83e2a3a73d0467a5185a30a17542eb855721de11028c2c7a120221d548c251d185660aac2824195832a062c28347598c0e0ffc3ac843aa39f0e8401151cd87fe10045c651cb8bee17ac1f151c987ea42c28e3c7710975471627091bea387183c2c98654a383186c20b83e2a37f186428e51bd885e0c828ddc5910b2a30ca5ecc48709122f628dcc3f908062da221dc38b087546de1d783d905e212d28dac3a10bf946ce77b8f92a3633bdc7ac51af8ade2d0a8d6c66309a146ae1ff83b48cf319e409051a997be0a523e4c7c90c55156626f85950ab13d3624483f102e63e4c82e8f4ca34f05cc7dccfb91ddd46960d2850aa347164c84251a18e023ba28cfc17320ed46761fe83ff1729466e3009192829f05cc0a7519987fa0ffc1f88b7ea32f31d48cacfe10cad464e2b784db2021460630390b0a2ef0fe4858513b87e23b32870c47321c141a63099068992f024c64b4c4f82ce313a635c09d18d50cd604e8334a15309fc854420981460822871c09902f10a3e1b2828ea1b715bc8bb4f6f85023dba811c04f227534b60278d2c9da70c0c7694c69812e31a2096c0af025933b60168cec9fd70e448114e8988c23faa677ccef1d113c5e2bb8f169937198c64d4cbd812e32f23d4c0a10f510cc61ae83308f4b00943d250bb88f642ea153c355054d34a60168d28a19b199488750818b0a438a833c56f21013cb613790cc9e3315b486d4d038136340a64ac46920cd32262c38f2c81e701340794c7f8cbe3c6263ec0651912019c63f81f518fa07e464a85f10bd24602801c5832005430e32f90c2a323036c873518f806e01828c6c46108d6219a8c5c55b03b6462603e801b0671461e28d8004a30b1784220518380420ce28c0c51b0a4e1ffa40fc371096920768c0881d0b06207a8c0c58b0b0a224a42cc429083e216415f8854a2ff102c1de517d88320faa586cb0d00020034672517b831206da8bcc4e30b06141a64ec5fb04ad19e664e8122800b001433c48df84fa0a0446f517588c645d2581c5350a5e2c0a8bbc2bf210130de8bb8c370aee15d45e44c37a2ee30dc2bd8bd2a2ef15b42b8856f179545d6238846f11f545ce23d83bea2d714dc8b551718b2616445cb516f8c42138428e4ed9936214bc4d54d339a660c0c76c516d935245ae29d89fe889f0afc15e899e818303042275169831606a28b3c39708ad3dbe2338f6e865f13b401142a7854e) (ReplayFast.packedGroup 6 0xcda9c5c4e30ac5459e23b9166a713026c02b5387a20a4c8a876c21721d90e4e053839307b5207e235881e9fcf04a47f344b188fe03742585385884a409a0bbc09902ee312c02b5383859e444a641c46907fe320a9c0c3d31cb94dde21293769feb3fd402b537f842e08ea9bec5890cca08442e4537b8f5a4de61ea8e6aa6ef0b3c81f53758b0e4d1e16790e4829f0a140a7433586ae0cd2917c581268d480623f9200a44f489c91750578cbe415a676c09319d93c5e2358f168dbb11d436e52db88f24b6a60ec58b183940fe23b903e9deb187477a53738cce40da338c0650ce144ae026912a8f83146c3e0915ca65f05949974ce5861200ac02b4003866a0bf479487990022000c672522d8c0248b282ec4b520ba19627a5c1251e9549ce2379272a6e3038c9b6536f808e0b629b6c42122e54dae21084cea6d305cc23684b6a6cf4d9c621857717a94d9e2b6857117ad34be2438f588a4f07d42934d2b9da634bc6954f3388d23cca9b2c5ed0bde030a9b1c4e5059a1412977d2ef0a1948962319224a6c317e42f58254a6bf1ae4343535d87160eca9adc483099d49863108522a4bf497c93052f585aa4bd29acc46b22ed4d5e1cb839b02793076273819d0a0d2f6e9238bdb18394d5698d8022a6a70cec047535189ce4cda9a7c39f05694d3610681ea84b3122412c530f834e4c3a9a5c21d20e54b462cf933f0b9931c696883f508022c4a36ec49920911ade36e8c710d6d4d26166839907854d1e2ce8562a68b177c32c4b298afe15cc59451b58c3e46d2644c1a719112fc69a28bf108d62eba9a2c46908de2f1296bc57f06da11ac83b4ff181b64b5c7f88160a1d718fc11290eaa68725d42378976a68311a425d52db82664b6a875c39d21d54cfe0f681f30ac54cf60f68562a67740bc8014ff19fe211f43278587262d4ce693283ff0802269a7f8c47d06fe193c2c38ff0a66f161c2834c7183ee31c40e586bc98d300bc634533583160712999c58709c640bc98453318556008a983c26925cd2bc69838add08022bc2983c3ff260d4cbe05380f4a65b068c03e532b8bea4a02994c1ff0b914c7e2a781bc999f333c047530585620cda92fd25f08064c62944d31f260a4a22993c379018e3e3439c532581fe3dc40fd9018a5e3055409152d7a5e2010496b807ca5e34bc42c3850b0bf24a2a991c27d05254c8613e8c74a63f0874875531d84fe31d296bd2d70bf2068c9454d2f85ea34ba98dc47926354b5e2c392f125ad4c6e1d281330672116a96fc33925bd4c665488a9707fe2a8298bc37f0ba14c564d889f706da270a987cf0925fa4c3a989c621044a17f2988c1a322514c3e069822ea61b009c02b530b8c06423a984c59f20054c1e2018ad8a24b0bec89253058c4646d2978d2f121254c0e28385f909ca139c119930181a6008a97fca3507fe28c297ec21f0442008a8c0c5ff23010896111822494cb28f453283fd14a94bee1ce92de844b089401152f183464bc277dc6071df5455e3039156a5f33ac42578e3a980711ac1b684ba97b712246014bd997b22f6a97bc27d0cb23f8413b52f180864bc497ac2cd01ba4bce86e8233043e008a978c0430b0e4bbe16c84e50a0d4bb60748234a5d7068c64452e992c6121c4b2500588fa40127b8c6231ee14b9e06d8234a4c709f48ca8276a4c3498c55a4b33a4c22c7459983fd168d4986930840107fe2c5a5f3c26d04692f6e5ed849117cd2c360288b0c96832d042438b46a5cb1bec3e7502988fa40a2971c0bb0bf94af630392bca5c326c44e983f313c13b6676c89aea5bf11e422a501b89c6161480d52dd86de3f2296dc3a508ad43062ff83f521814b661b98b8516b94b5e0d1850aa5ab11f467c52d385ba0c9a5f0cbe108020fd45bd4be196e60fec5f052d196220fec59652cf9dee475a966c61f0a3d4b2e836811aa59314ac29c852313554b1e29c8535135d481630387cd24092fa65f4846517594ace15f92b2a58b10ac8095159a2b21e82961c6110e861952960c591257f081488352bd8c22184c55e52bba20a195a95cc619256f197c21486328483184424883910482195295acfcf23452fae5f5846308ca2eba5f5cbeb08de2eea959c2bd16cd43be23f83be9dff43bc77f52b1a5022d0a957c3f917b945de2ff9176a55b199410782a0a4b3119492c52ab8c3e17f4197c4eb065d4aa69248022a54f0e5480683c30816012416d802103511d0e3a183daa54b179421e47c98c0e1f2267fcf9319fe1f3a771c3f91dc54a8e205900c900319ac40052a18dda1c3a94fc39f09d648ea63bc469090e298463b8f58a53b3e7c1ba529b8a5627c25e4c6011791420e1309082a5331a743b28496a52f18441c884910482196294ac46523c93d8e2178f62a0bf417c32c52938cba1e7630e879ca10703a41174bdf85062f7c8415291882e18e2947c2b709fd480606e8427077d29c62ca8a7097932f2437e4a69a40229a2946c0c507de0ec2945c0db04653bee77d862a9dc7182c7715289873e3c22943d28116894a1677b8da88cff0814141867ea50708144c8528184d216b293fc2611ed145663aa843c9fdf03940d382329e670ff47f78f329e9f0ae41b683fd1e9e456293ec42f20a5470e24491c2a4f7099c31c527985a6142293bc2030d3949d632682a099471e44651527385723cca938c58d23dd)) (q (ReplayFast.packedGroup 6 0x4e4a83ac2fd060235342608d4e993f35146a4836503fe354a62cc2af20e91f066a182471a691ef605185b906f11c2e0de870b0b351e0603391328a83059c0b28d511a6a13041ef84a0836306c43de8fa500025082245c48b05de1b62245c5b106ca146c39587930b3615141008d450a821f0415481f70916352a395c51b06ca3f0412282e700264572393cd4f0dab045c6a1448b9a8234fc6a283650daa354469c809f02ce122a36ac6d51a72058c69b86f388a20cea36ac51700ce0d9436a86f1813e34e2245c5150daa019c24546d58f7e15060c1848b83ee34fa147c1ff1a8906be64f81ae84131bc410486f10a260bec2d980a306ae014462c82070506122c17387271f821e043b3873b0a7e150414793cb0daa0de4235922d0f421f343c28f271f8e123c7b6448b8b66028c37882070506144c17d835700a2003424582eb0e4e3f043c087670e763f1c2a093cb0daa0de4247846b1fa1122e00685b301461bc410382830a260bec1ab805118b21bcc39d87931f8e1b541bc93cb08d6122c8f546f3854a351c00980070b66028c3788207038e144c17d8689048a1dfc02b81af0a7e340469e84f3007a10d469d81c903ea34fa378c2fb0de61bc47e0872b20de0a3c15182a90a8a0ce46a554838216043c68083011a9d52060858d42a8ff0774849547d88d615fc14190de9be70efc7a390469b4b37cc6d24a25944a289c1ff8a2ca033089480c547b854a41baa3cc35709660be41bc547780920b723cbc0910f2d51d61ff89eea8e70ffc4d34f9f9f3e0dda8cfc285233d51c638f912b28df0044172546d888e04e2a35c581267e167c2e4546983da159aa33c28504fa2342a32cfe512e5518e2bd8a2ea8c30a0c14288baa8bf1974791545d807a0182a2dd02f05ad11162228f0ea8b3067c8bc545788e211cc5d452598ae24962a2ac3952475514e23e92c4a8a317fc785500b84be402a860c60b2181513e1c483f5076141467778f3f1dd1404e3319050883b1074809544d859e45fa80ac47b083a4052a25c41d22e551261ca93b6a52309b494854478c7e511623a8652a8873d042204e77837639daa20c5ef0bf214722a1c0250a861f443c1868ca0f715e483d4ed186063b428d4c46d050205cc8d44d318a2e34c20d6c2a90359467e236919e9c9f393c28b8e8ca87f11d422d4e778b2a39daa1ec14302f106b60288097035950ee7e082e6a8730e7422e528f8bde08b22f0c3870bc24a3ca01452789c2149aa1bc589206950d62b884730f2150ce0f481ed03d52376597846d11b950c62368469121946962c582d5234950be03d81e8a85b15b485852bba5764c8aa15c28708da1e42a14c4cb0ca2171aa13c4110932132aa12cfa10e9d1a6634c9398a8471a4469454218d0a015202dc69900b5339604e8ce4a33b2e248ce8b6ea83f15ec86f541d8b421722a0dc61305024282a0cc585282f13a42b1524b83fa492aa0ac0b522a547ce13e8ee9052206e48f9541384fa3c2a675c32b19d506460c8822c98a70064629541185060a42988c58b2621503e2c58506a81b0e74982469d8096026c34e4f61872a188c7b051198c7e4462891c48722451d0e30887430cb1502e1c486111f2612241f88742a8130524016809300e215fc6944f8f814e05947c75407806e01f2a02cccf0556023a9fec047077948be10b8272a30f13a49174df3a30e37cc9fe540388fe0f0a8bfc39522fd50062ce8ceaa30f05249fe4fcf86ca461a3e8c09100ad174e2b685d30f16154492885d51f9d174e3e8872d0ba6195a341c6831dd1399e30184710f21398ea008e630a26399aa00c5170a2a3b5a9ffcd471a7a35241b2817f054a0bcc3e053fd9ad205046b24df3828e37ca9fdd3f913fe282c2948a04a7f34fe44fe852f13f14fe6295853514054fde11582a0a7eb00a402b53f3804a01c29f8c0af01e94fbe2718583267d4fb6057812ea7d7168c0e18562a7d3114478753e78d4e033238ec0e30e3948fe91f845aa7cb145c00253e3879a10129f0c2a906ba0b9a38ec71d216a11ec210812302360efc13180bd02054f7e2c48a3d00de2d9a9edc01727b54f7603380651ac14f6e00f82da8e3b199c23d84211eee135234ac71d0d294f662c58504a7af161481453d591de121c47653d38cbe1352633c0a118cd4f4621a93cf843a0974022822ea79b003400987be994f0be465353cb8af215cc2cd50f1a1e2116c92b8508a45748ac2cd53c986ce0d6c25a538b8b064e2a11fc04d009e08fa9e3c64d03c94f162c481e4a7871eac89b52918c364a429e0c5ef0bf218d4326850699ff0fe467f53bfa5fa008c067822ea77b44148eb53bb84da18ee32e863aa77313ac29153a3843a4e8a9dbc0e3084a0f02878c5f721e2116a84bd0970cb14ed631f847920694ece1428292a76303a48134761892e04bc35c8760a107087484153af866611529d6c3a107d14eae12e8f68a7530a043c853a784ba330a9d2c04926614e8e12f9324a7431db43e684b50b5e19529bdc3f526f63f6a9cfc577137d4e762b68571138119f6309867d1eb130e661c857b17a91b5605186d4a6bf009c0548141013204bc9af8056a1ef0d8c87b539b86ae0f3487b539986ba0aa417253978152058c0974cbb861a0d1465d5395895a059c87153938172454a352c0270d494e4618f938f89820dfa9c6c07b0036) (q (ReplayFast.packedGroup 6 0x9d245bc8cf117209f445b48cf850609fc4675091850e0a0450f50338c0640ca227c44f1376424422782b91351457607280d3065d113e2279090810b10143a787511f421b34172808d010a05e2899c363095a0f2417294250809443e1d680cca1f70c349ca8c4b29111a9605486a4a1e3057c01f815c816f02dc8ec507d8cc609a488745538aa6429c1395075843a4d2c95450398b1244627f4d0471fd13dbe7df93d89e730a0479c8f6ea05b068c9795007816a04da57fc1a30ca22bfc81682329f4b0e941d18f089f07198c6a64ccfa5fa333c2fe4f7588320fa25c2d2d9170a2ee27b8cf0f0acd19eea3d83650cf532de2c48cb69aa70a048584c21a3ba30826a8c5811a9f500487d91869a9b18f481c4d4b885e187431c4d498cca16247c14d47a5fa08ca6a1cdab0a11350627092789a7f4f3c9d34231843a097c06f82309a7b068407282329a7711cc3224d39873e0fa269bc25f198534d6275851c9a03087412f8f70997f097414e4c9f840a5042476c47111d930ae2f685fb04a92ff6207900c95ff0b3416a83bb87764bca57bc22101a6407a52cc2870afe47f2393c2870afe01bc23991fe8dab15b492d454d859e0f042fb91128a8f162c28544dd8b1a4e2a077c0ef0daa187c2f785ed0a8e2bdc23f84dd1fb61eb438080e9045e0efc39390ed1ee9151e2a385ed01de12c456e854d0f8314e457e454d8bda03bc2588add1fe214ec57f454781de17b42a38f4707de1f2424889e281931a9c064454781de151c1f793b08a8f1b5410b86051fb63bec3d5858d0dee08ec0d5852089bb0fbc7a340ef81de272213dd17921e103be36a854707ea3f6c3d58ef71eb2120c26e84790bda115c09285470bde187c36a80ef0f8225f41fa8efb0b1a3f6c3d68701071217fc30285ef042e31d43d1827b04fa06e42a6938b250d1f0623c8bed15fa48247ed87c90f5a120c3808457024a31d413e92b089bb151c077861f09ba2fb460c920909221f2226ed3110a8e1b5426e87c114b2124483447c18daa13744e48547244617fc2f5937b056e14142b5907d239209fc65f44dd89ba151e30f89d681df187c07787ad13ae181431584dd87ea2722078c23d07963d62077c6d5027e17fc302870107aa1f044e48c9f042e2ff41fa8389212a1f243d180f101de124426d84dd0a8e190ca27937b0582031c351867306c206f4097827a8a8f48bc63a81bd0a8e04ba5fec6d5193e085c30f89c90e0204fc2f785ed1a022ff423c872718ea049422b8c2b090619f2615c7b9015e30aa680c5ff08c62ec42bd87910e4f09f43934c9f8c3e272457b83d50de22b9a3e0c7c1193e2e92679c1bb042e09fc1394c9f8f821c0436a85ed193e0fd4679922d08be2b9c911931d024a401c3e44cf384fe2b9a65fc5ef25022b4264fc7c10c3e2ec2596c58d241e0a423e0c3d50c3e275c37889c88e4f4a0459b46f187ea1a7a36fc47f077e0c64a0146d58c42259234fc389057e11bc1d7454181a60572245c1a101d608ca176c5f90bd6094a174c09f1f8d0a3e3278160848f028465f41c9831231620d8c3f907fe2cb2002cd49193e350c69e848b1a9a145c0e48d010d3e06c437880050602353c2a08d388363350c69e85170d3e072468086f1048e0a3c17483c7020608dc0d842e985da0d8c1748d5085db1a7c6a18d3d0de2145c17642e9891635340e48d0105d20bbc83a837e85d31a7c6a18d3d039234043788fcf1aa607e428b8d3f1f9a1b7c7d287290d0a0ba40039388851f0a3c0e48d010d3e350c69e8d35091635343788fcf06ca33cc18083c707a6353c8a88d5089171a7c6a18d3d0392340437882fd06ae4f92104c1bb12e5078e154943a83930a3c0e485131a9107261048d4d1eee1b546a781c903c64ffc69d41e39a92072469e848b0d3d072639387ff1a920d941048d4d1eee351c17a82a505ce1ca40288d3903921f0480486f103de35020e4c1f51a7e07bc8bd8d4103c634ec0e4894e8e4f16346a1852084131c9c10487ff1a920bec2d7948506ca014469c94790e761cfc7e082e705d60aa41e383cd1a9634d469b9008841335241048d410b1a487a642c35705f6145c3de873b1f820914642508986ae059417c83cd21120034a38508985f2422269bcd3902ce058c6a88d37226644ae228849aa11305941e6912a80273e947d0915d002641ba7c5c4e30a153516181906e8f7f059c8444247803e35247c58d37048e0d8c1ae8d511f6a352a123c2470de21a7a123c2471a6a1efc0b28d388f7f350c69e8d491a8a07dc0ff8d3f1aa6019c0c1851b0f7d47ae22884a29f6b114419b4cf38a360bb667993cd05d93e2e1478d431a7a091c69a81691a92146c1b28d4503e207dc6a08d3f0de21e026a1c1fb1a89017602e80f4848f091c147c28f1aa5091e123869fa3d63502123cd490d3e34f437894811a020d946a180b91a6e5234032801d048e06dc28794831f691a7ea45804f0de2523405c8d3700ca1a7c7c58d4503ee34fc0c1915d1a91523605c8d3702c634e278ac1671e29522e1b28d48a913026402b512ba2560b927ffcfff09a9521e39f8374a90b028469c4f9785e2329202ecf9700b91a0e13e8682a84313a42ae851e9fff19442e8409b81363ffa9e5c5130606016c17540bd849a17f415780bd1dda0e9a3e0c1650f813c561ac8f14a3d707c46a2513399d2) (ReplayFast.packedGroup 6 0x30bc2448c10837b060c0de4df58b0a13c40e085629b6f36dc0b481651be936de6db81631b7d39be819890308da2f0a709c3a50185377679092cc9b630f2c9f84d8781223f3a561ca9715860b8455b4d2d9dde3be48eb4cd9916a14ac4574a3588020ffc51a4c4d88e611bc4744a4f87f6100452748cf873a0f9a400c5810b911f2e2f685eb08ae19442b146a3a3ee11c423789048cef00ec66940cd85023f4a03ccedf0b623a42027c02d012a072c35140159b6231340668cdf1c2608d4117818d0442005473f8f9503da07bc6c38e6f1cb200b40a38183009e01e4151802300923a941528ea880f302a40328800802b08bc11a80cd189a337c7098db11d3601e40d081fb25fa39641518677002a027c71a4677989a36c401691f91b0d005602781c7015201943518d8703b239bc0c18d2d002a1a1c0958677018e4f9c68b46a38152051c3e54079819a3a6c11a8db1189a337c70980a900f207dc6c38e6f005a051c04a81cb0f9501e66268078819b36c46ee8e35189a03346c391451d5e1a8c08c40cd82ca029c66c802d0292024c0638f910d4e0a3434986cd00e201cca048179119e11ac0668f0a99db33b40ad4c4d9d3608bc1108235189a52d60ad816108f204f2a59cf69051531366548e7f03f6396471a809f03ee39bc0c181ff1d622bec0e38c4c8d47463c9f380a7063a3a947548033018e1a8c7d091151d6207fc74d53e7827e32ca8a2ccb307de03b48a2405b85ee016a87cc3031d5133b687c8f7c819b029c04a802d018e1a9c3498071039639bc0fb8e9a80ab36c40e382ef19da345c0138055019a032c09f80a70152377466f8e1280ab38d4095868b038e0bbc6768d17004e026402a4ceda31e361c71a8ced029200b49f38692a963019c7e354af92ca25bc1ff895e80b73294015805a9af3019c0318d789617446c5859398834b162c0d28c1d21b151b6060904728da0efaa56c5ef0bf2147a536d4ad179a15fc53654ad8afa15ec52654ab8afa15ec4a154a98aee1e827a7c4871e9d529e30784870cb13d4e7a982929e831c043ab82750bca3bf25fbcf411d111bd65fb857117591ace24388b8840f085c30685ff0df21c3c11d823d05260a44997809f0d661bd4103852f0b6e315435854a58e021bec358823aa9371d7c3ae87090fa6526a882d1051ed906960d2850495db2bb42bd8b049857188c61554a38372461a922d245132906967df81a50a19406680c86cc917304a423388b898570fa461581fb19393e9e1128fa6a0331abc9f84fa78c463e9c80c504d872a4132a50c409290947d623691f4a93f030c197549d8f423f4c7ee85df25a1526e9a292d0a06711ac239892a9c8f05cc9d944bb9cce1db430182b906da0ff481984bb0292437a717c173264523864708e2d0b62391a470c5b90b5e38ba46ec8dd08e211a44705499937615d44e054978a9206f2a4ac1732575310e6218fdaa35f46bc5a254938abe17f2a48c39d2092523e66f83e4a91b07d40fe938aa917085c33e54858932133a358cc7504e64fc43588fcca90702ec0815481826a116aa3dc4870f9151e64f1848913a9038606880e1004550960b194248e9b0fcc3a654718c3e3dd29afc16326bd43ee01590faa113028484440f782ca03daa1ec0a128f14876308921c8d3b019c34e4f0d88da3c3288dc35d22354dae23d936aa79b10949e650398cca40e26a5c2671a953e5e1ab8f969a6b187c69a4f5d83b23d72a1dc03b08691ade7d186b6a7d713b49f553d78c7a4f5a9e2c21127891f4601287d0a857103c7b053b98c3e4ee287bc3c921ed4e5e0a09396996b160c65a54018b0250029eec06327b9472630191c88bcf180c2f3534d8b124d325e4c57b179149462b692508cff15e433f52338c8648ca3bdc57b0ef53d3e2348f4ea5a309f413a52498b024b427e5c46b1f9529862318a608447088c92451e98a7247a27afc0451ebd5096049943ca7e305a49f853f383964fcaa08c04305560b6a88ac2f528f532762f68c9c8dcf445475440e781ce0354197440d81c62ff2083c40d020e1b9aa06c48920b94ffe2c48ccaa7cb1bec11d53d989123102641c4891fa51d2630c91c503fa43f2355c3890c160ffc234862b19061eb43d587b307aa1d243b8944f1cd60f6c1c984b50066059406380a10d4e1aaa9e7c39709611d36234874c988305cc62053cd81c20b441e04bef89c22fbc87e4fdf8c063f7a9d8c6111fca441432c536b883e0efa96cc2c90779476e06e8122a2b310847a34faf88ce04a48ac479b8c3e476a2ddc6570f3616ea3b3c2b721c9166e3b3859a9f1311ec9b54c439f124c8a620cf59220a4eca5a7c4d51eee046a538ca710b22164c1028b4e94e329c47d74c3f987e31042ca8c42987f16442c98c3e9e03097c9df80df1ed10756143806f08e63c040ea52b18c3650342fe52a98afe50aa952c56703f21582370c0670dc14a267d38254a50f09846614eff865a3bfc2a85279a80e0462083c395201a041c1f4525b843a4a227a9cf5304753e2e06d81228f47160c7c54695842e1e8a1bbc35706ed0b0e01782c30d2a01ca6d4c4d70bb636a42b15223a3023f6c3e487b509521c54991520f80a219ea176c2ed0a3d47fe1fc91368d3f0fc434f51fd863a0b5a8eec46f1fa5000e1ab8002a3b305940bc45bf8b8616fc32948b99eda1f343808757254a))))) (q (q (q (ReplayFast.packedGroup 6 0x7ec14d81fd10ed078e05d8189019a038c0888bf1009e03b401d90e50c9a07bc15086f50a7a07f491e8de703f606ac12a877f03c5174e2c885d284ab379c0fd869b04a91bd602780ed0dea07fc8b74bf1822602ea538c36505d5030e5388caa817702ec06142c58d5a1c641624b3b8c02180c5fa410380ce018c0348d7a817702ec1b481029567081444c49998b12326a08bceed078502ee6778189019a07ec02780ed0076065c08b825f04d209b40fa81ef0a7a166c0818999247a461c1bd84a1086a16240f3806b156602ec4c74ab3956602ec4bc89c504fa17fc59d8af313692cee13e8c0524122ae46078d2d1cea15249114af388de0afca0f4ab397e202ec5f28af917662cec6098c1504fa2f224ccc03b03120334677825f0b36013c076853d03fa07ec0f7826d04d2045c43bc1ab04aa1a6c3bfd2bd0efe02ec24186590f9e1bec4c3937f12dd1dfe05d84830cb21f243e783cd07ea1bec76185b115662bcc10b8f348d373a1c1e68e8084ab09544ef898f138a26d44bc860308de19ee2bb941284ab07f40f189df13b214d44f041e3996a068c4ef8999040a251a081c0cd19de045c19040bb81760f4c1e58ebe81773b041e68ecc809f062401d804f020a042c34d822f017608749df81fd1a6a040a027c1fb009e04446ed404f809e030e873917a809f00ec0c480cd03f607d40f781fd0a1e0bbc0278111019e036c82380231b6e0a8c6588095018609546e240c3a7ba377c0618d5f1ba5013e0c480cd03f61bd43bf832103de00ec2cd81f503fa143c33d82ef009e36fc43b8ccd03c6030c6f641e39baa37446ce81e300661c847c693e7221d030e04f8de31bc2030c6e54ccd82ce37a46f68de11b9e367c2d883ad1566522c5794877999a21dc6f48ded1bc2373c6cf8d5b19ba16c41d6814902c22442666cded1aaa025412a8de3199a357c1528dd09aab019c0318d56999b0d940288d5f05d2001c00882a50d4e35746d08149018d09566dd8dc31b82030e033920e809f0624066877f03f63bc40fe9441064207bc0fa850f0cf60bbc01d82551b6e030c01182a3056a0e0c66684bf02ba32cc9ee8de3009e357c04acd591b7a02546aa404f809e37626acc09f012635626afc05106ca3f0a666c0cd1abe50ec872864d1999357e251941919660cec85c84568eff044c08b8cee8cf719ec18f877e99df3e44117477f83de07f42e5467b831200ec33d853d274645ea33dc1fb03de07f433d46f58c421bd233dc0cd19de48f43bf803b086a16240c4837b05de166c0fa8ef1230e079c65984a101b636fc33d92df054637ac6f18de91bc2367c1d6913299df033401d81ef22f607d40fd825f23224d845a7ccb3222642ac21a467b9bda21dc33d8dca90ef059c6f5467b9bc6019c02888771bae37bc04f867a90ef2f646f48de1075a367a3bfc0cd06411bd610e8ffa8d3745ec08290e6888f18fc223459b9dda4eda027cda31abe36e40278dcc888f17f41d2c3a5088d14f6a38839f239d128e23e815c888f0e8c011435b87fe2742158c2b126950cc664d8651235909562fb949e83c737646e991151ba103360c480cd22f6352c7bb81fd03de172c9fd90d91e3a033c18e8ea8835b0fd41ff89d6819b03340d686211e3a439c114825f03fe09520d6c6210312147409cc4eb1e01033601d818903fa03349d2832f237e06b2066c0cd03fa3c7409c41ad831207f406681f503f63c740f781ad03f63ddc6da81111d3506b601d8f770b960c7477890b70a1e04e401182a305920d6c17791f703c62fec25284d31d96128c09a8433027e06b471580a106f21cec39e8fc10d9e0b9c63381651ba506b61ad87bd0e761ce439e8fc10e461b3c1738e3d035a05946334139a8823bc418e80cf018604e434d41ad9bda378c6e583311bc904e625890270271033678e831d03123bc40fe81fb03de07d428782ef21b23c848a280cd1d9e16bc0f140cd9e420d6c280851d0c0a4e2c8e282cf059613cc7bb85cb063a42dc28782ef088e21dc5a78cb3035a12942668483019a3a2c2dc87bd0e761dfc29e85ff07ea24445598bad0dea2bcc239941a819b12942d7859b0f7a1cec3bf853d0bfe0fd44888bad0dea2bcc23980cc8b37166c6de41ad86b6172c2508bfb0b7216bc7478cef1afe3a3403481ac969f4c6c25184cd11c22fea43bd0b70b96277c2dc85af1d151cde14287c4888f3c841ad938b238a0b3c16584f31eee172c18e90b70a1e0bbc81984b317f6134c76584a3016a4c6c2238b4f0cce390439b89de86b70d5c1ad473781420de439d87370efe14f41fa8879122221dc0b7877286b70d6c1aa8ed68b370f3471e41e39c863b3c6f4835b014201340b281e31daa39e4845854f0b35078e0b2804d01423b1473a81e3296147de47085b90b5e40cc7495145819e36d2819c5b90b5e37648448e8c9e3b04148194ecb89a650fc2514e418a020b3c9c591ef133326744cd898d1332263c1fa85911d9d379e78e8d4b22f536d67bb8de703f636d26f3cde71c813a165058955040a2672720cf7703f639026f3d033063a3ddc0fa81ef03f607f46f380a71bce3a1475e8ecb1ce63b240b2809f06ca019c1e6871ea067042c7b4822f22f63e460fe94409e430aac77cd38b06713aa612f811c9d4b11d432f94849d23138c9524c1788d648c25fdcbe3186a305c1f88bfa9cff) (ReplayFast.packedGroup 6 0x43b4824509f934204fca398670a08315ec5af4ecb842e183437c87cd26fe08f42958657035603b47658b8aa06709f44c4502192e60334145827120664082338c2171dde41a43388d2ca06711f43318a19225e353431f9352a04311f433180db02ba049463a87030e121ebc3ea8fdb1eda0fbc9ad4271819a2a6453d827120422a5c67f8f491525408653d827116f7198c70a4271950609c413e9319152e488c508c57b151d09c65488a8304fa17fc331847d1a9a2a742b782710c7e45845088a8f21b611bc1958cd516f509c62b78a910bfe2a541388a8e9ff73ecc3d08ff988da10745c74fc3824a1f343808c749f673bdc7ee8f5909063b0463a4f91890e44327bcd2350dfe120c760c12522cd3a860748b871e923b042308b8f08423a827b3c14118e933ee0cb8cfb21ba0caca404f458252119c8514f2d83ea1482790cb751b96489278ec46f16cd3b8e1f7925f152611d424c94909daf31345ac4781842e181c6968eef1f721eb43d587b520d2059c38086f70e2a0d9c917823b1fca027c3c046719f721eb43da8367212a1c0438a8c750522027c3384ed584d24dca767ca7b05022322754d1e7170523b64768ea911d13b3630987911fa61be43e68483047608f432b81ab01da3b2e2c68ddc9d8b11f40ae8f7d02393b065c391e516fd37be6f788e89d5311c42338b6a9d4311f4674815d231e3df408d4e8f83763a3a0c9c19303893a4e2328b5e9d1f0cb41c8812923be1102746d08d08d62d9a743c0491dd93a060948ee29cfb097c73a4dbd9b7a2e0273cc0e3201539d60718f689b070e446c14e419c8211cc2368b5e9c8323bc23588e69aab0f0c6aa839b073206847884de5a8ce37945674e3988fe0582715c19b1dd9373e23f80e91b3a0f148b9804921d128666e78acf0506286270ac47f22b2037421084cf018205726f7c8f707ea23aa6f5d07b1281309e61389ac9443518446d8287144137a6195845c9bcf09fc8584de584fa0a0446d4de18afa518a6efc47108de239a5bdc6fd0f421d147ee8b7b161e2c743788b1296f72dec0dd8ee915422a3c3788a9296f72d945ce86f116f513de238846911dd13d63058389042e13dc27a84f90bcd376e81585dd2161376621693d29baf18348584dd586565002476c46311d9374e7b3928d24fd374613e82170c1a4dfc8e486b1047918a629589aa84e3136c196838b057e11bc13e902b24b2466c31482709b9f09fc13e8a208103020486a803f07851e8e04090d500821e8a6e6c0e30785372e5ba92b3172937161d293af0045370e20790269b830fbc8138c709b7f08144a04dbd81c6409a6ddc0e5260136e633192029b6b068c2c590c89b4709a47fc4da18cce0a826aacd550465367e0748fb30bf6500a6cec0e91f6617ec1df4d8988da2eaa6c1c2811f5d35fe1198d638bf645ca6afc4751f05357623b90209ab304949904d5786ae0b926aac5fb078533be07483c499bb16143294cd39e8e17ec7d94ccd8ad6141a609c58d1a59303e1ff909f235513de27b902a980b059c0bc4afd81d24314a01477f88e24dea20ec0e321ad0ede23d841c841709fc14088c680ab082c7a282210bf61dfc071901d04d201541e1804900464d246694055841621dc21283ef01c63d1402a85ef1e5a17e43bf901d0ca2117c23f8477076e14140d4801b11a62bf45348b4f23022fc64d889ff0a5a28125a7c27f0502226257ec3372549082e7a280e3203a068c43b84250bde3cb4105937d0199082e134820b03fe0a6a469c5f90bde3e44291487781c640747a285fb0782012413482210bde3cb43bf887700460b3446980cc95cf01246694a1d84fe0a0445d48d3809243340d4405584d24dcc7a285fb01c601541e186510bf214147a285fb00aa4edc2f78f2d130e1f064b9853912fd01567a285ef1e5a261c071901d0efe3d14110804900460b244b987c104d2038c80e877f1e8a088402488d300460b240d183a90a722ba41b68055219a0df2469c0e3203a01243e08f4504421dfc5738023056e3d142f78f2d05920b3457488d3143a2b7c583836d11aa17fc8704ae781c640743bf80491ef1234e07182691ed211fc7a4815d02c241b493c47c18efe1f04071901d04d23d142fd82210092008c1668afd10ee2b742f78f2d0a722c023e0c2691e8a17ec2f78f2d160221dc56e88d322021f02469c26901c640747a285fb10ee2b744698117044219440118f7926c62bf2469c1a7034201240208ae715fa286ca0182bb11a601bc6c14877a79a4efc164859a8eff087c7a246f5859e108c319864d0c9e41021e2c47f078909562f585ed08463cda126c37f1e4500e601c806083f716bc2dc8e9283c708c403040cd819a4b1c8b689fc819b282c8b589b0809f00ec0278060817b093407f84470179030e228813c81771134982404f84aa06240f181fb009e02ec066917b0222033c06d81350076008c15181ef046e07f40fa8bf11bce0bbc65993dd0dea50ec65a8ea101da36dc0618e7d0efe38a2061c29b01851dfe026836520de144c3928fc11abe3ca417480930dde358a37ac1a327f5095605d80cd03c645ec088804f01da07ec9b080db03ea07bc01d8b4e83c700ec0f1843504aa162405d80db03ea07bc65981e684ab06d412a469b9c7236240a18e1484ab00ec05d8189019a038c0888bf1009e03b429e8de703de)) (q (ReplayFast.packedGroup 6 0x14ac32b81ab09ea2dc2359c2810d65091610b860d0bfe0ffc12286f90f9a08ec295865703562e2c27ac58d0a41091682093a881e306f44b9824501e231342388b5881e3085c1f7860d0bfe13d436e8b6b08ea152437c87cd01e23d645b48483292115262a493a88dbb0a042ff8f450a9315ec5ac44f5850217fc1fa854927521ba427a46958c7e11d467c4549842e18342ff86f90f9a08f411d852b0cae1634358937d0e1252ac32244f585021c049d48c750af604a45ae4245850217fc5b7847107ea2de484f8c7516c21c24322857f20fa28da0dec3ef0bfe23a447888d11bde1b7410b88e71bbe15ec29588f31d9a41f450e4127840e18340a28271019a169c7ed87ad0f561c0477b86f7048a25cc10b906905023bec84a823b090631d491780ed024e13d42a481bd079f13dc2368b6c837b060c1b3816d0c1a17fc6a98f5b0ade06f438586e509b21abc34a83cf01e915263808281245e06e463a81250b1a2dbc5c48ea91cce3e4c2a48b7917260e743e583ec89eb3f6c3d68701050248bc0dc8c750252049410b87ab0dee183411d81ab20d23bec1b3909502da120c77b85ff094a1d8c27a847508ae0e1c2f685f70d2a148c26c84db172e16046d444f5850218342ff88ed16d6354c7ad84f50ade06f424b87690dd51d8e1408b6f1d52399c374c63f08ea15ac67c42459fb61eb447888d11df616349be88e9143a22ec6ef922c840f03340a28271153201544648a9108e2181c53d8f4711922a447678a7b0bfe0fd47718a93152a2a3c1c5812924b214ac54e8a9b02d3187c6a8414584e203346f281691422051410383ef048a085c3748b1911b62c5c772846d10a11ba61f786e90ec61ee40b98a83090622e46de4a838f7205cc10b83ef0c1a2a0c63a87030e121c0437d87d51d9603c45bb4a83824a04a48b38b808f73085c3068293246a3d547a9870f0a560f2c6324763842e18344778af119fe12b432c867d0a561f34a5287ce8dd323c45c48173152d09166f285ff15be2b3c4688add206647d2103cde51fb61f2458987ad0f561ed43808fb30e2a31d49ea8129162a38bc5c04145942218346f285ff0cc611ec37483ef1506051446d8207090622e458a94a101c637020a2c21707de11ec33184a50c1a2b5c1228763099e120c32c852b0f9a1f3c38086fb245e31d411d8145039a48b42b786d6848b085c1f784a50c1a2bc426784830cb2442433e852b0f9a1f3c04f87b90e021bec0bc922f047609143664af1842e0fbc306923525763d547a9852b0906163407683cb035623cc6ee88ea95af11ec33188f1099e120ca3688b917060e5c91f4a978dfe3de47544a8388f6198c6f28adf11a2133c2418b1115ad1ba63e484830dd128466f285ff153229ec4648a8315e22a5c50891f495e32bc41f786070bfe198c23d84cf151e120c588c57b08e63f4a578c7c91886120c0b98a970dd31084103c66308f6133a0b4c2711bca03340b483ef12b6081c5789199166646741e390210dba05cc5b68471208217fc9d48fd109063b2a36ed21911d1081e1f78de50dd2085c84582070dba2c44638847110a321442bd8b0e90a317fc2958ecd16351b761f786dd16b215ec62681cc8dbb0fbc252876302e205bc2d383f508e207342bd857d10a621445ad86dd18ea1c2438087d50e1e475c7b6829106ce3dea36ec12502521b745ae4763842e1834149923525763d5437f8f530e1e14ac1b383cb0f7204a43808497245e1d8c122c2451f99081e845860d07de169c5b78b1907ea11c45bc8b9102de07345b0857f213e31d438187070e121c0437d86c50faa1c3c103937f23ae3db414881530a2a14fc1b387832045427e09286dd1d512e4610b860d246a4aec7aa8f530a2a120c2c680ed035637745c8508b87de23a447888db11ce377c2bd81cca043085c30682931eaa3d4c387852b18cb1c0435846e99bca2b7c56c8acf11a211c481981cd8cc617fc3c88f0b1fa21f34100848323ae133c2c686510b9105a61388de520421834374862b0f5a1eac3da870107aa1bdc38a87c91df60d9c589821718ea48bc84a823f047601940b480af030607346328fb90ce20a447178141028a453ca278b6c98cb183431587ad0bfe236c46e8b111aa648b427a949718ca4fc2589cde5159e23448d38adc8dd340843068de51fb61f2477d87ad0f560d9c38086f7213e085c63a922f212a08fc11d8169030607345898fb90ce205c40a2908b1aa648b43749496962704942ff88db162204a42388b1509ea1b7458941cd9fb61ed438a87c91df60d9c3d68b6f11e22c647338fb9052215240e681710dc1427e6f28adf15b2234473390338af62b5a810ca9914f62324548860708e23d1e5088d5284e309c402a80cd04e23d1c1f7867781b609a480e90cd0cee048a7a3c0cd04e23d1c4b98217212a03b47a5c0db04d24074866867702313d1e7a382711e9603327adc27f24593d2e98c8a970cca1f242438a950c7e11e406d9281203a44bc0b0821f1eb53d1e76a827184e240cc84f90211e8e2c5c67f8f4916253d1e85c8f4b07de03741e28f47073617ec2fb85f30bda11fc6ce81c925913d2e10b847f1dde1eb43808f4b25a142e65c48cff2485427e066903316f62b7467f8f4915b540ce138860d12e64084819909f16662c5c834862b19fe120c24387ad16262c5438090ab88f2) (ReplayFast.packedGroup 6 0x14ac94d8a1787fe273236eca830dba27ba45bc8b70f6e0a041438a16953b008400d81a89537189c2958cd902e6265a54cc52b0af626f254bc473174d2a3e2ff852b25362a3c4c0894f13ce181c13f8f90952b2a544ec89ef240e45da54ac52b253628dc9ac89bc951f14ac2be894e85130a2405b8665197d2a0e295929b08d626f253dd2070a56305c4de4a378a56276a314d1e90c5247a44d44a1d872e11dca4080b508b5286e332820f28392846231846f136d24c6234846f137123ce2c0859d0b8d23c62458e2a91db17f432583be91d318fc1cb85fc81cf17dc07386de91b73bb49894139816e168409c48d1a6f21f3245dc469091217fc7e941ad835a22ea464d2af17d922ee4e283f9139121de43b832e9173011c1194877834208cc01f934c90bf0a0c50d41398c42148428e81b30271217627685f709d603841df4851a3c227ba3e5cb7907ea2dba3dcc9a307ea26823dbc285116d1e56327824c8ec74ff41df471d8cc60a441008ffe8e1714e420089ca8d57181c230848717551216328864f0b910e8e7af83c284c7100c29c9240816f189c9fd80b70c4e0e8a05bc62727f6098c31380b70a6a266c4ef80cd090a17fc8c888b30d56274438580e313d6261424887628d570e2429a9191116611c41fa828524522702242c627019a1aac05b85350bfe27d44ef871d13a210940718985204e1d8c24289ea8ec7109481389c113d615ec6c1471d816e0fe4305846d0a6a17fc315877f0f5a13e49d489848d5702dc29a91911165147e24486aa816f189c9fd8627016e0e8e06680ff28e217dc0da926083ab15fc0ea42ed818a439a05bd3f9016e098e1318289036a0bb414d40b793b2189c0669191132a22b405b89e5092225fc14288b8816f02dc31f84750e16272c10e851f03663c041d190728a3f097c10e838907ea1884129825701da1d0c2418cdf08ae07fc2fb851e8e1718fc215839721ae40fc11186eb85920382176c62103e207cc17646e98266384a05bd191016d15be24485ff0add1b762358469174d17862c68efa8b6b0e9483a456fa74215bc3c840b793de02dc61b80b7115a16d4582828108da17fc9d4870f0bc238bc5a545e1a75603148c08fd507de21dc5f945b5915a11b42ff84f712fe0a042da91f5132916d69d580c523023f541f78877139516a6244905e8adf16d42d492548aa712241fc9156816f15bc05b89ef240e01542ff86dd0dd2154c46a88e30bc223022a9c21d0aa51ba629785ff1692299c2f08b028aa718f431084e928aa17f41cb85528dbb17fc5828b4b126229ac717870f25522f2a05bc9ef016e15bc4f786270cd2161431e821d27f222b488c84e928aa154a2b7c56f0dba27bc37493ab018a25344e5897f04fe15e47ea46e9a8622c144988bf314d6181c1ff8d530dcb15fc5e546dd8ade27bc05bc63d043a4e9c69f93ab27f222b40cd862109d202dc22385528bc315e410294128adf27bc45689cb132a25fc0b983ff1885154e4bf89d91d0227922a4c21d21ce097c3db822c89ef15b44fd44f5850a399a05bc0b724750e7e1cf92aa879f13dc1e788e88877377c76b427186e24382122c5b70b5246da103c0cd01e22e545508ae30c02051412288f70502081c5c7846d04e210245c390391f6628f42be87a088130a04697848702523d043e64271819a03c45ca8aa115c6051412288f7040e2e3c5ba821708762e1c23682810c02184c1388a3d1bc2320c3d08fd316fe3f74241839d18ea4acc5b381251bd22962138c60116ce15eca0d858d26f9081e5ca8ae3040e23dc1388b87207228f42be83970c7e11ec1408cf91f064f7c5ce81bb245e1c1434b878b19f6074a138c467025209c494b8b7e84e3102438e904c840f23dc5ba8271170e11d431f84710502199410b820719f244bc7c193df25662d9c51e8b9d0376136c91785530e0a163434b873303a248441a942718502085c300861302520e2c63a87030e0e1e543ae84d909b609c467a4245819a05140788b9515422b8c1228b8f0cca085c30084f516ea11fc6a68b9d0a922e1c81c8e8d1479152627a8b7508fe35345ce84db0ade03a410b86010c2611846978487211a1f3484b8a3d0eea162466585e10bea3eda27ac21708762e1c31f84791a9a44bc5ce90bd147910ee30086131a5e121c1c587cd212e1d5c26c84db087609c65cc8dd51739091676a814581e22b8c5ca8b1d028a2e3c12288f704fa180410391f4848b03c40a28b8f163a2b8c5ca8601154209c45ba820701d211fc58e8ae304fa2a841228ea11ef212a40ae8fc31eb109c63008469040e091613e86131f22320c3d08fd3170e2dfc7ee8483215505160788b95019a198c1038b1d15c609f43008aa10c2605141f7824511ee3d145c38475037a11c47fc8b74848b198c5718b1d04fa2a84309847d037a3c7470a8b74837b4d6c7e9414581e22e541038b1d15c609f43008aa110ba217c0a288f71e8a06f45c38ffb16e9081e2bd8b66837b11c4252827d0c02184c7a2873728361bf47e9816f02e20d9c3a29299256639aa0a2c0cd0cc603c458e8ae3154211f46a68b9d1c2a2e542b7827d042e18045ba8f21170e18fc8b08a3d16ce11bc84641278906049a078c14500aa03c2093c47b0812133a078c207019a05141388127037a25cc078919d079e085c30685ff048a152437c87cd0476))) (q (q (ReplayFast.packedGroup 6 0x67c02c85c716b2007c7804b8388de2ee25a9cb530a76250410489ac96a72d4c4a948bb917616446554b79939a14bc4e84b77a08a32ac32b4b7196da14bc4e683f513b52db64e883f513bd2c4619c8cd4960726cc23988a4827311bc45140fb93162634860898e817b016405b81b50b8e166c12f8f69016e01640da85c71a6e02f402780fb018a04e429789f1139a416c4ed40bd80b206d42e380b7017a0fbc50b82cf064d285e1ad852f142e27c21adc35b13e902f602c81b50b8e02dc05e859b859e095c0cf81a70b35236e46d899a84af14246a184e5048504e658189d081f7069c0cf821d0c46095c0808b110c922d6205ec0b71a6e01640da85c7017a06d469b93a30c0e097c05b81a70346087402c80fb0ad604e411783c3018a2c0c29789f120ca276a581c9f520b6277a46dc52f132d22ee5818a0682730a242ff879111761f3429788db13e204e44ed40fb81f6141245dc9f513a222ec4ef4b038a5e280246dc9c91f26271236eca01137a279c4f88bc113990a2635b852f051227c235bc9f508d227422e3c5c70c4e3b622e3c53b0a66280a21cc27f127d06d605b8621036a43f205ec2cb0871016605b8587017a016426ac66306f63c8a1e1c97704fe251205ec059016e161c05e847b26c60e8c1e18c1d01c240b2268c0e126d90f0e02c8663016e161c1e185c70b1a02f423d84d109aa120c1f791568747005c16a83a316350f0e02c80b71fe201fc1b48587017a4d8c23d86b70dba0adc28285f709ce03841e146dd8bfe096c450899f21c225021d1d3630a0a17dc2f885eb07451ade2c393630c4248f493484e100923ddc291916f0366171477688db0d6e333a21dc43b0a66515a156c791286a15cc4a140bd817a02dc0d180bd016e161c128c50d0a0e4bbc2fc8047203d02f605b9333017904d690280c5225902f605b80bd09ca444c15b8587205e3fc402c8663055a007c5b6900f0bfe094481885c906d2096c0ff8da3026a22dc36e4251816e02f42729113056e161c81780590cc63fc4156924b16da403c2ff81f104be09446d18f2306d2337c45b825b0dbb50fc36e425b8bfe14cc4a788af21c226f205ec0b7017a096c9b785012015096e05b8059017a096c581909c96db10ec2999457115d096e2c38663249617ac2fc825b03e24ca2156c621247a49a40248b6d003e0ab415590d521fa41d40278b6f811e07c435b4b6d89c202f206ac0d5280508c61ff83f51761016605b80590b0e097c11881a7033e03ec88982cb277d08c612f8507046203ea5acd0d91f7e141259bc2cf24a52cbe498846908d626ca498c93113912c4e7ed91810f66471c52140fb962603ec7df41b183622cdc1fa8b2e922f290c1ff8a529217245c48548c39fb646043d6914d14a50fa60b98c02849b230c2bf8900817b161c8898c990a0d016605e80b71fe2093402c8b6f1ec22db4303862b0f661dc45ac83e913112d66a158b5896df181c1f7840f0c562d643d989890ee20fa645089a307d2269a5b6cb6913460fe44d34b698806047a5acc6070a66047c5ac89db115e12246c4405984be01625b0d1f903cd016605b8b6901f601647df81a7046101667b480b70b0e189c05e900f16c22da499c810500b2320474e4b6b92822284393899e96d3189c05b858716c22c4c28386d902412d86218821d26492d66299811f06da26f25a4c6650532493477d424d849a02da589c5f9162509362c3866504992c7602a84308dbb267c4d589ad0dba269258dc50d0a0e0b547df4b17816608ca58ad37b114d2c4e2f5928896233c24272925a960703ec7844af19e66276a21cc19f1e010fa624493688487139c070411f8a6627c205ec627016e3fc42c3923d24d20fa402484e10c4202f49b18523044a06cc46d80231dda03847cc8438817b0124270862124ce0b648078431233243f4027805920e23c6c05e8243023d0fa631080ff15e20e5420783e895e302dc91e926900920b640da93b895c70a0c14288c095070e249144a7b88de24023a1c2b90afe40aa375c58d0402121236ec571065a48321a4c04f064d0a26234846b1751074621290270dd640fa09cc38909121d0c82d80c501da046205bc139016e0d24314842b051207442c694530dba181c1bd897f132a09f432b87d50e2a1c7236ec6070c4e17fc2958cd9153226044de828108e642822a9c589041a17421a4c139069227bc303828903a216344bf899513f242143e787af1fb6154ca4a83ff13b222b47a489ca8693181c14481d10b1a04e42958981132e09f432b8ef70bfe2a0c54c87a083a304e43148289016e1b741bd8db90b9615ac2c0858903da08040f881d112fe27e44fd8e77129907462ff852b137a26044cb8a01129e3f9413e8f0b03761c3c73986ed06920742467c5ff14f6233c4bf94131329233e31385ff0a564a6c66c89812352265a36ec0b70dba172c1009191027218a41448ae313de2bc431180ff0832233c4bf88ad132a44147174af195c62b7c4ec897f27622652571c6270bfe14ac94d8cd91302265c54c91a88dbb464409c862906d20a243038ad713de33fc4ec862301fe1064467942b0db9233e2418487119e279256bc6270bfe14ac94d8cd9153226044cb828123e91b7636e8ad695bf2b7c4f7848913b12b7e94d8489146d2b5e56b929b15422eaa56bc9ef17562b3e1ff89ca9543) (ReplayFast.packedGroup 6 0x43c932811f129e22bc4de8a190afe12ea50cc94f050e22ba4eec01f277d249e2c690a49247291c5938b8b15d50c2e5008969129e26045c5899684b70c44185825a8dd317fc31582ad0f5915be07e868e89a33fc4314426383f207965b081e4844f043c314413588d242c2087c0590c4e098c0879311040d043e131813500b2189c268820713ba2a7c493847f01d2232c491934907de4c3c1138f091462043c374860d084215bc50c90b0924f098c493826309a22a7c2ff89dd144228c43d08fdd13122d4c6f58ee915c128be23d840c9453067c7764923a5ea49aa2b7c56f1d262e02465c47f01d24d246ce83bf07363c22268c263026a016449185871fe248f4934936305aa24bc0cf8eed153e28844ad84d11fe217fc72088cb0f421634967492f925e28bc2b88a38925f15cc2bf8b64924f2284239899e9247098c481c05901e3189c07847818f423bdc7ac84ad0f89098e13193110f011f063e0890308ca248a3e0c47308ce2ee2131c2630a7604d43e083fb124e3d244ef492784c614ec51487c1925e1f0433381351c2a098c29d892714530c4418585ff1382254c87088b2924f1f0433381351c2a098c524853b13822a4c459847323011f063c09311026a098c29d85ff0f820c2c1fd8311080630245318bc31e92249a497c2630a7601644b68b53133641444c24927a1c224aa3e0c2630a76292402c896d13ea27044a9898508d62c523c0c2630a7614e44fe426384c64c4409a8263124e143c497878085ff0bfc68f47818a720164145858917621f04922827d0f020bfc6709012925f04d423d858920724df467c833b03fe023a493c26326222a7c2878539176249144f787c108062e42183ced1060d230689290f91a2d098e09a88c104c6198c23d85870ca62f742f490fc9183098c02c8a9f11820fec2018a9113ad2306131923d056e3fc402c85ff1182304c465c37f241523064b2893b113629cc4ae4263826a23045bd88c1026a098c29c8a3b1761230654f813511962302490c92108ca23fa465c53908f617fc20e840d115a26ec4ec89e5146629a494a48c1953e14e42ff88c106160c44201892714be43845de48c180b214e44658a29118224bc4718927247248cc83f4a298a722b645718a13850e28a2465c5ff14262a2c4658ac115c6100c0b992d715492d262338bb695b314e44a68bb113f622b44f785730c1a432a54fc055026928ee7778f3f1755098e7a482628e17181c32b41358e164c4451d89a1147604d429d89d0947704d43858ad914762d241fa8b73133e11bc54f4b7396fa2d6e30f8bee969326244ee80591282256c4cf846f20fd2a7e2ff8deb131128ee56c805914763b544ad860d135a25044d3897307fe11a413f942c9477016409a8ad9153e183476a8a3b13ba47345c684691bce2b8256cc53b026a254c4c2827f15b211bc4e04ad9826a016429d870b12da183456c840121612c563068de695b7234c1164ad98ad63bac8944a9391660a1c4a94a4fa12633a24eec9dd173615cc51d4a3180b2256a4eec56d0af228e23dcc47108de240a09ac70b262204d4385923d056e3fc402c89dd14622a443dc85ff07f6293c188890721c22e82518c70b026a27747f888a50c0e18ac3d68a330bfe273ca1a89b293bb04d438580590c4e2a444ee8be118e2466420083f51461277602c870b026a2a4491e82b71fe227743218a3316292776385858713ba198c5a44a91a4d2067c91e84e10c3e234c14594050bfa0e8462c49dd8e163fc48fd923d056e2a443038fe31bb639ac4a3857313b92a463859269033e48f402484e100b2187c4698bd1088e4ba43e44a33850e0a1449f4a31946615cc5ad46bda43e172209ac70b24d2161c02c85ff0cca04d456d8a9315221b645188b7315b24cd410b81bb211a1af47cd4adba6221c2a549c1350cca1c2c3138ff10b0e01642ff8bdd17da0fd461e8def17c214845498a3315b611c42c68573283530f6385858724d219940cf8bdd247a01249dc8c0384d24efa5f6c70b0b0e19945a4cbdd0bc2148214fc2171d1d04d63859311026a1c2c9348059266a19942ff86d912be273c4a289770376085c35e908d08be42fa09ac4010cca1c2c91e82b70b0e2f7487e85ef0bd2194c22f8521053e09a409a822e853f19942e2829f16920a825eec1ef28392f46385861f24d248f402482b71fe213840cf88d3088e489c5e889f393e6260c458840913d12f463068bd1169e42c42b98899129610244a44bd1927a22744bd8573050e48925d3c3fb08022f725adc3ef07ea2a4c5198ba716b52eae4a689fb19e61f025c5c1bb20a119c646a867111c51c2e5c580590c4e1c2a5c9c6630b912e2e31380cd1716143c5d58b929797189c29c8206976301644b34bab8b124334108866516920a7a5d3c28308de0732385c70b01e12e2e313805901e217fc29c8b8b139627ec4a6897f042e42345cbc46f13752e564698c7a9727491402c862701e21c2c3e08b8b172309f43c04b8b80b2256c29c89669713045414e4b87808201140b04b29850609f449e4a2b9652250c2b88a2a817b02f4297939d140d02f605e8c3d0ae22f422b7c46b08c22d7429d8bb8836b11b42b740bd8ada15dc5e740599cfa016205bceed09a1016602c81b50b8e02f405b825f08564e8c5c385830b4a2dc445d8eb4970f06d405b8d37034e)) (q (ReplayFast.packedGroup 6 0x163429081f503c9073633888ab039a0a0414289708ce333fc0e68609931e237c21dc28511390f0e13490cc839b06b43e486070c561ed438a81cd052229cc4c78489235d098e06a810f04c606960d281a30eee0e8e067823284c7043c06a858904c60e8c26a8a7b0d7a3f6c3da87150dd2129c6218e2f04fa2a6c3388a308747234c778947101fa168443b91ee84c71624108826326f90e862ff86e90d7a2b5c8fa88ac861728dc4ec42ad842e42a2126c2ad0499082690488c8839b0a4446e411f80b242c42ee860d0c122ac44979229158d0356087811f041207342c3847f27060b3c1d185f701aa3efa0e6c2090b0e043c26a8209023e161c08780db165e1ddc7f792810466067c5ac81cd122e06b41d080fd06160f0c1ff899307cb09f44be430b835a0fbc7e8848307c9073608f8209021e1ddc02c81cd25022cbc303862b0f563bdc37b830b122a10ec32b85950a2a4dfc4c1430b80b20734303811f021e08243bb862b0f563bdc7f7858701b608cc0cf8b59003e4c6c9408b2f061646041b48a430dba1aac32b859513d11dde2fc821f044219de86c91128413047c1048931021d171e07492a28ae70e2c85744a792fe14ac4c04209839a047c087945300b219dc35e8a7b0dd22ca410484a71471082610484690ae5047e08f810f0cc60dec96286511e45093654b890c84872b8c50988e2823f09340e6810f0b8e0fbc12180550dd21edc02a86e901c629a446186bd07de043c2ff86fd152a1e043bb8395202e4f3415b82c9023e065c97946e9932a15362958996823f016408f906712cd090e2c3938326c6090c2a645c7849a043c2e39383059e17dc9db45c7849a073437486070c561eac77b86bd021e171c77d87c91a5e294c2418adf08ee102ca4846e99186181c8c088b10dd226fc2bf89509163228c2b888b08dbb276c491424d80b209344ee81cd14f606b41f788b70c0e17fc47c89170f223f4c3e684830cae28cc4b58627295e1b742ca89f29467495c8e5911292d70e74a479438849b277445b824d11f20c2e0e68059230228ac519830a849b27740e6836911f222dc303862b23022c4c3d58a2b14863bdc0b9824d210a1654458430b8bfe0c2c4b5908f1275277653c81cd021e277453dcaa1159e1af253cc10f14f2277613485872192069c0cf89dd16b129e653c8269198207fc107848494f3073435e88f914d2181c087862b23021eac2e38ef70f923bec697848315be294c20c949094a72a3c610485d99ae411c11746bda53627ba0e6c10f039a514c0e686bd10ba0fbc07483c5878a424c71c4a0f84fe2b4242ec6bd039a11fc08780e92546181c507862b0f6a1c543d58ef70f5a1c0432b8a530b1a2ca4148820110b9298e0748afd045e283616882c925f924c623f925301ba424c0b046bd839a043ca29893124d2043c91e82cb039a1af479d931b1e1124c60e6810f28a624c435e845f039a06b430f88d31e7618fc1ce85fd09d613b48ae9355170e08ca498c10f039a514c0e686bd0c86283479d8a631fb61f243d687b50e021c545298293095224c2531c63f0c3e0e7446985fd09d61f2419c848325f5294e02c8971131e33fc4a58a8919e62d1235ec1cd0d7a514c0874a47845a08d407292fc944b36ec1194a1b9b764bf411746bd941e1af448b862714e62ca44b8827f14491af60e68a0f021e286c934923d0596067c6dd85872126168414786bc943729a42b9860d216210e6594843912e1283e50685871435255e27685228b8f171c13f8956941b01640e6810f0cef4a047a586770832520a48ac915050609f4506491594f209fc50745738bfe047c2e38957211a09fc2ef8572839b07340878915076e230a253c643094d245609c81cc9187305c4dc846d11450ab6238846f11fd073646188b70b42073446180591522043c91e82cb06720adc9ba85871b721af4250864f19a211640d682ac918707340879269247a0b4c1658269148d0ab62ff918111863f6c529838b07121eb460082ad1229291e0cf93be94673bbc3da8715165a34b2462c2bf21c1073651085ff14662314518889f148e46041f78781039a22aa523c283113128ce0878a471466326c32892c49467291c5108a33021e29ec0718a6914c621762128485077e21742f6851c94f728cc5348a7394be46047e8858d07de06b4241879a94df038c9c24a638b1a297e2ff86072141291e0f78a3b8b4214822b9c0590c4e047c2e38573295e42c2462d239118928e65348dd69463016444d4a21841e09a433282a092af01644ab4a1987fe4602497c05912b904e658184710271243e30f90fc8b8f016449d44d1a3da234c19082af05b912ee1ca93cd28e2089e46980fd2555082602c895e823f01644b5410f821e171c08784d1021e047c45084bb12820a1c4cf8473135a24bc1048a31097625042ff86450e12262489c89728413047c4d6810f0976089c2ff89410b0e09a4864819704122daa08fc10f0976134408f44bb8c52096e0d18c1d281e42742fc84e5203e011c0678022823f14cc087811f115e11cc4de411f823e14cc087805904b6015421dc94f137a25a44cb857f20fd047e299810f023e10ec53d890e823f12ec08f49db8afe15c45374923979e248c55344bb8a66043c2ff9265129e22bc4de825b14320ae42bf8a59244a40ac19589e7071233544ed411f8a66) (q (ReplayFast.packedGroup 6 0x46e05e80d511660a044c240e78a6a02f407386b7132a09f44bf40e78a6a22b4140897e81cb039446a828515a5039613e828111c502f602c811b0a5e02f44b48059017a039c08d80e50f6e2d6c4af895d21822582073c0e50b36043a072c0bd023614d45d840bd817a039c306811b0a6a035461b80e5026a42c2072c0e5017a0e64073811b0a6a19c21ccc0d5021e189c206864b09764fea144c47f0b8d04d64f7846b1375039e07280bd023614d42ff847b083a10344fd89d913ca0e444dd84911e0d039605e811b01ca168407340e581ce039405e811b0a6a272c4fd8ed507ea22e44ca40e7817a046c0738535172e272a073c0bd0c1a2372072c4d5017b039c08780e5268e1944a2682cf24d6046c3db80bd122a249c0cf8eed07820fbc461891681cf02f459780e502361edc05e860d0bfe1e443d6862b16b606b2072c10f0b36046c06a87b7017a183414440bd817a043c07280d7859e405485d825701ae0e6478440e58c1a046c29780d5021e039c23e87c101ca04d450088db039a4b044a741cd983a2bdc86c8f6e826b11f406d8ce901ca25aa073c0d501ce233c5bc8e670f9a22ec8eb411b81aa1b740e684f70236035461b89f50c1a04d47a489df26b2270209ac9f506b604d44e846b791a64a020e6c4f70c1a046c06a810f017a2cdc43b86b7039a2d6c5f1487782360354144c289142e42c23e0c0db04d24a0480e821f0442069c5ac85f38c9a40da27bc60d0236035408785ff09ee21dc4868a6f0f8230dc3c887ad0c5617cc206864b097521de26a84f7823613dc43b85ff017a0354467811b13ea11b43c887ad0c1a285c31545db890647520bdc4631705046e08d8a2f023603543138ed50bb611f446f93fb0c3e05ec469928b170e06a421a895691bf03542ed811b08fa043c2158b5b01ca02f45bc80db19d211f430385ff138211bc0de864d265a4c0a2edc0d50c0e189c07393fb01ce035405e8b79119e11c42ff88df0f423bdc06a8b768237043c21580d500b2189c2ed892f01b611f4674815d20da046c9fd805f11a64a2c490925309623bb40cd90929243176c06a89df12422742497c5db01aa189c9fd80e701c64db431380d51de24fea2edc607021e10ac05e892f01b611f44658ce901ca176c4b5d31100f9176e06a89df0bb62de2497c0d50bfe02f427b80e716e2233c5bc862b08e23dca493c0e91b3e500c0d38a289247225c79388949243035461b85dba18227020e6c0bd262242c406a80590bfe176c30681cd159a285453f892724dd03961698b8701ca350a27bc0d5021e0b3c12b819f034e3bb485d8e6f00b20f0420581cd07de02f485843c1859e0f0479b84e501c102f606a80bd2622292207dc39109223eba073c50f01aa01642ff887701ce4c445248ed516b604e4322870901f613dc4af89cf128a44e44bb44f78bfe19143848681239225846e8897881cf016443b8ed501ce14d44fd89cb115a259c27b899508e2472445cc9d9124225340bdc8b902f5248630692c081cf035443b8ed501ce035436e850f0bfe266c61b86450d021c244e88dd1130905ee08788d3085605ec116822f00be066c082853c9173043c469842b02f6017c08581110a7a066c119417b80b2043c469861f064e0a2c0bd82af05ba068445c487790ee2d6c06a8877035a4c4452488f9122f17fc37e80590f5e44dc7778960922b069c6a0487791f20164486853513de27ec4e5896707fe21da486c8f901aa1b74306835b11bb237485848df81aa281a46ec0d5186d233e459852f115d22c64908473169114761ce851c8d7b22c435e8aac91630ffc1fc8aaa8f731ee445888a29193118447e48b188ca22a23dcc47308ce26da073c7b901cd21de306942c8f6f15b49cf46df85023d1236ec05912d919c64ec83f913dd17ce4fa83f913bd168629a94751395147620c91d489ab03549fc43a197e60fd4608430b8c16183455c41cd8c16183455d40ef824602cc09040e7975a11cc48840d5821e035407780e7034b11fc0748d5505a20b2428e92f281cf03542c4810f09aa043c06a80ef01ce16240e68d49034a0c2c206864f0ba208042d041cd81de015408780d501ce0dec0d286e9039a129c13e83a08b4307344674263859e4272073c0d5041a03bc06a810f01ce16840d0819b1dda16242e8864f04c5168646981c88a3b066c268ceed04c50726071823281cf03bc06a810f09a211fc07380e91aaa1b7c16882c90bda17cc2fd839b25e6072429144d181aa08342c481e503ea28ea131c425077e109496c80e081df035408780ef09a235240d286e9094e09f40e68263165e047e53d811e89a303541e1810f06f603bc59780d5034a29ec37484a704fa047c0e6ca99137615c44fd40ef839a043ca2980d5041a0354077810f262216242e885cb0c8e1342077c0d5039a043c1bd86dd03424c442d0867101de0fbc28e81ac81df1684338837b0a4203bc20c851d9a6a4b4a077c1ab00b2181c250862b0f561bdc3db92db065e14740778cff12c24dfc4bc47b780b2181c31587ab0dee1eb41ea8f3b0c0e1f245ec92e90476179410b83af12ea0afc4bf46dd91a64a2a35ec3f5156d19c6027852089a317841f781ad0c3e13420e6c0d5021e069406a810f039a098e1068998839b098c0e6830b861633fc35e41cd84c603541e181ad01aa16240e682011df6) (ReplayFast.packedGroup 6 0x29665ce85951731231e51088c694a702f45aa8a8d147e1644528c6132329292e99192bb0e1e163438091312715292613e87910c8a1c3c38491f2947f02f45aa8a8d145a33cc56a4a1f947e287a17ac2f51a3a0c0c75c42f5861e0bd468f40d581d6035246ec2d511b928ee51d8aee948b0e9422b4a438932371251fc27f05062b5250fca1f04fa28b251dcb2b1552293489c8bd494733b0c1818d24946f17bc2d64a358a2a144c7304a298c7e440a50aca15145230ea519c4ef13e528c6309865727ca1f3a242c66321423f4c2c68483090a133a463c285118d0ad619982b4945315d42bd8bd6857b28a415e8bf4940f10840718a06857b0ae415e8bcc94530aec15e8bae91df3b844774637884e0efc3278636944f4af48504a21850e0a0c4724a1b8aea4ad250ac5770aea2f3206aceed01a9284e2c08936941f197c31b4a079ac608ba500cec91a460bf475f49fb88da2ed24f9c5810b3e15824f8c33314390d2615783490a45217615f87608dcb1b942bc85770aea2912372c85d0dca29aa42ec57b0afa292a077c26901de1b6442e80ee93b7291c0cd81a11435082e13f8c55263903be134937304d2165c07741898416424446c40ef81de3d0c510837d04d206244f889db1db127c61348189065f234c117418994420624134837d11823b620c4c26901de033c06f8adb0452187c197839f0312148a4edc119002926fe80f81a30bf2503a494cd2b1da644d2488c63d09d20e7a2e8c5810ba10e7e8da839f00451986053915a823304641b68373138104664fa836f137103be134811901de1b64973411981de24443308118922324440778b1d0cce0462488c91101dd233646682d718a603a46698e87077d24461348f8a91df2e7c5b38371171d233623f82d68233036c08c40ef80aa03ba34dc59d1e5a461a170d24f011e47e47d141238246342a14ecd150d350a6e14d85150a2e3ab214dce550a26397a107c9291a1a144c68740ef91de03bc107829b18f60b848bc85ef1aa218a214dc0ef053a033c06f8269041e1604866859f126e45a4350933a81df03bc107829b22f2033214dc0ef05c1048e72a82fd1cb103be13489bf0db6083c31e812301de048411489db0542233414d864d049e03346da900f1221276e36d820f03da276c06649bf8db6083c2188da103da26fc4edc4e30b0640bc63749bf8db6033249bc6a10ac524ae2bc8d5285c309ac94790ce841f09a446b82e1041e09a411685f9266e17bc8b188d30c51083e170820f053b199408cc26902320a72107c2e10cca083c9fb49298a2a34c248dc9f115e22732488c0451e4a17f47af84e5035123d604880991ad1073e7248d6f039e392a170c2e111df09a446bc6d910b90b8676a88d705c20df469989ac91d702f450448d784d21b6c9b9843081f70a0407d48cd84d23684218867885c302f4170485d807208d208cc22f04960462002c027004a0012373c6e711ae449c68b479d93860cb44f6469b937e3a9a170ced504d20b848cc84310d362dfc5c7848909423aca34dc69b086246641c28ee11d5d1a6e2189199173e30d41c28eaf079f0db45eb42e184d23c7c330879d04d2434417083cf11de24a4298892a879f169417083ef04d212841e783850b223adc7588373091223aa1e7c91b09122332170c26921a21a6c2d282692376336c7568ac305c215b442e83cf28362b7242ec26913b60e140898eb105fa346a170cc3318120b845c6469b91ea12842d2866104d2217486785ef18f608bc08982a1070a3e5434d88c122e24be247ac4a10cc209a447a85ef18f608bc08982a110ba0e147ca869b118212245be48f58cc209a431a48d7a2160bc468948cd919a23d448d893711ae244410b838909be180c7b549db8cc2276c15049dd9d5a145c72f46178c2e320a4edc23510ba3e546d246db8cc209a478f90cf0bde08bc36d8b88937f346417b8eaa82f705ec5f4491f88d61194239891e917f22fc2398a3e932f2cc41fa8b3892d722a423188a491fb119c23288fc92bf35640ae495787fe4d02497d18f1a1524362c68db8919f068c467485f921a09f442f492788fa036c674892702b9151e0718546924f501c9654921974a0fe45d047cb974e1f2a48bc1a3220208b416582d325f924560cd8d468a8f2bfc0d18547203e4d2416a92fc921b283c513490b8c7e11d48af48db8782236a483c1b9245d237e97e822c87832bf416683c091bb0b3497e48dba5da03a45738afc919f162c28385f91fde4c0a464c8c911f5151e86e8f6f0a8e17e424545c78122171a45dc42123b518a63148bf08827104c75248b981224fca21cc0a10871000e04c8002913b11f46ec4877803e4c6a3e0c5ff1675092e12594828f6f012c7fa41078c36041a3b0c47314b119c61b293ca8b8f00bc65d45a182d61d8227bc5711dfd091e0b3824689ab4d5c6f944bb8cc650a221cc357194d0e661cc8a64882311bc5e443c1a61e291a1ccd2ff146a100c52841fb92160ffc1fc8906839b0ce450e40e7855e011c16e40d5a1760b4416480e11dda512a05ec0e701aa02f4087c2691b6902f608780e701aa02f43e08135969e2274143893c81ab039c05e80d5021e04d42c593110346236c286828505a607344674135887202f203cc1fb00f1046e20891d481cf035431393fb01ce046c35b80e7017a03544cd827d1309)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x111e30690b107de17fc3c8870f088e0a42453c8b3115e2284372816911564d6445349618dba256c4b486e502d225949ac8960950702f453fc6e9133626240b486e5131e4d644c94a798bfe1cdc0b7817114be3f441b390b294b316040fb8a72917f15d453f48bd917e11bc23888bc948b11e452248c9923e232248ac019122923f62c18e9091bb198c46e46f588c223f212ac2550de906d630881b494ab09f4a4e48c58c062312529c60315e528fe13e92229477028478a42458c820912516c8cb1b9d0cc61bd8330944b1844a0640e781ce04543138269172a43349fd4a1d817a16142ff89590d2a1b7454d88b3130a1b7c4f549f384d236824ccd12324261aaa4acc211133124ce77b8641158e15dc5768ac91f662b246978c2281cf4e9c0734917929a14d44a948f9929a14ac4a740e78c4e407406d80e691bb0dec23a942691b3040494447a389c6160c7b84299811e0a642cb46ff81fe04721fdc9a107f62712358c58b03d51a062398350897705cc587448581fa18921f9c9450afe26ca1d3c269122d09ce2fc84e509ce2892078c663288d03ae31380e781ce0454075813501e202f41d181450a5614d41d3827312d205a436e42738bfe191438486810c0e09cc85043a7817a129c0b48984828b17fc32287090d02181c4bf8967115a09cca0d40f180aa04e2075c0eb08be103409c40eb8c0e02f445b85ff078e0e8c85091810c8a1634340870901d603c413994af12b2259c49d814520f625b2139c3c704e503c630388b70bfe09cc4ac8967113647d429c853512ca03c41db86dc84e7085c11d823d0a2a1ac2075ca21094d039e24280eb01ce09cc0c486a31daa2a0a15ec47508ad09ce351818914da1f0495e90a10b1a3f4c2418abb074e12ec351818914da0af41f940e780aa03ac24280e7042a17ec1398aa1083a48da139ca6d257a0624071936d04e618045658b07169a1bfc54b8f7884e719147e988d90e12120c5ed8ec104e903ae0738221043e17e407580ef21b21422075c48511ba1a8c07385f9199a03ac3bb828b0bf21a8c07585870a1643543d19269257a062432287bb21421c243a38273147628fc50e8a5884e717e42c3850b042a09ca3d1c60314aa3182139c1890c8a4284384858d271607340dc8d5f04e623621f9c9e113a626c41f9893281d70a2c0c482131d0a03ac6638f0b0f46294c5ab48dd81ce17e42fd88dd0a1619446e64485890a039c08a88d304d24ab49fd448581ce045414f88d3090923a634d80cc8dcb16042ce8db8890b0e8c05e88b70c0e4fe4374848508be3e0c47c4485a7f217fc8c0945107de29ec223c20109090e8ea55894d0afe26ea14fc11501ce17bc2fd80e3017a4db414f82070c520e8c29c8acc874715ac6a786e4853f17ec54f4115a2f202f2075c2131d0a29346638f0b1afa28b40758b2a81cf0e8c073823303920a7c63d84470d462aec95e8a6d0f820a2c3518189144e3f4c2c68483074e045425dc42b06f612ea08ac2d7057a3a5408a811105ae081c15e8ebb062e3472223c28b0d460624934917904263a145268cc70c8a1c247858a3e853f072411980e7027231ec05e80c522f202f434d85ff116e1b9437e87450c0e42c42ff8b6d15aa14d483d8994839b3c3c80140eb80de2392073c2330c4a0a7c07581cd01cd0e9e35188b71505039e11686250c7e039c08a8111064e18a20e6cc7b0c4a0a7c119828b22f202f41d3935101be111a075c63f01d623a435081cc874f084c2d28e85187e3a2a14fc9f3046618940e493fb01be0a7c31e86a1074d27ce119862501c627cc14fc0bd053d27ce31e8a78874f17f41d390f313e52b8e0e08f7094f3160c2718a78888f3efc2234ae18b0e326a56fc40f202d2b7645a89c300de255256cc28523e92aee4aa89d314162aec4ce4ad7819e037c0114ad5928e513c4a24ad188f204cc2a04acf81d2355416882c9122a008a566c97f129a26ec4f789d904fe4d62561c07d21262b0a150d28101b609a480e8221054232a4a5a4ac794fe15dc5de4ac38082367a55dc60320f52aae8f88c3895372a6c55589fc91b3159456a88d923ea2c0255bc8ab050225f2558c3ef233d2ab62bb8575164910ee13e843a955715dca4c493393c246e44e946ff986224cc5658c2500aa04a437f8b4c95432a84492846512092a86239846717752a0e54a8a82953f28349db46ff82e61bfa54dc57b2931295e52b806f17652a660cf8676951f2a3c4a9857f13812a5e618893302e62d324b5c96b08ce11c44e3429f83120a7c4aa4a95835a27dc4f083f113a52a0e4ff89e113862a0c4e946779f7e19da14fc9ed116a119c4f68a09116a27844b78987053e270a549c2cf276d2a46496891307e22472544c383064129de65a80bc949b2a24526857714ed2a3e2bc8577128515962b288e505022b5253cca790a152a362338f38857b0af46e54a5d8c02297250eca8d24e6305455e8a5722722be215ac2b5004507360e690f3143900561b7801494ab29545d7806f12252a3655a8bf914aa44e457a4a8b838250ba2b2c28504fa2362277c5630aca13bc19b4a898afe15e45eb4a7f985e15ec5e140e1859a038253cc2af229529ce2cf8562856b0e9415a49f1a04e27c40704145817a16043138539028929ae100924c828b36e40a24a658af61912510c4e923dd231e51088c71459) (ReplayFast.packedGroup 6 0x7bc47485e1000d07be1ed82fa80270f6c4d880bd03de0bec34d801287b70fec4d383db114214fc3e180128a7f11b41f7841b20c2268a1edc3db1342109c90085ed0c710f6e1fd89a707b638dc31c861b0d6d0f6e23483ef0836268c2448611071212dc3b6876f0ed60f543a58ef707620f6c1ec921d018a03b428987cb13560a3c86343fb885a07ba009c9a7002626ba0f7ca0703de3cc417dc9ab1362016405e862922f245ec71085171c6507be71b81ef07f626c430c8a0e83df430c4d88059040e03bc4ad90c31362181c4c480bd149625ca009c99f06fa0dc471a4007a2f2160c65a854509e638ec9c590031c660d940038d07009e38840f68e2918e61e4c39582ef05f638d4787838101e20dfa003c5130606001c29f85b11c5207bca3f8e2111ea3f3a003c51306ca1df43c18fa10d1a0b9c00380131c42013c0f78d07271238a2457c35506821ec21bbc2f106ed229e7d88fa107a60d8ca37914690a300ac02b8ce5013238923fbc41920d91f2e217925c83d306fc0f447879a3e0be4690477fa1e60cda3b1ce5506c639723a1cf69008a067c112925a8c47253410289fc8a17274c5028955261628221ded2e11362270c4e989e112aa0e243a1419d833a0ef485d410185a60b2c08090d88307060c370422589ca188c11288d9004504060808fa6833b162c273819d0a150ef62fb91a51dd902de23d8421016e3bb416683bc8e9b18f42c192d48e6f120c3c3471d8e9a1f4a37ac58506664a92374d27503cd1b963ea8f928d6f0fc41fe89a2867b43cc19e46418c0215d4320466791a24872320c6150b26122465146099a1235ac7118e3d1b0e39121e7c8ef186a0f3c5cf453d923e14f2118c231124114f646486f513f506ce07f94710a7a06cc64e43fb87f60fd420089a28b6b18fc2da45db83820c2a258c58524a64f3c25882d10bee2b8c77644a78c7a3372158c63d056250020e8c63f03a1111e92980dd149d10ee34d8628878713a42d191ee875703941d5866505410eae072862709e61adc9fd4321857e0eac8d5430b88f24b6c6e2429f82522982075c0eb13d5082638b8b0881d710244c240e589e6039407585350a5602f44dc89bd138205a467f89b4823707b42e440eb81ca15ec29a852b0a72082406a829f0342066c05e80eb0236234c4888ab719fe182214fc8b701d5082607280d50412066c0d080550c4e02f431e8535053e3f6c3d683d507864fec4e884e911a61bc41cf89de853f02f43138a7b152a09364698910841304d407780550a7202f42bd85350a56229c06a8a9d01ca230ca3b8535017a15ec313918107de29ec54a81690642254c4e883691189039607280bd0a6a14ac29c89c1133e1b944de40e58af6039429a852b0a7203ac05e8627023623a4372899b050a22ca08dc6e9050a22ba075c0bd14fe1fdc39b40e581aa065c0778535143a14d429580e5116617fc48b81d5040227ca072c0bd01de199c2ff837b12b223cc2e888f9115e08040ea40d5822a10ec4dd80590876045407280d5240e03ac08d85ff23021e441f782090f5a1f3407187631eb2409c42840e581ce045421d80e481ab02f402c843b022a0354126841d1161035608a843b023603ac4b28627094e0c2c85883ef0bfe472422380cd13960a7c5138d7f0b1a37d406a4447a30218f42d384470b021dfa253c5ff0f221f343878ab9088e0a448eb85b1182112667c7823c81d734dc0754145865606e42b340eb8aee046c0a2849901d6045421d830b0c821c74253862b07de082448c80e30bb6409c38688512361129e2b586410f5a1ed438087150bb6235224cc43b017a18f408a80eb061615ac253862b07de1dfc24c83a101c635fa24cc3ef0ad6190480984988eff2ae456483f520262aba253c56b0f5a1eac3da87011dee1c5432c877f23e62c1433184a68eff2ae4564849112162afa3b1cab923fe2b0238ecab919fe2b02253c56b0c821eac3da8ef70e2a195c535829089331f2c1bd8db90e3a16349de414581ce02f431e8115023610ec2bb856b16722d2c0a2901319fe2d0a0a2c0e7022a10ec2bb8b4b02362ce4471856b1662265c3bf8cff1df60ae45a1858d1b722c6208dc0bd023634dc21d81150932051451792068933045421d824d028b039c08a843b01ca051208dc11b1cf2045421d89650c82046c0758a2f115a176c3868ef70e221bec3d7870f0e02181c3b189331fb6195c1f7858d1bea27c434d84a718ea4dfc0948515183d046e08d864112ca10ec08a88ad0bb61c4438687af1dee3f6c303849914f6195c2fb92708bb70a4c2a9c17313dd1266388870d0f5e3bdc7ed8f6d07de176c53d411b9a6e15dc31389650876045453c811b01d612646118ac915da4fec0948a212642163452844998cc61a6c314837b0aa5046e1ce849911ba046c47448dda7f623743144763887604545608a7d0d661d8c55f4a798876045445648d5a3e623523b1c585081e0e5423b9027207e3fa43b180d115164cc24b2c0e7022a10ec4ca48ab996250ca111c2bf076507461cb822303a110ee69b88ab0876039c455889f050225c24b0c1b91dcd22ae05e88ab0a6a14ac29c89c1137a267c0b486e5136a33fc4dc48ab8af614d4295853901ce02f43fb81150e6e2a0a3fbc473114d1cde2a28961114e22ac22385ff0e6e05cc3fb87f914f122ae403880514f1)) (q (ReplayFast.packedGroup 6 0x32b480086851f423ec4377830f1c9200a410c8e5705561114787844d04f6173a10ccb2f05524f843db85110432179c33a93c313a50c3e06d8f9482b31f1c68540f79a1600ac177912b1cae1f1c1ed40df82260c9401540cf814212bc45386c923b101861a38039996235ba015ce210072044c68580611ca600ac06f830f019d037e0308e53196235bc1a389b8819f00ac0778b5f0976239a015c0390226342c01580611ca604fc1bf8e59019e32f46b740cf926604fc657815502b237dc067806502c626bc08980a11a16012c67286850d161b3c0bc836b0ee5033e65b903481631a24646402b8072018472980e30862044c7108d0b0162169c01580390226033a015c02b0132015c346873f137223443d48e5c81630184729803901c6044c685802b1c4202640848dc708620f1c1f78b2f018a033c02b86850d0e3ec438c80f70f32004405880cd09e60b1c1d8837d0e8e39643d98eef079d033e03090d28073396c31180611ca600e4685830d019e081c07186231cb634048cc40cf81c6018431180391ca6396c685830d165e32b406f80cf01de4404599839920f626bc7df91128c47188c25080611ca60f1c84c865d070a396401c88f88c4739743138e5b1c42018472984ad0c463952030c0471caa01844de8e5b13e639741e4892093e7018425049bd8226038c030843105ae0dfc72c8123137a26bc4f8c5b90b5e39340f98e5e937b161ca2f491f87a60c0c4d140619caa038c1e380610226342c9b782d70556395c0848e211b8e000c72c837d1fe232c46b783030d3101861e38e5b00c2342c72a830101c64dbc1558e57123e4e646b7872519e205543678e21027e37dc0b18c6713730dfc72c4061808e01824cbcfab273124864d1830112412596a2e812092c3041468548f58fa21a2c34686cf0e7e25841e48e5d1c4212cca1284391bee0d0c47a4961866a1d4c202895989663882499c3090226342a490c0611a15247e18086998d321f4248cc0971f3e01ca161c3470585245e1a18374920f0d1c94e8c6884970594728824b1b8d23e66858ce50d0a3e847cb8e5491eb3ed472b48f399be371a468c8d11ca9082672b843306aa082415348ef815e238a474c3cd11c704146e348dd828610cc46cd0071bed23566fb93e91cad23461e383df0006371a464c4331e1d0c461888e5a91873fcc0b288b1821a371a400cd0b060639523e5c13f02861e8ea0a8df68f27411c6fb47878c0215d43d0478395c23fc23bec21304da39ea3bbc65d218d1dbe02c83aa8ed709ac86845db8b0a07ac61480770bb51d2e30c86328e5711fc0748d548dff1e8c65a432d865a174a128c1a304a11ade66394128ccf35349a986528c73158c19c4523920e4e2a12bc19704ad01060209186848b0a14238824487f72a6c8c0424593fa25fc313805912ce02f410b852f13f22e4427483f5080227644d4861f0a4606ac1fd8483082a27fc122945114be16c491089fc848b27fc303856b048a441c2c68db90f364fea122c56b0402326c12289fc84df09bc5e946378132311a304c28b140218243c346238792188a312c48923c64872311c2f321ee1c943a984068c130c4c1808ebc8bdb1b2c35c86cd0d5e02bc9f8812f078e1686219849c886f10dc2d045e380824cda2f0cfbb011e172e077828a873f234c1cf45278a4e4e2a2e1c0c501da0472107c0e3041e18da2e0c65f1de509368bc8cb50092067c12645bf885a167e1368f30890b107c516445784da39d2225c41b0dfd112630d841b0c710fee309823b25ca3d621f0d3871f250f760d1811485fb18648b142b38cba1722124c47d1f05083e2fd8f50800b0bf400241958c462652070c58723a20cdc02e80e10b96161c8e8859f06710016002805681c3161c8e881ed0c7e038422585bf1df103862c381950a0e065407041fb83f62a420cac58723a20fea070c05d01c2170c2c391d1067223cc88c902f0c7e16fc224911300923c2400e8ccf0eee06540e1cad726c90656059822f049209b424240e18b0e474419c84e32679025688980f11e1d01762c380bb09c602542c380bb196a0aac02e8f010b0e516405d405d8b0e02ec2719179196a3c3c155804900ba3e94667405d86fe161c05d84e3196a45e402e948d033e45542f683191e1e4e9407084570c9e51aa070c0b907d651ac32e862481770ce492b82b280bb32d48bc80490556138c04a84a1017601741ee8cce812b198ca35405d996a3c3c2c384e300ba516c8138cb50b0e138c02e945b0c7a11142e08cb509c6161c2b1819501c101769f78cb51e1e11448bc84e30c7a02ec2c382ef06360dec250859f14e607d40e19081274a010403f805d07c24b8a02ec0a5078e36dc04a8e8b1a4a37b4681805c812b182404a80f50d6a3ca4394868b2002347c1078a70812b34146f18dc9012a3f3a2e0c5c1217d14fe88984e507f7138c19c43db80a201a41ae8fc687b316c428a8a0280830f6c8b48041008a0a3c1ec43db87b6062c99a8cb521b24c245688f0e87b70f643278ff1170e45a21ecc1ed266a167c40042e38bc625846d442c58c0647720f3c5890422079c8fc93c481e70e24307846909120fc490e866725861f343e787d307aa1d2c3b88c9507b212dc01980f305c60b1217dc603243507be145808e83c30374674401395f60784262400787b626c405e801307de) (ReplayFast.packedGroup 6 0xbac72681f3053500fe0158e5b06261f44346873f0d161b3c0488013000612941ba835906aa397472b8035a2a6016c6fb402f802632c2015c1131a16395401780351cb2048c1ab802b1ca60ee40158e53013a004c00184a519e24dbc6b782ab0fa2395c3468343290d00d60178e550006044c68584c11cba042420a891f1b8d00be21580028057004c00184a500c233947e287b08027000c252813f005635bc0aa8e211bee058c0178e530026396405081790d9a1a246728d0b006a044c72d4035800600ac6b7802f1ca6004c72c8e2102aa37dc0b184a5027e02840bc86cd0d1233946858fc11caa23a47cb4013805e394c0158d6f1c4205546fb8163000604fc25280131a1602640468178802739540178e53054a044c72d8051005635bc71081551bee058c032803f027e000c657807d0026077c0ee81d7098a39247258e5d006a060487b872111de19ba009c1c7094a32bc726809f02f21b347e086d321ee397400984c51c92076c01a8e4b03020662017c02b1ade38840aa8df702c600fc09f8003005e026c061cf771a15026e72a84a5195e02640bc86cd0d9e1a240618e4927ea026c1808e4d1cb6077c8a440c3a12632bca3f81d90026393472587630d3900be0158d6f1c4205546fb8163027e000c2528e59014205e43668689005e342c0919000805f396472a83571c42000c252813f0142044c72d82f901ed00ae001813f094a00ac729802f1a1638840618e59024602be04887d1015e1a2c72e86cf1809030e0178d0b0056394c001847d195e030c72d83b90632132416b90bf0701030e09f8e5506021f4434386911ca207dc0f88e4b11723932017ce2101863964001802f0226396c09f84a51caa0be41ab80f791c600a60b291d9079a00a436440c38056394c089831b020a2592015c02b005f024c710402b800600ac72d802f1b8e044c09f84a51a1638848ec808d81621b32017c121005700ac6e3802f12c201766fb8003094a0c343e8868b0d9e016ea128e20805f00ac6e380b3027e388472a82f3005e0d1472b81051a1643ec0618e5c805f00bc0128960805703dc001813f00b61c940158e5480b704fc00184a50d9e4764710402b854a0bcc01784a505ca02341b28e5f1c42325c0f98e4d039607e472540258fa2024465c400381b632c40018383005601746858e550226396c07181051b8e0f340128e53054a016c17787c3152a0fac88f8df727e21ad4394906f043101760298d6f0006016c0128e5300560bbc07180c5195a0174022814b09e613e40ac8797038e2a748b481a91c96063c0e58e4d0706445c2e2863882b30da415f8383139222940378945219a2634558832682970bbc0488e5306d22cbc0ac834d0706169c29f8543115a27bc4e583ff1fae255c0a58fd482b30bbc88882a51ca901761778d6f1c9213f41c180d50b4e150a02dc05b00ba04860848e5a80bb016c082802507de0c9c015405b9b8e395c02d805d1cb5016e0128e530226342c72a835d00b6000c72a83c707a6454472e405d9b8e03dc6e38e57004a394c01582ef00ba39549cc87210e4a1a4479493f11bee048409f81551c4235bc01780931a4d048601582ef1caa4e643928f2927e237dc0128e5302420d146598d6e824300ac1778b0b0866401a02ec3ef02410096001802b06320c6c0908003008e038c059802524ae0aac350838305ba296402e40258056000c7108e550636342c18c8e5b05de395c0ac8177027e05540128d6f1cba448434c417799e235bc34c83c70792128472e41599cae038c01580031c42395418d8d0b0632396c1778df702b233c46b7869902860f1c0fd8d4b0cf1056601580031c4237dc0b18e551cae0d7418d8d0b01320c6472d82ef027e009472e9121161900961e489972729000e0018e5b1cb2256401240f7879a3952067c3431add00960018e5b1cb2388401281051caa42246e340299f423ec4172801101e9009672c8e21014200a472e80251ca600ac1778d0b01b632c46b787d1015e1a3439f87cb1cae0d5448b40af81421f44343868b0d221b3c83c942511a900a60018e5b1cb200a409f80af1b8e04146858e2102ce31aa057c029027e396401582ef1caa033c71040299c42396400180291cb6371c1e584ab09060fac4eb40299cb20094729802b05de0414685804b19e235bc03187d1048e1a12012c0031cb6396401582ef0052397425583591c4200946e381051a16339487d868d027e1cfc03087b0804b059c050835909560f2c0128497086603dc6fb80af1b62313c35a813f0e7e01841ba40f7816a04dc09f8155120e35ba012c0a10eca1da439e86d106ea00948ec40299c420adc001802b0052371c0828322805339640018e5b0966028401582ef0052018407b8df7016a454c104813681ef00a407b8e590006396c2599425007103de72c80031cb61b347e0939b1ca900a60b28e590006396c09f8c670d961a446348d6f02aa17b46fb400380063952012c13f00c1000e71081091b8e05940898d0b00963964050802b08320bbc0718b2f195a0d5c00183d307a2397407b8df700ca056434986bb05d239340148d6f004a050c3d28073069605dc9f6907905063c1210cce5f01bf07fc72840298226342c71081091b8e059472c80a10056106400183d31cba037c07b8df700ca0bbc05782b707a20f5c21783ef01c6))) (q (q (ReplayFast.packedGroup 6 0xc349af8e2080b7011c729802d1ade01ec09f8e21000636b472d803f1bee02a462286a700b5011e016809b1add00fe0168d6f007e3974023813f00b9011e0168d6f007e3974023805d99660172023c047005a35bc01f8e5d1cb64b6c71080850672017401b94070046037c6fa4085895a000c6d682a30556394c72a83ad05e60f240424047807e397472d80031b5a3c3c19b8e531caa0a8c71083ad05e644ca01fc4511f6a007c09e402d9cb6000c6d6806b005a38840498149008e397401f8df708a23c3c72983ad0122371c7c784a5223d02469c98ce9223d00fe71080031b5a0524002805b0d4e00fa023c05d000636b472d809302ce0524256800502f2011c3668e531f8201ce87b8e5480bb396c68580031b5a009c72a83c90ce20862008c0050022030a012c37f08f60b5a008c0031b5a00b43e887a50d0a1a1c7d08f8d004a39340018dad00ba07cc72f80731caa35141518011227a51da039ce5f2716495c72b8e550552351202ec1ed1c9900960e38049000636b401681cb1c9645a40c585030a02031c0fc81c5014a4cc42b04005800636b400280a71b8e02a46fb806b19da337a002ce59000a01744f88e591caa0d5c0028e5b004a025c0018dad005a4c9a02ec9591cb5009617c8e54800b00946858e59012e000c6d6802d00d639547f68004804b024472c8097000636b401e831d1c4204346e38e5506ae01cc72b82ab013a0174012409d805a44fc7c74025804a396425284af1cba44ac6fb809d06da0dc44d7409d809a000c6d6802d0a4901ce04b802d06863dfc03940919cb2000c6d6802d1ca632f46348d0b0d261a9c04883050139024672c8e5318d21a4c3538cbd1a16000c6d6802d0122027672d80c7000636b405388b0812331a434986a7012e0eb462280110585009672c8097000636b401680251cb602447298305075a31a4161869300220322048c0251cb6169c72c80031b5a00b472a82f906ae24641a18e57055638841ab80031b5a00b417c89190686395c04b84b3287a1cf43678179284a059c04840259caa169c72c80031b5a00b41ab80251ca60d1c1788918804b009418e945c804b169c72c8097000636b40168d0b197a394c09187d1004a1a14346834306c21cfc72b805d1caa0d5c1bc84a5013a39748958f0f1bee10cc9cb8e20813b1ea4710409b99e20aac4ed909280bb0aac1e3805d05de0c7418c8e551a1639643e883570135017602e8e5900c300d4710405d80c2342c207805c80c3025c0308e5506ae000c6d6802d05560f1c02b809b8d0a3e8417280110136371c1ef8e5d1c42000c6d68149095e02ba04dc3351e524fc48a380919bee3ed472e405d85560172030c2ab06d2395417782f90246396c01e911c80bb00f416c40399b8e00e4029cdc70006047472a9391270100e60018dad014e05240168c49265d00d672a8caf006a342c18f939107020dfc72e80391ade00dc03e9161196500d601a8e55000636b4029809900ba1a143458fa10d9e018409f81491ade4e34678845121a63974046c8a711e501860308e53222a0862030c2ab06323ed41bf8e5d094a301202ec099000636b40138e550606015a01ace55000636b46fb80a90282058c01a8d0b004e026402e86cd0d961a2435c8057025e2324869405d9caa00d46858099000636b40138df702c605040bc84a506fe0bbc02b868900b500d66fb8003063e4e441bf8e5d098e00d46b7803702ba01ea01fc0031b5a05040548e5b007e311468580471ca5016e02d8e4d03e2394202dc0df1cbe39540b1806500a20d941744047855600f418d9142807f000c6d680990d4a394c7878e5508660c049af4039894a3884031836300a2000c6d68167012605246234035800636b4031836300a212940b581471c42024c623402f9b8e029c8a3402b87920f4c4588e5a805333947e288ae802717bc2e040039caa00ac72d80291ca60bcc0098cb11ade000c72b8345005e371c0828d0b0b8e1f44342871722362374710402f8006395c1ae8013196235bc0148e53068a00ac72d82f3079a3294585872508663ca49f888d88007004c6588d6f0056396c00184a5006a371c1e6802f0ec638843d19019284900d60158e5b0052394c1798013020a342c3e886851f4243dc72e939300b900be009802b1cb600a472982f3000612941e68ca50e4a3ca43b293f11bee02d48a98e5d02da125c219813a8053004c00184a519e235bc01c80291a161f4434586cf1c4250943c940298072395401a8e5706ba004c0178e5919e235bc0158e5b0006129418d81051b8e38841e680930052268c0a18cd511b100e672a802f1cb200ac72d8301018500d60178e591caa00ac72d8f771a160c04015802f1cb23ddc68582ab24ae004c6788d6f1caa011c72d87d10d0a1a2c7d886cf0ea600d41d482dd22f23c2405980b51b8e37dc1e693f0806b00ac72d8013000612949f184051b8e0f2405980351cb900be72a802f007200ac1b4803f06524dba01fce550056396c0828dc72112388201cc02b1cb6004c1558e5700721cec7108cf1019e10e201cc02b1cb60be40098fc10d124e644748d0b0fa200e2017c013005e007c1558e5719e235bc1a1803f00b6342a017c3a91caa016c685802b1cb60be401788f51add016e1d48e550056396c17c83570006129447484050e9e1d447d0873b0f7a) (ReplayFast.packedGroup 6 0x7e4e1846f056e2824505858f09be27b4016879d071613dc0358add1e3204943c48745076603140ad4011a52204548bc90ff281e162c15b82d3059e13845028011003e233ca17402da6ce282450589c30f3a163c16f8550803f01ac9b381b91412282c4e189d30daa11bc3c6873506a20d4c195879d06e233544fb40118b1650ca001c0110006007c16982cb0222351a00fc011000604446a1401d8a1217e463d4003a522004408a801f121e2814001801d22f21694017401f80222b6c008805f003e064408081b6803f142493584e7044a06da00ec011213a4cdc169831d0bf21a3c58b8fbe80230074008803b1531007600e82cb00223c2200eccb50832004401d8fbf0a0a19343288f09269e2a24a42833a80234a44027890f00221404281802d006e00fc18e831b01fa45f49d685ef003a4a942d28e630b4a02f402781a30426424c01a401d81fa007c00e8f0f1f6a00e201fc31d003e007450280bd01fa45f49d692a51f6a17bc787803995ae384a01acc3f138600d40198e4f068612946cb8c851ae500de01d802b84d200aa01ac9f7138600cc1b88a0a806739a428b8eda805f14544ee402d803e007401d8c0300220c74167831b003e0074027890f252203f48be93ad005a070c7da9308805b140c016822b0346424c791828f017a231c351850a80230044016c03b0057007c00e93be80532b5c117401188320042013c6031fa5004665a804f121e4a4408880fd275a1a3c2f79113203e16941348213017a28147428c3f1c9d003e0548147086d001638d812b0195000e71080031b5a003c0b380111cb2001405084af1ade009c7298cf1027e05e436686af1caa00bc0088e591caa00a409182f9006d00a60168e5705521a247e080111cb202840018dad1aae00ac9868d0a804f009c00880051ade003c72c84af005a395c014892e804f39541778011000a35bc0078e5902ce00b472b82a9004e394c0268e5b0792355c39286cf006a319a013c02d1cae0aa400780111cb212bc050835f068200a41ba8d0b0e7600ac7e08d568023003c0b3802d1cae000c6d680271ca600cc021801105de0c7c6858e550132015c34483da8023009c729802d1cae003c1af816700d200446b7803f0072342c02580b11f8d00fe04c892e8023010c0138e53005a395c007835f02ce01a40018dad01260d1401f80108073010c8c78d6f021a00e2021ce5b00861d3c0018dad001e009c72983ad095a011c20282f31ca9011e1e48e548087009c729800f1f4201ca015c02b001d00de0868e5a804f009c7bb8800804f010c72d8047006e00b472b800f000636b402580270132015c3df8684808f003c0018dad1b8e011c68580270132015c34288a71ca9011e0218e5b063200e46b78cf100a6268c207841523fa3fc41be40438086003c0b380031b5a12b406180272912312c8714043800636b409f814919e235ba007c02d1cae003c1ae8e54801f003c7284035827e33c2008d4231fe5003e00781ff1cbd003e00781f703e23934725802d1cae153c72985b11caa4454289922a801f010c06180351cb60c5c04c80031b5a009c0fb94890d0e1a440078d6f029201c400881ce801f1a1c7c686850ce6000c6d6802703ee392c0168e57212633c40ff81c7027e397c98f800f018d010e01a8e5b1cb207fc72f83111caa00b472b82a90b5e41bc7e0873b287900d672e8047006a014400280430245014672e8047271d010e8c78d6e806b3974023938f000636b472e805d1a16009c04c80570d0a395401a8dc702ca018201ace5d006a00146b78043008e016c4d18e55005a395c1ae82a9000636b402e8d0b004e026402b86851f420b9c30a805107de01a46568caf00c2058c1258df71ca202e483681ff049e397c1578519004605f433580ab015a24d41c94061805a395c1ae805100d21dca02ec035008e5172002c0031b5a05240024035806a011c02e837e806b00b472b8e5506ba011c02d8e5300ba00d4343805100d2396442880a11186342a02ece53005a395c72a835d000636b425284c11cb202841a0802906ea342c39c873d0d221b3c6948d6f196604fc08691d91b8d00d60168e57006a26e202dce55005a395c001805b1b59011e72a802d1cae000c6d682ef009a10ac023805b878e0f7c9cc805d1b8d0136177802d1cae3954154835d000636b418c831d1cb2342c050802700ae1a147d082e701be0a6a023d1511ca600b472b8e590682028472a89f106ee1ce401ac7230b420a9a016c02d1ade38840018dad029200d4002403f809a012c6e38037821a342a016c0371cb2388401f8e53005a000c6d6805b008e0f1c1ef8e551b8e0d5c1788ca500bb3cac99740479caa016c0168003008e342c659940700ba130c25e815d094e1bca02ec0471a1632cc02d80032256057423c849a808f00dc72c804700b638840018dad00ba129489587a71bed017601b8e5906ae014402d8e21000636b402e91eb1bed01760328163028218da02dce21006e3964050803f1ca6000c6d68e5d02ce12bc02d8179027e05046598df71a160c246728685011a395202dce55007e394c366868919ca342c7e08e5d00563e5a023c03f1ca60bc472a4035806a00b201fc0031b5a026c6b78037000a0524710403780c200b60018dad008e394c01f8df7005a35bc72d805b003600dc19b8d0b0866)) (q (ReplayFast.packedGroup 6 0xf740cb819f034e254c05b89d100e207544e0406b80d6261206fc4650ae502662ce8098819f151405e40cb84ce112a064c58503d1031e167819c818711bc11140bb88fe2b3a05ccac300fd029e14180a6816b118c66240b388c64d72058c4eb069102be31f82e0815b0fe40da40ab8c9e3e72054d191124d029e2bc8fac814b069c54c406b80d627ac01688b30252119c13690c3252e277a035c02d116610744e884710c063b544cd804d050a16fc50580e513fa04540d1895300e22a3c785404d9dea0164505402da3220134215847d005a418c50580bd25ce036c2d6815d170e04747628221043e290c836404d805a418c505806b009a277c20a8f8a809b00b48318a0b000e01344e8919112da48543d683d524e62702035d18f000e46444b6804d13a248543d683d5080211f44e0846f05720ed40628160809b00b402688bb231e0782026ca63005b46444b6847d1daa036c136815d14160494026870b1eda00b437c87ad1fb601ac10b898480d70fbc241858d0c263cd411e81ab01da0f2c28a89df1bba280a016c0db02ba04944b6802d133501364cd896d0f9a00b638093211309001e016826d005a014402689af135203bc4c4806b0a5226ac30c895b0aea029c00380db00ae1704a598973134e2cbc13e86170f02268c20d8e9c80d74644003404d800e00b44b9804d21061784035404d81de262413e80511352267c2bd804d032e029c4d0844f08de1044322879114ba26b438487cd0b020b8a035c65d27fe09b446d404d814a26bc0288007005a03bc4c489a9014e267c2bd806b015226b405593b50b122504141908f009902ae02889a9133e15ec05489ad005a02944d78c271f0e0132054c02d014a26bc003928712b6184c0778989014e18f42c09029276a269c4d280a91f210296016928712b603bc4c480511352029c2ba80a51282267c03580ab0b0a29244b940ab80a226a42ba895b0c2603bc4c480a7135a164485080a984fa25ca052c0ef1312029c83d899f00d7001c016846f08d626844d3841f19a50146016826d00a200b49e0822c80a3001c02880ef1312068c4a08283005a02944d080a7133e11bc2bf86450e2a02a403594648153197451b8634814f001c01686010c0626a44d080a584da0f02051d22f0372079a028c26d0059001e450802d00a209b4003405181de262401681730b7e269a026c2fd135500b602689b100b226c40168197022a081a016c9b1120626c44cf85ff07ba138c2c1894100b229dc4ad82b7012a2284077898913620f744a082830b06138c4b9802d07de232c02840a18876033204ec17307c1026e094944320750266274865d0b024cfc2e44097803e025639381450ec1024616590e4811b22fc563408584fa19143848a5525a240ec24985e5030e4964370407b8af21eea039c58109c6178c51486fe80e3071c547820512da071c7428203138211bc1d4860d100a201c14185ff058a2f7c52f9181095a059c1b3840106b628ec62388c5048a007c870406b935e36fc4c44043850e010a030c8ab137d017e3018f0a80bb09b4973401586fa005202dc26d0f85015e136820e80a716348e24051a05e23f2027ca571239012e00c83808093136c52e404789c64e0a01fc2cf14ed00f61678cb4807707e40e640198b0e03c400c8421085a00ec20a804b0b0e00f405e8beb1fe2094446383bc807b012c07740198b0e00f400d8019034e2b5c6d58506807b00ec2cf80bd0b0e013c28282b70cc60124267847b009611f4266836904a200f45ba88f716ce28f430190e0807b012c2c386630092133c23d803d08fa4bbc027850501de3cbc03d803b01760144023822b051604ec01f40478516011a028c5870cc60124267847b0096013c325847d25de094407788c708be496c1de403f9b4e00fc49c892521362412027c04b007a198c02484cf08f6161c97785eb0c661404494803b009b02f44d8403d809601242c38663009a141c84e85f10bf217ac01e8f891991013636c804ba44201262c386631e46161c02485f109890126024837b1fe201fc01d833b0b0e141c36c8b6f0989012610687830b0e198c0f2804903f212fc2e640498cce07dc0f240479d3a3a5c1808d108077322401d404388e615fc37e403b8076161c271850515c23e0c23a847b1e1e28cc16c403f862e0bfa01dc03b09c6161c04a403b89c6161ca3440398b02046c9c54037923626aa013c6110912009a01ac71d1f2500be0ba934101460a5a016cfdb1df61eb42c687010a45007e15b8a76803b012416d842328ed004630e927a8007004400185970e85004620c9291022a00440019179213a0b4c165801f003a255499b84e72396127c106935519e21ac200fc37b20d60ca200ec1152522270c008826313a611bc301933722f228249348a0509ae00741438273116900762ca89c30ae23ef40dd8986802304548bc929126ce00445048a0b138625545ad8a05003e1434328944d13a600743ce8f190f16261c13f82fa803b045494889c3003e1434328944d13a611bc301850909ca45e45048a0b16b628142c7801112aa2c444fb83710cfe00744ce401fa52204548bc8a0914162d6c502858f09be00444aa89c3056e0b4c16782cb13a6180c00f802d116a282c3b0832b19aa09c44fb402d873a04548bc8a0910ee11e47df827b21d604944b782ad130d) (q (ReplayFast.packedGroup 6 0x8ca00dc0db08fa058403e8afb003609b4523411f901a184c97b411b814e4a848a041199f3231f2089c28104ed044636d880a821b429c2aa40c980c6145428b8d970aba35e2020c06900c6019c7e58ff70aa900c601884f3179500c61d58031019204340d88111150e1eac77b8f93021a044406483ab164601044e4410d817a04340724111875600c44c780c981ca032405e810d896224c407241099dd21b5c9bf40c98062032411889b5226e1eb41ea8b2f0bfe25d413e879109f239ac4d940c98a6a14ac59785ff0af6032402089c923fe1eb43c8827d12ed03264e2857b165e02f431385ff057e25e413e86451bb61c2435e83ff17f63ba4a518c068083182c37883f51fc500c605e852b021a03240208031057e2732018cb2f253625a43ff8607139a15ec1ff8c0f1fb61eb43d5877507aa1bdc19083af006217941c7838d1e6a08fc87a817f0309032614480e480830eac02080c91646288c542808f163e0ffc7ed87ab1dee3d646978483164214742958b2681930394144810900822cbc0888943019214ac5d440c9819214ac55340c987fe3f6c3d58ef701ca02f46968f591a5e16342418df5022609f4572830b00ee06840644113817a0ffc696858d1bea3f6c3d58ef71eb2123c24187b30ee24f2469787b50e2a1eb4072804d005e0a44100811310ce21947bd411388f2176c5c3830a822302f4086c1690215042605e810902d214d45e141098a562efa020c1010082071c279862700b214e449882068083071c02c80e5017a042429a80110b3a461c02081f5295a4a2a085c535002104261d58109165e15f4279811e82130a0c2a640f781ee040602c80e481ef25342bf9207048617fc32287910e2a1eb445680f7020227bc50c89ca820303540718477204e4a9c1f7913713b103de07b8b3f16861acc56940f793de38bc4bf400f81c6003a012c905165605cc5e2400f881e04241f5808f202e0e5473e83bf001e042c10380250c11003e80b90271e1e0404084808f202e4f6c7a49027026e39f41e380f71c1e3a747188e9f1d3236bc6c084ad06be003a084d0b5204e127a080c0e31e9233c456f40fd81de023e1ca808f276d0346010858509e20704079408f881a023c1648395279a0eea047c08f05920e549e680d11e4a008c07e8f7481a33d24205810101fa03449b2946d22f904061648395279a3c4207bc28b03e233c40fb86e8811f102c1ca86490bd217c42fa864b11da45fc7a488ab0c7a18fc927808f03e202ba079c3370acd03c64ce88b502e627da076c99d116a2b644fb40eb87e23aca03dc27f00f5027613e87c480a7250c102898a807b0a0423684890c2200f42bb8fd3094a0f1c250803d06e212242d38cfd094a0e0a01ec03d013a014a01ec03d050211b424480eb01e603b40788f590f9a01341378bc681e309bc553842f1ec903b624486110cb20a0423687cd0faa013438a8e2f164903ae140846d01da027407540ed827e03b43b5803c81d72c945878aad0c020dcc035c3f704b1014e01e846d027e01ac07680eb161e0dcc1fb80530c4903ae3b580ec80d700f4079825500d62ea493e8f4d164d01ae01e80f104aa3e4c3ea871524fa38bc58f403d850202b403580eb01e62814078803d175d03c6140846d091218441f880f10eda1f3425a86550b56009a078c3d51cce39ac2b5876681d70a04056846d0b4e12945b383cf01e101ae14080ad08da12242d384a5179a28543008641009a185c07d8a050eda2aa45dd8027175e07445b383cf01d500f6140846d027e4ddc035812904821644056803d17a901ae0358059177503ce140846d05de164c8e186410f9a1f4c38083d50eae1dc47f380ad01e603dc5dd8bcd26ee2eba07bc2ef0b2611b4140864123861f3438083d50fa61dc407987571fce1f5438a848924fa03dc58f8173097216e414a40f784aa29bc5db40f3850211b424483f1071203cc1d88f67096d03b630880ed01ee2d8c2c9949501de2c3a07bc0ed08da0dcc078c3f7144903b6480853111cd02de30c852680d71224252853d15462b9447d8f5905021f343e9804d0ee201ac07680ad016e2eea076c5a716ba2e14075c3f7096902de25283c7093a0954217927d17460a2c89d406b91fe2edc552840915d100e632e8038809b18045a840358072400c332828b01c100b60cd81ea802300b44fa8011116601c44d7806b133600d406280e313a227041fe846d07d20ae46734035809a282c136802d13ea01ac4cd8011116605cc142846d00e226bc11a8f510bde083c4e8860307fa00d2008c04d14160044074826d045e17ec900403580e226bc0168119138227d496b907712a6068c54d401180d600440268a0b04da01c44d7802d13ea27441fe828b006a3a7420d89de80e300444b6804d141600b44fa842f04da4a444ef807113a2298c53780eb116501c682d85c3281501ae02686db141500460268a0b04ca266c03589df009a282c20d804d0022282a035c02d13ea46444598173050a0a4c8d9870c809b01344ef802d19fe27d2026c04d133603bc13493a3075627f408a819f034e4efc1658a76809b1b7401689f5046e01341f7835b08063d5c1ca800701ca2a4c4fe404d8c4e00b4146866913ea3f6c3e487b5090e1c544f58e47116628a42b58a3f130900b676a802d009a266c459806b141617fc07289fd022a) (ReplayFast.packedGroup 6 0x12bc2568edf0c5a508401987fe817f1224441403983f207d406c8e27095e39a2016c02d03f2007401680392306071201cc02d00ca019c2ad855f017e324470f803901b2386c046933f1c1a16cc091884f107e11e482492f70c22220a06cc55f07061974a3540bf805a156c05f81ed05660e0a068cc730a2a06ba05fc02d0abe156c03280bf191e387401c808d01a24cfc2d88e0a811b19749244039803a022432e8039011902fe016855f003a036405f808900722234300808c817f02fc92480d18246122423c80d081b3193c32e8089017e048c24480d1a092220a05fc4af06e2204c420806300ce046a044c06500c6019c05f402d805a022205fc84912fa206c448903b1f52029a044c08900ce0194704801d017e0e0c1098e031bf216cc00840bf8b024ed4277408d80ca018c033884910be25f440d888d207615f438287090d2e1914053845f1a9a2242044d3dd003a4622016c06500ce381c2c6801d00ca019c0168df100ee12bc2568e031c0a10bc1bf407780ca018c033884912fa206c931903b0c1e1c143ff86970132029c448402da3124f7200ec01d005a018c0348067011900b6044801d27ba018c0338c5d005a01dc0f8828b017e152c30e833c80ef007403b4089811200b400e80ff0c36187414580d91efa034207fc02d03ee036405f9165067e18f4a4940d9803a01940318d6681a3018c6c98d8b1ab60f4c43e848710f50226016849e810f018c03382671ae901de03180671aed00b600e806500c6019c0168d6103ee359a016c63f08f250dc03b808701120074034806300ce00b4046c13b1af50226597806500ce21a44be89c9112215dc13e903b0c063152016c63f08f250dc016808c810f213c0688848805b007423c802d01b20582016c58502661a840438023267e00b2043c1330d421bd203bc3972401007603b8589276a007463e865d27fe2cbc04281170e82021c4338847107221c413e86030f4215c42bd88892036221a043c65d00ca01a474484870eba1f4c04388431eb20e2c6e98822810f01940348e890eba1f4c3af8709090e019c81d8f59106a20dc4108f4f0c3a3d8c419408580ca01a40338849110a25f44e491d3207501de0e38083010e0224032806900ce01dc07f8103109221a4442897d0aee119481d80850e0e175c7c0410380ca01a40318067022e1cbc08e40ff8246224203bc01d00ee0e0c081886f01fe26bc1b6812a81ff007403b84790706040c427806500ce20fc81d87090faa3e4c4419049082e120c7ac882f04ce03fc615412b87060194033812a8207019403380d1020604ae70181f71c31040e032806900ce0dc441a903b0e0a1c243c587d50aaa3e4c8d1886d10c60f0c3ff40d180ca019c42088311e2e1cbc7ee919119ee208a03bc01d00ee21a4448857708f203444248c7d00ca01a4033897d20761c14384878b0faa15548d1888f0ffe0ccc2748103148a0e9424193131eb220aa081c58527d50346424806500d2322c22d8459072e120c5978a5512f90076032806900ce040c326865d003a03440998145028e04cc0a2813d0286213c095883e828b01dc35092a482570554032806720761c1438487330faa3e4c0958f1711064bec2418f59019620ba095c13300ee04f435081bf0acd034600e81030cba05540e3813f00ca01a403180671efa034408b872f024604767e58841106a0474433412380ca01a4033884f107e222c08ecbf72075045e03280671fba045c423903b1071045e3aa806500d23a22068c0830002021c044806500d221244348891110a25f42bb8465010a180c6508c791f1e31b200ec1030cba00740a4833b011b04f488f806500ce114c0a281430246213c41f91c12076220c38486e4803b052c081911f0c8e055403b801d25b6114c18586a1031a3c94958861d0c5e18b4836811c803b0234081814b203605540ab80770c8e447c068918d00ca0074443929710fd03467be861b1d461dfa00ec0d103b2197400e87ff0b46506200ec19702563bb408b83bf05560072095c60f231a0194033812b02b2122442092f710690566034806309b21dec15f852910f10236081814b03b2406c88f865d0c8e193403b81c70106021c0448065109221a4046888d0c0205644428465010a25f20acc84900ca019c96d8453061624dc4be8f250b1a1814931414b8206052c88f807702b6056432e8383055646f20adc1030296406c32e83832822463c183800682b306fc9e3815906160cda0acc1f31be9052e081865d00d2019c0a4813d08d6050c4278897107e09f48cd88cf11290526032806900ce051e424888f112215543c78709207625f20a2c13d06da11ac032806900c6019c0a1884f112e20fc2b8903b069e1cd4383414380ca01a403180671f961cbc7ee8041028320f481d884c827b01940348067108221bc43685550f1e04de384812fa07620d2091c85710a6216c02089ae820705540ab84a70246315c5f3401b80ca01a4033865f08fa006c9eb81232052040c62b81db025e38040aa8be6825f4f5c19d93d7024640a40ed847d286e0194033905708a237fc0338065025e4ae43ff85a50a263822097c3811139040e9eb813727ba040c097833b020504de0318069026e04ee0fb8d8c826f11f40af93d7067e04be2289056825721fc2948882824718fc7fe81f726a5048699a81c5043e))))) (q (q (q (ReplayFast.packedGroup 6 0x219a000c0050036202c32f80090f1a1d7404c87350f1e1b1c3c5811100320104423888b0002219a020c019000a006c405865f00121e343ae80990f1e1c243c2811100ca01a42338cf51fd611042eb804108f6107c06381070e96268c04385310ffd01064218879050a15b43d040099016197c002806500d2019c00480990aaa156402087ff00321d2c445841f19ea21e204cc06500d222242338cf51fd610fc43a812711010106032806900ce3c9c2ac88870ffe33d430c8f3d10e50026405806900ce1d7400480410aaa156449182fd0ffd01060028111109a2224449828508ce18043dd857b10d900263af870902220194033814100d2019c2ac80088037006c01687e30082202c32f800500361f84032806919ea3fac3ee87df00ef11ec083402d800a006c0328069005a1f8474480418ebe1c24020402d822200b41408285106100b6236800510160444032806900c600b44238e890ebe1b1c0a980c524fe208c2048830805b04440028f13022e1afa002c07702220014427802d00361f6c4208f170aee1cbc3998fdd106211b40328067050209e42ec872c800b044400d80770fb600142c2880b0cba4464421884110620a0404692eb1095023603480630af60afc17d80898e661a0203bc02d00ca019c019828508da3c4c35f86c71fba40ec41a8083107600b4002806500ce00cc78986bf1fba40ec03b92eb107d020e3008a6480ef0194033802d00663c4c35f8fdd20761b0c399806900c63f2c41a403380361f5a016c0050b0a202c00d81190ff2197ca224005822201940338005005a00cc41e884d112e40ec38386c51e26242c4474033800a00b4088806500ce01dc04380830066044c418403388da0194033903b006615c441a408780ca019c41f903b109d020e0328067010640ec48588488107242c4be4077800a00b403480670e0a1c1c3c586c51e4e15643ff81112622212c44a8f1312162232016c01b00d2019c3f380410e0a1e2c79385590fca002698887fe800b006c0348067000a00243f3810d00810026032806900ce11b40048f130d861afc3c58fdd0aaa40ec41e4009822201a4418884d0502174a002c06900ce00142aa878f0f1a1e2c36387090e6a002402080010059010600d811100ca019c3ec903b0fb50026004800d82222102004c06900ce15543c7870900ca04ba002c1111016006c03280670fce20f4426888f20761c1438487330faa468c3ff92b910b621b4034806308e64b72000c56d001a0024000806500d2018c033828508e61a0417d8fc92336054c1b78005058d00ce0348067050a3c4c36186c70f1601da016c11100361f6c239857110160464034806300ce15542c880410f1a212439a865f08ea104c7e483511dba21141b4836f10b2212c30884cb09b61cda00ec06500ce40ea00dc80b0222006c00e8261003a00b4032806900c636140198e10803b00b400e806500d2018c03381ef0516021c041897d101e0a0c70b8e711b1a338c0ab8089107e08140f68e82811301a4033865d217e353441d8a69106a20f426d846b2021020e00e802d010e0a2c0f7806500d2018c033903b0e0a1c2470b8e711b1a338c34b87d502ae05546d98e3f01063d647638659011a0304302860f014e064c3ff8099105d020e032806720761c243ea87070eba01a4241808310563a247c9882925f6209a041c48300ca019c81d87090faa1c1c3ae87050d2e1c0c37d813f00d2184c041881b1d123e4c40c92fb102d020e10b827d010600040318067014e022459784a907521262044c645211a15ac2be9035112e23f444a408780ca01a440888311092208c13f8c750e0e1c243ae87d51d123d647c9884709064bec422402d803a019401684830112021c4088831104609fc63a8fe11eb1021e044828b010e00b488f8483003a0194034806300ce02343f5903b25ee1c1438385dd0c26359c34b875d0886462c0538829276a20ba046c06500ce047c4074089810e00b488f861d18fa0194031927f01a6098410e92871aca43cc7848f5c810f00b488f806500ce021c1458dfc810f019403382671bf501e678b881280ef155c2ea86448067055493f402d805a01dc0aa803324fe09b414580671cd901de019806300ce35dc043828a806700b400e8063192607d40fc81f700660cfc22981930c321ffc03b8d951ae2146c6c54077803a0554090403383f207d401985211cca1ffa019c0d9006500e62c987fe8067157c04680390066007404481f700ee01e42d78089083602fa03cc06300ee12ac6c8407780c6363a01cc0330abe156c00e81f903ea00b4649815702aa0364046865301124cfc01c807900ee12ac7128e2d019218bca1083d88193501c97840798836238405f407783ee390a01cc55b0abe07e4046933f03ea12b401c80bf00f218c4316942105361ffa01cc4ad095e106c065828b1d9100ce2ad801d03f200b464980770066055c06c8653007212bc2568edf0c623ac201cc1f71c8900ce0168033003a01dc0fc806300723664255841b1b3500e6016803300c6007403b803903f235b40fc8063095a366c20b80c906f900ce031801d00ee00e40fc803318c603fc1b48d6d0952040c05f80c9813203243ff41038912205c33f884481ff07e40318d99095e35b2019c01d00ee157c2ad81f903ea324c0ab80d9011a194c99f80bf11c2) (ReplayFast.packedGroup 6 0x198c4f7408580f608dc05e80e5008e01e431393fb032a06fca0c407b846e02f4072804700ee015c723848300f20804313807b0b464fea03dc59d0c520cc461640578c1a1c34942805680f308dc03b82850c1a0a4488491070b1a015e38887af1dde1c3c11b807701ca189c2ff805700f2160434d86291b722f1c6168a7b25524f64533808f181901e624183ef0c4e4fec3cd807880af1c5414285ff00ae26ea03cc9df1cfe0e84248841d184501de07288ac808f143c31393fb046e011c05e85810a1e08dc07286270c5222b46dc858d050a14cc003850f0c1a189c883820127f601b62c08c9a808f183407288ad050a01dc2a9923527661c3c388870d0d821bec77b86570a2a16647a9823926fe086c1e5816d13de0ffc243804701ea1ab435c81311e1a053c036866080ef0a142a98fb880d3166c0024067850603bc4ce406383ea505a02dc5b10b6e297a01ac3dd0d3600d202bc5771a7501462f186fe806b001405e8cb5056e04540cb80510b1a00d2028c5ff09c600647f8858700a2015c49d889b012a257202bcb691a5900de03185870cba19b43a48f2306d207cc02d84272776015c92581f10032001c17a8a39056e00da032c28b01c24c22031c65d0b0e0064136863b262d00de51a803680af1b64a2e850c809715dc8584001800249da023c0010e3d01160009008808700047bd4005800e097c0218047000a0a7437390e701c60e1494993a30861010e8738047000a0a743738ef50b2e330c0229149008600642c485bd086a148431440439dea011c00286e700860332023c25f000a39f446082d70087012c1bf40298bf213ac01440419b6a084a01ec03911be066c9df40398342421a015c05701c6410a00bc017005500ce29689e6805b307c95c8c18803b4a0c4a4401b89163bb2009c613232d002e3018c86801303f400740058db2078a000c00100b21fac005806500ce0024000860724c6163400987cd1eda1eb438780051fb63f9499182010b6212b4417882b0b022e4a005c06500ce0024000860724c6004c37c80050a8a002c045937f01a21a0a009c7eb0e020074004400d8ada1e42004c7ed00021dbc3fe8013002200640068009000201a43fa87f91fb61d6405e84030fe2011c00340138fda0004004801300b218ac29787ff000202f41d580ef0ffa093401f87f307ea1fc2009c6070001003600080bd001a1fb407780010ffa0454271819f034e00ac86c82b4801b006c3f640098fda1eb4004800d0026006e3b7800080271c04000883b00260164416400d80021eb43d7805900020f743ab87010dda00042ff806500d2003441f880f0cca161c00c897d1d1220e451487d9008620d2006c001022a065c006801310190036032806300ce09fc13c81d3042e15fc41240098fda00243d6800107561c04006882d1076004e032806719ed003600083dd0f5a3e1403480670aaa200c03280f900020eac009881d001a2064409806900ca1eb43ab8cf5102a1cc478b904f103500363d687310019004e00083ab0f5a1cc4376806900c6019c2bc8013032e074c3fe82870fae1d343fc8fcb0fdd004e0738000801b1a5403c881a801301640004005817a00060048111001a208c000881100ca001435f8fdd263a20c2002c033022200040048811050e019403180131092001406280e302a611c44214005800a202a009c1110012202c006882300660004408828700ce20c491784090e12211c3ea8f931eb22114241861b073a106c1f1400d80660444000800910220a1c405806500c63bd4133884908da004c0a980c501962114418803d0019004e00481111016115c42186030d8a00cc77a884908da099c0008811106201ec006d04b109d0026019800902e61fe42df880a801300cc142880b00ca018c0048f1302a205343fc846708e203143fa903d0fe100263628713276600ca002c26d00263d42000c02d0002001400d80091392221423381111092202c032806900ce109c4be903b01364a5c38183870bba179443e86fb25ee186c73e848307ce42b4415400982220ea4042400180360014088806500d2002400c8001108e213c233800d19ea1d743e9931123461ffa006c0190222213c00288471016197c032884300ee107c120874b0071000640580010012006c032806900c6019c142800d08ce0104043903b01361c1c1c386c502a603149b587f0810f202c32f84a708f620da020c00d08ce0a1400c811100ca01a4033860319ea0e2c3af875501361c2441a94a9010d003600287f48013000400d80050012221c0888005108e0a14405865f094e11ec433808d10e10026000880b0cbe006c034806708ce002400680410112129c23d88730716026c41d4089850a119c032806900c618042bd808d0f421eec3aa8735087e0d3c1a884a709060da415d847b09a62152020c11100ca01a4031884b00ee15ec67a82bf01121d6a006c4671016197c088806500d2018c7f5875b0e66129c23d800d10964094421400d80ca01a47f5875d0fa612441c8846700ce026c7ac8ef510410026006806500ce002409b875e801301940348cf51016197c253847b10c10006405865f00360014032806900ce00243c6875d01320004020846719ea3fac03b8285230a466c2b8886a80ef202c32f8111108601dc4224041800a04440348067108e221c142919b08e6)) (q (ReplayFast.packedGroup 6 0x2f43e6804680a70f7400984a5165e2a3c8c080bd035a093450b403b87ba004c2528b2f114a04d444c83ff003e15fc451401d806204fc00e813505020f744bf401d802612945978031003a25fc4bb83dd07fe460449e80238afe25d200ec13f002612945978031003a004401d83ff00a63f6c8c087ad0f6a1c0438a8e2f132a0e8c01180a312cd014e009801d002200ec1ff8fdb0f6a1c54717801307fe3f6c3d58ef70c0e1294597801f006a04541ee80a7033e19dc02380171455011e98480e103ee137432b403b806217fc4e58587022a0f740cb8945019e26cc4e784e300f232d200ec013006200ec00e89cb015a2d6c4e2401d8b4e004c2528b2f07fe0fec00983ff0b4e1294597801d003f007c6ed403b8026129459780310a5e27e44e680890c0e0ffc495401d8aee00c44dd83dd151d004e01885ff006a0164055801d132a27bc4b3804708fa514c06d815d00e2049401d81a5139626ec4bf846f04fa004c2d8867a807700c44ca85ff129a111c83d89cb010a284200ec0ab00ca00d400c807101ae10ac05e858307ba00ec49f852f01122d6c00e90e5015222f415b8086807700d400c807101ae29dc2bc8115032e02f4271858307ba00d42ff82b7007604e445b87910e1e014c04a889f15660a42029c5ff1316014c7854065822a016405580bd033e069c1ee80350bfe264c4a5809920f6019400840ab806a005c0558115033e436453b40ab80623b544f740a7834e045204dc1252872005204cc45f09a22cba04bcd5d0029023622a80148063042c0809191017a0924018403b8596138c2c18f0915a200ea045c9ef19fe2762043c5ff20f60224487808707ba4dec4a2408987ba253a043c5ff20f60f744a34085965e02f42a2852f2686021409280891eda120c15e85f70a8a021c2c6808b0372158c326852f01123db42418b2f08be2e441f784ce811716c434140898c1a1f343e787d50e021bec38a8c9f0211021e10b852f0c86183432b92bf14621f3436b91a0810b190c0098c750e021c3c2d88fe480ef18fc19d829880db008448a4063837e4f1a030c461090e3e443d085dd0eaa3bf202ec0e919de334c87783c5119a2834478405b85621522020c21d1a7e4e9c12e8435242d00d605e8041000e14ec01a8010803717ec00d4041817a189c05040338cca08442c4899914520052016d2fd0bf900762c181fd00c5005600e8015132100760778033252200cc00e80150852414c4c8401d802a00cc24e801d166a2cf4244802b04da10bc075898c803b49f40194015851a016c019802d051609b402e801513ca00dc02081a3003a39ea00ac02d2322258c146823700660a2c0308015003a1df200ac9b700c200cc016806d08d611bc04289c709e603a43958077119a001c136841f00290216019802d02f6306c242807781d2108c05d839b21dd01b603080330c2600b4008806d13aa14a429b89e7000e186495b89e328f20dc482e83f1034a271a036c03300c2004429b9291000d0186016803300c217bc82a4061a2c600ca028c531000d00ce01989ed005a02f40368061038e01444f2406180ee01b403089e480ef01b44f680bd006600b40288a5a80db00cc4f6805b017a160431e802d200a00c2019c9ed00da264400880770bfe0f744a4907b006628444e34077802227b429a89e480db01b44f6805b075501ce332807280db01b44f289ed09c6160c53b80ef059600ee01d80f280db02f44f6406187ba27b202fc69f20b23e4a028c4e300a1016e8c8802c80af0dbc00340338a7600fc003402d8066016c93e805f0066016c454806d00ae00b430092b900c226444a489e30afa2b62016c02d157d015e02f89e50c020214454806100b600cc02b899112d6279c4a480770afa19748478ad91e1627a44f1820106f61742042c02b00b501b602d8d4b0065018602f806113c900b6287876b005a2cfc72393d918821c345ff84831dee105c8c9879a80c3018403680110a52279a03bc60100e2286c4f3406d80b600cc03b806d04da31fa03bc26b219901b602d865d00da01dc6a6406d80b601b403bc02b090101b62c49293206a0cec0f7406180b600cc95c853d136e016c01992b900ae020c38a80611152391c4f140618ed6264202dc05b13d900ce02d89ed04da001c030853700221ddc019406180be279200ec01d13d5017e02f858b0346018202fc05b13da01dc036927d0022264400e807704aa021402b8087148215e402f4087803a01dc02b857700bf095402f89c6810b45d45d18473121101de036805b002201dc4f6407b8516331a03bc0ef003a01b40028007151e26dc4b1836f0c2616ec2c685910b2627a405b89e680db016c01b89ec80b71ee402b805901ca01dc4f288a90022016c036407781aa065c03b85ff00b202f4072858113ca22a44a489b709c6025a03cc2b7012901de02c83dd01ca2792036c3dd129204540cb85ff03aa26da02bc8a9050225ea011d3a70046068c02b4023802e15ac31e80231fb208440554023a74e008c0d1826527f5008e9d3819b1a7e008c0d182650562016450a405784ba433461b4047808e08dc05e80e50c4e01dc03c820100ae3d6462087cd0e0201b49fd81950b0a01ec2d1941680f706e4774897e80db01ec036843a80f71a6c6164057846e02f4072804700f2080403b80571c8e01ec04285810b92) (ReplayFast.packedGroup 6 0x14c05d8f0309b6027a022c001003a011401d802d00b201cc06d815d024a0182022d16128a6178200ec00104b61f040168045165e00744c6827d01fe1e8402c8fdd2322036c4af8078803b011c3018001008a00b400e811901d90076000805111d6007480d800e803b014447580010b120444329846f0c06011401682bf007609f417d800b0f221de438487cd003a03dc8c381b900b63ba40328f9302d202aa00ec4d909fe065c00e40518076000412d800f08de180c2c4802d04fa10440cb8a4900a216244558233043a00d2022c1110cc604548974001805a00ec018803f008e180c141800b08de1c24000805900960114028d1910069011614187910f9a475c1059139245e163409288eb037215048788a12800300c4301802d007600fc141804708de1e443e6800b0e2a01c42d380f3010e012c04e94131c5e03b40b8816f0032003c15f8a530ec20d5400080450eca1cfc354800501d600d41e38f590dbe125a016c02d008e15fc01f4049801e15ec023402d808e15ec2b8811b001d00262078008804701244754009810600ac016800f008e040c73e80350c2602844758009007e019c3008f57010e50d487087cd0cb20da401180f4801300ac004802d8132038c56f8501059a0b545fe864b011e020c015839500a203dc30f802c8133038c5fe8651081e141c2b78b1a811f103c04180e3216a161c3ca900c8107166c07180830056102c7ab808f0132015406c40998132065ca248a0d039102662058f570056003c07b84d9011e032c1ca8099056e4eda04cc0bd14b9020e205900d0c96405c1688395044e42da030c461090e09f40668f410bba03e202ec059023201742bd8571001e23ac041901b01ad017602c805d01aa035c80d80c880bb018c045847f0146016402e81190106003c07380612802461c19581b9016a1d7c3ae87090fa64d147734083919e030465a88c926110166023811908fe016402e80830c0600c2041c45f1fa6039422f87a11dee3f4c2ee808280bb11f408c848700e5016623e81190132121c23e809901a611fc08c80f100c60164467800f00c2017c054813f01b64644036805d1a5e31dc3e6812d0eae19f406f821511d634f4488411ba03623aa078c27d007502661f280a48107117c3288f071e0a196c2c68ceb11d5018630080f709b2018408c847d08fe01cc04c8031009600ec243857b0c1e09f4162406181ee1804279845f0ca203840258083008e15ec03083a90236183c29490a100222434314406181c218042bd8087006204a423d806100e5020e070803b022a011c07b860109e6117c2bd80830f424fec38a8ef701e2421437582948133028c04480630716121c3079097042e464404c408d822e0232091c17318b5048600f8117077d01460288010816f0bbc05b400785ee001a08fc315000d04761fb8006823710cc240401588ba005208cc4790029045e23b8014822b11d400a4113873a0052088c63f002900a62768028821b1194196410b8c3e34e2013c469004d02be31e80ae81cb183c07b40cda93610f205ec0e5019a107405e40c7818e12246e1898e820f03bc07841038576001a080c36d000d03fe4e4898d15b200ba07ec0350c2e010a035c06b000d03e63e68658813f085c309827d0f221e847e99413013a1be47ee84950926027c11d81831dd1003e00789fe80cf003c03340f1801e03c2076c00f01d900960078024809f003c02740f7801e281207ac00f262903ce0078adc81d7003c1de40e7801e2aaa072c00f15410386007856481b3003c46340d7801e293206ac00f1429034e0078a1e81a3003c0c440cf801e3a12066c00f0d45032e0078a6c8193003c9b340c7801e2d02060c00f14e902fe0079246817b003c91b40bb801e1fa205bc00f080d02b60078be48157003c55e40a9801e2be2053c00f181502960078b468147003c5d74099801e2aa204ac00f1765022e0078b2a8113003c5e24087801e22d2042c00f125901e60078ab480e7003c4fb4071801e2022032c00f1589018e0078aee80bb003c5404059801e2bd2029c00f11c9012e0078986808f003c4e14043801e278201fc00f12a900ee007899c806b003c4b74033801e2472018c00f13a500be00789128047120c266401f872e005200ec20d00c5004e1509281260e191c32785fb0bde2e1c628400f801e007401f8034801f007400984a50062189c4dd801f00aa03dc007808a803f00d4212805c803b004c2528031165e007400f88ad12fe272c00983ff0c0e18ac3da87150f661dc43d58ef700621fec4dd80230b4e00ec8c0857f074600cc4ca8f6d1fca00bc246848f008500ee00986070c561eac77b803104fa09fc4ca80331299008e01889bb0026181c31587b30ee200d40388a9b00960dc440f8a3f04fe14bc3558483091226544a689f9002a2764073819b0c3e4b6c1ce81a1148a0fb41f185b50fed007e00984a5165e0f740238977127a0ffc01d8023003d00ee023801312ee0f7449e801d00760a0c4b8851f12f200d402980710a5e2d6c4c0405392ea0f7408a8035002602940398ad100b2260a023c01d00760f7408a80350026011c13e827f128a24fc28f89471286014c00880a500e62b444a8805997820052029c52f16b60222023c11507ba00d400984a5165e014c02383f3014a0ffc568947b0029011e30385ff0f22))) (q (q (ReplayFast.packedGroup 5 0x44bc01380bd01a6032c00492bd001e180421081bc80530004006847f01ba108426a84a2803704040354015800203a4036801b21de0fbc00480a912fa005403181011449009e00080e908fe02e40b040218006000401d80091c5e029c21280e3252a0482006c00301c2035405e800d001e1804000800923ca010a006c001003e000c07080d5001e180405e8e7d26e2003200ec0030075005e065800301b200040048043017a003c30080030002479400f80e326da03b200ac97d08d6018a009c0bd00020024035804f21bd0036000800901fa01ca005c01f0119000e02a8001802a0004077825d0016003400980d1005a00c40018043004e3b54039400b800200549d580c5274e087469f825d001a004c068800b008a00b400793d1035214a40c793a301ee3b540208621020a094c2cb8c81070e00c454a8fde802b00d4005804b001a004c0688045002e003c3c38fdd009a1f3400a80f70c26475c91790450b1a06e447584e90ad20cac3e0800f0026003401f8031010e21740234017802a03dc00080ef11a609a400b822d1e1217cc04840158016164c307804b008a0034016803f006209fc30190a0802700040068013260e036c15081a700fa0a3a006c00101de00341d3800e801b00c402382bf001614a407b800d000203bc1348419005200f401c810b002a00740828b95004208a494f891100ee02bc371401d800209a41974015804209a401c932b073d003602380310002010c006800f1daa017c039400d821e0002005c01100164ab4000400b84d20006000801100620074043803b050a180c0058545003a02f4000802d09ea191437c87cd0e120034002821d017a0a1431e8f0b01da033c8d180f71a6e10ac2a486210161003683d804b006a468c30981088017011c018804b11d600b400e8603017a0384006800b05f61f34384878b002a16448229251021a196c2ef86110656120c13a809b131d005600e80bd11d6038400687cd0b224114928810d0cb6177c308832b09064b4409280150226010a00ed191009600ec01a801d008b011c2378030803b0a2c000805d005a007406d802d005e233c3e0402f84fa49b4851401d819e084c35b4001809600bc8c8802f000a0074000825b0f82162401680bd01c21e4438787cd008a014c7f2820123ca00cc64d8085294e097c07b803903650116000825b0f82007401780e1005a02f407d8045274602b2022c0fb02521eec3a386c50f421d54002825b001e071c1c582ed053e2a3405980c302a63f7c04982c100ea1a4c3a880b6805f000412d801d008a03843e0802d001e071c02880790dbe00ba028c38b006a02f410b86df0c26) (ReplayFast.packedGroup 4 0x25c15b8027022e007c040859b0912025402780330202048ca3e400380260004071800d001e00640018010802700340078019004e00040048069257a166c32c87d50fa61c543b88107001a003c00c80270006036405e80010b36002414980a50f3e12da008c0c70149003e01f8047004e03cc06b80030426033c01380d9017a003c0088f0b00a5003e00780030426033c0138001001a004412b81d4802301fc62f400f8026035c15b8003019e003c0084013801a00040018213019e01a403d400f804e000c06c80bd001e3c2c045400f804e02f400180d9000200342cd805701e6437a006c00d004e005c006c049002a004c007860100060004004801b017a03843228715001a4794054809500660edc010401b8002069400940158026000421280e30241004e01480030002002400a80bd005a004c04a80250c2204742d44013805a005405e802f000600740078601000200242bd81030026038432287a10036008c52e87091dee02a42c282e2802b00a40398027008e003c2bd8014805f011c01480730062003c27d8027002b11ac000847f001e00a400e8601000a03a400a802f006900c600784fb0c02000c0008009017a00b4070801b008500b601480728027003c081800301b2032c3008101002500a60148663000211ec00180050bc2)) (q (ReplayFast.packedGroup 2 0x3400484a11d3e12b44eb83c91d2d003622480008017047c74d40059a960012004d0630001000e46b826d000300040068547007e0004071800d001e0064013859b0012004c24180bf0016045c00f80970656020415b8003010a02240378761020e316a001c003007e00040718009001a003c00c8013017e) (q (ReplayFast.packedGroup 1 0x9b400080050002000c2e5927d0515000e000802b001200340018d11000e0e1400540078002000c68880371d2e001c16b8e94801b0004718842f1d3a) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30402 : (runProg 6 (evenMask 217) (s30402,get4 s30402 0) p30402).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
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
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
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
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h20 h28 h31 h52 h63 h64 h76 h80 h84 h87 h90 h93 h94 h99 h102 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u26 := (R u90 Z1288 90)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s30402 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4173 u20 20) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1182,(R (R Z5183 u20 20) u84 84),Z1182,Z1182⟩,⟨Z2256,Z5792,Z2256,Z2256⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7337,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z4607,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u62 Z1510 62),(R Z5429 u93 93),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2396 u102 102),Z6252,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3339,(R (R Z7698 u31 31) u99 99),Z3339,Z3339⟩⟩,⟨⟨Z535,(R Z5007 u102 102),Z535,Z535⟩,⟨Z1827,(R Z5570 u93 93),Z1827,Z1827⟩,⟨Z2596,Z6713,Z2596,Z2596⟩,Z3591⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5110 u20 20) u84 84) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z2079 u72 72) u102 102) u103 103),Z5680,(R (R (R Z2079 u72 72) u102 102) u103 103),(R (R (R Z2079 u72 72) u102 102) u103 103)⟩,⟨(R u126 Z2800 126),(R (R Z6992 u28 28) u31 31),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4315 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5235,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u76 Z2281 76),Z5824,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u121 Z3059 121),(R (R Z7413 u28 28) u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4909 u20 20) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1658 u80 80) u94 94),Z5452,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),(R Z6325 u80 80),(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,⟨Z3390,(R (R Z7740 u28 28) u31 31),Z3390,Z3390⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z5030,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R (R Z1865 u99 99) u116 116),(R Z5600 u102 102),(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z6851 u31 31),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,Z3644⟩,⟨⟨(R u90 Z907 90),(R (R Z5128 u20 20) u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u121 Z2125 121),(R Z5708 u102 102),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u87 Z2858 87),Z7045,(R u87 Z2858 87),(R u87 Z2858 87)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4427 u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5260 u102 102),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R Z2320 u61 61),Z5866,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u62 Z3192 62),(R (R Z7456 u31 31) u80 80),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u65 Z431 65),Z4931,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1732,Z5488,Z1732,Z1732⟩,⟨Z2485,Z6472,Z2485,Z2485⟩,⟨Z3452,(R (R Z7779 u31 31) u99 99),Z3452,Z3452⟩⟩,⟨⟨Z653,(R (R Z5061 u20 20) u84 84),Z653,Z653⟩,⟨Z1925,Z5630,Z1925,Z1925⟩,⟨(R u52 (R Z2691 u20 20) 52),Z6890,(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩,Z3707⟩,⟨⟨Z1056,(R (R (R Z5145 u20 20) u84 84) u102 102),Z1056,Z1056⟩,⟨(R Z2186 u122 122),(R Z5734 u102 102),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z2912,(R Z7194 u80 80),Z2912,Z2912⟩,Z3876⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R Z4515 u102 102),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R u90 Z1424 90),Z5294,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u62 Z2351 62),(R Z6065 u31 31),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u126 Z3303 126),(R (R Z7598 u31 31) u99 99),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z481 76),Z4984,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1773,(R Z5529 u93 93),Z1773,Z1773⟩,⟨(R u121 Z2535 121),(R (R Z6576 u31 31) u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3517⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z5093 u20 20) u84 84),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u7 Z1993 7),(R Z5657 u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2766,Z6920,Z2766,Z2766⟩,Z3752⟩,⟨⟨Z1121,(R (R Z5163 u20 20) u84 84),Z1121,Z1121⟩,⟨Z2234,Z5757,Z2234,Z2234⟩,⟨(R u57 Z2945 57),(R Z7257 u31 31),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4181 u20 20) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1207 u20 20) u23 23),(R (R Z5188 u20 20) u84 84),(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,⟨Z2269,Z5799,Z2269,Z2269⟩,⟨(R u57 Z3020 57),Z7342,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4635,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u87 Z1584 87),Z5436,(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨(R u63 Z2407 63),(R Z6268 u99 99),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3353,(R Z7702 u31 31),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z576 76),Z5013,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1831,(R Z5577 u93 93),Z1831,Z1831⟩,⟨(R (R Z2610 u116 116) u122 122),(R (R Z6784 u31 31) u80 80),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3596⟩,⟨⟨(R u65 Z840 65),(R (R Z5115 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u57 Z2086 57),Z5687,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z2813 126),(R Z6998 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4339,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u90 Z1322 90),Z5241,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2285,Z5829,Z2285,Z2285⟩,⟨(R u52 Z3079 52),(R (R Z7434 u28 28) u80 80),(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4913 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u1 Z1672 1),(R Z5462 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2458,Z6404,Z2458,Z2458⟩,⟨Z3417,(R (R Z7749 u28 28) u99 99),Z3417,Z3417⟩⟩,⟨⟨Z609,Z5037,Z609,Z609⟩,⟨(R (R Z1869 u99 99) u116 116),(R Z5604 u102 102),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨(R u52 Z2667 52),Z6858,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3651⟩,⟨⟨(R Z913 u84 84),(R (R Z5132 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2136,(R Z5712 u102 102),Z2136,Z2136⟩,⟨(R u52 Z2879 52),(R (R Z7072 u28 28) u80 80),(R u52 Z2879 52),(R u52 Z2879 52)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4443,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1377,(R Z5264 u102 102),Z1377,Z1377⟩,⟨Z2326,Z5968,Z2326,Z2326⟩,⟨(R u126 Z3197 126),(R Z7491 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z462 u12 12),Z4954,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1740,Z5496,Z1740,Z1740⟩,⟨Z2497,(R Z6500 u31 31),Z2497,Z2497⟩,⟨Z3469,(R Z7787 u31 31),Z3469,Z3469⟩⟩,⟨⟨Z663,(R (R Z5065 u20 20) u84 84),Z663,Z663⟩,⟨Z1939,Z5638,Z1939,Z1939⟩,⟨Z2723,(R Z6894 u99 99),Z2723,Z2723⟩,Z3716⟩,⟨⟨Z1077,(R (R Z5150 u20 20) u84 84),Z1077,Z1077⟩,⟨Z2194,(R Z5739 u102 102),Z2194,Z2194⟩,⟨(R Z2926 u116 116),(R Z7218 u31 31),(R Z2926 u116 116),(R Z2926 u116 116)⟩,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4527 u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5299,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u62 Z2360 62),Z6124,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R Z3315 u127 127),Z7626,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u90 Z485 90),Z4992,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1789,(R (R Z5536 u93 93) u102 102),Z1789,Z1789⟩,⟨(R u121 Z2544 121),(R Z6588 u31 31),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3524⟩,⟨⟨(R u7 Z716 7),(R (R Z5097 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z2030,Z5663,Z2030,Z2030⟩,⟨Z2771,(R (R Z6936 u28 28) u80 80),Z2771,Z2771⟩,Z3757⟩,⟨⟨(R Z1127 u94 94),(R (R Z5168 u20 20) u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2239 u99 99),Z5765,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u121 Z2954 121),(R Z7261 u31 31),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4203,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1223,Z5210,Z1223,Z1223⟩,⟨Z2273,Z5804,Z2273,Z2273⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7356 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z335 7),Z4663,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z5444,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R u63 Z2413 63),Z6281,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3373,Z7723,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z586 76),Z5018,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u52 Z1835 52),Z5588,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u52 Z2616 52),(R (R Z6839 u28 28) u31 31),(R u52 Z2616 52),(R u52 Z2616 52)⟩,Z3616⟩,⟨⟨(R u65 Z851 65),(R (R Z5119 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u57 Z2095 57),Z5693,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u63 Z2827 63),(R Z7005 u31 31),(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4371 u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5248,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2289,Z5841,Z2289,Z2289⟩,⟨Z3116,(R (R (R Z7444 u28 28) u31 31) u80 80),Z3116,Z3116⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4917 u20 20) u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u65 Z1703 65),Z5468,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2467,(R Z6416 u31 31),Z2467,Z2467⟩,⟨Z3427,(R Z7762 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z625,Z5044,Z625,Z625⟩,⟨Z1897,Z5611,Z1897,Z1897⟩,⟨(R u52 Z2672 52),(R Z6868 u99 99),(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3672⟩,⟨⟨(R (R Z942 u20 20) u23 23),(R (R Z5136 u20 20) u84 84),(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨Z2159,(R Z5718 u102 102),Z2159,Z2159⟩,⟨(R u52 Z2885 52),(R Z7132 u28 28),(R u52 Z2885 52),(R u52 Z2885 52)⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4469 u102 102),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1388,Z5270,Z1388,Z1388⟩,⟨Z2336,(R Z5992 u28 28),Z2336,Z2336⟩,⟨(R u126 Z3207 126),(R (R Z7588 u28 28) u31 31),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4967 u93 93),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1753,(R Z5514 u93 93),Z1753,Z1753⟩,⟨(R Z2504 u80 80),Z6532,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3475,(R Z7798 u99 99),Z3475,Z3475⟩⟩,⟨⟨Z676,(R (R Z5069 u20 20) u84 84),Z676,Z676⟩,⟨Z1949,Z5644,Z1949,Z1949⟩,⟨(R Z2740 u61 61),Z6898,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3727⟩,⟨⟨Z1100,(R (R Z5154 u20 20) u84 84),Z1100,Z1100⟩,⟨Z2204,(R Z5744 u102 102),Z2204,Z2204⟩,⟨(R Z2930 u116 116),Z7240,(R Z2930 u116 116),(R Z2930 u116 116)⟩,Z3884⟩⟩,⟨⟨⟨Z268,Z4559,Z268,Z268⟩,⟨Z1464,Z5304,Z1464,Z1464⟩,⟨(R u62 Z2367 62),Z6160,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3320,(R Z7654 u31 31),Z3320,Z3320⟩⟩,⟨⟨Z512,Z4996,Z512,Z512⟩,⟨Z1819,(R Z5544 u93 93),Z1819,Z1819⟩,⟨(R u121 Z2551 121),(R Z6636 u99 99),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3545⟩,⟨⟨Z772,(R (R (R Z5102 u20 20) u84 84) u93 93),Z772,Z772⟩,⟨Z2044,Z5667,Z2044,Z2044⟩,⟨(R u62 Z2780 62),(R Z6962 u31 31),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3762⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),(R (R Z5173 u20 20) u84 84),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2243,Z5772,Z2243,Z2243⟩,⟨(R u121 Z2958 121),(R Z7295 u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4151 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4223,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u57 Z1250 57),(R Z5223 u93 93),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u76 Z2277 76),Z5817,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u121 Z3046 121),(R Z7365 u31 31),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4904 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1637,Z5448,Z1637,Z1637⟩,⟨Z2428,(R Z6304 u80 80),Z2428,Z2428⟩,⟨Z3384,(R (R Z7735 u28 28) u31 31),Z3384,Z3384⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z5023,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1855,Z5592,Z1855,Z1855⟩,⟨Z2625,(R Z6844 u28 28),Z2625,Z2625⟩,Z3633⟩,⟨⟨(R Z887 u20 20),(R (R Z5123 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u121 Z2117 121),Z5700,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u63 Z2842 63),Z7030,(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4391 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1362 u28 28) u31 31),Z5254,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2313,Z5858,Z2313,Z2313⟩,⟨(R (R Z3121 u116 116) u122 122),(R (R Z7450 u28 28) u80 80),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z424 65),Z4924,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1723,Z5475,Z1723,Z1723⟩,⟨(R Z2478 u64 64),Z6436,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3443,(R (R Z7769 u31 31) u99 99),Z3443,Z3443⟩⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),Z5052,(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨(R (R (R Z1920 u69 69) u102 102) u103 103),Z5619,(R (R (R Z1920 u69 69) u102 102) u103 103),(R (R (R Z1920 u69 69) u102 102) u103 103)⟩,⟨(R u52 Z2680 52),(R Z6886 u80 80),(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3690⟩,⟨⟨Z1023,(R (R (R Z5141 u20 20) u84 84) u102 102),Z1023,Z1023⟩,⟨Z2177,(R Z5729 u102 102),Z2177,Z2177⟩,⟨(R u52 Z2897 52),Z7187,(R u52 Z2897 52),(R u52 Z2897 52)⟩,Z3868⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4491,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1392,Z5285,Z1392,Z1392⟩,⟨Z2345,Z6029,Z2345,Z2345⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z7592 u28 28),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4977 u93 93),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1760 u102 102),(R Z5522 u93 93),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u57 Z2509 57),(R Z6549 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3501,(R Z7823 u99 99),Z3501,Z3501⟩⟩,⟨⟨Z696,(R (R Z5089 u20 20) u84 84),Z696,Z696⟩,⟨(R u7 Z1986 7),(R Z5653 u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2745 u61 61),Z6906,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3737⟩,⟨⟨Z1108,(R (R Z5159 u20 20) u84 84),Z1108,Z1108⟩,⟨Z2210,Z5753,Z2210,Z2210⟩,⟨(R u57 Z2937 57),Z7247,(R u57 Z2937 57),(R u57 Z2937 57)⟩,(R Z4067 u93 93)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z4579,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1472 u61 61),(R Z5418 u93 93),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u126 Z2384 126),Z6209,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3326,(R Z7669 u99 99),Z3326,Z3326⟩⟩,⟨⟨Z519,(R Z5002 u102 102),Z519,Z519⟩,⟨Z1823,(R Z5557 u93 93),Z1823,Z1823⟩,⟨(R u52 Z2572 52),Z6664,(R u52 Z2572 52),(R u52 Z2572 52)⟩,Z3574⟩,⟨⟨(R Z780 u12 12),(R (R (R Z5106 u20 20) u84 84) u93 93),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z2055,Z5674,Z2055,Z2055⟩,⟨(R u62 Z2787 62),(R Z6975 u99 99),(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3780⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),(R (R Z5178 u20 20) u84 84),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2248,Z5784,Z2248,Z2248⟩,⟨(R u121 Z2962 121),Z7332,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4163 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4175 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1196,(R (R Z5184 u20 20) u84 84),Z1196,Z1196⟩,⟨Z2259,Z5794,Z2259,Z2259⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7338,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z302 7),Z4611,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u62 Z1515 62),Z5431,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2401,(R Z6256 u28 28),Z2401,Z2401⟩,⟨Z3341,(R Z7699 u31 31),Z3341,Z3341⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z5009 u102 102),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R u52 Z1828 52),(R Z5572 u93 93),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2605,(R Z6716 u80 80),Z2605,Z2605⟩,Z3593⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5111 u20 20) u84 84) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u103 103),Z5681,(R (R (R Z2080 u72 72) u102 102) u103 103),(R (R (R Z2080 u72 72) u102 102) u103 103)⟩,⟨(R u126 Z2803 126),(R Z6993 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3800⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4319,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u121 Z1276 121),(R Z5236 u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2282,Z5825,Z2282,Z2282⟩,⟨(R u121 Z3060 121),(R (R Z7414 u31 31) u80 80),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4910 u20 20) u84 84) u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1659,(R Z5456 u102 102),Z1659,Z1659⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),(R Z6328 u80 80),(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,⟨Z3412,(R (R Z7741 u28 28) u99 99),Z3412,Z3412⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z5033,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R Z1866 u99 99),(R Z5601 u102 102),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z6852 u31 31),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,Z3645⟩,⟨⟨(R u90 Z908 90),(R (R Z5129 u20 20) u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u121 Z2126 121),(R Z5709 u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u87 Z2864 87),Z7052,(R u87 Z2864 87),(R u87 Z2864 87)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4431,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1369,(R Z5261 u102 102),Z1369,Z1369⟩,⟨(R Z2321 u61 61),Z5869,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u62 Z3193 62),(R (R Z7457 u31 31) u80 80),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z436,Z4932,Z436,Z436⟩,⟨Z1734,Z5489,Z1734,Z1734⟩,⟨Z2486,Z6484,Z2486,Z2486⟩,⟨Z3455,(R (R Z7781 u31 31) u99 99),Z3455,Z3455⟩⟩,⟨⟨Z654,(R (R (R Z5062 u20 20) u84 84) u102 102),Z654,Z654⟩,⟨Z1928,Z5632,Z1928,Z1928⟩,⟨(R u52 (R Z2692 u20 20) 52),(R Z6891 u28 28),(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩,Z3708⟩,⟨⟨(R u87 Z1062 87),(R (R (R Z5146 u20 20) u84 84) u102 102),(R u87 Z1062 87),(R u87 Z1062 87)⟩,⟨(R Z2187 u122 122),(R Z5735 u102 102),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z2913,(R (R Z7195 u80 80) u99 99),Z2913,Z2913⟩,Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4519 u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u76 Z1426 76),Z5295,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u62 Z2354 62),Z6097,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u126 Z3304 126),(R Z7612 u99 99),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4985,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1779,(R Z5530 u93 93),Z1779,Z1779⟩,⟨(R u121 Z2538 121),(R Z6577 u31 31),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3519⟩,⟨⟨(R u7 Z707 7),(R (R Z5094 u20 20) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u7 Z1995 7),(R Z5658 u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2767,Z6921,Z2767,Z2767⟩,Z3753⟩,⟨⟨(R Z1123 u94 94),(R (R Z5165 u20 20) u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2236 u99 99),Z5758,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u57 Z2946 57),(R (R Z7258 u31 31) u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4183 u20 20) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u87 Z1210 87),(R (R Z5190 u20 20) u84 84),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z2270,Z5800,Z2270,Z2270⟩,⟨(R u57 Z3021 57),Z7348,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z310 7),Z4639,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z5437,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2408,Z6269,Z2408,Z2408⟩,⟨Z3355,(R Z7704 u31 31),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z580 76),Z5014,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u52 Z1832 52),(R Z5578 u93 93),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R Z2611 u122 122),(R Z6808 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3613⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5116 u20 20) u84 84) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u57 Z2089 57),Z5688,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z2816 126),(R (R Z7002 u31 31) u99 99),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4343,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u90 Z1328 90),Z5243,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u76 Z2286 76),Z5832,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z7435 u31 31) u80 80),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4914 u20 20) u84 84),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u65 Z1692 65),Z5464,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2459,Z6408,Z2459,Z2459⟩,⟨Z3422,(R (R Z7750 u28 28) u99 99),Z3422,Z3422⟩⟩,⟨⟨Z615,Z5039,Z615,Z615⟩,⟨Z1871,(R Z5606 u102 102),Z1871,Z1871⟩,⟨(R u52 Z2668 52),Z6859,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3661⟩,⟨⟨Z917,(R (R Z5133 u20 20) u84 84),Z917,Z917⟩,⟨Z2145,(R Z5713 u102 102),Z2145,Z2145⟩,⟨Z2881,(R (R Z7073 u31 31) u80 80),Z2881,Z2881⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4447,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1379,(R Z5265 u102 102),Z1379,Z1379⟩,⟨Z2330,(R Z5972 u80 80),Z2330,Z2330⟩,⟨(R u126 Z3198 126),(R Z7568 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4960,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1741,Z5497,Z1741,Z1741⟩,⟨Z2501,(R Z6508 u99 99),Z2501,Z2501⟩,⟨Z3470,(R Z7790 u31 31),Z3470,Z3470⟩⟩,⟨⟨Z666,(R (R Z5066 u20 20) u84 84),Z666,Z666⟩,⟨Z1940,Z5640,Z1940,Z1940⟩,⟨Z2731,Z6895,Z2731,Z2731⟩,Z3719⟩,⟨⟨Z1079,(R (R Z5151 u20 20) u84 84),Z1079,Z1079⟩,⟨Z2196,(R Z5740 u102 102),Z2196,Z2196⟩,⟨(R Z2927 u116 116),(R Z7229 u31 31),(R Z2927 u116 116),(R Z2927 u116 116)⟩,Z3881⟩⟩,⟨⟨⟨Z247,(R Z4531 u102 102),Z247,Z247⟩,⟨(R u90 Z1433 90),Z5300,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u62 Z2362 62),(R Z6136 u31 31),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3317,Z7631,Z3317,Z3317⟩⟩,⟨⟨(R u90 Z486 90),Z4993,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1790,(R (R Z5537 u93 93) u102 102),Z1790,Z1790⟩,⟨(R u121 Z2547 121),(R Z6592 u31 31),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3525⟩,⟨⟨(R u7 Z720 7),(R (R Z5098 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z2038,Z5664,Z2038,Z2038⟩,⟨Z2772,(R (R Z6937 u31 31) u80 80),Z2772,Z2772⟩,Z3758⟩,⟨⟨(R Z1128 u94 94),(R (R Z5169 u20 20) u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2240 u99 99),Z5766,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u121 Z2955 121),(R Z7262 u31 31),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R (R Z4135 u20 20) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4211 u102 102),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1234 u72 72) u84 84),Z5216,(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨Z2274,Z5805,Z2274,Z2274⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7357 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z336 7),Z4679,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),Z5445,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R u63 Z2415 63),Z6284,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3375,Z7729,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z587 76),Z5019,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1836,Z5589,Z1836,Z1836⟩,⟨(R u52 Z2619 52),(R Z6840 u28 28),(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3618⟩,⟨⟨(R u65 Z854 65),(R (R Z5120 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u57 Z2099 57),Z5694,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u63 Z2830 63),(R Z7006 u31 31),(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4375 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5249,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2295,Z5844,Z2295,Z2295⟩,⟨(R (R Z3118 u116 116) u122 122),(R (R (R Z7446 u28 28) u80 80) u99 99),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4918 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1704 65),Z5470,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2472,(R Z6424 u99 99),Z2472,Z2472⟩,⟨Z3428,(R Z7763 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z632,Z5045,Z632,Z632⟩,⟨Z1914,Z5615,Z1914,Z1914⟩,⟨(R u52 Z2674 52),Z6874,(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3675⟩,⟨⟨Z958,(R (R (R Z5138 u20 20) u84 84) u102 102),Z958,Z958⟩,⟨Z2161,(R Z5723 u102 102),Z2161,Z2161⟩,⟨Z2888,(R Z7139 u31 31),Z2888,Z2888⟩,Z3863⟩⟩,⟨⟨⟨Z141,(R Z4471 u102 102),Z141,Z141⟩,⟨Z1389,Z5273,Z1389,Z1389⟩,⟨Z2339,(R Z5996 u31 31),Z2339,Z2339⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7589 u28 28),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4972 u93 93),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1754,(R Z5515 u93 93),Z1754,Z1754⟩,⟨(R Z2505 u80 80),(R (R Z6536 u28 28) u31 31),(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3491,(R Z7799 u99 99),Z3491,Z3491⟩⟩,⟨⟨Z677,(R (R Z5070 u20 20) u84 84),Z677,Z677⟩,⟨Z1950,Z5647,Z1950,Z1950⟩,⟨(R Z2741 u61 61),Z6900,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3729⟩,⟨⟨Z1101,(R (R Z5155 u20 20) u84 84),Z1101,Z1101⟩,⟨Z2207,(R Z5747 u102 102),Z2207,Z2207⟩,⟨(R u57 Z2933 57),(R Z7241 u99 99),(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z3885⟩⟩,⟨⟨⟨Z269,Z4567,Z269,Z269⟩,⟨(R (R Z1469 u31 31) u61 61),Z5307,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u62 Z2368 62),Z6184,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3322,(R Z7655 u31 31),Z3322,Z3322⟩⟩,⟨⟨(R Z514 u12 12),Z4997,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1820,(R Z5548 u93 93),Z1820,Z1820⟩,⟨Z2560,(R Z6652 u99 99),Z2560,Z2560⟩,Z3547⟩,⟨⟨Z774,(R (R (R Z5103 u20 20) u84 84) u93 93),Z774,Z774⟩,⟨Z2047,Z5668,Z2047,Z2047⟩,⟨(R u62 Z2781 62),Z6970,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3763⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),(R (R Z5174 u20 20) u84 84),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2244,Z5776,Z2244,Z2244⟩,⟨(R u121 Z2959 121),(R (R Z7297 u28 28) u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4155 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4227,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u57 Z1251 57),(R Z5228 u93 93),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u76 Z2278 76),Z5820,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u121 Z3047 121),Z7389,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4906 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1653 u80 80) u94 94),Z5449,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z6308 u80 80),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3385,(R (R Z7736 u28 28) u31 31),Z3385,Z3385⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z5026,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1857,Z5593,Z1857,Z1857⟩,⟨Z2632,(R Z6847 u28 28),Z2632,Z2632⟩,Z3637⟩,⟨⟨(R u90 Z895 90),(R (R Z5124 u20 20) u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u121 Z2119 121),Z5702,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2848 u23 23),Z7033,(R Z2848 u23 23),(R Z2848 u23 23)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4399 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5255,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R Z2316 u61 61),Z5860,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R (R Z3123 u116 116) u122 122),(R (R Z7452 u28 28) u80 80),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z427 65),Z4925,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1724,Z5478,Z1724,Z1724⟩,⟨(R Z2480 u64 64),Z6440,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3445,(R Z7772 u31 31),Z3445,Z3445⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R (R Z5058 u20 20) u84 84),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R (R (R Z1921 u69 69) u102 102) u103 103),Z5623,(R (R (R Z1921 u69 69) u102 102) u103 103),(R (R (R Z1921 u69 69) u102 102) u103 103)⟩,⟨(R u52 Z2683 52),Z6887,(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z3691⟩,⟨⟨Z1032,(R (R (R Z5142 u20 20) u84 84) u102 102),Z1032,Z1032⟩,⟨Z2180,(R Z5730 u102 102),Z2180,Z2180⟩,⟨(R Z2902 u64 64),(R Z7190 u80 80),(R Z2902 u64 64),(R Z2902 u64 64)⟩,Z3873⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4499,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1393,Z5286,Z1393,Z1393⟩,⟨Z2346,(R Z6041 u80 80),Z2346,Z2346⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z7593 u28 28),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4979,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R Z1761 u102 102),(R Z5523 u93 93),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u57 Z2512 57),(R Z6565 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3503,(R Z7826 u99 99),Z3503,Z3503⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z5090 u20 20) u84 84),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u7 Z1987 7),(R Z5654 u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2755,(R Z6908 u31 31),Z2755,Z2755⟩,Z3738⟩,⟨⟨Z1112,(R (R Z5160 u20 20) u84 84),Z1112,Z1112⟩,⟨Z2212,Z5754,Z2212,Z2212⟩,⟨(R u57 Z2939 57),(R (R Z7248 u28 28) u31 31),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4071⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z4591,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z5419 u93 93),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u126 Z2386 126),Z6212,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3328,(R (R Z7688 u28 28) u31 31),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z522 76),(R Z5004 u102 102),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u52 Z1824 52),(R Z5561 u93 93),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 Z2573 52),Z6672,(R u52 Z2573 52),(R u52 Z2573 52)⟩,Z3575⟩,⟨⟨(R Z783 u12 12),(R (R (R Z5107 u20 20) u84 84) u93 93),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z2073,Z5676,Z2073,Z2073⟩,⟨(R u62 Z2789 62),Z6976,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3782⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),(R (R Z5179 u20 20) u84 84),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2250,Z5786,Z2250,Z2250⟩,⟨(R u121 Z2963 121),(R Z7333 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4165 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4177 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1197,(R (R Z5185 u20 20) u84 84),Z1197,Z1197⟩,⟨(R Z2264 u12 12),Z5796,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3018,Z7339,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z306 7),Z4623,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u62 Z1516 62),(R Z5432 u102 102),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2402,(R Z6260 u31 31),Z2402,Z2402⟩,⟨Z3351,(R Z7700 u31 31),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z574 76),(R Z5010 u102 102),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1829,(R Z5574 u93 93),Z1829,Z1829⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z6755 u31 31),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3594⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5112 u20 20) u84 84) u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z2081 u72 72) u103 103),Z5684,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u126 Z2807 126),(R Z6995 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4327 u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 Z1277 121),Z5237,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2283 76),Z5826,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R Z3069 u127 127),(R Z7418 u80 80),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z387,(R (R Z4911 u20 20) u84 84),Z387,Z387⟩,⟨(R u1 Z1663 1),(R Z5458 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2454,(R Z6340 u80 80),Z2454,Z2454⟩,⟨Z3413,(R Z7743 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z599,Z5034,Z599,Z599⟩,⟨(R (R Z1867 u99 99) u116 116),(R Z5602 u102 102),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z6855 u31 31),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,Z3647⟩,⟨⟨Z909,(R (R Z5130 u20 20) u84 84),Z909,Z909⟩,⟨(R u121 Z2128 121),(R Z5710 u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z2872 u103 103) u127 127),(R Z7058 u28 28),(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4435,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1373,(R Z5262 u102 102),Z1373,Z1373⟩,⟨Z2323,(R Z5918 u31 31),Z2323,Z2323⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z7460 u31 31) u80 80),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z440,Z4933,Z440,Z440⟩,⟨Z1735,Z5492,Z1735,Z1735⟩,⟨Z2488,(R Z6496 u28 28),Z2488,Z2488⟩,⟨Z3456,(R Z7783 u31 31),Z3456,Z3456⟩⟩,⟨⟨Z656,(R (R Z5063 u20 20) u84 84),Z656,Z656⟩,⟨Z1931,Z5634,Z1931,Z1931⟩,⟨Z2719,(R Z6892 u31 31),Z2719,Z2719⟩,Z3710⟩,⟨⟨(R (R Z1074 u69 69) u93 93),(R (R Z5148 u20 20) u84 84),(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,⟨(R Z2188 u122 122),(R Z5736 u102 102),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z2914,(R Z7201 u80 80),Z2914,Z2914⟩,Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4521 u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1427,Z5296,Z1427,Z1427⟩,⟨(R u62 Z2356 62),Z6108,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u126 Z3305 126),(R Z7615 u99 99),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u90 Z483 90),Z4989,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1787,(R (R Z5534 u93 93) u102 102),Z1787,Z1787⟩,⟨(R u121 Z2541 121),(R Z6580 u31 31),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3521⟩,⟨⟨(R u7 Z710 7),(R (R Z5095 u20 20) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u7 Z1996 7),(R Z5659 u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2769,(R Z6922 u28 28),Z2769,Z2769⟩,Z3754⟩,⟨⟨(R Z1124 u94 94),(R (R Z5166 u20 20) u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2237 u99 99),Z5759,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u57 Z2947 57),(R Z7259 u31 31),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4195,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u87 Z1212 87),(R Z5208 u93 93),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2271,Z5802,Z2271,Z2271⟩,⟨(R u57 Z3022 57),Z7350,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4651,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1606,Z5441,Z1606,Z1606⟩,⟨(R u63 Z2409 63),Z6272,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3359,(R Z7717 u99 99),Z3359,Z3359⟩⟩,⟨⟨(R u76 Z581 76),Z5015,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1833,(R Z5581 u93 93),Z1833,Z1833⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z6811 u99 99),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3614⟩,⟨⟨(R u65 Z845 65),(R (R Z5117 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u57 Z2091 57),Z5690,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2825,(R Z7003 u31 31),Z2825,Z2825⟩,Z3808⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4347,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5245,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u76 Z2287 76),Z5838,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3103,(R Z7439 u80 80),Z3103,Z3103⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4915 u20 20) u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u65 Z1694 65),Z5466,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2461,(R Z6409 u28 28),Z2461,Z2461⟩,⟨Z3424,(R (R Z7753 u28 28) u99 99),Z3424,Z3424⟩⟩,⟨⟨Z620,Z5040,Z620,Z620⟩,⟨Z1879,Z5608,Z1879,Z1879⟩,⟨(R u52 Z2669 52),(R Z6864 u99 99),(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3663⟩,⟨⟨(R (R Z938 u20 20) u23 23),(R (R Z5134 u20 20) u84 84),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨Z2151,(R Z5714 u102 102),Z2151,Z2151⟩,⟨Z2882,(R Z7097 u28 28),Z2882,Z2882⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4455,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1381,(R Z5266 u102 102),Z1381,Z1381⟩,⟨Z2332,Z5984,Z2332,Z2332⟩,⟨(R u126 Z3201 126),(R Z7578 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z4963,(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨Z1746,Z5503,Z1746,Z1746⟩,⟨(R Z2502 u80 80),Z6512,(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3471,(R Z7791 u31 31),Z3471,Z3471⟩⟩,⟨⟨Z673,(R (R Z5067 u20 20) u84 84),Z673,Z673⟩,⟨Z1943,Z5641,Z1943,Z1943⟩,⟨Z2732,Z6896,Z2732,Z2732⟩,Z3722⟩,⟨⟨Z1080,(R (R Z5152 u20 20) u84 84),Z1080,Z1080⟩,⟨Z2198,(R Z5741 u102 102),Z2198,Z2198⟩,⟨Z2928,Z7237,Z2928,Z2928⟩,Z3882⟩⟩,⟨⟨⟨Z258,(R Z4539 u102 102),Z258,Z258⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5301,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u62 Z2364 62),Z6145,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3318,(R (R Z7643 u28 28) u31 31),Z3318,Z3318⟩⟩,⟨⟨Z493,Z4994,Z493,Z493⟩,⟨Z1791,(R (R Z5539 u93 93) u102 102),Z1791,Z1791⟩,⟨(R u121 Z2548 121),(R Z6600 u31 31),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3528⟩,⟨⟨(R u7 Z723 7),(R (R Z5099 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z2041,Z5665,Z2041,Z2041⟩,⟨(R u62 Z2774 62),(R Z6945 u80 80),(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3759⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),(R (R Z5170 u20 20) u84 84),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R Z2241 u99 99),Z5768,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u121 Z2956 121),(R Z7264 u31 31),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4139 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4215,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1235,Z5219,Z1235,Z1235⟩,⟨(R u76 Z2275 76),Z5812,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u57 Z3032 57),(R Z7359 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4683,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1630 u31 31) u64 64),Z5446,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨(R u63 Z2417 63),Z6292,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3380,(R (R Z7733 u28 28) u31 31),Z3380,Z3380⟩⟩,⟨⟨(R u76 Z588 76),Z5021,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u52 Z1837 52),Z5590,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u52 Z2620 52),(R (R Z6841 u28 28) u99 99),(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3619⟩,⟨⟨(R u65 Z856 65),(R (R Z5121 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u121 Z2112 121),Z5696,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u63 Z2836 63),(R Z7008 u31 31),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4379 u93 93) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5251,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2304,Z5850,Z2304,Z2304⟩,⟨(R (R Z3119 u116 116) u122 122),(R (R Z7448 u28 28) u80 80),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4919 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1706 u99 99),Z5471,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R Z2475 u64 64),Z6428,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3430,(R Z7765 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),Z5047,(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨(R (R Z1918 u102 102) u103 103),Z5617,(R (R Z1918 u102 102) u103 103),(R (R Z1918 u102 102) u103 103)⟩,⟨(R u52 Z2677 52),Z6884,(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3677⟩,⟨⟨(R u87 Z961 87),(R (R (R Z5139 u20 20) u84 84) u102 102),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z2162,(R Z5725 u102 102),Z2162,Z2162⟩,⟨(R u52 Z2890 52),(R Z7140 u31 31),(R u52 Z2890 52),(R u52 Z2890 52)⟩,Z3864⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4475,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1390,Z5275,Z1390,Z1390⟩,⟨Z2342,Z6000,Z2342,Z2342⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7590 u28 28) u99 99),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z473,(R Z4973 u93 93),Z473,Z473⟩,⟨Z1758,(R Z5519 u93 93),Z1758,Z1758⟩,⟨(R Z2506 u80 80),(R (R Z6544 u28 28) u99 99),(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3498,(R Z7819 u99 99),Z3498,Z3498⟩⟩,⟨⟨Z683,(R (R Z5071 u20 20) u84 84),Z683,Z683⟩,⟨(R u7 Z1981 7),Z5648,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2743 u61 61),(R Z6902 u80 80),(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3733⟩,⟨⟨Z1102,(R (R Z5157 u20 20) u84 84),Z1102,Z1102⟩,⟨Z2208,(R Z5748 u102 102),Z2208,Z2208⟩,⟨(R u57 Z2935 57),Z7244,(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z3886⟩⟩,⟨⟨⟨Z270,Z4575,Z270,Z270⟩,⟨(R (R Z1470 u31 31) u61 61),Z5308,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u126 Z2377 126),Z6188,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3323,(R Z7656 u31 31),Z3323,Z3323⟩⟩,⟨⟨(R Z515 u12 12),Z4999,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u52 Z1821 52),(R Z5549 u93 93),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2561 52),Z6656,(R u52 Z2561 52),(R u52 Z2561 52)⟩,Z3550⟩,⟨⟨Z778,(R (R (R (R Z5104 u20 20) u84 84) u93 93) u102 102),Z778,Z778⟩,⟨Z2052,Z5670,Z2052,Z2052⟩,⟨(R u62 Z2783 62),(R Z6972 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3776⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),(R (R Z5175 u20 20) u84 84),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2245,Z5777,Z2245,Z2245⟩,⟨(R u121 Z2960 121),(R (R Z7298 u31 31) u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4159 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4231,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5229 u93 93),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2279,Z5821,Z2279,Z2279⟩,⟨(R u121 Z3048 121),Z7391,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4907 u20 20) u84 84) u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1655 u80 80) u94 94),Z5450,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R (R Z2450 u79 79) u127 127),(R (R Z6316 u31 31) u80 80),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3386,(R (R Z7737 u28 28) u31 31),Z3386,Z3386⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z5027,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1859,Z5596,Z1859,Z1859⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z6848 u31 31),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,Z3641⟩,⟨⟨Z897,(R (R Z5125 u20 20) u84 84),Z897,Z897⟩,⟨(R u121 Z2121 121),Z5703,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2852,Z7042,Z2852,Z2852⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4407 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5256,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R Z2318 u61 61),Z5863,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R (R Z7454 u31 31) u80 80) u99 99),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4926 u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1726,Z5479,Z1726,Z1726⟩,⟨Z2481,Z6452,Z2481,Z2481⟩,⟨Z3446,(R (R Z7777 u31 31) u99 99),Z3446,Z3446⟩⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z5059 u20 20) u84 84) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨(R (R Z1922 u69 69) u102 102),Z5625,(R (R Z1922 u69 69) u102 102),(R (R Z1922 u69 69) u102 102)⟩,⟨(R u52 Z2687 52),Z6888,(R u52 Z2687 52),(R u52 Z2687 52)⟩,Z3692⟩,⟨⟨(R Z1046 u23 23),(R (R (R Z5143 u20 20) u84 84) u102 102),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R Z2183 u122 122),(R Z5732 u102 102),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z2907,(R Z7191 u80 80),Z2907,Z2907⟩,Z3874⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4505,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u90 Z1421 90),Z5287,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2347,Z6056,Z2347,Z2347⟩,⟨(R u126 Z3301 126),(R Z7594 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u76 Z479 76),Z4981,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1763 u102 102),(R Z5525 u93 93),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u57 Z2516 57),(R Z6568 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3505,(R Z7831 u99 99),Z3505,Z3505⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R (R Z5091 u20 20) u84 84) u102 102),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u7 Z1990 7),(R Z5655 u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2761,Z6909,Z2761,Z2761⟩,Z3739⟩,⟨⟨Z1114,(R (R Z5161 u20 20) u84 84),Z1114,Z1114⟩,⟨Z2221,Z5755,Z2221,Z2221⟩,⟨(R u57 Z2940 57),(R Z7252 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4083⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z4595,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u62 Z1504 62),(R Z5425 u93 93),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 Z2390 126),Z6244,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3333,(R (R Z7690 u28 28) u99 99),Z3333,Z3333⟩⟩,⟨⟨(R u76 Z523 76),(R Z5005 u102 102),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1825,(R Z5566 u93 93),Z1825,Z1825⟩,⟨(R u52 Z2576 52),Z6677,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3579⟩,⟨⟨Z811,(R (R (R Z5108 u20 20) u84 84) u93 93),Z811,Z811⟩,⟨(R (R Z2077 u102 102) u103 103),Z5677,(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨(R u62 Z2790 62),(R Z6983 u31 31),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3793⟩,⟨⟨(R u87 (R u71 Z1174 71) 87),(R (R Z5180 u20 20) u84 84),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2253,Z5789,Z2253,Z2253⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7334 u31 31),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R (R Z4167 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4179 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1205 u20 20) u23 23),(R (R Z5187 u20 20) u84 84),(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨(R Z2267 u12 12),Z5797,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7340,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z307 7),Z4627,(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u62 Z1520 62),Z5434,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u63 Z2404 63),Z6264,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3352,(R Z7701 u31 31),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z575 76),Z5012,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u52 Z1830 52),(R Z5575 u93 93),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R (R Z2608 u116 116) u122 122),(R (R Z6783 u28 28) u80 80),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3595⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5113 u20 20) u84 84) u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z2083,Z5685,Z2083,Z2083⟩,⟨(R u126 Z2809 126),(R Z6996 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4335,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u90 Z1316 90),Z5240,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u76 Z2284 76),Z5828,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3071,(R Z7422 u80 80),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4912 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u1 Z1666 1),(R Z5459 u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2455,(R Z6368 u31 31),Z2455,Z2455⟩,⟨Z3415,(R Z7744 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z605,Z5036,Z605,Z605⟩,⟨(R (R Z1868 u99 99) u116 116),(R Z5603 u102 102),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R Z2665 u99 99),(R Z6856 u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3649⟩,⟨⟨(R u90 Z910 90),(R (R Z5131 u20 20) u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z2131,(R Z5711 u102 102),Z2131,Z2131⟩,⟨Z2878,(R Z7059 u31 31),Z2878,Z2878⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4439,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1375,(R Z5263 u102 102),Z1375,Z1375⟩,⟨Z2325,Z5956,Z2325,Z2325⟩,⟨(R u126 Z3195 126),(R Z7482 u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4935,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1736,Z5494,Z1736,Z1736⟩,⟨Z2491,(R Z6497 u31 31),Z2491,Z2491⟩,⟨Z3458,(R Z7784 u31 31),Z3458,Z3458⟩⟩,⟨⟨Z657,(R (R Z5064 u20 20) u84 84),Z657,Z657⟩,⟨Z1937,Z5636,Z1937,Z1937⟩,⟨Z2722,Z6893,Z2722,Z2722⟩,Z3713⟩,⟨⟨Z1076,(R (R Z5149 u20 20) u84 84),Z1076,Z1076⟩,⟨Z2189,(R Z5738 u102 102),Z2189,Z2189⟩,⟨(R Z2925 u116 116),(R Z7217 u28 28),(R Z2925 u116 116),(R Z2925 u116 116)⟩,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4523 u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u76 Z1430 76),Z5298,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u62 Z2358 62),(R Z6112 u80 80),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u126 Z3306 126),Z7622,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z484,(R Z4991 u102 102),Z484,Z484⟩,⟨Z1788,(R (R Z5535 u93 93) u102 102),Z1788,Z1788⟩,⟨(R u121 Z2542 121),(R Z6584 u31 31),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3522⟩,⟨⟨(R u7 Z714 7),(R (R Z5096 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u7 Z1997 7),(R Z5661 u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2770,(R Z6923 u31 31),Z2770,Z2770⟩,Z3756⟩,⟨⟨(R Z1126 u94 94),(R (R Z5167 u20 20) u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2238,Z5761,Z2238,Z2238⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7260 u31 31),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4199 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u87 Z1217 87),Z5209,(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨(R u76 Z2272 76),Z5803,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7353 u28 28) u31 31),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z4659,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1620,(R Z5443 u102 102),Z1620,Z1620⟩,⟨(R u63 Z2411 63),Z6273,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3372,Z7722,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z582 76),Z5016,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u52 Z1834 52),(R Z5587 u102 102),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2613,Z6817,Z2613,Z2613⟩,Z3615⟩,⟨⟨(R u65 Z847 65),(R (R Z5118 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u57 Z2093 57),Z5691,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2826,(R Z7004 u31 31),Z2826,Z2826⟩,Z3809⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4359,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5247 u102 102),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u76 Z2288 76),Z5840,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3104,(R Z7443 u80 80),Z3104,Z3104⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4916 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1695 65),Z5467,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2463,(R Z6412 u28 28),Z2463,Z2463⟩,⟨Z3425,(R Z7759 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z621,Z5043,Z621,Z621⟩,⟨Z1893,Z5610,Z1893,Z1893⟩,⟨(R u52 Z2671 52),(R Z6865 u99 99),(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3671⟩,⟨⟨(R (R Z940 u20 20) u23 23),(R (R Z5135 u20 20) u84 84),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨Z2157,(R Z5715 u102 102),Z2157,Z2157⟩,⟨(R u52 Z2884 52),(R (R Z7128 u28 28) u31 31),(R u52 Z2884 52),(R u52 Z2884 52)⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4459,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1386,Z5268,Z1386,Z1386⟩,⟨Z2334,Z5988,Z2334,Z2334⟩,⟨(R u126 Z3202 126),Z7587,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z4966 u93 93),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1752,(R Z5509 u93 93),Z1752,Z1752⟩,⟨(R Z2503 u80 80),Z6524,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3472,(R Z7793 u31 31),Z3472,Z3472⟩⟩,⟨⟨Z675,(R (R Z5068 u20 20) u84 84),Z675,Z675⟩,⟨Z1948,Z5643,Z1948,Z1948⟩,⟨Z2735,Z6897,Z2735,Z2735⟩,Z3725⟩,⟨⟨Z1082,(R (R Z5153 u20 20) u84 84),Z1082,Z1082⟩,⟨Z2202,(R Z5743 u102 102),Z2202,Z2202⟩,⟨(R Z2929 u116 116),(R Z7239 u31 31),(R Z2929 u116 116),(R Z2929 u116 116)⟩,Z3883⟩⟩,⟨⟨⟨Z267,(R Z4543 u102 102),Z267,Z267⟩,⟨(R u76 Z1439 76),Z5303,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u62 Z2365 62),Z6156,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3319,(R Z7647 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z509,Z4995,Z509,Z509⟩,⟨Z1818,(R (R Z5540 u93 93) u102 102),Z1818,Z1818⟩,⟨(R u121 Z2550 121),(R Z6632 u99 99),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3531⟩,⟨⟨Z761,(R (R Z5100 u20 20) u84 84),Z761,Z761⟩,⟨Z2042,Z5666,Z2042,Z2042⟩,⟨(R u62 Z2777 62),(R Z6961 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3760⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),(R (R Z5172 u20 20) u84 84),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2242,Z5771,Z2242,Z2242⟩,⟨(R u121 Z2957 121),Z7269,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R (R Z4147 u20 20) u84 84) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4219,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u57 Z1248 57),(R Z5222 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2276,Z5814,Z2276,Z2276⟩,⟨(R u57 Z3034 57),(R Z7364 u31 31),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4711,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5447,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2423,(R Z6300 u80 80),Z2423,Z2423⟩,⟨Z3382,(R (R (R Z7734 u28 28) u31 31) u99 99),Z3382,Z3382⟩⟩,⟨⟨(R u76 Z592 76),Z5022,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u52 Z1838 52),Z5591,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u52 Z2623 52),(R Z6843 u28 28),(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3620⟩,⟨⟨Z864,(R (R Z5122 u20 20) u84 84),Z864,Z864⟩,⟨(R u121 Z2115 121),Z5698,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u63 Z2839 63),(R Z7021 u99 99),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4383 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1341,Z5252,Z1341,Z1341⟩,⟨Z2310,Z5857,Z2310,Z2310⟩,⟨(R Z3120 u122 122),(R (R Z7449 u28 28) u80 80),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4923 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1712,Z5474,Z1712,Z1712⟩,⟨(R Z2477 u64 64),Z6432,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3441,(R Z7767 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5048,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),Z5618,(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,⟨(R u52 Z2678 52),Z6885,(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z3689⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R (R Z5140 u20 20) u84 84) u102 102),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2173,(R Z5726 u102 102),Z2173,Z2173⟩,⟨(R u52 Z2891 52),(R Z7179 u31 31),(R u52 Z2891 52),(R u52 Z2891 52)⟩,Z3866⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4487,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1391,Z5283,Z1391,Z1391⟩,⟨Z2344,Z6016,Z2344,Z2344⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z7591 u28 28),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4976 u93 93),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1759 u102 102),(R (R Z5521 u93 93) u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2507,(R Z6548 u28 28),Z2507,Z2507⟩,⟨Z3500,(R Z7822 u99 99),Z3500,Z3500⟩⟩,⟨⟨Z687,(R (R (R Z5088 u20 20) u84 84) u93 93),Z687,Z687⟩,⟨(R u7 Z1984 7),Z5650,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2744 u61 61),Z6905,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3735⟩,⟨⟨Z1105,(R (R Z5158 u20 20) u84 84),Z1105,Z1105⟩,⟨Z2209,(R Z5750 u102 102),Z2209,Z2209⟩,⟨(R u57 Z2936 57),Z7245,(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R Z4051 u20 20) u84 84)⟩⟩,⟨⟨⟨Z290,Z4577,Z290,Z290⟩,⟨(R (R Z1471 u31 31) u61 61),Z5310,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u126 Z2380 126),(R Z6200 u31 31),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3325,(R Z7659 u31 31),Z3325,Z3325⟩⟩,⟨⟨(R Z518 u12 12),Z5000,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1822,(R Z5552 u93 93),Z1822,Z1822⟩,⟨(R u52 Z2563 52),Z6660,(R u52 Z2563 52),(R u52 Z2563 52)⟩,Z3572⟩,⟨⟨(R Z779 u12 12),(R (R (R Z5105 u20 20) u84 84) u93 93),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z2053,Z5673,Z2053,Z2053⟩,⟨(R u62 Z2786 62),(R Z6973 u31 31),(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3778⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),(R (R Z5176 u20 20) u84 84),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2247,Z5783,Z2247,Z2247⟩,⟨(R u121 Z2961 121),(R Z7322 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4161 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4239,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5233 u93 93),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2280,Z5823,Z2280,Z2280⟩,⟨(R u121 Z3058 121),Z7396,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4908 u20 20) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1656 u80 80) u94 94),Z5451,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R Z6324 u80 80) u99 99),(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3388,(R (R Z7738 u28 28) u31 31),Z3388,Z3388⟩⟩,⟨⟨(R u76 Z596 76),Z5029,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1862,(R Z5598 u102 102),Z1862,Z1862⟩,⟨(R Z2661 u116 116),(R (R Z6849 u31 31) u99 99),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3642⟩,⟨⟨(R u90 Z899 90),(R (R (R Z5127 u20 20) u84 84) u102 102),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u121 Z2123 121),Z5705,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u87 Z2855 87),(R Z7044 u31 31),(R u87 Z2855 87),(R u87 Z2855 87)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4411 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1365 u28 28),(R Z5258 u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2319 u61 61),Z5864,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7455 u31 31) u80 80),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4927,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1729,Z5482,Z1729,Z1729⟩,⟨Z2482,(R Z6460 u31 31),Z2482,Z2482⟩,⟨Z3451,(R (R Z7778 u31 31) u99 99),Z3451,Z3451⟩⟩,⟨⟨Z652,(R (R Z5060 u20 20) u84 84),Z652,Z652⟩,⟨(R (R Z1923 u69 69) u103 103),Z5626,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R u52 (R Z2689 u20 20) 52),Z6889,(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩,Z3696⟩,⟨⟨(R u87 Z1053 87),(R (R (R Z5144 u20 20) u84 84) u102 102),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨(R Z2185 u122 122),(R Z5733 u102 102),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z2908,(R (R Z7193 u31 31) u80 80),Z2908,Z2908⟩,Z3875⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4507,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5292,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2348,Z6057,Z2348,Z2348⟩,⟨(R u126 Z3302 126),(R Z7596 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4982,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R Z1764 u102 102),(R Z5526 u93 93),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u57 Z2518 57),(R Z6572 u31 31),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3506,Z7845,Z3506,Z3506⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z5092 u20 20) u84 84),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u7 Z1992 7),(R Z5656 u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2764,Z6916,Z2764,Z2764⟩,Z3741⟩,⟨⟨Z1118,(R (R Z5162 u20 20) u84 84),Z1118,Z1118⟩,⟨Z2222,Z5756,Z2222,Z2222⟩,⟨(R u57 Z2941 57),(R Z7256 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4087⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z4599,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u62 Z1509 62),(R Z5428 u93 93),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2393 126),Z6248,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3335,(R Z7692 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u76 Z529 76),(R Z5006 u102 102),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u52 Z1826 52),(R Z5569 u93 93),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2585,Z6708,Z2585,Z2585⟩,Z3589⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5109 u20 20) u84 84) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),Z5678,(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨(R u62 Z2792 62),Z6991,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3795⟩,⟨⟨(R u87 (R u71 Z1175 71) 87),(R (R Z5181 u20 20) u84 84),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2254,Z5790,Z2254,Z2254⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7336 u99 99),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4171 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30402 ok30402)
