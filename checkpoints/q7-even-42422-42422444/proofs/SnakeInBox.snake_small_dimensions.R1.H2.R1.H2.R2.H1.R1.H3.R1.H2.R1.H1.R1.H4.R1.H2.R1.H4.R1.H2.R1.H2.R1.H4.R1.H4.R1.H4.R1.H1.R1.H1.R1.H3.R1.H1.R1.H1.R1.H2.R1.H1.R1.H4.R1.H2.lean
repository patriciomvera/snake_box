import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s36805 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116978478823964700) (lf 57349) (lf 57349)) (node (lf 2214846491) (lf 864791190724673590) (lf 2214846491) (lf 2214846491)) (node (lf 96111964126363120197550110) (lf 828750301493461000) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332689952801) (lf 7453250307880231714852) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1188989884648439812) (lf 136348770959436) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 29140078338053) (lf 1116994970223034426) (lf 29140078338053) (lf 29140078338053)) (node (lf 47834057990211) (lf 6124985642184786214924) (lf 47834057990211) (lf 47834057990211)) (node (lf 13282196226605860044872) (lf 7969885249331675054128) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 10805715085) (lf 85768618442780) (lf 10805715085) (lf 10805715085)) (node (lf 4228243495) (lf 1008926169741606984) (lf 4228243495) (lf 4228243495)) (node (lf 7449731143) (lf 7674521155976508391444) (lf 7449731143) (lf 7449731143)) (node (lf 136905708208312) (lf 7969930296323065118788) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 10134659209) (lf 123152013983788) (lf 10134659209) (lf 10134659209)) (node (lf 105015777091751) (lf 1117015860944044118) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232641470487) (lf 7453205266386399789082) (lf 52232641470487) (lf 52232641470487)) (lf 3162411))) (node (node (node (lf 1204357) (lf 837769595577647158) (lf 1204357) (lf 1204357)) (node (lf 14966579355) (lf 1116992771199696950) (lf 14966579355) (lf 14966579355)) (node (lf 4362584112) (lf 747672311913824264) (lf 4362584112) (lf 4362584112)) (node (lf 6778806339) (lf 828759099599880230) (lf 6778806339) (lf 6778806339))) (node (node (lf 42334217674757) (lf 1035947767908483083) (lf 42334217674757) (lf 42334217674757)) (node (lf 15503515811) (lf 1116998268757803072) (lf 15503515811) (lf 15503515811)) (node (lf 48933166964805) (lf 7674521151578461880332) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449927759) (lf 972881985465417790) (lf 7449927759) (lf 7449927759))) (node (node (lf 5570256915) (lf 1008892085149630492) (lf 5570256915) (lf 5570256915)) (node (lf 35737416605713) (lf 1008922871206674508) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750412361) (lf 7453340371076686266388) (lf 53331750412361) (lf 53331750412361)) (node (lf 3211529) (lf 936859780147445834) (lf 3211529) (lf 3211529))) (node (node (lf 14563942537) (lf 864790091213045812) (lf 14563942537) (lf 14563942537)) (node (lf 9076653869361651826838) (lf 1035951066443448416) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691792317210438565960) (lf 8191210137324945391642) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3227973))) (node (node (node (lf 1409359877) (lf 102263910432826) (lf 1409359877) (lf 1409359877)) (node (lf 123705863954589) (lf 981884781841825846) (lf 123705863954589) (lf 123705863954589)) (node (lf 13356277955) (lf 7231979435594699227144) (lf 13356277955) (lf 13356277955)) (node (lf 57731273482279) (lf 7674755353052736733222) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 385031) (lf 136348770959460) (lf 385031) (lf 385031)) (node (lf 101166882275492) (lf 981890278594658368) (lf 101166882275492) (lf 101166882275492)) (node (lf 48933703852041) (lf 828752500785184780) (lf 48933703852041) (lf 48933703852041)) (node (lf 811059) (lf 936859785516154954) (lf 811059) (lf 811059))) (node (node (lf 46732801187861) (lf 1116992771199516716) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550840499) (lf 7517012044) (lf 12550840499) (lf 12550840499)) (node (lf 15034097808) (lf 8191048005539336503318) (lf 15034097808) (lf 15034097808)) (lf 3326223)) (node (node (lf 85232590831888008332066826) (lf 954862083760619572) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622837) (lf 7010393326728413020168) (lf 16711622837) (lf 16711622837)) (node (lf 122610245066907) (lf 7305676353091263610912) (lf 122610245066907) (lf 122610245066907)) (lf 3211601))) (node (node (node (lf 11074183301) (lf 123154362794056) (lf 11074183301) (lf 11074183301)) (node (lf 2617548835) (lf 9150449853951027707962) (lf 2617548835) (lf 2617548835)) (node (lf 55531042054213) (lf 891787499989942280) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108016365720846502) (lf 7453376411968333201450) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1433759) (lf 8264961085922410414108) (lf 1433759) (lf 1433759)) (node (lf 26941055131685) (lf 126450682921032) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921869) (lf 855760901994168332) (lf 44535388921869) (lf 44535388921869)) (node (lf 974935) (lf 7674728344649111994430) (lf 974935) (lf 974935))) (node (node (lf 14295670933) (lf 116553870311468) (lf 14295670933) (lf 14295670933)) (node (lf 101167217918100) (lf 1008922872280514644) (lf 101167217918100) (lf 101167217918100)) (node (lf 48384216547348) (lf 7305766419586253045782) (lf 48384216547348) (lf 48384216547348)) (lf 3293467)) (node (node (lf 15944730714125) (lf 98963563511860) (lf 15944730714125) (lf 15944730714125)) (node (lf 104466155454618) (lf 7010438362724686807048) (lf 104466155454618) (lf 104466155454618)) (node (lf 52232909938767) (lf 8191237162221244547104) (lf 52232909938767) (lf 52232909938767)) (lf 3244399)))) (node (node (node (node (lf 548869) (lf 5100634123) (lf 548869) (lf 548869)) (node (lf 2080595991) (lf 954863182198407222) (lf 2080595991) (lf 2080595991)) (node (lf 106115691372719) (lf 828752500516749320) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332622835744) (lf 972878685588357156) (lf 53332622835744) (lf 53332622835744))) (node (node (lf 1138699) (lf 116554944118795) (lf 1138699) (lf 1138699)) (node (lf 12148056227) (lf 1008908577824047162) (lf 12148056227) (lf 12148056227)) (node (lf 98530627489893313900199942) (lf 7010429357724455305228) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1663147) (lf 8191264192615101841456) (lf 1663147) (lf 1663147))) (node (node (lf 11879456905) (lf 1116978477548535836) (lf 11879456905) (lf 11879456905)) (node (lf 11879702695) (lf 123152013983816) (lf 11879702695) (lf 11879702695)) (node (lf 14027448519) (lf 828750302298767380) (lf 14027448519) (lf 14027448519)) (node (lf 7919747166) (lf 972885278631592004) (lf 7919747166) (lf 7919747166))) (node (node (lf 12416458903) (lf 136347495825452) (lf 12416458903) (lf 12416458903)) (node (lf 135802102669479) (lf 126451354222678) (lf 135802102669479) (lf 135802102669479)) (node (lf 4353854988144777773078) (lf 7453232287984164061210) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 3309867))) (node (node (node (lf 1204359) (lf 100064886964278) (lf 1204359) (lf 1204359)) (node (lf 1318945) (lf 954863183272247350) (lf 1318945) (lf 1318945)) (node (lf 106115691389089) (lf 7453250292487068925960) (lf 106115691389089) (lf 106115691389089)) (node (lf 15504007363) (lf 882806693175001126) (lf 15504007363) (lf 15504007363))) (node (node (lf 81000834017446539126980612) (lf 123154362826848) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8486322024707295297670) (lf 1116998268757835840) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874311) (lf 6272586616372495335436) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911023) (lf 891820490707484740) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161191059) (lf 85769423978524) (lf 14161191059) (lf 14161191059)) (node (lf 11216124826914795126800) (lf 1117009263874179148) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62127843418185) (lf 882786897804951572) (lf 62127843418185) (lf 62127843418185)) (node (lf 3326217) (lf 8781623070961850581072) (lf 3326217) (lf 3326217))) (node (node (lf 972865490509791368) (lf 98961818452020) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 136901614297269) (lf 9150621011627589025888) (lf 136901614297269) (lf 136901614297269)) (node (lf 136904298930389) (lf 891797395594592282) (lf 136904298930389) (lf 136904298930389)) (lf 3211591))) (node (node (node (lf 2483134469) (lf 105559827677195) (lf 2483134469) (lf 2483134469)) (node (lf 10805813393) (lf 9150593966940080570422) (lf 10805813393) (lf 10805813393)) (node (lf 13624729795) (lf 8191210127429340741640) (lf 13624729795) (lf 13624729795)) (node (lf 65428391780423) (lf 8781559997477323096102) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 81605370723245044590002182) (lf 1117019160754192486) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 101166882259080) (lf 1008911876358930496) (lf 101166882259080) (lf 101166882259080)) (node (lf 43435877294147) (lf 7453250294686092181516) (lf 43435877294147) (lf 43435877294147)) (node (lf 2023635) (lf 1071967774337515594) (lf 2023635) (lf 2023635))) (node (node (lf 10182981059645083369476) (lf 105557948629036) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12282388643) (lf 136347495825484) (lf 12282388643) (lf 12282388643)) (node (lf 5704933443) (lf 828753600967917590) (lf 5704933443) (lf 5704933443)) (lf 3277077)) (node (node (lf 120407060603027) (lf 98962758090804) (lf 120407060603027) (lf 120407060603027)) (node (lf 2039993) (lf 5534689829625983565832) (lf 2039993) (lf 2039993)) (node (lf 122060489179290) (lf 882806692772347936) (lf 122060489179290) (lf 122060489179290)) (lf 3342673))) (node (node (node (lf 73735) (lf 9328951368) (lf 73735) (lf 73735)) (node (lf 11208532131) (lf 102261292859450) (lf 11208532131) (lf 11208532131)) (node (lf 14228693186) (lf 8781559980984648679432) (lf 14228693186) (lf 14228693186)) (node (lf 9076870067985174806694) (lf 909820590197129258) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187857) (lf 8264979100320919928860) (lf 1187857) (lf 1187857)) (node (lf 26391299309604) (lf 981901273039798344) (lf 26391299309604) (lf 26391299309604)) (node (lf 43985633099788) (lf 7674737324360576057356) (lf 43985633099788) (lf 43985633099788)) (node (lf 7986667575) (lf 7453376422963449479230) (lf 7986667575) (lf 7986667575))) (node (node (lf 117110136283269) (lf 136347495530540) (lf 117110136283269) (lf 117110136283269)) (node (lf 1499191) (lf 1117009263874310228) (lf 1499191) (lf 1499191)) (node (lf 119311307415701) (lf 7453376400973216923670) (lf 119311307415701) (lf 119311307415701)) (lf 3244321)) (node (node (lf 17594132414476) (lf 1116991671688364084) (lf 17594132414476) (lf 17594132414476)) (node (lf 1564735) (lf 7969669054559328321544) (lf 1564735) (lf 1564735)) (node (lf 105784551419033653416149022) (lf 7674755349754201849888) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3252619)))) (node (node (node (node (lf 286731) (lf 126453166161964) (lf 286731) (lf 286731)) (node (lf 6375596055) (lf 100062269603894) (lf 6375596055) (lf 6375596055)) (node (lf 7084410014100092207262) (lf 7453223270889304653832) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 123710025113761) (lf 7453367401470543560740) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 614411) (lf 119856096297046) (lf 614411) (lf 614411)) (node (lf 56628540203047) (lf 1116994970223149114) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821735768159698950) (lf 7674512144379207122956) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15235375275) (lf 936845486496284720) (lf 15235375275) (lf 15235375275))) (node (node (lf 14027202705) (lf 1008892084881113116) (lf 14027202705) (lf 14027202705)) (node (lf 12819226795) (lf 126450683117640) (lf 12819226795) (lf 12819226795)) (node (lf 14966972619) (lf 828753600833699860) (lf 14966972619) (lf 14966972619)) (node (lf 3187075) (lf 909835983359918150) (lf 3187075) (lf 3187075))) (node (node (lf 14564139159) (lf 819754094939258932) (lf 14564139159) (lf 14564139159)) (node (lf 105015642742935) (lf 8486511200076538052698) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426882133) (lf 7453277323980437848090) (lf 66526426882133) (lf 66526426882133)) (lf 3309873))) (node (node (node (lf 1335435) (lf 100062269456395) (lf 1335435) (lf 1335435)) (node (lf 53330676293661) (lf 981884780365398070) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115624272032) (lf 855785093397463048) (lf 106115624272032) (lf 106115624272032)) (node (lf 57731139264581) (lf 972878685722574886) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 79174300680324) (lf 1035951066443415563) (lf 79174300680324) (lf 79174300680324)) (node (lf 12416589991) (lf 954868681635692608) (lf 12416589991) (lf 12416589991)) (node (lf 57729259986953) (lf 7453178237092054122508) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129856716849) (lf 999906881764573252) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013756563) (lf 98960878764076) (lf 12013756563) (lf 12013756563)) (node (lf 105564995960976) (lf 126450683002956) (lf 105564995960976) (lf 105564995960976)) (node (lf 101553901283135817486237712) (lf 7674755343157132083220) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3260685)) (node (node (lf 972878685320413320) (lf 98963563282484) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1515703) (lf 136347495825508) (lf 1515703) (lf 1515703)) (node (lf 136354476007636) (lf 8191291202118238208026) (lf 136354476007636) (lf 136354476007636)) (lf 3342663))) (node (node (node (lf 4630814725) (lf 9328754760) (lf 4630814725) (lf 4630814725)) (node (lf 123705863938193) (lf 9150620988537844842550) (lf 123705863938193) (lf 123705863938193)) (node (lf 8338874188302428700867) (lf 7674728314962298044424) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143526599) (lf 7453277332776530870314) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1433745) (lf 810733699665920028) (lf 1433745) (lf 1433745)) (node (lf 32438613270563) (lf 1116998268758032448) (lf 32438613270563) (lf 32438613270563)) (node (lf 12175202411205714526218) (lf 909828289194442764) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1728691) (lf 1071971072872398928) (lf 1728691) (lf 1728691))) (node (node (lf 99516339626131) (lf 5100863532) (lf 99516339626131) (lf 99516339626131)) (node (lf 1482805) (lf 116555749441620) (lf 1482805) (lf 1482805)) (node (lf 14698586323) (lf 7453277321781414592534) (lf 14698586323) (lf 14698586323)) (lf 3227927)) (node (node (lf 6862900449933387776138) (lf 981883681524891700) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 34088820293674) (lf 7453151213295266594824) (lf 34088820293674) (lf 34088820293674)) (node (lf 53332690034775) (lf 972878685319921696) (lf 53332690034775) (lf 53332690034775)) (lf 3342681))) (node (node (node (lf 1122439) (lf 9329049672) (lf 1122439) (lf 1122439)) (node (lf 11476983971) (lf 102261292892218) (lf 11476983971) (lf 11476983971)) (node (lf 116561454579844) (lf 8191327221019652587528) (lf 116561454579844) (lf 116561454579844)) (node (lf 66528037642343) (lf 909828291610361904) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5435957261) (lf 8043645193033766928412) (lf 5435957261) (lf 5435957261)) (node (lf 1433647) (lf 116555749425224) (lf 1433647) (lf 1433647)) (node (lf 5436465227) (lf 8191264172823892541452) (lf 5436465227) (lf 5436465227)) (node (lf 136356019617974) (lf 7674755366246876266558) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 10256632915856606773254) (lf 1117009263874179116) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 65425170161703) (lf 1008926169741606998) (lf 65425170161703) (lf 65425170161703)) (node (lf 117112082825364) (lf 7674755344256643710998) (lf 117112082825364) (lf 117112082825364)) (lf 3227941)) (node (node (lf 86322065875085) (lf 8264979114614571089974) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356211759) (lf 6272586614173472079880) (lf 35738356211759) (lf 35738356211759)) (node (lf 1008928926708908190) (lf 8781559994178788212768) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 100064886702087)))) (node (node (node (node (lf 548899) (lf 98960878764043) (lf 548899) (lf 548899)) (node (lf 12819112095) (lf 954863182198439990) (lf 12819112095) (lf 12819112095)) (node (lf 864796144030826654) (lf 7010510420318724866056) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123709957996704) (lf 909817291662245924) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 1663115) (lf 126450683002891) (lf 1663115) (lf 1663115)) (node (lf 10847144912193109417990) (lf 954868679756546112) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 126457193447558) (lf 8781316788803793485836) (lf 126457193447558) (lf 126457193447558)) (node (lf 62129856897103) (lf 882809992917844030) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1812111379) (lf 8265123215508996046876) (lf 1812111379) (lf 1812111379)) (node (lf 16040583343) (lf 1117019159478976584) (lf 16040583343) (lf 16040583343)) (node (lf 16040845519) (lf 855785094202769428) (lf 16040845519) (lf 16040845519)) (node (lf 3260675) (lf 972886378143219782) (lf 3260675) (lf 3260675))) (node (node (lf 12416360585) (lf 864790089333997620) (lf 12416360585) (lf 12416360585)) (node (lf 7010591510958326464662) (lf 119854284439642) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287332425) (lf 972878684917268506) (lf 53332287332425) (lf 53332287332425)) (lf 3309887))) (node (node (node (lf 1597603) (lf 864793392365174842) (lf 1597603) (lf 1597603)) (node (lf 87046201075363972919820304) (lf 1116992771199778870) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4765294659) (lf 936849886690279432) (lf 4765294659) (lf 4765294659)) (node (lf 57181383442468) (lf 7453340380972290916390) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 253969) (lf 126450683117579) (lf 253969) (lf 253969)) (node (lf 11879620745) (lf 105559827857472) (lf 11879620745) (lf 11879620745)) (node (lf 57730333745221) (lf 7453205258689818394636) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129386946608) (lf 972886383511928902) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 29139004465171) (lf 100060390408236) (lf 29139004465171) (lf 29139004465171)) (node (lf 3557187619) (lf 1117012562409111628) (lf 3557187619) (lf 3557187619)) (node (lf 123159329751184) (lf 828747003898052630) (lf 123159329751184) (lf 123159329751184)) (lf 3211535)) (node (node (lf 32437673615379) (lf 98963563315252) (lf 32437673615379) (lf 32437673615379)) (node (lf 12953526453) (lf 5682227753418909384712) (lf 12953526453) (lf 12953526453)) (node (lf 51683154083914) (lf 828753601639006240) (lf 51683154083914) (lf 51683154083914)) (lf 3260747))) (node (node (node (lf 13221568645) (lf 9060401224) (lf 13221568645) (lf 13221568645)) (node (lf 15101075617) (lf 8043645209526441345082) (lf 15101075617) (lf 15101075617)) (node (lf 55530505150531) (lf 7453376393276635529224) (lf 55530505150531) (lf 55530505150531)) (node (lf 135805726941351) (lf 101166479114282) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1695883) (lf 819740898920677404) (lf 1695883) (lf 1695883)) (node (lf 10994520702000933650442) (lf 5771984968) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14698537163) (lf 101164465848332) (lf 14698537163) (lf 14698537163)) (node (lf 8121147495) (lf 122058139566174) (lf 8121147495) (lf 8121147495))) (node (node (lf 12147990677) (lf 6711476268) (lf 12147990677) (lf 12147990677)) (node (lf 29140413874196) (lf 981901274516242516) (lf 29140413874196) (lf 29140413874196)) (node (lf 14698569875) (lf 972878684648833046) (lf 14698569875) (lf 14698569875)) (lf 3162395)) (node (node (lf 8043618172539877081226) (lf 8486511179185817124916) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911276699) (lf 5682272789415183171592) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510338135) (lf 7453340377673756033056) (lf 6510338135) (lf 6510338135)) (lf 3342687))) (node (node (node (lf 1122313) (lf 123154631229516) (lf 1122313) (lf 1122313)) (node (lf 8338730055520019054755) (lf 8265096210403906191418) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56629748359235) (lf 5534689831825006821388) (lf 56629748359235) (lf 56629748359235)) (node (lf 62129454227529) (lf 7453340386469849055280) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 3288604689) (lf 954848888547246108) (lf 3288604689) (lf 3288604689)) (node (lf 7449485359) (lf 6711590984) (lf 7449485359) (lf 7449485359)) (node (lf 5302214727) (lf 8191291194421656813580) (lf 5302214727) (lf 5302214727)) (node (lf 8121139288) (lf 999903577860980798) (lf 8121139288) (lf 8121139288))) (node (node (lf 12282159251) (lf 1008926169741606956) (lf 12282159251) (lf 12282159251)) (node (lf 531458844581576726) (lf 1117012562409111638) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 52232775721031) (lf 8191291199919214952470) (lf 52232775721031) (lf 52232775721031)) (lf 3227943)) (node (node (lf 87971467575436) (lf 864791188845625398) (lf 87971467575436) (lf 87971467575436)) (node (lf 4362592287) (lf 7305604282303086018568) (lf 4362592287) (lf 4362592287)) (node (lf 122610177917086) (lf 972865487422292000) (lf 122610177917086) (lf 122610177917086)) (lf 85771235688476))))) (node (node (node (node (node (lf 90117) (lf 100064886702124) (lf 90117) (lf 90117)) (node (lf 2214846487) (lf 8486367065097252634678) (lf 2214846487) (lf 2214846487)) (node (lf 106115691405495) (lf 7305631303900850290696) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332287299617) (lf 7453277329477995986980) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1188989885118226438) (lf 116557292945492) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 55528894341157) (lf 981886980059775034) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630151012419) (lf 6272559594774731063308) (lf 56630151012419) (lf 56630151012419)) (node (lf 1958091) (lf 891809490222497840) (lf 1958091) (lf 1958091))) (node (node (lf 11879456909) (lf 85769423749148) (lf 11879456909) (lf 11879456909)) (node (lf 7449468967) (lf 119853479051336) (lf 7449468967) (lf 7449468967)) (node (lf 7449862223) (lf 828747003763834900) (lf 7449862223) (lf 7449862223)) (node (lf 136905708208312) (lf 8191291225207982391364) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 12416376981) (lf 1117015860944044076) (lf 12416376981) (lf 12416376981)) (node (lf 105015777091735) (lf 126450683117654) (lf 105015777091735) (lf 105015777091735)) (node (lf 47834326425623) (lf 828752501724708890) (lf 47834326425623) (lf 47834326425623)) (lf 3195179))) (node (node (node (lf 1335429) (lf 100064618414134) (lf 1335429) (lf 1335429)) (node (lf 12819095703) (lf 954863182332723254) (lf 12819095703) (lf 12819095703)) (node (lf 4362584096) (lf 8781397851398063046664) (lf 4362584096) (lf 4362584096)) (node (lf 6913024067) (lf 7453277330577507614758) (lf 6913024067) (lf 6913024067))) (node (node (lf 42334217805837) (lf 1035947770391609434) (lf 42334217805837) (lf 42334217805837)) (node (lf 15503581351) (lf 954868679756578880) (lf 15503581351) (lf 15503581351)) (node (lf 57729259987013) (lf 675616916899020812) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927727) (lf 999903583229689918) (lf 7449927727) (lf 7449927727))) (node (node (lf 10134659219) (lf 8486511165991677591580) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446957) (lf 116554944118860) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843434569) (lf 8191210134026410508308) (lf 62127843434569) (lf 62127843434569)) (node (lf 3227913) (lf 972888577166475338) (lf 3227913) (lf 3227913))) (node (node (lf 14564139169) (lf 9150449850652492824628) (lf 14564139169) (lf 14564139169)) (node (lf 106115288719541) (lf 123152819322976) (lf 106115288719541) (lf 106115288719541)) (node (lf 12691900403601495457864) (lf 882790196339834906) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3260741))) (node (node (node (lf 2483101701) (lf 1116994971498381370) (lf 2483101701) (lf 2483101701)) (node (lf 12953329823) (lf 9150566945342316298294) (lf 12953329823) (lf 12953329823)) (node (lf 13624713411) (lf 7305766411889671651336) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616135) (lf 7969903258232626429990) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 385055) (lf 126451354222603) (lf 385055) (lf 385055)) (node (lf 96768164659336) (lf 8486484164185122619456) (lf 96768164659336) (lf 96768164659336)) (node (lf 57729796874249) (lf 7453223273088327909388) (lf 57729796874249) (lf 57729796874249)) (node (lf 679987) (lf 972888582535184458) (lf 679987) (lf 679987))) (node (node (lf 46732801122309) (lf 981886979388424236) (lf 46732801122309) (lf 46732801122309)) (node (lf 12148170915) (lf 136347495727180) (lf 12148170915) (lf 12148170915)) (node (lf 1728595) (lf 7305631311597431685142) (lf 1728595) (lf 1728595)) (lf 3178773)) (node (node (lf 85232590957989897477251082) (lf 9150539922645040398388) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1581241) (lf 7305541231908302716936) (lf 1581241) (lf 1581241)) (node (lf 122610245001371) (lf 7453250305681208459296) (lf 122610245001371) (lf 122610245001371)) (lf 3244369))) (node (node (node (lf 13221666949) (lf 123154631229512) (lf 13221666949) (lf 13221666949)) (node (lf 2885984291) (lf 954865381221662778) (lf 2885984291) (lf 2885984291)) (node (lf 55531042086981) (lf 7674755336560062316552) (lf 55531042086981) (lf 55531042086981)) (node (lf 1071983720075411622) (lf 7674755355251759988778) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1695903) (lf 819740900799725596) (lf 1695903) (lf 1695903)) (node (lf 26941055131661) (lf 7516815432) (lf 26941055131661) (lf 26941055131661)) (node (lf 42336231399437) (lf 7453367388276404027404) (lf 42336231399437) (lf 42336231399437)) (node (lf 974903) (lf 7969876249829001691198) (lf 974903) (lf 974903))) (node (node (lf 99516339626117) (lf 5771984940) (lf 99516339626117) (lf 99516339626117)) (node (lf 828761849185206420) (lf 9150593983432754987092) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 46734747664404) (lf 7453340372176197894166) (lf 46734747664404) (lf 46734747664404)) (lf 3326235)) (node (node (lf 18143888187405) (lf 1116991671688265780) (lf 18143888187405) (lf 18143888187405)) (node (lf 104466155389082) (lf 7231799291609604079624) (lf 104466155389082) (lf 104466155389082)) (node (lf 6376087639) (lf 882793494874718240) (lf 6376087639) (lf 6376087639)) (lf 3285391)))) (node (node (node (node (lf 155655) (lf 116553870049291) (lf 155655) (lf 155655)) (node (lf 4228112411) (lf 100061330079798) (lf 4228112411) (lf 4228112411)) (node (lf 106115691372703) (lf 7010501413119470108680) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332220182560) (lf 101166076461092) (lf 53332220182560) (lf 53332220182560))) (node (node (lf 106507) (lf 116557561495636) (lf 106507) (lf 106507)) (node (lf 12148056197) (lf 8486511182484352008250) (lf 12148056197) (lf 12148056197)) (node (lf 98531217785703672605851654) (lf 7231790286609372577804) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040878283) (lf 909823888732012592) (lf 16040878283) (lf 16040878283))) (node (node (lf 14026940553) (lf 954848889621086236) (lf 14026940553) (lf 14026940553)) (node (lf 12819243183) (lf 1035951066443415624) (lf 12819243183) (lf 12819243183)) (node (lf 14966989007) (lf 7010483405318030360596) (lf 14966989007) (lf 14966989007)) (node (lf 7919747134) (lf 999906876395864132) (lf 7919747134) (lf 7919747134))) (node (node (lf 14563942551) (lf 819754093060210740) (lf 14563942551) (lf 14563942551)) (node (lf 135802102669463) (lf 1117019159478976598) (lf 135802102669463) (lf 135802102669463)) (node (lf 1777753) (lf 7453250302382673575962) (lf 1777753) (lf 1777753)) (lf 3178801))) (node (node (node (lf 1335431) (lf 981884783653765174) (lf 1335431) (lf 1335431)) (node (lf 53330676293663) (lf 8486457137089800208438) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115691323553) (lf 8191120055436793167880) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007331) (lf 891813892429758502) (lf 15504007331) (lf 15504007331))) (node (node (lf 81000834017453136398098442) (lf 123152013983755) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11879637157) (lf 954868679890862144) (lf 11879637157) (lf 11879637157)) (node (lf 44535120453641) (lf 828747003226963980) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407076245678) (lf 909834889216999492) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10403111059) (lf 1116978477548732444) (lf 10403111059) (lf 10403111059)) (node (lf 11216124835161333678096) (lf 119852807929932) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 62128917192781) (lf 7453376399873705295892) (lf 62128917192781) (lf 62128917192781)) (node (lf 3178765) (lf 999917871512141912) (lf 3178765) (lf 3178765))) (node (node (lf 972878685320429716) (lf 1008905279020531764) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12953526455) (lf 1117015860944175200) (lf 12953526455) (lf 12953526455)) (node (lf 15101272277) (lf 7674755346455666966554) (lf 15101272277) (lf 15101272277)) (lf 3227975))) (node (node (node (lf 4630618117) (lf 105562445217856) (lf 4630618117) (lf 4630618117)) (node (lf 12953329821) (lf 1035927976699265078) (lf 12953329821) (lf 12953329821)) (node (lf 14161600707) (lf 8781505937789120135176) (lf 14161600707) (lf 14161600707)) (node (lf 61029808136231) (lf 8191291208715307974694) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1187979) (lf 136348770959472) (lf 1187979) (lf 1187979)) (node (lf 1400875) (lf 1008911877164236864) (lf 1400875) (lf 1400875)) (node (lf 50033081294923) (lf 7010555458514021908492) (lf 50033081294923) (lf 50033081294923)) (node (lf 2023603) (lf 972891881070067792) (lf 2023603) (lf 2023603))) (node (node (lf 10537312403) (lf 954868679756480556) (lf 10537312403) (lf 10537312403)) (node (lf 12282388627) (lf 981901273039814740) (lf 12282388627) (lf 12282388627)) (node (lf 6107619411) (lf 7453232285785140805654) (lf 6107619411) (lf 6107619411)) (lf 3326229)) (node (node (lf 120409073885339) (lf 1035926877187522612) (lf 120409073885339) (lf 120409073885339)) (node (lf 1531963) (lf 6124985639985762959368) (lf 1531963) (lf 1531963)) (node (lf 120410617757850) (lf 891813892027105312) (lf 120410617757850) (lf 120410617757850)) (lf 3178841))) (node (node (node (lf 188423) (lf 126452897726536) (lf 188423) (lf 188423)) (node (lf 11476967587) (lf 102262098165818) (lf 11476967587) (lf 11476967587)) (node (lf 116561454579844) (lf 7969930263337716285448) (lf 116561454579844) (lf 116561454579844)) (node (lf 62129454243941) (lf 8781559999676346351658) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1140957193) (lf 837755299309240348) (lf 1140957193) (lf 1140957193)) (node (lf 26391299309580) (lf 1008922871206674504) (lf 26391299309580) (lf 26391299309580)) (node (lf 42336164282380) (lf 891789699013197836) (lf 42336164282380) (lf 42336164282380)) (node (lf 16712130791) (lf 7674737351848366751806) (lf 16712130791) (lf 16712130791))) (node (node (lf 7822230220957683957892) (lf 116554004594732) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638307680279) (lf 1035944470044786772) (lf 34638307680279) (lf 34638307680279)) (node (lf 118761551708356) (lf 7674737329858134196246) (lf 118761551708356) (lf 118761551708356)) (lf 3277089)) (node (node (lf 15944663597068) (lf 837769591081353270) (lf 15944663597068) (lf 15944663597068)) (node (lf 35738356244535) (lf 8191029983444245594120) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025195727) (lf 7969903254934091546656) (lf 123710025195727) (lf 123710025195727)) (lf 3187075)))) (node (node (node (node (lf 548875) (lf 7516553227) (lf 548875) (lf 548875)) (node (lf 6375858207) (lf 1035927976699035702) (lf 6375858207) (lf 6375858207)) (node (lf 864796144299327662) (lf 8191093033839028895752) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 123709622460577) (lf 7453376408669798318116) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1155211) (lf 123154362794070) (lf 1155211) (lf 1155211)) (node (lf 10846928735012479320070) (lf 9150620990736868098106) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 127007486173379) (lf 7969660049559096819724) (lf 127007486173379) (lf 127007486173379)) (node (lf 130857051963562) (lf 8191327243009885143088) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 7674638256168252833928) (lf 85768618557468) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040452267) (lf 7517012040) (lf 16040452267) (lf 16040452267)) (node (lf 16040714443) (lf 7453232284685629177876) (lf 16040714443) (lf 16040714443)) (node (lf 3195139) (lf 7969930297422576746566) (lf 3195139) (lf 3195139))) (node (node (lf 10805747849) (lf 9150404814656219037748) (lf 10805747849) (lf 10805747849)) (node (lf 135802505322663) (lf 1008926170815397978) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287348809) (lf 882806692369694746) (lf 53332287348809) (lf 53332287348809)) (lf 3326257))) (node (node (node (lf 1597579) (lf 1035927978913873974) (lf 1597579) (lf 1597579)) (node (lf 10625612834976808796176) (lf 1008906378532274230) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 869299194036617376) (lf 882806691161735176) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 55531981545509) (lf 999900283486847014) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 85771571798154) (lf 123152819290119) (lf 85771571798154) (lf 85771571798154)) (node (lf 11879637129) (lf 9150539929242110165056) (lf 11879637129) (lf 11879637129)) (node (lf 48933703852101) (lf 828750301761896460) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129454063665) (lf 107764488405060) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161240211) (lf 981883680853491756) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 136347495612492) (lf 1466419) (lf 1466419)) (node (lf 101553901350691461298454544) (lf 7969903248337021779988) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3293453)) (node (node (lf 1269787) (lf 1116991671688036404) (lf 1269787) (lf 1269787)) (node (lf 16711622839) (lf 1117019159479058534) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 828752502127362080) (lf 1794139) (lf 1794139)) (lf 3162443))) (node (node (node (lf 9463472261) (lf 116553870278663) (lf 9463472261) (lf 9463472261)) (node (lf 123708011454621) (lf 1116992771199991862) (lf 123708011454621) (lf 123708011454621)) (node (lf 1613893) (lf 7969876220142187741192) (lf 1613893) (lf 1613893)) (node (lf 131407143526567) (lf 891813892698193962) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1695889) (lf 8043591149838238384156) (lf 1695889) (lf 1695889)) (node (lf 90067113590792198824411146) (lf 9150620994035402981440) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12175256455500821782538) (lf 936849886958714892) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 135255098540210) (lf 999917876880851032) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 117108525670547) (lf 116553870278700) (lf 117108525670547) (lf 117108525670547)) (node (lf 29140480991253) (lf 1117009263874195540) (lf 29140480991253) (lf 29140480991253)) (node (lf 14295916739) (lf 882806692101259286) (lf 14295916739) (lf 14295916739)) (lf 3277079)) (node (node (lf 8043492070650799079562) (lf 981883682330198068) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 34088820293658) (lf 7674512142180183867400) (lf 34088820293658) (lf 34088820293658)) (node (lf 53332690034767) (lf 101165808025632) (lf 53332690034767) (lf 53332690034767)) (lf 3211615))) (node (node (node (lf 1237127) (lf 136348502523976) (lf 1237127) (lf 1237127)) (node (lf 12013854883) (lf 1116994970222952506) (lf 12013854883) (lf 12013854883)) (node (lf 14228693124) (lf 972852293282758664) (lf 14228693124) (lf 14228693124)) (node (lf 62129454243913) (lf 936849889374634032) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 2214731785) (lf 8265006121918684200988) (lf 2214731785) (lf 2214731785)) (node (lf 3288719403) (lf 1117009263874179144) (lf 3288719403) (lf 3288719403)) (node (lf 5436465223) (lf 909804097522712588) (lf 5436465223) (lf 5436465223)) (node (lf 2039929) (lf 909831585313407038) (lf 2039929) (lf 2039929))) (node (node (lf 10256777031044682629126) (lf 123151745466412) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 65425170161687) (lf 119853479051350) (lf 65425170161687) (lf 65425170161687)) (node (lf 118761551593620) (lf 8191264178321450680342) (lf 118761551593620) (lf 118761551593620)) (lf 3309861)) (node (node (lf 88521223348365) (lf 837769592960401462) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738356211743) (lf 6493947543058389352456) (lf 35738356211743) (lf 35738356211743)) (node (lf 123160269373598) (lf 8191291205416773091360) (lf 123160269373598) (lf 123160269373598)) (lf 136348770959367)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98961147199499) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 14966595743) (lf 100061330112566) (lf 14966595743) (lf 14966595743)) (node (lf 860289795624386718) (lf 7231871349203642138632) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1013431976446263456) (lf 7969930278730879074340) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1155085) (lf 126453166162006) (lf 1155085) (lf 1155085)) (node (lf 88859811120685952352403462) (lf 105558888218688) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 126457663250566) (lf 5682272791614206427148) (lf 126457663250566) (lf 126457663250566)) (node (lf 62129856897071) (lf 891817192172601406) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5570207763) (lf 981870487385358364) (lf 5570207763) (lf 5570207763)) (node (lf 1450033) (lf 136347495825480) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 909828289731313684) (lf 1712209) (lf 1712209)) (node (lf 3293443) (lf 999907975907491910) (lf 3293443) (lf 3293443))) (node (node (lf 14563844233) (lf 7822284277342989189172) (lf 14563844233) (lf 14563844233)) (node (lf 9076653869361651925158) (lf 1117012562409193562) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769429) (lf 999900282681540634) (lf 66526963769429) (lf 66526963769429)) (lf 3350935))) (node (node (node (lf 7158066364012550996100) (lf 102263910105146) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10625756967207516225552) (lf 8265123229802647207990) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5033730115) (lf 999900281473581064) (lf 5033730115) (lf 5033730115)) (node (lf 55531914428452) (lf 7453376409769309945894) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 385041) (lf 7517011979) (lf 385041) (lf 385041)) (node (lf 12416491657) (lf 105560633163840) (lf 12416491657) (lf 12416491657)) (node (lf 48933166948361) (lf 7674566187574735667212) (lf 48933166948361) (lf 48933166948361)) (node (lf 974947) (lf 999907981276201030) (lf 974947) (lf 974947))) (node (node (lf 46731190509587) (lf 100061329932332) (lf 46731190509587) (lf 46731190509587)) (node (lf 3557187603) (lf 123152013983820) (lf 3557187603) (lf 3557187603)) (node (lf 14027440272) (lf 7010456384819777716246) (lf 14027440272) (lf 14027440272)) (lf 3244303)) (node (node (lf 50031738740763) (lf 1116991671688069172) (lf 50031738740763) (lf 50031738740763)) (node (lf 136902151184565) (lf 6124949611188743929864) (lf 136902151184565) (lf 136902151184565)) (node (lf 51683154083866) (lf 7305658338692754096160) (lf 51683154083866) (lf 51683154083866)) (lf 3293515))) (node (node (node (lf 10000375941) (lf 5771952139) (lf 10000375941) (lf 10000375941)) (node (lf 123708011454609) (lf 8265006138411358617658) (lf 123708011454609) (lf 123708011454609)) (node (lf 55531042021443) (lf 7674737322161552801800) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407143297191) (lf 7453340383171314171946) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1302663) (lf 7822239228152575868956) (lf 1302663) (lf 1302663)) (node (lf 12550791339) (lf 119852807848008) (lf 12550791339) (lf 12550791339)) (node (lf 14698504387) (lf 7231979437793722482700) (lf 14698504387) (lf 14698504387)) (node (lf 8121147479) (lf 130854232637544) (lf 8121147479) (lf 8121147479))) (node (node (lf 14295474325) (lf 126450682888236) (lf 14295474325) (lf 14295474325)) (node (lf 3557064724) (lf 9150566961834990714964) (lf 3557064724) (lf 3557064724)) (node (lf 1744981) (lf 999900282413105174) (lf 1744981) (lf 1744981)) (lf 3195163)) (node (node (lf 1286173) (lf 1008905280094470196) (lf 1286173) (lf 1286173)) (node (lf 105015911211163) (lf 6124994647185017716744) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690001951) (lf 7305793446681575456800) (lf 53332690001951) (lf 53332690001951)) (lf 3228009))) (node (node (node (lf 1188959098322862084) (lf 6711509003) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1351717) (lf 954865382295502906) (lf 1351717) (lf 1351717)) (node (lf 47834058006599) (lf 5682263784414951669772) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500738633) (lf 855780693203468336) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5436088337) (lf 85767678918684) (lf 5436088337) (lf 5436088337)) (node (lf 3154468903) (lf 126450683002952) (lf 3154468903) (lf 3154468903)) (node (lf 6375989323) (lf 936825695286984716) (lf 6375989323) (lf 6375989323)) (node (lf 8121024600) (lf 7674737355146901635140) (lf 8121024600) (lf 8121024600))) (node (node (lf 12282224791) (lf 119853479051308) (lf 12282224791) (lf 12282224791)) (node (lf 105015777091763) (lf 123152013983830) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232775720983) (lf 828750302701420570) (lf 52232775720983) (lf 52232775720983)) (lf 3260711)) (node (node (lf 86321998758028) (lf 7822284278442500816950) (lf 86321998758028) (lf 86321998758028)) (node (lf 34638576148511) (lf 7453178234893030866952) (lf 34638576148511) (lf 34638576148511)) (node (lf 1843297) (lf 828753601907441700) (lf 1843297) (lf 1843297)) (lf 954848892238331932))))) (node (node (node (node (node (lf 155653) (lf 105557411594251) (lf 155653) (lf 155653)) (node (lf 4228128799) (lf 9150449851752004452406) (lf 4228128799) (lf 4228128799)) (node (lf 106115691405487) (lf 7453205256490795139080) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332622901328) (lf 909828290805055524) (lf 53332622901328) (lf 53332622901328))) (node (node (lf 1122437) (lf 116557561380948) (lf 1122437) (lf 1122437)) (node (lf 10773132750418740527108) (lf 981886980865081402) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 56630687883331) (lf 6493920523659648335884) (lf 56630687883331) (lf 56630687883331)) (node (lf 1958059) (lf 7674755358550294872112) (lf 1958059) (lf 1958059))) (node (node (lf 14026940557) (lf 1116978477548503068) (lf 14026940557) (lf 14026940557)) (node (lf 7449600047) (lf 119854284357704) (lf 7449600047) (lf 7449600047)) (node (lf 4058707078566841499718) (lf 7010456383720266088468) (lf 4058707078566841499718) (lf 4058707078566841499718)) (node (lf 16711876792) (lf 936856481612562500) (lf 16711876792) (lf 16711876792))) (node (node (lf 14563860629) (lf 136347495727148) (lf 14563860629) (lf 14563860629)) (node (lf 135802505339063) (lf 7517012054) (lf 135802505339063) (lf 135802505339063)) (node (lf 52232641372183) (lf 7453223280784909303834) (lf 52232641372183) (lf 52232641372183)) (lf 3244331))) (node (node (node (lf 1597573) (lf 100064886882358) (lf 1597573) (lf 1597573)) (node (lf 14966579351) (lf 8043735279319965663286) (lf 14966579351) (lf 14966579351)) (node (lf 4362469408) (lf 7231889363602151653384) (lf 4362469408) (lf 4362469408)) (node (lf 6913024035) (lf 8781442903887011250214) (lf 6913024035) (lf 6913024035))) (node (node (lf 80999653353768227677749252) (lf 1117012563684425818) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15503646887) (lf 105559827775552) (lf 15503646887) (lf 15503646887)) (node (lf 40136939708425) (lf 8781325796003048243212) (lf 40136939708425) (lf 40136939708425)) (node (lf 13503521126143398363182) (lf 104465953521726) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10403094675) (lf 1008892085954936860) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446929) (lf 1035944469373550668) (lf 62126769446929) (lf 62126769446929)) (node (lf 62128917192783) (lf 7305793440084505690132) (lf 62128917192783) (lf 62128917192783)) (node (lf 3260681) (lf 8191327260602071187536) (lf 3260681) (lf 3260681))) (node (node (lf 14564139145) (lf 98961147363380) (lf 14564139145) (lf 14564139145)) (node (lf 12416639157) (lf 1117015860944076896) (lf 12416639157) (lf 12416639157)) (node (lf 12691900407449987498056) (lf 7453376403172240179226) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3342661))) (node (node (node (lf 4630585349) (lf 105562176553024) (lf 4630585349) (lf 4630585349)) (node (lf 15100813471) (lf 1008906378800791606) (lf 15100813471) (lf 15100813471)) (node (lf 14161584323) (lf 7453340364479616499720) (lf 14161584323) (lf 14161584323)) (node (lf 61029942616103) (lf 8191264187117543702566) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 647199) (lf 126453166243942) (lf 647199) (lf 647199)) (node (lf 101166211170440) (lf 981890279399964736) (lf 101166211170440) (lf 101166211170440)) (node (lf 57730333745161) (lf 828753600296828940) (lf 57730333745161) (lf 57730333745161)) (node (lf 64877763379250) (lf 999910180299456586) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 10182836931262867980292) (lf 102261292744748) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12148170899) (lf 126451354222668) (lf 12148170899) (lf 12148170899)) (node (lf 5839167571) (lf 7453205264187376533526) (lf 5839167571) (lf 5839167571)) (lf 3195157)) (node (node (lf 85232590957989897410068490) (lf 981883680853770292) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16711688377) (lf 7453115184498247565320) (lf 16711688377) (lf 16711688377)) (node (lf 122060489244874) (lf 7305703374689027883040) (lf 122060489244874) (lf 122060489244874)) (lf 3260753))) (node (node (node (lf 13221798021) (lf 9060515912) (lf 13221798021) (lf 13221798021)) (node (lf 2886000675) (lf 102260353335354) (lf 2886000675) (lf 2886000675)) (node (lf 97926090784102505085681668) (lf 8191264170624869285896) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1108012517094375590) (lf 7969903260431649685546) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1695919) (lf 9150404801462079504412) (lf 1695919) (lf 1695919)) (node (lf 24741897609229) (lf 136347495530568) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388872717) (lf 882782499758440460) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986798679) (lf 8191237178713918963774) (lf 7986798679) (lf 7986798679))) (node (node (lf 117108525670533) (lf 123151745384492) (lf 117108525670533) (lf 117108525670533)) (node (lf 99517749035156) (lf 1035944469373681748) (lf 99517749035156) (lf 99517749035156)) (node (lf 48384216432660) (lf 8191210135125922136086) (lf 48384216432660) (lf 48384216432660)) (lf 3178785)) (node (node (lf 144131132739452940) (lf 1035926877858742324) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 102816283967642) (lf 7305586267904576503816) (lf 102816283967642) (lf 102816283967642)) (node (lf 6376054863) (lf 7453376406470775062560) (lf 6376054863) (lf 6376054863)) (lf 3309935)))) (node (node (node (node (lf 548871) (lf 9328836652) (lf 548871) (lf 548871)) (node (lf 6375596059) (lf 981884780365283382) (lf 6375596059) (lf 6375596059)) (node (lf 105015911309487) (lf 7231862342004387381256) (lf 105015911309487) (lf 105015911309487)) (node (lf 123710025179345) (lf 7453340379872779288612) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 221195) (lf 1035944469373550603) (lf 221195) (lf 221195)) (node (lf 98967120789636) (lf 1008908578629353530) (lf 98967120789636) (lf 98967120789636)) (node (lf 98531217821732469624815622) (lf 7305577262904345001996) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040878251) (lf 8781560002974881234992) (lf 16040878251) (lf 16040878251))) (node (node (lf 11879587985) (lf 9150539909450900865052) (lf 11879587985) (lf 11879587985)) (node (lf 16040468655) (lf 123152819290184) (lf 16040468655) (lf 16040468655)) (node (lf 16040730831) (lf 7453205263087864905748) (lf 16040730831) (lf 16040730831)) (node (lf 7919616062) (lf 7674755370644922777670) (lf 7919616062) (lf 7919616062))) (node (node (lf 12416376969) (lf 8043600170231632674868) (lf 12416376969) (lf 12416376969)) (node (lf 105015642841255) (lf 136347495825494) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287348821) (lf 828759098794573850) (lf 53332287348821) (lf 53332287348821)) (lf 3211569))) (node (node (node (lf 1597575) (lf 1008906381418037302) (lf 1597575) (lf 1597575)) (node (lf 35736342732817) (lf 954863184077553718) (lf 35736342732817) (lf 35736342732817)) (node (lf 106115288670369) (lf 7305703361494888349704) (lf 106115288670369) (lf 106115288670369)) (node (lf 1859779) (lf 909828290939273254) (lf 1859779) (lf 1859779))) (node (node (lf 702640716170477700) (lf 123154631262304) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12416508069) (lf 8265096213702441074752) (lf 12416508069) (lf 12416508069)) (node (lf 57730333745223) (lf 7010456379322219577356) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129856913489) (lf 936856486981271620) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013723795) (lf 9150620974244193681436) (lf 12013723795) (lf 12013723795)) (node (lf 12953460911) (lf 123151745466444) (lf 12953460911) (lf 12953460911)) (node (lf 62128917192777) (lf 7674737328758622568468) (lf 62128917192777) (lf 62128917192777)) (node (lf 3195149) (lf 1071975465952804952) (lf 3195149) (lf 3195149))) (node (node (lf 972878684649324680) (lf 98962757976116) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12953526455) (lf 126451354222692) (lf 12953526455) (lf 12953526455)) (node (lf 16711885013) (lf 7969903251635556663322) (lf 16711885013) (lf 16711885013)) (lf 3260743))) (node (node (node (lf 2483200005) (lf 105562445316160) (lf 2483200005) (lf 2483200005)) (node (lf 15100813469) (lf 100063075139638) (lf 15100813469) (lf 15100813469)) (node (lf 15235342531) (lf 7305793433487435923464) (lf 15235342531) (lf 15235342531)) (node (lf 4353927054535982596166) (lf 8191327237512327004198) (lf 4353927054535982596166) (lf 4353927054535982596166))) (node (node (lf 1187975) (lf 981870486713892892) (lf 1187975) (lf 1187975)) (node (lf 25841543503907) (lf 9150593972437638709312) (lf 25841543503907) (lf 25841543503907)) (node (lf 50032947060803) (lf 7453277316283856453644) (lf 50032947060803) (lf 50032947060803)) (node (lf 1859795) (lf 999913478834339920) (lf 1859795) (lf 1859795))) (node (node (lf 12147925139) (lf 981890277923356716) (lf 12147925139) (lf 12147925139)) (node (lf 12550824099) (lf 1008922871206690900) (lf 12550824099) (lf 12550824099)) (node (lf 5839151123) (lf 7453250300183650320406) (lf 5839151123) (lf 5839151123)) (lf 3162391)) (node (node (lf 120409073901723) (lf 98963563397172) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638576050203) (lf 7231790284410349322248) (lf 34638576050203) (lf 34638576050203)) (node (lf 999919527894007962) (lf 909828290536620064) (lf 999919527894007962) (lf 999919527894007962)) (lf 3227993))) (node (node (node (lf 319495) (lf 126450682888203) (lf 319495) (lf 319495)) (node (lf 12013838499) (lf 1116994970222919738) (lf 12013838499) (lf 12013838499)) (node (lf 13222035588) (lf 8191291192222633558024) (lf 13222035588) (lf 13222035588)) (node (lf 66527500755045) (lf 7969930282029413957674) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 2214731789) (lf 9150422815860589019164) (lf 2214731789) (lf 2214731789)) (node (lf 24741830492172) (lf 116554944118856) (lf 24741830492172) (lf 24741830492172)) (node (lf 43985633050636) (lf 7674755338759085572108) (lf 43985633050636) (lf 43985633050636)) (node (lf 16712130743) (lf 7969885257028256448574) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237015) (lf 1008922871206674476) (lf 1237015) (lf 1237015)) (node (lf 30239992635415) (lf 9150621005030519259220) (lf 30239992635415) (lf 30239992635415)) (node (lf 118761551708308) (lf 7969885235038023893014) (lf 118761551708308) (lf 118761551708308)) (lf 3326241)) (node (node (lf 88521223397525) (lf 7822257256844736544822) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356244527) (lf 675614717875765256) (lf 35738356244527) (lf 35738356244527)) (node (lf 123710025195679) (lf 8191264183819008819232) (lf 123710025195679) (lf 123710025195679)) (lf 3219847)))) (node (node (node (node (lf 286739) (lf 136348770959404) (lf 286739) (lf 286739)) (node (lf 10805829787) (lf 100063074910262) (lf 10805829787) (lf 10805829787)) (node (lf 864796144299327646) (lf 6272640657369000624136) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 123709958062288) (lf 7969903257133114802212) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 1269899) (lf 123154631229526) (lf 1269899) (lf 1269899)) (node (lf 10847144907794593103878) (lf 1116994970223247418) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 113263053914246) (lf 8191020978444014092300) (lf 113263053914246) (lf 113263053914246)) (node (lf 1957999) (lf 972874283515314224) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 85769423863836) (lf 1204243) (lf 1204243)) (node (lf 12819226791) (lf 136347495727176) (lf 12819226791) (lf 12819226791)) (node (lf 14966972615) (lf 7453250299084138692628) (lf 14966972615) (lf 14966972615)) (node (lf 3227907) (lf 936857581124190278) (lf 3227907) (lf 3227907))) (node (node (lf 12416458901) (lf 8264979113515059462196) (lf 12416458901) (lf 12416458901)) (node (lf 135802505322647) (lf 9150593986731289870426) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526963769431) (lf 891813891624452122) (lf 66526963769431) (lf 66526963769431)) (lf 3162431))) (node (node (node (lf 1335443) (lf 1035927979182309430) (lf 1335443) (lf 1335443)) (node (lf 10625756950164884652048) (lf 100062269718582) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115221553312) (lf 891813890416492552) (lf 106115221553312) (lf 106115221553312)) (node (lf 57731139018789) (lf 101166210678822) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 85771370446980) (lf 1117015861950873696) (lf 85771370446980) (lf 85771370446980)) (node (lf 12416508041) (lf 981890277923536960) (lf 12416508041) (lf 12416508041)) (node (lf 57729796874309) (lf 7010483400919983849484) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129789796432) (lf 909835988728627270) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 7748434236364146507923) (lf 1008905279020367916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 1008926169741606988) (lf 3691421747) (lf 3691421747)) (node (lf 101553901350691461164236816) (lf 909808495569223700) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 3326221)) (node (node (lf 32437673631771) (lf 954862082686812212) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622839) (lf 5460866824533992112136) (lf 16711622839) (lf 16711622839)) (node (lf 52232909905947) (lf 7305649331493499338784) (lf 52232909905947) (lf 52232909905947)) (lf 3195211))) (node (node (node (lf 10000343173) (lf 116557292929096) (lf 10000343173) (lf 10000343173)) (node (lf 12953329809) (lf 864793387868880954) (lf 12953329809) (lf 12953329809)) (node (lf 42336097181763) (lf 8191237149027105013768) (lf 42336097181763) (lf 42336097181763)) (node (lf 127008828350631) (lf 909828291207708714) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1302667) (lf 810733701544968220) (lf 1302667) (lf 1302667)) (node (lf 10994466657705893576714) (lf 1116998268758130752) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12175256455500754599946) (lf 972878683977744396) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2023543) (lf 118759604682840) (lf 2023543) (lf 2023543))) (node (node (lf 117110136283283) (lf 5771952172) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557179428) (lf 981901273710936148) (lf 3557179428) (lf 3557179428)) (node (lf 14295916691) (lf 909828289865531414) (lf 14295916691) (lf 14295916691)) (lf 3293463)) (node (node (lf 8043618172539944263818) (lf 9150566944242804670516) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 32438948806682) (lf 8191020976244990836744) (lf 32438948806682) (lf 32438948806682)) (node (lf 6510338139) (lf 1071957877122252832) (lf 6510338139) (lf 6510338139)) (lf 3244383))) (node (node (node (lf 1368199) (lf 136347495497739) (lf 1368199) (lf 1368199)) (node (lf 12013887651) (lf 954865381355978810) (lf 12013887651) (lf 12013887651)) (node (lf 1630279) (lf 999873891047030792) (lf 1630279) (lf 1630279)) (node (lf 66527500755017) (lf 101166881767472) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 3288473609) (lf 9150449837458353291292) (lf 3288473609) (lf 3288473609)) (node (lf 3288719399) (lf 119852807929928) (lf 3288719399) (lf 3288719399)) (node (lf 6376005711) (lf 8781559983183671934988) (lf 6376005711) (lf 6376005711)) (node (lf 66528373178456) (lf 7969930293024530235454) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 10256777044239291965446) (lf 126450683002924) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 65424633159703) (lf 1035947767908483158) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106587207) (lf 909809595080851478) (lf 48934106587207) (lf 48934106587207)) (lf 3162407)) (node (node (lf 720662262378037388) (lf 8486340043499488362550) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4362592311) (lf 7010456377123196321800) (lf 4362592311) (lf 4362592311)) (node (lf 1008928926708908190) (lf 936836690403262496) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 819740903416971292)))) (node (node (node (node (lf 1106053) (lf 98963563118603) (lf 1106053) (lf 1106053)) (node (lf 10671579287) (lf 100062269636662) (lf 10671579287) (lf 10671579287)) (node (lf 1581121) (lf 7305658325498614562824) (lf 1581121) (lf 1581121)) (node (lf 123709555343520) (lf 828755801064947750) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 24740957921293) (lf 136348770959446) (lf 24740957921293) (lf 24740957921293)) (node (lf 11745419427) (lf 105559827742784) (lf 11745419427) (lf 11745419427)) (node (lf 1035941177349128326) (lf 7305586270103599759372) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584211023) (lf 909831590682116158) (lf 7584211023) (lf 7584211023))) (node (node (lf 1812127763) (lf 981870488190664732) (lf 1812127763) (lf 1812127763)) (node (lf 35737416622125) (lf 116554004594764) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750412365) (lf 936849887495585812) (lf 53331750412365) (lf 53331750412365)) (node (lf 3318163) (lf 7969930299621600002122) (lf 3318163) (lf 3318163))) (node (node (lf 14564139157) (lf 8043645206227906461748) (lf 14564139157) (lf 14564139157)) (node (lf 9076653869361651925142) (lf 9150621008329054142554) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426865737) (lf 7231979445490303877146) (lf 66526426865737) (lf 66526426865737)) (lf 3178821))) (node (node (node (lf 1089541) (lf 102263910334522) (lf 1089541) (lf 1089541)) (node (lf 10625756967207516209168) (lf 981884781036519478) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 5033746499) (lf 101164197412872) (lf 5033746499) (lf 5033746499)) (node (lf 57181383196708) (lf 7969885243834116915238) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 647185) (lf 9329049700) (lf 647185) (lf 647185)) (node (lf 12416589961) (lf 1116998268757917760) (lf 12416589961) (lf 12416589961)) (node (lf 57729259970569) (lf 720652913172807692) (lf 57729259970569) (lf 57729259970569)) (node (lf 974931) (lf 108864000032838) (lf 974931) (lf 974931))) (node (node (lf 46732801122323) (lf 981884780365135916) (lf 46732801122323) (lf 46732801122323)) (node (lf 3959873587) (lf 1117015860944044108) (lf 3959873587) (lf 3959873587)) (node (lf 123159329751184) (lf 7453178242589612261398) (lf 123159329751184) (lf 123159329751184)) (lf 3260687)) (node (node (lf 50031738707987) (lf 954862082821095476) (lf 50031738707987) (lf 50031738707987)) (node (lf 1515701) (lf 6272523563778688778248) (lf 1515701) (lf 1515701)) (node (lf 50033282596890) (lf 7453232291282698944544) (lf 50033282596890) (lf 50033282596890)) (lf 3342667))) (node (node (node (lf 11074117765) (lf 9328836680) (lf 11074117765) (lf 11074117765)) (node (lf 8265006124671624773776) (lf 864793389747929146) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 46734412161093) (lf 7969885227341442498568) (lf 46734412161093) (lf 46734412161093)) (node (lf 135805189808295) (lf 855777394668585002) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1433735) (lf 819740899860201500) (lf 1433735) (lf 1433735)) (node (lf 12550758563) (lf 123151745384520) (lf 12550758563) (lf 12550758563)) (node (lf 981897982089117834) (lf 7453340366678639755276) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8121147447) (lf 7305793463174249873470) (lf 8121147447) (lf 8121147447))) (node (node (lf 12147925125) (lf 7516782636) (lf 12147925125) (lf 12147925125)) (node (lf 99517816152213) (lf 1008922871475208276) (lf 99517816152213) (lf 99517816152213)) (node (lf 48933972254741) (lf 101165136936982) (lf 48933972254741) (lf 48933972254741)) (lf 3244315)) (node (node (lf 18143888236565) (lf 9150593965840568942644) (lf 18143888236565) (lf 18143888236565)) (node (lf 102816351084699) (lf 6272568599774962565128) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510338127) (lf 7453367399271520305184) (lf 6510338127) (lf 6510338127)) (lf 3309929))) (node (node (node (lf 9740205138888510980100) (lf 126450682920971) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 29140078338083) (lf 9150539925943575281722) (lf 29140078338083) (lf 29140078338083)) (node (lf 56630151028807) (lf 5903624713299868942348) (lf 56630151028807) (lf 56630151028807)) (node (lf 66528037642313) (lf 7453367408067613327408) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5436219409) (lf 981870486714122268) (lf 5436219409) (lf 5436219409)) (node (lf 4228243499) (lf 7516897352) (lf 4228243499) (lf 4228243499)) (node (lf 7449731147) (lf 972854492306014220) (lf 7449731147) (lf 7449731147)) (node (lf 16712122584) (lf 7969885260326791331908) (lf 16712122584) (lf 16712122584))) (node (node (lf 819742003734659206) (lf 1035947767908483116) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101717107957927) (lf 1035951066443415638) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426915254343) (lf 7010483408616565243930) (lf 65426915254343) (lf 65426915254343)) (lf 3309863)) (node (node (lf 87971467526284) (lf 8043645207327418089526) (lf 87971467526284) (lf 87971467526284)) (node (lf 4228341815) (lf 8191047997842755108872) (lf 4228341815) (lf 4228341815)) (node (lf 53332690018385) (lf 7453232293481722200100) (lf 53332690018385) (lf 53332690018385)) (lf 85771235803164))))) (node (node (node (node (node (lf 286725) (lf 9328721964) (lf 286725) (lf 286725)) (node (lf 6375612447) (lf 100060658991158) (lf 6375612447) (lf 6375612447)) (node (lf 106115691405471) (lf 8191075019440519381000) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332622901280) (lf 936849888569327652) (lf 53332622901280) (lf 53332622901280))) (node (node (lf 1187977) (lf 1008922874092453972) (lf 1187977) (lf 1187977)) (node (lf 10773348923200854310916) (lf 9150566947541339553850) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 56630687948871) (lf 828743704692031500) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859787) (lf 7969903263730184568880) (lf 1859787) (lf 1859787))) (node (node (lf 10805715081) (lf 85768618475548) (lf 10805715081) (lf 10805715081)) (node (lf 11879702699) (lf 1117012562409111624) (lf 11879702699) (lf 11879702699)) (node (lf 14027448523) (lf 7453178241490100633620) (lf 14027448523) (lf 14027448523)) (node (lf 7449862207) (lf 8191327254005001420868) (lf 7449862207) (lf 7449862207))) (node (node (lf 10805764233) (lf 1117019159478976556) (lf 10805764233) (lf 10805764233)) (node (lf 101717107859607) (lf 136347495727190) (lf 101717107859607) (lf 101717107859607)) (node (lf 4353854988144777773126) (lf 828753601236353050) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 3260715))) (node (node (node (lf 1138823) (lf 954863185889493046) (lf 1138823) (lf 1138823)) (node (lf 14966841503) (lf 8265096208204882935862) (lf 14966841503) (lf 14966841503)) (node (lf 106115691389105) (lf 7305676339897124077576) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892579) (lf 855785095410728998) (lf 1892579) (lf 1892579))) (node (node (lf 81000833945388945089052676) (lf 123152013983751) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 127005875298467) (lf 105560633081920) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933703852103) (lf 6125012663782550487052) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911055) (lf 1071961177267748926) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013707411) (lf 9150593952646429409308) (lf 12013707411) (lf 12013707411)) (node (lf 11215908654132681342992) (lf 116555749425228) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53331750395977) (lf 7453367392674450538516) (lf 53331750395977) (lf 53331750395977)) (node (lf 3293449) (lf 972891875701358672) (lf 3293449) (lf 3293449))) (node (node (lf 828750302433935496) (lf 954862082686779444) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12416639157) (lf 1035951067114553440) (lf 12416639157) (lf 12416639157)) (node (lf 12691900407449987481672) (lf 7674737332057157451802) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3162439))) (node (node (node (lf 1409392645) (lf 105557948629003) (lf 1409392645) (lf 1409392645)) (node (lf 123708011454623) (lf 1008906379606097974) (lf 123708011454623) (lf 123708011454623)) (node (lf 15235326147) (lf 7674701293364533772296) (lf 15235326147) (lf 15235326147)) (node (lf 57731273252903) (lf 909818391173873702) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 647215) (lf 1117019159478976523) (lf 647215) (lf 647215)) (node (lf 101166882275464) (lf 9150566950839874437184) (lf 101166882275464) (lf 101166882275464)) (node (lf 1663051) (lf 7453232280287582666764) (lf 1663051) (lf 1663051)) (node (lf 2023651) (lf 111063023288394) (lf 2023651) (lf 2023651))) (node (node (lf 10182981046450943836164) (lf 1116994970222805036) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12550856883) (lf 1117019159478976588) (lf 12550856883) (lf 12550856883)) (node (lf 6107603027) (lf 7453223278585886048278) (lf 6107603027) (lf 6107603027)) (lf 3227925)) (node (node (lf 102814874558611) (lf 1008905279020646452) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711688377) (lf 8190984947447971807240) (lf 16711688377) (lf 16711688377)) (node (lf 122060489244826) (lf 7453277327278972731424) (lf 122060489244826) (lf 122060489244826)) (lf 3293521))) (node (node (node (lf 1105927) (lf 6711476235) (lf 1105927) (lf 1105927)) (node (lf 6644129827) (lf 1008908577555415098) (lf 6644129827) (lf 6644129827)) (node (lf 97926681079912863791333380) (lf 909801898499457032) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1108016365720617126) (lf 8191264189316566958122) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 7600842271574581133446) (lf 8043618171436002656284) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 26941055082509) (lf 116554004594760) (lf 26941055082509) (lf 26941055082509)) (node (lf 43985633099844) (lf 7453376395475658784780) (lf 43985633099844) (lf 43985633099844)) (node (lf 7986798647) (lf 882809987549134910) (lf 7986798647) (lf 7986798647))) (node (node (lf 117110136348821) (lf 126450682921004) (lf 117110136348821) (lf 117110136348821)) (node (lf 101167217803412) (lf 116555749556308) (lf 101167217803412) (lf 101167217803412)) (node (lf 119311307530437) (lf 7453367393773962166294) (lf 119311307530437) (lf 119311307530437)) (lf 3211553)) (node (node (lf 17594132414484) (lf 9150620987438333214772) (lf 17594132414484) (lf 17594132414484)) (node (lf 855786745484361882) (lf 7453160220494521352200) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6376054815) (lf 891800694129475616) (lf 6376054815) (lf 6376054815)) (lf 3342703)))) (node (node (node (node (lf 155659) (lf 123151745122315) (lf 155659) (lf 155659)) (node (lf 4228112407) (lf 1008906378532159542) (lf 4228112407) (lf 4228112407)) (node (lf 105015911309471) (lf 7305649318299359805448) (lf 105015911309471) (lf 105015911309471)) (node (lf 123710025179297) (lf 8191210142822503530532) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 352267) (lf 1117009265149542484) (lf 352267) (lf 352267)) (node (lf 1368103) (lf 9150593969139103825978) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768226848774) (lf 7453151215494289850380) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16040681643) (lf 7969930285327948841008) (lf 16040681643) (lf 16040681643))) (node (node (lf 14027071633) (lf 981870486714236956) (lf 14027071633) (lf 14027071633)) (node (lf 11745452199) (lf 1117015860944044104) (lf 11745452199) (lf 11745452199)) (node (lf 13893198023) (lf 7453223277486374420500) (lf 13893198023) (lf 13893198023)) (node (lf 3162371) (lf 7969903275824812474438) (lf 3162371) (lf 3162371))) (node (node (lf 14563860617) (lf 8264961099116549947444) (lf 14563860617) (lf 14563860617)) (node (lf 105015642841239) (lf 1008926170010091610) (lf 105015642841239) (lf 105015642841239)) (node (lf 48934106603593) (lf 7010555466210603302938) (lf 48934106603593) (lf 48934106603593)) (lf 3244337))) (node (node (node (lf 1204363) (lf 100062269456391) (lf 1204363) (lf 1204363)) (node (lf 53328528777233) (lf 9150539923744552026166) (lf 53328528777233) (lf 53328528777233)) (node (lf 106115624272048) (lf 7453277314084833198088) (lf 106115624272048) (lf 106115624272048)) (node (lf 1859747) (lf 936849888703545382) (lf 1859747) (lf 1859747))) (node (node (lf 702640716170477700) (lf 1035951068658057312) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11208532105) (lf 954868680830386240) (lf 11208532105) (lf 11208532105)) (node (lf 48933166964745) (lf 7305604284502109274124) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129856913457) (lf 972885284000301124) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14161207443) (lf 1116978477548830748) (lf 14161207443) (lf 14161207443)) (node (lf 12953460881) (lf 6711590988) (lf 12953460881) (lf 12953460881)) (node (lf 101553310987325458780586000) (lf 891794097059708948) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3244301)) (node (node (lf 972878685320429704) (lf 1035926877187407924) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 136902151184567) (lf 1117019159478976612) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711950553) (lf 909811794104107034) (lf 16711950553) (lf 16711950553)) (lf 3293511))) (node (node (node (lf 4630683653) (lf 1116998270033264704) (lf 4630683653) (lf 4630683653)) (node (lf 106113677893777) (lf 1116992771199893558) (lf 106113677893777) (lf 106113677893777)) (node (lf 14161633475) (lf 7453367386077380771848) (lf 14161633475) (lf 14161633475)) (node (lf 4353927054535982596134) (lf 7010555475006696325162) (lf 4353927054535982596134) (lf 4353927054535982596134))) (node (node (lf 1302673) (lf 1116978477548273692) (lf 1302673) (lf 1302673)) (node (lf 32438747504683) (lf 105560633278528) (lf 32438747504683) (lf 32438747504683)) (node (lf 99739700883462732043010058) (lf 882806691430170636) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1859763) (lf 114361558171728) (lf 1859763) (lf 1859763))) (node (node (lf 14295408787) (lf 1116998268757737516) (lf 14295408787) (lf 14295408787)) (node (lf 12550824083) (lf 116554944135252) (lf 12550824083) (lf 12550824083)) (node (lf 6107586627) (lf 7010555464011580047382) (lf 6107586627) (lf 6107586627)) (lf 3211543)) (node (node (lf 120409073868947) (lf 1116991671688151092) (lf 120409073868947) (lf 120409073868947)) (node (lf 32439015923739) (lf 7305577260705321746440) (lf 32439015923739) (lf 32439015923739)) (node (lf 1826911) (lf 936849888300892192) (lf 1826911) (lf 1826911)) (lf 3277145))) (node (node (node (lf 581639) (lf 9060614216) (lf 581639) (lf 581639)) (node (lf 15235063971) (lf 954865381221695546) (lf 15235063971) (lf 15235063971)) (node (lf 116561454579844) (lf 936823496263729160) (lf 116561454579844) (lf 116561454579844)) (node (lf 57731273498697) (lf 936842187961401386) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 3288473613) (lf 864776895194464284) (lf 3288473613) (lf 3288473613)) (node (lf 26391299260428) (lf 1035944469373550664) (lf 26391299260428) (lf 26391299260428)) (node (lf 1695823) (lf 7969903243938975268876) (lf 1695823) (lf 1695823)) (node (lf 16577781943) (lf 891817186803892286) (lf 16577781943) (lf 16577781943))) (node (node (lf 47832447049751) (lf 116555749425196) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638307581975) (lf 1117009263874408532) (lf 34638307581975) (lf 34638307581975)) (node (lf 972894631594852500) (lf 891795196571336726) (lf 972894631594852500) (lf 972894631594852500)) (lf 3195173)) (node (node (lf 88521223397517) (lf 8043618185729653817398) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362592315) (lf 6125012661583527231496) (lf 4362592315) (lf 4362592315)) (node (lf 123160269373646) (lf 909815092638990368) (lf 123160269373646) (lf 123160269373646)) (lf 85771235328007)))) (node (node (node (node (lf 548883) (lf 98965106786356) (lf 548883) (lf 548883)) (node (lf 10805829783) (lf 1116992771199664182) (lf 10805829783) (lf 10805829783)) (node (lf 864796144299262110) (lf 828753600028393480) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123709958062240) (lf 8191264186018032074788) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 1400971) (lf 126452897726550) (lf 1400971) (lf 1400971)) (node (lf 10847144912192639614982) (lf 105558217130048) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1035941177349128326) (lf 666609717644263436) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584211047) (lf 8781623053369664536624) (lf 7584211047) (lf 7584211047))) (node (node (lf 1543675923) (lf 1116978477548617756) (lf 1543675923) (lf 1543675923)) (node (lf 16040452263) (lf 126451354222664) (lf 16040452263) (lf 16040452263)) (node (lf 16040714439) (lf 7453277320681902964756) (lf 16040714439) (lf 16040714439)) (node (lf 3252619) (lf 8191327255104513048646) (lf 3252619) (lf 3252619))) (node (node (lf 14563942549) (lf 9150422829054728552500) (lf 14563942549) (lf 14563942549)) (node (lf 135801968320663) (lf 1035947767908565082) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426882121) (lf 909828290133966874) (lf 66526426882121) (lf 66526426882121)) (lf 3244351))) (node (node (node (lf 1597587) (lf 1116992772475125814) (lf 1597587) (lf 1597587)) (node (lf 10625756967207516225564) (lf 1035927976699150390) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1597507) (lf 909828288926007304) (lf 1597507) (lf 1597507)) (node (lf 57181383442500) (lf 1071957877524906022) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 139275) (lf 1117015862219309152) (lf 139275) (lf 139275)) (node (lf 12416589989) (lf 1008911876090413120) (lf 12416589989) (lf 12416589989)) (node (lf 44535120437257) (lf 7305631306099873546252) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129789796400) (lf 936857586492899398) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 1220629) (lf 1116991671687872556) (lf 1220629) (lf 1220629)) (node (lf 3959857203) (lf 119853479051340) (lf 3959857203) (lf 3959857203)) (node (lf 15034097870) (lf 936830093333495828) (lf 15034097870) (lf 15034097870)) (lf 3162383)) (node (node (lf 50031738724379) (lf 98962758008884) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953526453) (lf 5534653800828964536328) (lf 12953526453) (lf 12953526453)) (node (lf 52232909840411) (lf 7453223284083444187168) (lf 52232909840411) (lf 52232909840411)) (lf 3244363))) (node (node (node (lf 11074084997) (lf 116553870278667) (lf 11074084997) (lf 11074084997)) (node (lf 15100813457) (lf 7822284280641524072506) (lf 15100813457) (lf 15100813457)) (node (lf 46734412128323) (lf 882780300735184904) (lf 46734412128323) (lf 46734412128323)) (node (lf 135805726941383) (lf 936849888971980842) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1433739) (lf 9150395794262824747036) (lf 1433739) (lf 1433739)) (node (lf 10994520702001000833034) (lf 116553870311496) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 13893198019) (lf 999900281742016524) (lf 13893198019) (lf 13893198019)) (node (lf 991351) (lf 1071975470918910040) (lf 991351) (lf 991351))) (node (node (lf 10537312389) (lf 123151745351724) (lf 10537312389) (lf 10537312389)) (node (lf 3557179412) (lf 8486484175180238897236) (lf 3557179412) (lf 3557179412)) (node (lf 14698569923) (lf 936849887629803542) (lf 14698569923) (lf 14698569923)) (lf 3326231)) (node (node (lf 8043618171440365453450) (lf 1008905279289163828) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015911276715) (lf 666607518621007880) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690001999) (lf 7305766425083811184672) (lf 53332690001999) (lf 53332690001999)) (lf 3318163))) (node (node (node (lf 1630343) (lf 136348770959432) (lf 1630343) (lf 1630343)) (node (lf 15235113123) (lf 8043735281518988918842) (lf 15235113123) (lf 15235113123)) (node (lf 43435608825923) (lf 1071931485487693832) (lf 43435608825923) (lf 43435608825923)) (node (lf 66528037642341) (lf 7305766433879904206896) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5435957257) (lf 85767007830044) (lf 5435957257) (lf 5435957257)) (node (lf 4228259887) (lf 123151745466440) (lf 4228259887) (lf 4228259887)) (node (lf 7449747535) (lf 7969930265536739541004) (lf 7449747535) (lf 7449747535)) (node (lf 8121139304) (lf 936853183077679166) (lf 8121139304) (lf 8121139304))) (node (node (lf 84023517546408279781031942) (lf 136347495612460) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 531458844581576742) (lf 119854284357718) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 48934106587159) (lf 8781559988681230073878) (lf 48934106587159) (lf 48934106587159)) (lf 3211559)) (node (node (lf 87971467575444) (lf 9150422830154240180278) (lf 87971467575444) (lf 87971467575444)) (node (lf 4362592303) (lf 7231817306008113594376) (lf 4362592303) (lf 4362592303)) (node (lf 123160269275294) (lf 8781587015776552484896) (lf 123160269275294) (lf 123160269275294)) (lf 85770967253020)))) (node (node (node (node (lf 1138821) (lf 1116991672963498036) (lf 1138821) (lf 1138821)) (node (lf 12819095707) (lf 100063074943030) (lf 12819095707) (lf 12819095707)) (node (lf 35738356162593) (lf 7453232278088559411208) (lf 35738356162593) (lf 35738356162593)) (node (lf 6913040483) (lf 7453250308979743342630) (lf 6913040483) (lf 6913040483))) (node (node (lf 42334217707533) (lf 1008926172627337306) (lf 42334217707533) (lf 42334217707533)) (node (lf 12282290339) (lf 105560633049152) (lf 12282290339) (lf 12282290339)) (node (lf 44535120453701) (lf 7453160222693544607756) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584210991) (lf 936853188446388286) (lf 7584210991) (lf 7584210991))) (node (node (lf 3422740499) (lf 9150566931048665137180) (lf 3422740499) (lf 3422740499)) (node (lf 62126769446959) (lf 981901273039798348) (lf 62126769446959) (lf 62126769446959)) (node (lf 62127843434573) (lf 7231979442191768993812) (lf 62127843434573) (lf 62127843434573)) (node (lf 3178761) (lf 8191291228506517274698) (lf 3178761) (lf 3178761))) (node (node (lf 12416458889) (lf 8265006135112823734324) (lf 12416458889) (lf 12416458889)) (node (lf 9076626847213796245654) (lf 1117012562409291866) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769417) (lf 7453340374375221149722) (lf 66526963769417) (lf 66526963769417)) (lf 3195205))) (node (node (node (lf 872488965) (lf 1035930178205564986) (lf 872488965) (lf 872488965)) (node (lf 10805829789) (lf 8486484158687564480566) (lf 10805829789) (lf 10805829789)) (node (lf 3615931174303144902723) (lf 1071957875511640072) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 1892455) (lf 891803992664358950) (lf 1892455) (lf 1892455))) (node (node (lf 253963) (lf 136347495727111) (lf 253963) (lf 253963)) (node (lf 828759099600830600) (lf 8265123235300205346880) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57730333810761) (lf 8781370831999322030092) (lf 57730333810761) (lf 57730333810761)) (node (lf 811091) (lf 1071965575314260038) (lf 811091) (lf 811091))) (node (node (lf 46731190509573) (lf 100062269456428) (lf 46731190509573) (lf 46731190509573)) (node (lf 12282405043) (lf 126450683117644) (lf 12282405043) (lf 12282405043)) (node (lf 123159329751184) (lf 7674539171474529533974) (lf 123159329751184) (lf 123159329751184)) (lf 3293455)) (node (node (lf 85231410240267290920763402) (lf 8265096207105371308084) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711622837) (lf 828739306377019400) (lf 16711622837) (lf 16711622837)) (node (lf 122610245066955) (lf 7674593220167616217120) (lf 122610245066955) (lf 122610245066955)) (lf 3178833))) (node (node (node (lf 13221601413) (lf 119856096297032) (lf 13221601413) (lf 13221601413)) (node (lf 1335331) (lf 8486367067296275890234) (lf 1335331) (lf 1335331)) (node (lf 55530505183301) (lf 8191246156226359771144) (lf 55530505183301) (lf 55530505183301)) (node (lf 1108016365720846534) (lf 7453367404769078444074) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1695879) (lf 8043600157037493141532) (lf 1695879) (lf 1695879)) (node (lf 837765199679471754) (lf 6711509064) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 44535388921925) (lf 8191210129628363997196) (lf 44535388921925) (lf 44535388921925)) (node (lf 974951) (lf 7453367415764194721854) (lf 974951) (lf 974951))) (node (node (lf 14295408773) (lf 136347495497772) (lf 14295408773) (lf 14295408773)) (node (lf 101167217918116) (lf 8486511196778003169364) (lf 101167217918116) (lf 101167217918116)) (node (lf 48384216547396) (lf 1071957876451164182) (lf 48384216547396) (lf 48384216547396)) (lf 3277083)) (node (node (lf 18143888236557) (lf 1035926877187637300) (lf 18143888236557) (lf 18143888236557)) (node (lf 104466155454634) (lf 828744803935240200) (lf 104466155454634) (lf 104466155454634)) (node (lf 6510338079) (lf 7969876233336327274528) (lf 6510338079) (lf 6510338079)) (lf 3162479))) (node (node (node (lf 9740205138888510980100) (lf 126453166161996) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 55528894275619) (lf 1008908577555529786) (lf 55528894275619) (lf 55528894275619)) (node (lf 56630687899719) (lf 6051198665889813790732) (lf 56630687899719) (lf 56630687899719)) (node (lf 13282160193960349040712) (lf 7453376415266868084784) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9731940489) (lf 1008892084880998428) (lf 9731940489) (lf 9731940489)) (node (lf 7449468971) (lf 136347495612488) (lf 7449468971) (lf 7449468971)) (node (lf 6375989319) (lf 7453160227091591118868) (lf 6375989319) (lf 6375989319)) (node (lf 16712122552) (lf 891820485338775620) (lf 16712122552) (lf 16712122552))) (node (node (lf 10805764245) (lf 1117012562409111596) (lf 10805764245) (lf 10805764245)) (node (lf 101717107957911) (lf 123152819290198) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106488855) (lf 7305631313796454940698) (lf 48934106488855) (lf 48934106488855)) (lf 3326247)) (node (node (lf 1302559) (lf 8265006136212335362102) (lf 1302559) (lf 1302559)) (node (lf 4228341791) (lf 693629116385280008) (lf 4228341791) (lf 4228341791)) (node (lf 53332690018337) (lf 828755800930730020) (lf 53332690018337) (lf 53332690018337)) (lf 85771235917852))))))
set_option maxRecDepth 524288 in
private def p36805 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13d4064473d8e7a0322848c06d21214416036836f1fed440e088850901cd440608890ff8a16039a87ec261052543ee19680e68e931f8c3a450f98d6214c287bc41f046543d61b78fbea1e7023c81750f18f4e1c7a877cfdf0f5143b600290eb80d201ea874c71f214941d683a823aa1cf10f426a4ff79fee0322872c2fb1f7d438e08890dea1c31ea43dac7ed0f69437e04b830701cd42fe03480c90e6e1fac38f807f000e3f027fcc069217d1eae0648ff902e51cee06487370e761fac3f4871f0f5642fe85f8488a1bb01d418480e6a1b712dc29750d9810640d411d50d18416023486848ef883e23ba86bc00700f5435628585f8a1a70dbc7e750d1823a433e1b7902ea19b0b6400a81bea19700fc05450c9a0661e12863c0f509f242da861c4f100d210f486150c580d2430e255848aa1831efc29850bf801201f23a0c741019142f60348172815f033c06a80aea1770fac1194f5b8c023d6a85cd0330f8542de258871780d21c5a85ac2e1064d42ce39b80c89f833f0414a509586de4252858c0f51f9d42be22090ad8ad211aa84fc069213d42ae1e68400a15340cc3c7449588821252853c0f3214b01a404150a38bf617ba850c58d0469427e021807aa13b03cc17a8fcea13701a47f5504f80d2413a84cc41f0655425e3008532a12b0c047e7c069200a1f5c3be8293002a001c7e7500580d21c9c3aa90049fef3fdc14c509383b608d2848c11d0412023c1e6836f037e41fc847cffb0eb93f6e00d80c91fb61c4a846c7d70f11422e072853ea113082c04690888f431fa43d047b18f361ec2844c401037e1e643eb8760a10f1ce40644fdd879a03247ee81be9eb703242998f5b0e6d421681a8232a10701a407580a500fa4206819872ea0ff04740b842d3879a0b4a83ec54b0ba216ea83dc08f05a541e61f78420a0ef01a40798203046605c483acffb0ed141ce3f18786a0e31f243cd8734a0df0294836c7890fae1cca835c09302064092834c2590c39419e3eb871a9f7703247dd807ca0cb109c20950639ff61e12830c73f0191417e19b83569efb1e047be8326a0bb0994810d0211f7d416e1d8839aa0b30fd421050578fd21c8c03d50558dc2414e2ec870ca0a3087c20d504f897a011403f504d867a0ff41e94ff182023fc23a2c7450fda1c82825c33707a5412628680e6a08f0c6c163504581fe3fca7dcc0cf01aa3ee2821c33706a9410616a903f81923f6c3c1503d8fd61e0281dc41d065540e6132864b053540de3f48778a06b1da4819c7e90e4540ae036902aa06317ec11c502f80d603247fc8176a05b1e0c8008328a057010403d472d8fda1cb27decfbd065140a639b8781019206ec16c5027820a409602e80aca047023c03682652016408616a8777203f1fb43c14ff79fee1de280ec2530869406e036900aa033117c31e50178402077c06480a70e6e1fac3954ff38126014c056471d80a601540fd47118eea1df4388871d0e3e1ebc7f950158e76032238bc0c90e6e1cec38887170e3e1eac7f9cff300fd404e064848b0e7640463f487aaa01f1dd4805500d8efa1f5c3d7500b84ca0a52804c43d0b0a1242803c11d1fe9401603d800502e1400e05283270e5a40063f6878c9fff02647fec50701cd3fd67fa80c89ff71fa43a84ff98ea23fde3f4873a9feb1cf47b781708f231c743c84ff38012122a7f8c09303e63ee27f7c7eb0e993fb6035804301e63fae03d8fe981923eee7dd871e9fcf1f8c3af4fe586d2104a7e5cfcb0ee93f8e10481709fc31fac3ba4fdf8fda1d6a3d3c7eb0f4d3f763ad8fdb8fda1ce27ecc42b082d3f5e3b2823483ab02540ea4fd588360c2c21a4fd3800a01ea7e8c7530fc61dea7e7c17100f63f363a68fcb8fd61c7a7e4c7671f8f1fb43a24fc58e3a1df27e1c0fb04653f063be80c90e3a1cfa0ecc09503b13efe132829283b304ac0ec4fbd81921e2c7ddc7eb0e6d3ee602d80ac9f6f033c068841a9f6b1b7c3854fb3812a07627d8c6d70ded105636b870a8827105407084129f5f038c20b4fad8dae1c327d5c31b08413ea62ca86f89f4f15142b04fa58dca11fc2c34fa3867e0d827d0c6ed075e1c027cfc6df0e193e761da87029f3709bc01d4f9987820d827cbc24902b607da7cac54b0b753e4e11884229f231b8c3864f8f868205841b04f8d878a1c022a0c31105bd14de29b80d30a810dde37183f506ed3e2e2c78f898a8a157a7c3c5151ec93d5e2248f569f0b0edc1af4f839f0631ac2548c5c9f073dd463784ad18b53e061948f7f8eea3df63f5878a9ef7033c06985f09ef3145411285f08f2b1fac3ca4f7780ee1b4c32a849c9eeb12fc2538c609ee701dc24a4f718f5a3dbe3f187529edb0d041af4f6b81b2037c01d426f84da09bc3694f6980ee143c24a4f678a32039a7b2c21b0be13d8e37587029ec318447afc50b0a7d3d7608683309eb71fac3df4f59861a1aaa7abc0990a1e13727a7c09908863d3a7aac5090be701dc22084968bdf17cc07185ee9ea7142429f4f518436184428585f49e9f141c26e4f4d8a1212527a5c27105bd3d2636886c9043a087c1ce4f478cb63cda7a2c13303a53d067a08f4396c216445bf4f418b2a166c5a84f3f8dba1be279ec5530aaa00ea79dc3230d713ce619e83eb07a13cde138830f05513cd62e88f338a9616e2798c32305d13cbe294852d1679) (ReplayFast.packedGroup 6 0x41bc16b408381060a5471c8e791cb6358c74e8d9f0a46376408e8209011a1cfc07c847a8e7f0b8415d8e0c88f7099417a806d00e20b5481187850f0618fc3f487ed0ea21ce40b980c9090e13bc23d45b59c1a0aec74e4523833e3a7214ac2951b22388c7288d51093b02341e6830104ca0b643c287e90ea211da14ac2f7052a12742918d8b1a9a3324046820b023a0dbc2da8e01057639522dac0ef00da01c413082e700920a4c3be87750fae1fac39f871b0e661d543c580c9003602a40bb8329086e120428f8e611e9a398a291c2f7011e09942918d3d193e0f3416c87850f061fa43f687710ef21e346aa82e301de099403682bb1a8e01248058329050e19ac6ba452386de0994047806d05ee148c65882e32041148e1b78265011e01b417b83cd225d127617b8e1f1b12352c663808f04160f3408e82e305ae1e243eb8761037e077c0f08dbd0326344a14ac295093a362c6a6836f08ee1d4c3f1877b05ee395403682bb21fa380224ec2f7093a34f41b78265011e01b47df87790fd21e1416a82e11b0a0aec6cb449d84ca023c03682f7079a0b643c287830fd21fb43bc878d093a03e487a8d55033e351224ec06d05ee3efc890836f033e0aec6a28d47083e42d223bc20b00da0dbc83f42959c3e36246a5808f079a082c14a80fd01f239046de81a11c8611dc6a5811d079a023c07f82f705b20b5c81282630642076c6fe90890576448223bc11d00d61e143c487e90fae1d443b08173038a15ec2d98f511c890dae15d8e2c852b352c08e806b0416387c1e6808f01fe0bdc14a81db204a1e143c187890fd21fb43eb87510e721d840b980c9038a152c2f085b8852b352c08e806b04160f3404782f7037e1d743af87e90fc61d443c3907f05b244841318267857637f2041c47704ce38e473c8d9f1cb631146b18e9d06d6082407a8265011a0bd4036849d052a348402d80f500da076c0f98dd9092a020c05881051de2130c7794495823a082407a871f0e461fac3f4874d0ed242f479a823486e714fc77840b1812602c214ac11d01ea099404682f500da0104815871f0fd61c3c3ba902900360a54277843709063ba403b849486d7082407a8265011a0bd4036836b1bb20dcc0ed849d893a408c16a863f0f0a1e0c3f487ed0e461ce43c6807b01060324194804508fa148a24ec09305c2383402e80b4892b01b424a849d0e3e18fc3f5900e892b01ec02284951dbd11ee24d8ee886e70474104808d00da07043ae875b0fd21fb439187510ef21ce43b3807b010642f414a80c9046a011423d863f0a4244a21b5c11d041203d4132808d05ea0dac16a87850fd21c8c81581951a410dae08080f5011a024c1708ff11c1a348402e902b015a1c7c0ed87eb0eb20702133c4771ace388c70f8c1f1b12352c17b808f079a01a407a820b023a35dc1b9836b1ae607140df85b303b640c46de841f04ce39142da87830fda1d9c851823a8b6b03d4034808f05ee0b648128007020a390403d8e470e461acc3f4878f2131099e08e808f0b6a3f4c16c82670d8940c60ed8069011e0bdc08090250f0a1fa43a890311e6605ca818c0f500d20bdc7e95025811e024c16c8263204a37f27e9c7850f061fa43f687510e7244ac0b94d7381ea01a41e6808f05ee1d743af87e90fc61c8c3c38d729aef082c07a8069079a0bdc83f874d0fd61c7c034808f200a1f5c3c48d73a1ae0b626b3c477012601b4180905722420dbc69e8d5117ce3534046820b01ea0f3413282d90f0a1e0c3c487e90fda1f5c39187790e721d9c3c68761052a032431f84ef1fa616cc6b38d7320ba351420f9099064e1a741708d771a8e1aac02e80d101c202b42fa81db2061417607a8195205633fa6b3c0f50192441c27f8d711ad23d546b3804500fe12f46ba4fd381ea02347e981c4a0af0c0482b8bfb1b2234f407a820f1f9d415e180806d011a44c410583012162394223bc47720ba448482b8e231c3e307c6c48cc705ee023c1e680f5007e0b8c16b87890fae1ccc05281df03c236f4896c1951a25415e1b790571a79417623b905d08ee0234105912d1c46387c60f8d4b198e0bdc1e6806905c60b5c3c287e90ea241fa896c20b011a01b4180912d185e39446a88ccd079a099408e80eb007e0b643c287830fd21fb438a87790e72006c14d80c9226f10dc241863f09de44d673f913380ee1272896c30100da02348969131879a0994897c2d90f0a1fa43bc8fbea25b0c0410590b1a1623532895c5e1019111de71c8e791b3e396c6228d6319ba01b417a808d04ca03d4104811d007e0b8c16a90230f0a1e0c3c4863f0fd21fb43eb87150e461ce43c68733003601fc06483290152115423b85238a4644a676f8ee91eaa3bc282ecd891b2232c46c5806d0602022c171905ca24f41cc16c51258c1e448e10d85f6a16342c46145073a0e61d7a82bc08d00da0c041b78d5117ce353464f80f5079a099401f82d920ae1e123ccc7d70f3142ae180806d041642ac7df87790fd21e5a4f7d1210b9227f41f783e313dd4486716911f86de35523dec79b0f7944763f58758a237022c07782e70092029288cc7e90fda1dc43bc878d050e0a5488bc66b0651419e00d90670ef9445608b8170a22702541109100a223085c073510f807211c2886c179026940fe81f82d8a21717a4370870aa21301b414a510781fa)) (q (ReplayFast.packedGroup 6 0x41b6052906d05a9099e6de8e2d040206340cc81a51a96344c721811d03ba099c07c82f305c2098c02682d50f0a1e1c3a38ffb0ed6051c8508172a073023c17082630e710dae03f903906d5425e1b483831ace352a1b5ccc701de0b8c1f490971bfa405c68981e1008e0294397903306d643ac60f509781de0b8c114808f04c642262118738888f111c22286d2a10b01740585083841a1f7a83fd0eb1f9a359a81cd0391c5941be35884f70a61415e18c8418a07340e460f80f520ae44b46fe805d020206246a590230082046410490eb0e3e1c847f78fc702e2051482ec33506a9415e07a82f300860b8413182d50f0a407c81987710f1a01f414383290cf2391a81cc19f1c5940c60f083a0a00703bc02482e7200540ae0878538a0533fa47e95027832a3452811c1db01590e8608c875087330e6436583a0a0430a64806d00d0915405e0ca8e2c8e6f01a439b473985e61ce2801c08b20053f060368fc09fef01b47fb500f81da405a805c091218d1c4603787109fdb080c7f6475185fa1d42169c08f05a5402607b90daa00313d484b4fe385ee42627dfc09121cd3df618090d09eeb01bc81c4f6989f640227a6c08b21053d2e10191149e8f01dc88147ed840642f23f5c20321391fa627990c48fcf022c86547e585f6408a3f1c4c11ee90206034808080fb01a403e41bf811a06fa149c06d052502a604580a885ab023c16a41c1811a07020e2c08d03891236037848c891701bc24540a581160292268c09109a112260378488892301bc248448f80de123a0e1c08d03850a5e0368296853701b414d429980da0a620bbc06b02ed05ce035817282eb01ac0ba417180d605c2267c091099d134e04884d2814f022c05340ab811602aa273c52b09cd0b6604782d889ab024426a47158fd21c523edc7e90fb51f363f487cc8ee31fa43b847478fd21d1a3efc7eb21651c3e3f5870e8fbb1fac3ef47b38fd61eca3cdc79b0fcd1f663cd87d88fa31e6c3e847c98f361f223d2c79b0f491f5e3eb87e48f9f1f5c3ee47738fae1dca3cfc7e30f9d1dae3f1876a8e271fb4389476f8fda1e7a38dc7ed0edd006e38d801a8e331c6400d47158e2a006a389c71300351c3e387801a80f703cc034807a9e8b0f3410582fd08013cde034820101ea01040ee807a9e6b01b48724d67823a01ac7f144978402125a057c05f015d150604b85408f1301dc7a6478382163d4a3c0c10f1ec1137604c84dc816b024c05a477980ea3d1a154c07505510b7e04b82de8eeb025c7a5417d80e605f2056c093015902ce04980b28eb302547a241d3812a074a0e8c09503a1075e04a81d6893301dc24c449b80ee126a291c4491ed10b5e03a8f3681070c64824407f810601fc71c8e7905ae37646cf8e5b0a46311414a8d2103063a7239ccf7d05a90a5607c820104ca023417a806d02320774020902b0e3e1fac38787590eea006c14a84968a47063474e42d783123a7214ac1c120163efc311854f079e032637386c480ff020c29180c90e720bdc16b807f1b1232c46c58d8101160b8c1328f3480ff082c14a806d00fe30a46648dc301ea00fc20f81df00f7421403d4295811a0bdc70f8c1f1b7a331c1e680f503be00fc171829485af0dc40bf82f7011e0b5c6838d8917f632c413282e305aa1c8e3c287e90e463f4a16bc08f02fe0bdc10583cd05ae099416c87850fd20624800476197a207845e242d7811e331c68982e30232078416b9073037d032604180c90e7336447118e51011a082c1e6830104ca0b643c487d70ec239c40c48dc7092e060c68b4497811a04640ee81be8193148c04180c91b16387c614820b06e2370c20f84971a2a060c72a47378c06130486c45dd8c5a00ea24bc0f503ba4214815437183123952064c5230106359c39b807f17f6360424b8d070306365a03fc26500da023c17b807304160f3403f82d90f0a1e0c3f487ed0ef21ce43b3878d0bba06140c18ec31b9a30dc079841f04764264855900b019217fc1b886990e111776105806d011e0bdc5e88d0d01ea107c11d9099019242ac80583710d321774384473785ee307c6c48dbd01ea082c1e6841f201e344c0c18e2c892f107c10280f504ca01b404782f7012640ac38f87230fd61fa439b87810ed21e3c06482d5047608cc84c82e10a4a076c6c290271b5501fe17b808f04ca0f3416c87830fda1ce43c287e90ef21c8c38a820b00da04643a881dd180a03d402080c92016006c03f84ef0c7e10dc23c84971bc9403e0ee873f0465359e04782f70a46020c6b38265031205fc80087e90f0a0b641e68d96a0031c8c61b8d1b1fa703d48154d678106062471645238106148c0c68e708a47020c2918d67031a39526b9c06d0f0a44643c14d6785ee023c13281871ace35cc6588d8105c63cd616a87830fda1e343a94d7384ca0bdc0c68cd11b9a03bc17181df1ae535de6bb81df03ba323a6bbccb903c234326bac2bb198535ce04783cd05b21e243eb87330ea20014052475385ee1d4a6b3cd67031a365a6b3c26505ee1d7c3a88119031a1df60c08d1a8ebf03fc0ed8ff28eb737340ee8d1a8ea703e420f83268ea3023c10583cd224e06fa291ce1f1b12061c6de841f01f20f3417b85231c591d363008e448e7f023c3b587670fc61fb43c3875b2199148e04782bb1bfa098c1708f7d05b111ee8008782852b) (q (ReplayFast.packedGroup 6 0x46402087231b8607747e9871f0e4244747e38deb892e05146d6c33707a11c8e3918e63020a01046c5811901ea023417a806d043210a40c48d4d041241fc7e983690e3e44743ef90571cd6140c73386111ea237ac12e472381ea362c04682f500da024c3918dc304023cdc7e9841d0e3e44743ef84970c820f2c699c0d1019e105a391c0f51b16023417a806d0126040432081891a9a08248144641a25a13cc03b8e6088b719040828e8d21ae01fc1f4845b17f644fc8448d0688b719040828d331d1a116c3918d3580b64312391c72300ba4312320cdad1d1a435c03f864117f636ac6958dae8c8336b4080909301d23a34179807f08b6080469a8183033a190469580e9019e03447919141228a1cda320c2f31ae23c7408e87eb06ea0db47908577898a429438f8fef1fc21fb480d85770c821b1269acd352161451620e90a521561c7a8a1c4411ee534d669a8d2b81d2033c06882f309861acc852871f1a561c9a849c6991b0136b674690d700fe0fa469980f922862fec6d5913f1a0e016c0c1819d1a7a36b410184c10c06429439280ad0ed6424a8a1cd331d1a116c058805b00ba1c8a8a0c4c309823c8a858c2951a6134ce746826505e6435c34c8bfb1b0242c40ca81891b0a341c69e805d00823f4c08b8d32a27f09941798fd30e3e3f8481e829305b244f619e83d28e4742c439181dd1a1d34d614a8d349f030bd432286af1f02442289dc1731fde1d0a746c2671b113a2627a8e8d044e3a2289cc58502ed3a3627784f701ce0c6474651318c8a191c74690e71cfd44be3ef8fd6a25b13d489682271ccd43063ef90c0a25b13bc27b80e7063239aa893c55d028d40ee02980b088b7099c03f845b01a2033c07f903b0786106222dc07f04ce1a6422d908980b602c23c6c3190d55116e100826505e6116c07f8bd103ba0464893908888b703e486b8bd103ba046422d878ca11f41cc1e584128baf175c2e98173211e0702894c2010f0e407c7f3876b210e070411a84ef0b66174c2fd8c65044e17c23f2c7e50465422606780d1083640ee1b48383219a2f9a695c791207642aa3f2c41d08251a661338265011e01fc1f4869901ea34ac3f29088a22b065466850c9a1d600fc66850ab84ca3f8481e829305b20da47dbc3cb08211f96695869901ea099c13282f30fca065466882e3007e42aa3f2cd2b0d32099c7db80f504ca01b4179808f0312068c3f282e3191e327c677811900823f4c104871f0fbe3fbc7f0870f09de05cc80d84370afe349e31f913319cd1f9613282f30fca0b5431f87852066349a7dbc26505e6334468d82e31fa6432416a4deb8b66076c0e04d2b9a561a64133807f222a37348588db700ba03d4132806d05e6023c0c18d45219a0da40ce8deb0162033c0828de9098244a4852871f207a3edc16c512b9bca18fc8995129823a082426090a50e3e3fbc88e87df02e6070427785e10b6617e46f65127879641ce0df907305b144661e581bea22b34ac34c90b11b6e0174133826505e601fc68681191fa6010438f87211fc240f47e3829305b20da487e8fb78796076c7db80ac9a571a64695826684df09bc1465103a06601f2837c0f5098241ba699c71f0e4240f47e382d9015a076c87e4d2ba20601748684d2781ea3f4c8528d271a6613042578d311eaa34aa881d0b11c0a42c408080f504ca01b4179808f032a06243918d0f1a8e076c08c8fd300820824056871f0e1e1f7c012805f1fc213bc708901b087218fc8998e129a4f03d47e990eb008a349a858c0f505e60b84858472384ca0bcc39182e11a1e04647e980410e3e1c8481e8fc705b243f682181448e4703d413282f321620b543918d0e8d331a6407790fd1972440c5e251078872122a881c0ef033e334287ec69901d2436c84282c2a1eb142489950db80a61ce607480b08d33099c132808f00fe0fa434c8739211332e417190888e73099403682f3011e1ce45e282e30fca0b5431f8785211a3fec39990db02fe2f9c104811d02e6418424384ef18b244cc21b84410036012c62750db978a1d8486d8bd08e730fa439c82bb19a20b8c132808f2111439e18c90e58a2e039a39cc3e904ca108c04790390e720b8c66150db808e029234cc69921b630140cc8dcca1b7064c0ca8c368d33099c34c90db180940b6179902d05a9436e6868119208a076c22d8db70576373222dc26505e60b843f2845b05a9435e02980ff01611a66133807f21ae1a6461b50d98f7e14ba34cc1010d320b843c6d08518211a66214821904ca01b4179808f0fca0b543c2901f211a40dc3c6829306520da40c48be70412418434c905718d1116e13282f30f0a1dc43a3908d00da023c0268d7308b5435e02990d1820202c2866cf351fa2359a22dc04d00360a1c0a3862308b618da24acfef1acd0dae1e5841d0821099e1b58dbd01f2099c60f8495198e0b8c0ef803f21970294863d0b30e5d125624a8e2ca16740cc87550a184020774020807a892b03e48508d1300b6060c6a5819d1c8642cc24a81db016942ce85990a4a18b041405850bd8986391a85ac44108dd125608e82010e3e447424a81c0a167131472350b184c6010c855c2d52147432487550a180d203e410082f3011e077408c804121d61c7c3908725223a1f7c7e3876b0382051c11a8547213b174c2dc426786d6099a84cc04904c6) (ReplayFast.packedGroup 6 0x1fc70f81990e9a37f46634d139b12307c71d80eb007e344c08c8dfd018639148754dfd9b1237f460f4e8b8c3e18ea724c0eb0e45391638f8721223a1cb40df82cf014937f671d80eb0c8237f415b8e2c9c77077c0f08dbd202e344a71cc2ff20291e560cc8c1f0e9a331c0758e1f1b1238e47908d891c3e066460f874d198e03ac01f807f21d6077c6de810d03c2344c71c820b079a0bf40758069011a1c7c88e903d0f2a1f7c16c8015038a16cc71d8331083a10b47a2817f224138ee277830d1c9213dc2818e411c8a18447b2474d80fe040c0498199183e362470f8e3b1b7a03cc7458f211c720c2c3a68043210a37f23a6c0f3040201a4046807b21d6107438f872520663fbc88e876b046a1d346a5811d0fda359c0df81c10ba20da41e58e45044e10423a6c0730446039c277901505fe392404186990e9a3902791c069213a1f7a790ce8d0e3e43ac00280070ea13a361e682fd223a40f4746801505b13a2e08181db03ba344c723c05b015938ee71d8e2c9c870864215830b1d1138ee74580930332307c70f8d8900fe390c0f98d1302320104790871f21d6020407b8e411e461d4471c830b04323d1c71d84b11c8d3c8e13182b71bf93c866c48119085a387c7f7911d1d1a38e418582190312425c6a5841104124462746c3cd041606fa745c1db1c5a390e03f8d891c3e06647468e39085608641858c1f20d637f402180930312068c6a58e430412047479080f71c823a2c7a380811c761c7c2bf8fef02e53c8683f8f1d86d21062746cc1f20d637f4021810305fa0f348128785206602047168e8b9c8e13140d18e429d13105c20c834707c906660cc8e2c880f101c0734e878616089c8804e7f844e1a62738c6030a5d397e21c848883330af403fc19900fe39c2728c12302f9388e032846a8107088c03980829c070bec80d8fc5015a1c9c01e80809bd700dc7b94dc7846a029c6c8c72d0ecd01fe0cc807f1ca93546223846e9a5700fc0ef807a9a2f14643c64ccd8a2a44ca399c2f50c8a1abc352469986323d9a1bac51509350a563a3872e84cf189c332407f8332365c133826505ea01fc17182d5211a1ccc3c3876b01de023c03681990d3208040ef823520c20dd405585fb09de147461b8ec1021614e203fc1991b2e0664668869904ce066403f90d7052a30da39bc4c10c0642942bbd03504690a5614a81051d8234ac7634295a1120a5222dc44106db14547b94295852a346a0ccc45b0332388c6c88e51199a02342bb8dc7040203b439b8c2f007e0db468b81831cbe35426bad11d038135ce07687250ed610841194737999a388c17d8d911b8e077c07686410576380a320c2e5213115de7288d91199a067c617836d032a345a1bac03f01d641b21b6c1e1023200fc075826505f643ac38f8721207a3f1c16a82d905ca43f20ccc45b00fe099c17a864101f206646c58cb104ca0b8c16a878520661cdc07c8d8b04ca0bd465882e305aa0aec6c280491ae636ba0ccc19906da332401f81df040203e41f4807b21d61c7c390911d1f8e0dd468a81831a9a04743f58f39037d0dd608c8dea86db0bd4132836d007e39fa1b6c295191e060c0ce8cef05ea03e464f811d0fd60db41ba857719e5349e2849142890f099403690eb0e3e3fbc7f087df0e1e1fb480d84ef086e121c693419981f206646648c2903be0aec6ba80491c013a1627280a69aeb0bd415d8e691c02098417380a50e5e1ccc3b890370f220a1c88b9108833303e41148d751d0a06645e28be7008e060c5e84d7584ca03e411482f500da3a14744819983320bd46bb8e871aea011c15d8d0e9d13047404680f9178a0b8c0ef912905a93a1e1709099009a323a742c26501f20bd473f8bc51aea099417a82e105aa35cc6794e7f81f2077c171906c8c83099c17a845b0c82362c6588d8104ca0b8c07782d50f0a40cc0cf873797f61c8e01f90ea8c83099c22d807f0d3233246e1819f185203bc17a864103123532320c03f21d61c847e3871f1fde10a410c808d00da082408e907f02e61f7c1b4836d0c82398c39b8261204e07841aa81448c8313dc82b8e6a84cf36241338e1e88b701fc86b845b1c4636447288c2f0e46371c3208e8501e6080417d826507d239fc875871f1fc240f479a901b05b20cf43738379011a397e08e8e5e9cff041401e80b09cbf0bec132806d21d61c7c7f087df0e1e44dc80d464181e608040498e5f1aa2088c0c186411a2d39f630182348c8301040798201011a0bec85090eb083a1c7c32080d12155397e08e808d1cbe011473e8e7f0e3e42942618e8a9cff0bec0368fe10fbe406c27784f30c7e17cc73f4e5f85f6099403690eb0e3e3f843ef870f203613bc27984371cbd1c8e6c88e51031206546a88d1700821c8a732c1731a6b3dbc38c4723811a082439184291a6a3a2a72fc63f226934d6080821905f6024c69a80810e3e3f84855901b01ba44c269ac101098a12c47438e7f0c263d4a391c429020208640498e850c8303dc17d806d21d61c7c85587df01ba3a2222dd0d700fe116c70f8c2900da0bd407a87231a2a060c6a681951b861fac1b486411a6a398a39bc4ef1fc201b4884863f090e39848998f55086e397c022870e8c83060c6a68d8b041202340498e8d0c8203440678419083a1cdc0ce8e649d1b1f7c38f90a5098639a2391cd8b07d2)))) (q (q (ReplayFast.packedGroup 6 0x330a373ccc7084e0c2c17d82192156104415b871f06d2427c8668d468a9f390c17d86e70e3e099481e82d907961c943b58fe11e6a0da43918dcd0f2a153c68d47958206016c05681db0fc91d36039822301cd1c8e373871f1fc23cd41b482fb04ca40f416c83cb20c9175e11a811d0bad1b9e875803d07f7040c05841f3856e07cc7088d0f1c32110426290ad1c2907ce15b8e13096238620dac121033201fc0da8d9f03e61b9c39183fb0e3d1c8e3918cb08dcf04840da807f033207cc65882fb04ca11f421fc2d505ca361415b8d9683e7367c21f82051b020fec38f909f21d63614020906b03e6341a1fdc2fb04ca3f8481e8f3507f60b6221fcd9f087e36046cb82fb04ca1b9c3a6871f0e4a3f8481e876b1e6a42ec16c474da13e0adc6c246e7820619060ed80b2887f365c6cf82fb21a6062469e41b58242066403f81b50206043421f8cdd1bb2077c17d86411c1a0adc74e4549807e12dc272851d80fa115e84080a6887f1d3417d8265079a11f416c43cf9986077c6db437398c633420dccc9f206233fa0dac12103320bec132808f00da01fc3ca816d06e6082c3a683cf19ba00fc875871f0e423f8481e872d1f8e406c16c81b5037205fc053870f1a42188c0a3854908ae10fc3238ef2879f082c3a682fb04ca3fc46908041079e43aa1b9c07f033204843ca82fb04ca023c03686e708fa0b641e68cdd007e43ac38f87210e4a3f843ef872d1f8e1dac80d84ef090634840bf8dd903be029c11a85fb0a3a0dca241d11d090511f617d808f00da1e1480f9033206e421c87590a5203613bc022803f08fa18fc67185f319cd1b9e03f819902421e546b18e9d1ac605b46fe82fb04ca427c1e7c71f1fc240f479a901b05b21b9c1e783788a9f0bec132808f00da046402081dd21d61c7c392911d0e1e1dac0e082350a9e3c8a6b1c2fb04ca023c03683cd1e420b640ed8785203e41ac8199037210e427c87590a5203613bc022847d0c7e38442f98e12890704640f0870f0382029c0a386230906153c22b843e98c740c468d479585f609943ca8d63079a3c8416c81db0f0a40cc84f90eb1a8e00fc631479585f61e547e7836f1d3a04746c48dfd856e38326c4c2fb1f9e0dbc132808f00da010c84f871f1fde3f843ef870f02e6406c2778437090218fc8998ee898c741ac64f4121833201fc09085b505f6099463180cf0212040c0868bc5180a077c1008d8917ce30dc0c18cc717a20f2c08c90729b13080418582fb04ca047483983cb082e109c61b4c6398c636226decbe7186e1e1e0c18cc717a20f2c16c87871fce125c0c48c049b13352c61b4d778e7e06543b04d4b884e344e185833098d300740564c6398d2318a67acfef1fad31a663482fb057a33d40ef8dcc98d30af40c38c6899eb190415c8e0498d30bec67686410e7e31a2676c1e10326346a663c2230616109c1c1841098c740ec6894751840208246a2473f843210ac18582fb04ca082408e9073079610441b490cc8ba74114668412183320bec132808f00da01fc0908109020604340888bfb188a30145e2874d18c60f340ef873f20e60b647468235000a407c39590870a3a029a090c07f024216d62da8bfa8b7301b47a587551f8a3cd22dac2bd1b2d04860cc82fb04ca023c036807f0b7216d43a685d3198e311460283cd0ea21cfc16c8121046a1e1c80f8fe7210e42740e14cc785f6190415c82bd1c0931a615c8d468ba7026c17d826503be35dc6028dd9079a0b643c28ffb08ee06046a245b584ca1df42da8c452062424467645b585f619042e985b48efb026c17d82650efa31143b083cd05b21e147fd847702fe2f9a3beccf50ba70bec13283cd05b21e1481b8187057a448479a45b983320bec132808f00da01fc2dc8cc70e9a1df46228bc5180a0f3484880930e7e0b645f382350f0e407c03985fb1fce421c0e184ef0b66174c63282251ef2039c62c830d0a0231a23bec19900fe33d41328751212204646a582bd0ef9352e15e8d54998f16e40cc8265198e31143a89091023233b65f3817f17a1331e2dc819919da33748488cc699db16e40cc807f057a33b40f989ef9d3a09943a881191a3516e603f819905f609942dc89ef0ebe344e15e8cd099eb0af474e45b98b72076c0cc82fb04ca023c0368ced188a2f141e6820b01260b643c2901f1ff6421c23b84ef17ce33c6039911099db066417d8265208a33741e682d90f0a3fec23b8cc7830e327a3cac20b0412358a2dcc1db03320bec13285b90f2a27be6228c05079a077416c8bd10f0a3fec23b8be7030630da3cac2fb04ca1d7c66e8d77079a0b643c28ffb08ee060464f474d841608046ec45b980fe0c3407082fb04ca023c0368cc704ba16e4308874d188a31a463283cd0416140c81f474d80fe0c34070825d0c22061c0cf8399208a337467a8cf1193e27bc28185e31ef916e603f830d011e16e43ca9045188a1d346344cc7885a33448228c368f2b023c66e8cf50e9b0f3410584f7207d16e6631904519d9066603f8d891c3e066460f874d198e00fc0758795061638ec6898dbd0402352c6fe83310222390485e807d1e9a1c7c39282cf223a1dac0df81c3046a048430085b89a97109c7164d1380fe362470f8199183e1d346638e3b01d600fc6898dfd018643ac38f8721223a1cb405282cf037e04740bf8d4a9bfb) (ReplayFast.packedGroup 6 0x1e363c68d3b042236823c6c20f0416084c6a04787841a082c6b2477d8e5a1ea23b0c43d096217723adc515042a16d42e082510be11d4610d810f21fd1cfe03585851ed23dc40bb473983c60292200c2f7083e1002391c04501ea12f403e46e785ee107c83087990801194602284a50bbb122c2e9d0f100f916e610e812b03a116d62e08758893b034c313878c890f1ab432186a4890b02946c88234890704c41a081d088fb107c102807a88f30ec40be4477841e0dbc0b8443f81e2012c27280a886e70b84131902c86e3010c03e435384ce1aaa0f9c62f0bb906e62d985f08333142c2fb41838ca2195c36941218c7e126a05bc44d08961b4a057c08f05fa3f7203fc07f0332048405d80af016e30a407980f701d6370c7318cc91fe2362c0c18e01056e39520c1cd150082024c1308183061608647a38e611cd212c43238081036b3f2c884418384c2396c0c183711a99060e1b784771fa20a4a05bc07f036a02be09080b90176066403f81f301e603dc07580af1b0236ac65880b71fe2341a05bc093008202dc185842b04323d1c8558da50e3e02042588dae816f367c05b8d3d0312365a05bc36f022e3cd47e88170815f04840f980eb01e602ec0cc807f015e32e488a8c8f016e337410c842b06160104855871f0102334467984c5034633ba05bc265079a0b643c28ffb08ee06e40c48372815f04840f980f701e602dc05c80bb01d2066403f8353087e3fc46f48dcd04ca109c0c182b71a8a36dc08e90cd00860da405781db211d10fe1a9812103e603cc0cc826501763fc46ec83cd05b21e147fd84771a8a060c6e643a1a2423a721a9c12103e6066403f835301ee03cc05b80b9017603a47218d0d1bd237340208119061609942138def015e076c83983cb198e351486683690822038c1d0871f0e8602040a384bd0962156c6ee8de500be42d21d0c26500da3fbc7f0870f02e6406c21b8485225502be18584271bde02bc04083a10e3e351411190aa815f024c25e84b11bba37940578f468743099403680811c061c7c31f8fef0e1e42ac0b9843701c612148998de486a704840f980f701e6066413280b7017601b41a98dd91a1a37a41e6811900820b643c29033206e1c5421b8081203611e431f90f51bc90d4e09081f301ee02dc05d819906a60e8468d811900823a74132806d079a0b643c29033206e1c54040901b086e11e431f90f51d690e860c480bb01ee0d4c05b83a10232010421f8265016e02ec0368ef30e72009402f8edf097a020438f8fe10e1e406c21c863f21ea3ba221fc26500da0f3416c878520663fec81b8715010211dc80d843708f218fc87a8d688743348424e8cfe86a7099477883cd05b21e147fd84771ae2062476041f380fe16d4090819900fe07cc1a983a1087e2f140768c05186e060c6bb8be6887f0af40c9843e87430d4c074908886a7099405d835307421d845e280ed180a1cfc6de43a1857a0e8421fccd101da37321d0c2bd030e3344676873f1aa90d4e86d8bd11c8610fc61b80bb0172390c602811904ca41cc1e584270f0e2f9c7f285b883e707cc0cc8121017601fc1d08353186d0e8615e8e9d04ca02ec1e682d90f0a40dc79a8181223d0d4e0c1835283e7066403f81f313de0664132807f03e60af462283a117a10d4e1328c4517ce0f3423b906305b107ce1a9875b06a630dc0ed877d030e174c0f9435386a60af421fcbd103ba30121a9c189057a07ce622849d17cd048603f812103e610fc72a842706160fa46c5831b06a634540c18d4d0412047423e8cc9007e43ac83f871f06d2447424181bf079635cc20882191b85120e0ef81951b8511f668a81831a9a047410484270616040c15b805b1c02010c84f907f0e3e1c941b48fef223a1dac0b99023037e07041e58411044e08647338dc30ba208d21a9c04121d61c847e3871f223a362c08c82b71c0211f40a28353090635340c48cc71b860f2c24b4483808243ac38f911d02320fa410483d1037d11f602084270616121c0ee8d4d1b8641fc10c8f1c887f048472a8121033207cc03f8d8b1cb610fc664803f21d61c847e3872d041601b404683010e3e1f7c7f090d31a9a0adc70082612212120c23e443f9cb610fc6c5454f84c2427c7e58292890f06246e181dd08fb060c68a443f8206024c180820b21a63534039808d00da0adc7008e6904c2010c84f871f1fc21f7c88484ef0c8a39ac18680e7042e370c198841d00f642840ed8fb91a290f3e19f835e83e7048403f8c29036b0af472a4121833201fc09081b503e60f3c658803f05f60994875871f207a10fa1e7c1f31b2e040c6a541f3879e08040ff830b05f6099424381f3197200fc875871f1fc240f479a82d906d20f2c20d41f3890e07cc1e781ff06160bec215847c890f0f3c72181030126083410080c503fe0c2c17d87511bda01cc3a686991d0e14546f88de91bca192c2558711203507ce1e781ff06160bec21390ab0e3e427c87590a5007a011402081f2879f153c24383ce8baf13d43ef43cf879e0fa418d8cd11b9a108469544878a9e0f3c18582fb0856086423ed0ab0e3e43221e7c26505f611f416c83cb0616109c66386e7056e099417d847d05aa121c047806d0e461c7c39287df21561dac1138db7079e351c2eb8e16890f0bec047804305ca327c65c811d090d1c8e84f90eb007e)) (q (ReplayFast.packedGroup 6 0x1bfa09dc5af116102861e180a1027604fc0ddc0d901ae026404b86c70dd640ea09dc0a11ece133409d83c3102a200404980951102028c0dd8807114906ee460888101ae03540498033003e35f444784710836118c1fe8cda814304ec3f883c30ff222046be88a5102a1fcc04c80930112007c04b8031012a2304413880103f6059c40f828d0506360c6608e051bfe06ec0de80a1013e0b3c16884ca904f220404980950146201e0db8caa8ffb0a0c17447f98ff20364065853c8ff30f0c09d87f1116e232c440888f0066007c29588c108e2118c75647f19052209c3fe87f1104e0f0c3fc80d901aa025444885f1100d1fc61e187f1104e20b644885d5112920ae1008d2a90530f0c06b80d508363f5a413c4cd0786036406b80d50ff217c420d882707fa3a8a413c5e30bb2227a412c43d1fb5201e0db8d9a90070f0c37f47ff8a5a1ad23fcc3c30fe31fc437f47f58a5618123f8c0d901aa026404a86c90bee1732266c3c301320254266882d0fe220ac6be882710521fd42e785c88feb024c04a858d0a8a181c1148561026e07d43fa81dd202d1fc6049809520c606dc81f882c899b04ec41b83c3099a3d9c3fa81b70ffe200a266c3c30132025441585cb0d9204fe2d7870082770f0c6e88099012a201c82887f90fea217c413813b105617242e588290b9e150c36486cd0db616442c387090dea11d432186950cbe20d209dc8270fe2024c0448097012a06dc6028825014613346548c9b03d607a4168813f027634d47a5485f9afa20ac0db87ff8126025465580a310491fee12c81aa8ff3201c6e883c320a21ffc19e8093012a1fe40db83d5195634e417182e507a636346c1836f0556361a3fcc7f90ff641443ff8d7d113e09646be83c30b563414448859710bd1ffe36e86f70ffe1b7433b866d118921e612c84348ff7201c3fc83c320a21fec8368879110e22b40498033003e028c684506d8786035c06a841b198f096421847fb8ff61b7466387fca0cb118c31b4d0988e2118c667488588c6157a3fcc093012a342444290651e7e167c3fc506581260254831cd090fe9414604980951a13092c0fc48859a1222144138d7d105606dc81fd07d10512216684903f1e7e1654442503f867a35f41fe83d3036e3cfc2ca8890a0771aac3494d098b363cfc2cd86f90db620a2462c099012e231431386930d2a340e1fe870a901b342468181df190d201e40186dd0df220342cb8806a0631b7437b5029866a0d5a7b3c093012a3d9a813c7d720c1409614190428997132c2668fda9fcb0b941708cca9ecf094c0fc4d7d813202542a885ca8ec313e43b04d0b867a3f9265ac093012a32b66568f671a16078465a4cad995a35f280bc093012a35ec65581e31a053f960db83d29fbb00fc03e90810fcd3f5e12584309f730fbc7d64dd1805e03540be4d998a8e1582682c093012a366466a81df1ba132b668281e319593d9e0ee81df19113d567e681709e8b017c058427784ea09dc3694f398bee033c29e4f3789f210f42488f23a1c21352790c1110a793c7627e843d0c961242779c11d0f553bc604884fb0fbd3ba61808213202937860ae83669bbf377c2fe86031bc1377e78386011bbd3b7e10f83db03a13a360868e6b8432039a734c10d1ccf086c0734e638a2e126a730c30704d60b7a72dc67b0cee2c5a72ac6710cea19b45894e459bfa039c04a83e49c87138426f8c8a9c830c8c21045d38ba6122271dc10f0202324270fc4f30956174c2474e19807e385e27080a69c2b16dc2674e138cb60aa2708c209023a06fa706d0b90a61380e30885389c03013c8934dfd812e0c440734745897615743a2807c9bdf045c08e8c7a8e8b1d140a347ab80d61eaa6f6c2e304ca41ea6f4c0650075379613182e520f5377631486ef0da511ee179832708f641ea6ecc2f304c60b8416a4dc38a02190c2454dbd8d620caa6dbc21d025605f245cc50f117136be10f83db062210426d2c3db0a810ea637683a90e01367e05184ec9b17100c6c4c34707bd35de6bb84349b0b14647ac4d818b5e1c12631c3e918c516f612c85bc9aef3a1c30e4d738a8a16342b048c78c3e18e2461c5af0c2d22c61e2870487830f0444cc15906c122360b083b906c121b609281d088e711cc46188c70b1635cc45885ad111a21b444c85d90a8a3e2c302858b0dc2161c24f886c9ae7230c2d788c69ad30c4420c4d658aa215aa676c5190d5522e622491328b7b187430b84351d0e10c2239c86d08e622e42de888d08c233b22dec5bd0ad5358e2a2858f0ac13536045808f1a970a0c176487d8d8218ea239c87d08a6024404584ea88d311a401284729a8f017c6a2c44308d535062a8856c9a7b1b0431b4d3b86820f92690c5510ae1346e045808f199134562cd86f899c71b5c6714d0f866a0fd41bc48c391861b5c45c86770ded34362c885609a0f094c2184cff8396171a2dec08d0122150c2a885bc99e71b5c37c46bd8ac21af437c48a18aa217122dec5bd114133b67c5889899cf1b6c37c425184a209040734ce38b161be21b2c16706c933760ad856c99930c8c1754cc78b221be2661c0910116327a65cc3b706cd327e29584e898c708a42184c058a8e16f25e8c31107b641424f7c06d0f5e40447e29015002244223f2c09109fa1f7a3cac0930202039a3c6c05f01591e1e3c682090f0d) (q (ReplayFast.packedGroup 6 0x1040a3855b2256376c25e8de69843156c0a345778aee31a445484c318422f3407980411a5a34ba634c5fb18d134be03b80731add15de610914511522f3403b8eb700e601dc6b58203022e03cc020914721d615dc39085fb1f8e051c2ad9130984345145e680cd00ee00740ed81e3184202b46744c21979a076c45484c303c601dc6108cea9a5b080c2bb4c0f80e601c40d34c038c1a06a25f2c04121652f0e0ed8c20915301dc0388bcd186a22a46078c031a5a2f0c8a28c5a978717ec038807700e62f94101811702e63fec3b480cd003a03ec11a81db03c602b45e14d2d80e201dc0398be5179a30d44548c0f1806080c08b81731ff61da484b8c5b01f631a411a81db03c630845e14c698c023aea610c0cd18d130760f180ed014d303e03b8071181e068c62e4c0f80e201dc016801d181e156c2ae846b1899303e038807700e6162c09b80db005234b460e8bc3181e2fe40e981ef0351303e0388077026e34b460e8bc3019a0074056807100ee01cc5f28117041205cc3a78fc7183a2f0c0ed8147009a303c0669084983b01c403b807317ca045c60e8bf9041244ec6924c1d808e01c403b807317ca045c03a8c1d01b600a40e98fb303b6051c3a187471fde1cbc23b8173188602e41ed80a51842309a696c58b1a82220a454c07100ee451462d88a90fc63172692c04703c2051a616c7470eb922a645485ab228a00b400e846b179d22d60f18dc6852b011c0768294915322a406f80db00ee01c42fb85d918bd22a60388077186a22a4630867b11692f4e32382f501f227bc2488013003241ca5e7c07700e22f4c5e78c4c97a72f5c62b849f18dd2f3e62d84b518c12f366928bd300ee01c45e6912918692f366928e8300ee01c45e6819d179d308617182e5185a0adc6074bd7895244525e6cbd31a4a3a0c5eb8071094606745e64bd780e206745eb4c1b983a306c2518c209a530dbc3f545778aee43aa692cd25097a34a4696915900ee34ba696cbd31a5902a617380a89a6f44b477d4d2580ee2f4c6948ea91d0606746924d2d80ee440a694cbd300ee440c7418bd3094a12c40ce8d2897a73a0c06f80cd005a0074696846b0ad22f4c25584b122b634da5e9c071005a0074235856901be03348488bd322b716ac29c511f8f5242763da84d09a5b01dc0389145213a34b488f8bcea13b42748acc19d1d05455e34b864ca2ab1a5c1fa8fb4a26b19ec37d5131879216c284ed14500e244c484e91351871427689884ab213944c60388077186a44c475b4d7f81e635fa741d145228d35b66b684c51add3a0674084c51d0543b607a82f50fbe1eac38f90eca2a71c7c87548b5879222d28a8c4ad09723132893d1271dfa131477f51278976449a8a5c4a5096212bc784514780ee01c48a587e322a2451c62d5151895a12bc637514ba2a2452c8a3515180ee01c47c18c72a29f09947e0514d895e452e25884ab1e4d45263229062a0370bec80d514780ee44828a2c0df019a14ea888c0752221450663084a118ad44fe62e8c53094631ca89bc1cb068e0f8289ac4b11d9d44c62618ebca25b130c77f512b805a00742375129987a128c6195127897a3c62890d1210982130c78c51219e26131478a511f898634ba88bc60d0bed35fe0ef8d7ea22b128c628511180e20b0a807c08d201d199e3da87768cc7199c3638662a207440c25e84a51d79440e75484b11d6543f60098490a1eb01048754d7f807e431c053429583c60a52657ccaf1afe078465b4caf83c6077465750db9fde05c2866c6d70e1117d62e185f4a193098483950bda1c2133a858c43d099d3bce1048ef2a157151c2af50a1850618f214ac0a7052a051a84ec07700e230d42548c3ca12301dc0388bd709522f3a2eec019000e1772449c89321223aee84e8ebaa123424406f80dd01b60f248478419104621141fa85f71d4542461e288930dfe1bac84e8ebb10d6424403a90a11c653b4e1f490548efb1df405343af8dda0ebc37f4ebb80ee01c475d8f1b0986317a75dc4ab095231d2148d09f0e3e0a443ef46518872194244bc76f08c9224e1e48893213a225a6adc6df0d2e1c2244bc07300ee01d47698ebb1ab638cc2bf87030dd6225c850c6471db1427606f80db0bed426614d8fd102ed425e06f80cd0a7d424e29f8ecc91270f2444948af80ee01d437582669127036c06f85f72122162c37f86eb1126424c23f8605115d424e2c5860510c1224e3028892a12301dc75d508f8dda1bfa844c3f51f213fe639287ad09563fe2840c68f0d22197a200c205080141ce17a8fc08e231c44884506d88721284244506384c240fe1819108a04f14bc80bd1030f8515be012802d006600e479e856e9f3b145c8994e05888613726ffc11903c207022e0c5c11f65366e2db81c49b1b082408e81769b0701ac10890609a7b0334065844300c600ea69ac5c31ead34ae17d829a9a13018c2364d05825e05f2660c79b0d49326e81386a4980b0b2c2638692918b01cc0388259035122de0db85ba915b19dc7d8489f8dda3e7244ac3a71f45224610c8dfc910f1b5c37a485f83f242240fb48298cde209e30f8636904334f41ab480787ea108a3fcc5ab1a811fce217831b0d6d1fc660b8e29094a38aa266c6eb0dfd132e2d687008143028426588431042210436e86f70cee20f20dac1b500f9132e1e181bd8376) (ReplayFast.packedGroup 6 0x197a8d3c34708060f828d2c6ef10391af609b86bca347028c17644eb814613aa8d0c335232d201e1188806a33f0504361519d8bb23eb28cdc58b1fc546661f48420a32f09ec1aa46c38d86158a8cac5450ac545de8bb8ba4a32715144425191868e3772776cef51dda127c771518f87ea1c32430c01d10c146360db8900a31719dc33d89b0a3131b848c3c5e30e19461633b867b120544360a7910ca307038c20c51818bb22dca8bfc5ad0ad921ce00e8872908b0074422517d8622087c20b4d158dae34528bdc3ef07a145e601a8fb2969f1b5c37c8595169d45de2c68b86a2eb1b8c1fa870aa2e708fc0735171854a198a8b7c67d0ded45b63388fb0a2d7087409581d2a2d3187c335863681930cd406451678dd6197a740c99907ea262a573c5950b3e2b9a3f1ce810fc545962f18b7ca18303f486051578a8a455a686c5451a193f6e7ed81ae9f531b6c7d451638bb2181a8b0c3ef1521457e1f79054a2bb11847c5515b828235ca8acc59119cd455e0a08d0ca29b0504814514b8d7e157a8a3c92f02822dba8a2c2590c3144ee34b8fb4a2630854073512d82820d5a895c14106b544a6118912787de108a40bc01d102d44864828677120544562cc859b1629432e2c581aa8fef00743fb5057803a2152813c23103cd40061188ad49ff316642cd858d15fd3fc60a085649fc71584361c6c306ad3dd62cc859b13653da607b9026890b03b424240af841602ba39bc0f70e6d1b6633686d8837303b40dc4f4d8dbe455a7a5c0f71ff120a622f88289b7b03f46de4ee980da3ba279cc0f304693aa62858f389c3f03dc70f473f84221cfa243c501090d3a3628d8ea88d33024c34c4d2582323492054c04901512f5e2588bd69d0b452c8934d9b841a366a461c24d1185396e3368e5a9c2703c47424dc586163a3239cc0470e711526078854885a70bf41694d4d81f640026a5c0f91fc5346e27c8fbe99630bfc7ba4ca980de3da260ec03f1e9922ee2788dc48beb08842fa48ab84422f9244ac0471839132e1e384ca90eb19ac463485b862e384a42bc22720ad20660358f4a8fcf03ac3f345c184421702409c159112916d611085b48eeb0c3c3ba47598eb222ec40c88130506022c04782ed102521263318472901f192c388480b8396171c36883e49013146418980e6900b056c2b8475990322024402808b012213ac27485290eb222ac42b47598122022c40484e90a3613ac2298cc3101e0234047885b0c3a15cc2b5821b1fe215443ac8cb10d1232a2402c81910ea201440480910116330c27584e9101e146c30a885b1156346c40548058116023c4028d4b109122ae23188aa90eb206440488751986203a43ac81910ea222612c861690eb202442d887511562024048808b08c613aa43ac08b011e202c6a5888890b7162c4048091011616a445590cb1a9a21d442d91038db61bd26a6c6790cee21d2455c0910116432c433480f8116023c4078d4b115521ee1298618901321ec6a68808903b0d1c1cd481b84520c6c21a4819903602440458819103a432e29484e8a1671b8438450a387921bfa401c6eb10051cee39d80030026174a2eec5dd052d425e3678664a12303d438850858da20e7a81fcfcd00f9123621c848c9fb739440d84fd3820a02ca3a9c2e10ea51c462ee87109a5709946954f8380c205aa788c4631b3d3c3e33c86730cfa2eba75dc10306613aa62558bc29d033a047c147e39d0231bc3f18c729d0726b4576814112013a068a691209cab2db42318b469c7f19ac33c8677163138f658a8e55162136ee01f8dba8b8304cc2e0469980e203fc34c4e0384c20c041494ded8aa2171a6edc22110d9375e315803a9b8b10ec26f84ce9b830f9420d4dbb81d6432a3acc1ed0eb136d602884b50c6a119a2fac5110be935be13482a89a6f023408e82091fb51b6636c86f69a5f0cd43624d2d8c9640fa45ac1ef015906e602388b480cf1ecc268402d8c1a06e200ec01d00ce00b42364be58b86074a5e7c23b179b17ec29c48a9840603e43d5477386d236ba033c067228a2f3a033d14500ce12c425584a51e0a00b400e846c88ab1dcc143442d8422037e2c2817280cf22a403b80671d7a130c8a28eb680cf11544548077085a34b47408d2d17ca11545e688a91a5e03d409b80df019a01dc03a8067224235bc6da84c51c7e3c4417a8fd30e3e380c69b8f1a9b6b03d406f80cd00ee01d40338e3d1e1e0bd47e9871f1c0634dc78b4d6f805a00746b6cf4f1a8735042354d3784223bc2697c07700e635b2696c1a308a931a6108817097cb115445480770346449a2bbc323084910b62168576978734dc25b84bd1e2915de06e80cd066111564548bcd00ee15dc6e58bc31b8a1154066801d0161115603b80731a86045c03a8dbb0082019c016801d196e022c0758c6917ca1cbc05382b71b6a427c13087210e263f1c22a81471bb632be2ad846a97cb01dc65b80eb17c931a603b8cb701d601cc6a180751b7601040ed8caf18d2375c107909498d300a406d81d1079601dc76f8dc118d20b9415b8db498d301d403b8dbb04ca0bec07590a320f52f0e5e6807700e615dc6a1811700ea36ec45480db00523f4c17a871f207a3fbc23b8dd718d2076c5e18cb7195e3b7c0e88dc1079637b25e1cbcd115215dc5e18c6980ee01cc6a1811700ea36ec7e987211f8e))))) (q (q (q (ReplayFast.packedGroup 6 0x224e43092fb11254c0e3d68f6f02e5153608b854d0b114036280826120194bf698292fd10c21654981530599e64bf2981c01d10b1161e2a28586a60303cc119903500f94bfe2528f04a5f7007497d52fd90c20074439889325f7176442c52f9878606ba97bce2b25eb1614719506780ea01cc36786c7073d380e13090671c0536f617c8dbc8d33089c34c40a981de02a239cc0ed0e7104fe37683b5027d3dde05b8f76852301b41484ff580d63fd2373c2050dcd4036325900d1a594bce10192b49e9712dc022807c8ba73d2c2558f6f0fda005c00285d29de7023477952f1a5460f02977c06308d54bb60be834506c14bae2d5856ca5d30c3473452e78b562222972c5d51f214b8e04a80990b9544fe742913e98e33cac78b84b118e14b860bc839e9d131b243658134804f025404b80d501ae3a2401352078dde0a9490352df834207f296ed2b90b954b6e7ef87209aff138c6bf52d981aa17da96bc6590da54b5612981fc9ff31bbc3324153a43a054a5a6cb4d1ff14b4e2a885551f654b460ad921a82a73cf40a9803aa59f08547d952cd86963eca0e3c03b038e4882965c52723fd4b2619f8ddca5134a242c8859d15354b1e0ad87f8a58b025404b83e4a2f345e416f52b981324ae2961c22707c10f4e1f783d2a5831b2490352bf8bee172295ec30705bd48f6067923c9c27012c70952bb86820d8295cc44300754ade07282dea56b045c0b9529b889e13725bcd1f116f217645ca4b4d969a167c94d52b38d9a172a938c0cf24e14ac60f781f10361343e3718d0ea52f16147794153a52e054c0e38135031607da94dca09141e166c50b52998dde4a6c36949f793ee4a62957c3ef13d54ab6020807ca5572acc1f78a7ca5530e7c953c12f0da54a9625484c3186905460a8803aa5470d0c1a2803aa5370d2494d52a180be431294fc95f130616644b8529d844a06ba94dc34b007543b603690eca53329841fe8a04a52f3cf401d81530ad908fe0fe81fb047e3eca94ac15906cd3fe67fc8a2ea527166c4f65291849a186a53bcb6116fe163c586473b80de1cea52bca5707fa27ea4fbc3f507de27da53aca750bc629da8b9c12702521b4a124c24922e54a3e1f7913aa51b149c94649b99372149c4d8528d88ba16647804407880a101a945c9cd0b2e26c2944ca990b2e2aaa574cae90b3a164457a4ae99696165c57452879b6e07da4f2c66d0cee2792942c0d1019e1062941c9870506279a940c24d0c3949fe2208498a4fb27a433c89b2a4f719bc5d9525ba4b61bd293cd26506bd49de079807ca4db118c936527593120a0c4f452738f6a1f02938c0d30bf149be1fa8e40a4db11845724adb88c6118456d526b8b163cfa6ebc6291bad49a61418638a4cf18ac01d496b8b2a166c4b5524785060d6c1aa81370d82491c2b8526585120a2c01d526388320c6418a8662a4c32d748ac8b7aa48349045c3525fa0e214ba92ec7b30e55496e35d8638a4b3118c2308ae2a4af118c2308adca4ab0fa48c45253850621d2928c5cf0e19493e0d981f6a49b132c3649242a49716348c9460b8a56182a924c3c90e05491e229863aa48b17542ec8b76a487056c8bf50e580ee4392920c1b320f948fe05b9132a447488c2e5523d81c614e291dc3bd113148e67e387a8a46f178c2dd520f8a56483a91ac52b0a4e2bc2919c05f03f548c636586fea45f0f846b480cf0432217a6b4c3e51ad20f8235bc3230d6d0c86190831d0e7948b622e8f8aa4570cd41bc52298b222cb28e0c3c303612c762ca8b1ca1a307dc86881fa8047008c8874ff99492166450b4f759eea26cc4ee859913853dd67fc8f7523813fe64d5859d137d2d36513859d141d009e04a802724412b9e5a68ff915ce48a26fccf271bf2180479551bba43a0f7a5a6cb4d237648aa5a6cb4d16c6165c575522b961e163c5c0522996a6164c57952278a5614b44d24f9782b63e5c7a281faa44b1b7437a52238a2217da910c3e107c6025c90e521f812a025c1f1521d869a0d3c01d521b812a024c0fd52198db61b745194fc9828e3f2411a500780d6401a90bc3c91ec548562c98606a4271764908c5930c09483e293895ca167176485950cd8bb24332906cec51d62138c66b51d982b647628e3c6db238d482e2f190b2a413474c1aa52078cca1984902c5171ee5480e33e8fb0a3870c8c8e152018cfa221a8dfc323237d47fe2ec860489d3028c2744f4d88fe3d328e4c6df0d2e47228fec1ed03a547ee2ea870ca3f316b445851f78a4e367a8c0c5d5230147d61598662a3e746ac4bf462b8dde18ac36951f18bc617545c051ef8b161bd28f6c4bf097212b477d4d098aa215ac6a084431a1147ae1d891a4a3d30d1c20683dea3cf33cc19a858b06ae04dc6a051e5863641628f1c3470dda1b4a8f0c34707cd477e22f8636a3bb151c2a28b78a3b71f5c3d751d9849607f2318c6310d8921f643e8354a3af1664230855ea3ab178c5bd51a5854a46928e9c33307bd47466cc8b9aa39f1b2c367865ea39b161464a51cb8f9e1eba8e4c5d90e11471e2cb86f8a38b40a452751c3884a0bbc0f1835aa38316544de51bf84621092829c6e307ea414a8dec6ef073d46ee2c8859d15ed46e6141912aa36f06cc1f483e6a36b40a452251b38b3a3cfa8d8c6ed07661bfa8d7c28306a946b602e80b4a3570a0c82e51a98d2a) (ReplayFast.packedGroup 6 0x189c7fc409d8c7e0cec04c80930066007c04a8bd9176e2fac5f385b709fe083421e809d099e1edc3dc90111fce12442458dff0af2128c5e48be9215a2f8a04ec09917ce024c5db8033003e138c2368be281130cec03780990126022404b8095181643bc6e88bc107ce1e1c0ca8bd9176e2f745f58be70b6e13fc21e84d505fa16dc1e687bb0f721ef48468fe70e82366c0e1809d002a0b4a1f3d0ef1ba22f0406c80d5184e35f41f3883b0bee025c04c8c2901262ef43758033003e1bf4237860d105a309241dcc271afa1bac04c80930066007c04a83cd17722fec96c86fd08de18345fb882d97ae21421f3cc2701b203542fb8d7d0dd60264019801f012e025437e846f0b9618343688bd707ce20ea0cad0ef099a37445e0820f0c7e01bc04c80930112025c04a882d18ca2f1c5fe8c2b09f20f3417e8bc50f5240447ef90151c2203b40f08c07032a2f525e2c09918ca10f427c8033003e1244245857f094631c462a85ad08dd20b610786eb0c7e0264019801f012e025427f858517e22fec61483cd05fa2f142488439189e11bc6be935310592f1604c80971852024c5e284ff00de02243d49011203e40546f280ef18220adc6174bf18c7e024c04a8ca90f523f7c5f88bf317720f3408e8d9a97e332a43d68f6f0b0a025c04a8bf1023a36341fe8c5897e718fc654901109fe083c03780d901ae022404a82fd232e40540778bf305622f861a98662978318fc04c8095188a2fd45e08be1232e31225e0c099188a024c5e086eb0066007c96c93530dfa11bc3068bd7188221462718850a5b3036496c5197841204742c29303195143be37583b321dd302e9c883b1272220dc1e1884f07ea0ef440f8335232e0ef49a78c0aa7234e4437790eea72320dc9c8938f109d4e461fa8c30a71f487c05050ef854a1994367839a9a77025c04a8d3a98b3025c04a8bf117ba30ac5fccca921de366a19dc33b214630d462c8bf925c6309e06c80d50bf12fe606b80d5012e025436486cd0da219949c8809517f2025c6138c4307ce4e3a9c8c3811b81316604a8bf9013231629c7c3cd1085428e37590a286770cec9c681bd879206f29c6c8c10cde21da62cc5c918b2229219dc8c9079230d209cc33b02720d5a9c5c5eb0c314e26103807aa7074e0c4e1538784b216c24f2c9e513be19c44f0538583160e729c1c46313754e062e18f64852f098414b537f8d820d529bec7a70f954dee04090f1a1e24c429bcc2530c2d4dde17a9108a6eb1e9c3ce5373828226ea3bec0f1262213843be537181ee3d2a9b7c4e11ed14db60a08904a6d735a42094927924e05045b15177a2ee2da29b4c59d26d14456584911515d94da62cf8b5ca6cf2bb433b8af0a383092c8e05309809e4c22681c6e31a054d9671a8d5d06de3a929b1c125115545ce8b9803aa6c314a478252e98a324ba2961c2212585389617f82fb05e638929afc60104714d7603480f505e61cf2801c41f05ee400a854d0a9213d44362a88347039e44327e4c5ab0ae535ee08b82031f9132ae031856a87a30ff419e83d08c434d746bd8caa88b30b9c00c80090eee1cb438d80a9050e188422c8636879f0e941e7535d83c632aa653c1e303ba329a9adc3010531297e323932c9407297c1fe8a02901f1404407496185ca138c4b0535981d601f29abc50909354d5630a810f0c2d4d4e2d486fca6a30eac2194cab996607746554d7b83c235ea9a7c8c1102a0a0c40f4d9181da078c44a8d9104794d36019846ca69700fc0525349823a05ca9a3c11d03814d1693880e684ef09dc16f4c5f8a22170c7024c5998be16dc62c53438a2238129a0c5b303a54cfe13b8540a15342a4193533d822214ea99dc57f0b414ce621e84f909154cde36e86db14154cd606780e30a7534162d581b10c2e06a42b683ad044a3412999cfdf0ecd11ee13182e108f540e66428c7f2072320a83ac20320ea05c2998c1811a214cbe715836f1d351e963d2873491fb23fc2ea88fc9cfb03ec73e532d93de122c92dc01323b700647e04e71894e39c2887d1db0d493e960b0836692c325844b1c96912c633ca4b3c065221e0a324b1c96312c225a42cb895092cb13c4298496187921c144b285ad12c1259638289670b5e25924b3c6ff12c6151437589670e0a162c2ec8fa512a13ed6951803b029a0d82492c5cf0b89248e31386d291e719dc92d48e98a2213723e9c5e903823f7c3e947f387d21fca470c8f3265a4cbc9988927124a248c34b83c5075e1bfc38288e10d963ed41f483fd086223a40d083df05ae0b12998d32f124645b4492532f91e624944018921124e19dc7d88926a65b23cc13d8921265a248c40189270dae1bdc33d88fea65b21d4492532b854a1bbc994c6270cc14c9e14782c0a64b136c2e243a387463e8a991c3a3079d4c8603292b8a63f16dc6c3509185ea42427fec215012a043c7fe50f981fa43e2028c43b00a21c627ecc2191fb13eee0348fbaa5b7010408c81dd01e6070496d807ca63b137c6da531b842215ec95a531989fe41b298bc4f30afe41b298ac74f1f8e052287fc10b00e2089c87f5313812e0c3c073531189f210f4244530f823208040e0451d8976138c28e530d8bfe081c79c530b825622aa3a2c0410e8944e61089138a61310e4250855d08c94c1e08593058c1a3d7a97dce3106de3a821f6c3ed0841)) (q (ReplayFast.packedGroup 6 0x324a625c48b1893191c64b4c459816321407e804300fa1c7c3d38bbd193214642898c95191e4c442c2857918f2062c6494c2f820e38ec5da8c0b0086308a615c0430ec130a60be8c78984f39fc8e64bd589fe2f5464a4c25802a0a4a611c0f700f92fee5fd848a983f067c6434c19990a305615e8c86982703f43598532982308ac64b4c0b8956129c5da81a11925301e170832897fb0e1c6434bfba39619fa5fbd23f19192fd610a8c7c97e70e046434bf180da1d047e087bd003213525f7c08f229d2fae6418daf18f52fa614c8ff71fc2000c8a94bcb97c22f2a5f3c0191a592f8e64981a5834a321a5f0c0fd060612ac4074bdd80e2042c5edce7f17b3022464b4bd589f213cc6478c91013243fa5e3c6af0c8a0bd45ea8011178e44225eac2f500da326a5e5cbb517930aec6434bc799821dfa2efc5df0a6506d6001801103691f6e10d851500ee325c04486a90fb6039a5e2c09109e242fa5e1cfe121d11f6e10d851504ae17da3c5c4f10d03148c6474607a14a2ed22edd0d318f108ae3c58dbd0c8612a417c84f30456122c3d787d7090d08ae35882f901fa190c25484f300de004c115848f0f5e40443e787c3202a1a0429983f90bbe3eb2115c0130d620be407e84a909e601bc11587c3202a14cc2ed86e107f21c32115c0130d620be407e8643095213cc03787db0d02121c3cd87dd0e821efc299822b0bb61654303478b85f21e2c3ee8486977b321417c80fd0956203c6408bbd17830ab46434bbd990a325c32184ab0d6213cc07e8c7f008601f470f87270e521f3c3e486811f5214ca5ddcc87177306340c88bb5095e324a5dbc5010d16326252eca5d031231f252ec2011b6e31ea52dcd2d191922f635888bc940706346434a0181121ab43578c91190a0c2c7a349ff8c9610e4280849093eb098c1708285209641ea4f9c9f318a612ac78049f3893e1294635480d8c4220324b2d16115a1232e4658a0107fa2972465c3f507de27ca464ca0307ea0fbc4fa48bd81fa40b2452cd6f0591228e4fb88a307de20d41fa92929147295c2cd889d93fe0ff452d489b81e608ca447c88f1a62138c648488f89ca137c647487f81ee405c42048779caa2eba438c4f30c06129c2994851822e3fd2427c0eb1fb9213602d816a9097137c420909d0f81210e031816a9083137c4b2483f81ee130480b8532907b41c4298483b802e1222122c2450c3520de22f8d9e906b0fbc1fa89f0905b04c40e8482587ea4aba40fd26506c506fe08e872f0e561cc47fd911d0ed6359c85d81be902312ac24f8c568f7712d4789447982ce486a0d4c1b108f206a237ec2a5058d0efe0ac921a81130efc044867b0cfa22f21dfc08910e219dc43442d18126099e04a81f8837b1744302419581b2035404c8095257d022604480d9013f00cc7b9408984ce06f41d08195011201e404f82d1109d0e8669d80a0813f06540de808900f210741df82d1077a20dc06b80d5037a34ec20e8411032a00c41548dd1011201e404c82c5058e0e8413d831b1182205430f82ef013e18ea168c0d700620aa406582d0877f035c0de841d032a00c4154808900f2032c46482d1877e0cc41634195837a0654167c3bf0999065604481bd032a34ec6e88837108601a406b80cb0132024c04b80950142205437e884f07d6232c19883231b1e393c73b8ccb1cf2353c16882cf09f210f4075803f1a6d06f606c80d70f7606f437782a517c106f60de938d11911eee3dd81bd1022213c465883701ae0354421841107d6207c7d583eb012a20ec4128d8e903f02240de8811109e20dc42183eb01ae035420888cb103e20b441a883b8646205241ac093012e393c82e8ccb1fca36ea416c84f07d63eaa412c81f036e22946be914d111d1eee04b881101ae035404a87ba902306f4465938f07d220dc06b80d5012e02546e086e30d961b3c89d870b235223223ddc41907c51ee62588bc28f0f13e441241bb9fce0712044c1bb01111bf606b80d50df906ee0dd88c110ee19e446546fd81421042237c6cb212d0cee63f8635191506ee0dd86ff034a4922133d1b11182232c33588c9032b1bbc1528266813f138c4404089813e02240ca91b1119106560ca809f01120cec321846f0cd6232c1d780d701aa105c06c86ab109a21041f78c4a88df036406b80d5118220f41d7841710960fbc3558c4a832b027c057c3472589027e044833b032a027c0578647106a1b8c04c8097012a1a4c36686cf25c60f9423788a3107e178c1f3c3fd0e1902be06b80d90d55027e06b80d90d56035c01882a90132307c27c8093177602545f78097182a01bc06a8c230c86232434986cf0dfa204443f8dc107ce028c04f80af183111be323889a87cf02545f78119023a2f2c0c28bda832b1b1c04ec0d901ae026404b903a8113035c06a8097012a022404e86cb0dde370204ec26707ce309c04e80890676035c06a801f006206541c6926308de106a0cac0d701aa025c0ca446f9a76200c9a7828d113a16146094195812a06521f3c08901ae035404c8097012a172c36486cd0da219940cac2a51b81027631f833b0132024c019801f013a06545db8be7184e16cc6be83e708e22f8a1f3c43d09f2128c27190bd091506560ca808885a7077c11a419581b2035404c802f012a05f42fc839125663fe204ec09d01120354017817d0722) (q (ReplayFast.packedGroup 6 0xc9c63c821718fa107c3a990ef19061a3c64c4327990e0ad406f8c8905ee2ed439187270f22325c8cb8c95206601a45fa82ad18fe492488e8fef1b7643fc64c8c7d042a0fc46f78327085a0b8464687791905037e9248fef17ea07fc111821f01be31e46f78c8d1b7605cc64c832910b50fc60ff8217042a08648a98c7918f637bc64483f107d605cc04681c50bc2405206fc1ff0446087c1138c791bde037c64a52498e3e1c8c87450ef85f243ba391cc9722c2038c07a8723214a322c25891cda28632325facbc118fe2fd48b05153842e08548a94bf59f7a2ed4021836901ea43ac38f8fef239a321c1c38c9718f241fc87f8bf518f54736111821f22a7454c63c51cb97e632228d4c7570f62123a8cbc225044e086c63c90ff18f9353e28084fd1a9d43062c2848e9b77430410c8dbb18f943a67de8bb4a1833ef4860808d18f608548748c7ca1832ed4644830521d231f410a821b18f632542819197008631fc15590c101ea32128cbc21b192a140c182806b03fe3fac07a9161a29e3212874d0ff192d36ee7de8227192a140c10f8c7b011a07fc0718bb501e643a46dd50ffa29e43fa8a9cd6718f543fe8a98c99176a03cc64481ff01c60384642841f21520da4802879908020f2c3ba86ab1906196c1e68c8d207231ec87f8221192942a65da8c89083e0bdc0798bc118fe010c85482e119061de416b8c8d0c7e1a3c3b08c8ea2a72ed40798c89229e32143578d4b0f1e2f04819909f18fd453e1588c86a1ff03cc0ff84b10b0a13fc39d82f705563212877c6af0655430604681ff2182426a6ddd2971b763232874c0e3019e036c17f830505f2320c6448c851122088c15881a69b77023484d8045184f450c6454c079f821e6e3ef800722a51cce03b808901ce37f417883150616320c6408c8504ca301c884877f0f361cca2efc30309de1454284850f192a324464784c301ee177c5e2437181ee3eea194c271190609a463f803100560dc432d8329184e32321b8c271190609a463f8039006200ac7ce8c8d0b0a15fc64a8c930a3239fc1138371224a36ec08950e78cb63e72869c2ff19320bcc642832906e135be25880c701760bc403a8089087a434c31f82d7055235bc641803518fe0bcc0218c8500fa1c7c3d3848921c631e42c283711cfe3252871c22302f9434e05d87612183010c4fa45dd8962191c2ee50bd8a5608ec1f88420a17715fc0b88c930406068c63e50ad821a33c284cc4f11f9710ec2684c11856630446424fbd856a321a7bfc4bd226611046454c078112191c3228c8d21ce326214dc20f00d60dbc6039015205e40dc00a829a980f003c008909897971ac407e82f1062a0c446408c83179631fc80d8f7f180d387e178830906163204644826506de363614d8fd11b191f3e35890c08f27080c102867f98f20e446444329811e196c646806f192e03a406980cf01a2032c33f8bb50216041c7278c9118fa321427986b305e60b847de83290f261f246328871192519fe32d8c8d192e03a402184b100fa1c7c81e867f1bb2321233fc111192219fc27984f7191a196c64c467f821a31f40888c9101d2034c0678fef0f4e010c31f808f0cfe32342558e1f0fd2308c00b87250ed61f3c06182fd05fe322464c86530cb23f2c63c858502e232541b488570bee107484ec5fb04753f2e1c8817d025a4a9a3e7c0691fda1f7c63c8201040a31ec64483911b6d19fe0888c9101a6010c64b84c3184618fc13d871f0e4e3f843e78fcb1902196c64c8c9709861ab433f914306753f2e13182fb2211153e7e5807c86e30444648909d01d204245da81111922043463e854f1902023c06980d106e2323485682a91fda0bf4644838d072648fa1b8c10d18fa04245da8203011e01a40888c9101d212ac2e9858506e2325438f90330fbe34dc17f8c891a2e3262856c03901a644ca84ec4f109e6425e64788b91919153e047820305f6153c7f6909506d213d427b8c871912325464c907b884e215a1b5c2f305c242a41b5907aa0e316146144c458422081c63c8c7d030e31145da503b8f4e2fcc3bc82d7191a18fc2478fe58962325a7adc4f51eb53f761138fab8d1e172c2fc4f7787b617041138311083614541c683931eed27d664382ad18fd05d603887770ef6407c38d8f6f02ea05cc1b78005023a37bc6438c89012a0aec10f8dfd18fe039c641830b13ea321273ccbc918fd39de00b801902e63f448844e558f5a1ebc7b78fc502e600548844e4f80e204240734e11879637a60ed81d09bcb081417b87de9a6f023c17e9014835306a40c88d370313062464341918322321a0d4c18f0351374617a82fb190a438c6414dbb8a1a445a0d4c1871b7606a46484dbb89e613c46a7c681191934de0d883871a6e32023edce3b09e613c427a84f7191a323c64a8c990fb622e269bcbb506d202f42778c9303620e2c1bf8383191206a464884f309823234852923f0e3e18fc6a741a982f205ec69b810b035134de0bd807306d2324c5018bb503620e1c1c5837f190234dc6468d8f816e1e226a7cfe126b534de05e80c709de12bc27c8501191e326404c80e70626320c1328bc3052534c622487889997321c1c38c809983111c6f44c9b80ea427c8758c7f007a09a4022803b088e322a638cc87070e31e2632c203031e31e262cc4a9192d315663c8c4f831e) (ReplayFast.packedGroup 6 0x441601782f10052037c7ec8c99006a1a3485f82a90d4e039c64b863f207e323406380bb0eae3dbc3d8872521ce12a4245843d0d06323a873cc9102162ed425890a4a17f1a348a78c8505ee472a615cc8d05520aac31f91f518fe2ed46158c96a07f1a3481f8fd9193140fe01b90e69fb31a3417c91609eb7366c6474de982ee3dc498846538ca64b5a625c5f919291a3664082fb19060c046448c4b07b61a341818c9901be37a464a8ef39fba15642fc4de999020bec641830319321a3c64783011912312c1ed8c7b0796031c08a80370b6e366c3b187bd09aa10f49028c8c989732041808c8905f6320c01a85408d1b00a46408dd119220bec64182f5190a0c046448303193202ec178811501be146464a8c4b08363f6420b8369069631f420e84270d1a1804954839520ea31e2625c3031932144c6478517191a10f428c8c950052374464882fb19060c0464480c7022a0f2c1ed8c7b1b361d748088c59189537461818c9901be14346e84dbb8422081c63c8db5831231f2614c2071eb5177e322830322121dfc3e485de805700d406f8c290c7e00ac1508c80805700ac193825f0062037c1818db5011e02446418c8f060e09ac2878c7f1c9e2ed48848fe10e3e427a6dac30309ee0c9c12f8fc0805700c401582110406083c64a8c7d191214546e24d8d860616143258d8c98cb13dc28084fd1922323464780991e8d31561018115000a37bc6f4807a982b083c03583270e3e003c3ef830105ee45846404be38c7e196c3f48c8c97bb010c5e7c2ab18fd2b8e27b83052029280e17a8c1f18fa03e428b820300da280c31f913311720dd421b8441191e32546458ef11c861e746da8c9694070bd407c826122121ddc7e2876f1406325427a8d8301221a02501c5170a46116c7b98c8f191610dc98e8c9682eb32041308c8d1a5a1dec3bf8fc51ede1ec45018175192a15e42c28c5482eb05d46488be3064e320464682611a5a1dfc3e48c1f18fa21c43568c9694071404181864b00da307c63e8491091e004c00b8a03192a05d46488327094e41846328c92940710b463c818f192612b464b4723861a4122290c69508ea198a0d2c77f1fc21ec438f848b001202020bac50b01be05d488b8c9282eb042c2858175191a307c63e807101be325c04484ad01ce305464280f9034a2f7418b8313191232046418205083e191c80d877b0ed62f3a0d2cc97191a32643218c8500e2042c06f808901ce0bc40d29313055e0a8c6418c7f05c2256a0d2cc97191a32643218501183e31f464280f919022f2499682c10406063463c4175992e0db42248c8f0882322c21b81751922223c27881a5192212d41938c1f18fa324c301852f0f861e846da8c7f057232143598ae282eb05d419dca0318f105d61b684411916037c9838c93097215bc03885150066042c07382f1183e31f40b681ab05760af41e183c90676321454e8b1515da107c644859117ba326460f8c7d04060ad415d8c8118fe05d48a441219f8a34aa06fc1ff01be320499a8c91064e1c8c8828bb5183e31f40908c95044a089c1108c79191231ec6f7830106de02347fa8521207d048699a8c91220a2ed460f8c7d0c0213d419380df190201b40ff812118f2088c10e8c8918f60c04046873d0ed6498a090d335192213d46dd8c8d01c63bcc10f8c89024242fa779d105176a037c6408ef305ea3062779cc7b266a324427a9105176a0c9c779857b17c544163919335192236ec64680e3096e309a391d33519221c8c2788c8f1b7643fe2918c8ca07f441483a4723a66a324419380df190207fc8cb8c7d207e43fc6448223043e089c63c8def192a18043918c930af61eac0b983030eae1f4420a85a48e471c8c0d28bb4a1ff4cd4648832721fe1c8c5da903f232e31f406f8c8100da07fc180873d0ed642fc63c8225192a1804931c23b220b107c60c50bf81be320499a8c91064e40fc0ff8301220940fe6dd8c8d01c6024464784491ee51c8e99a8c91064e037c6408723011a000c0078c7b043a087c63c8c89207e11da391d19718fa4cd4648832721fe037c64081ff0e4642fc64a830105ea180485287250ed6108411d52498f9214ba8cbd33519220c9c87f80df190207fc60f821504322ed463d8c89011a0c0485f432781ee03ec19350ff8c7e36ec64680e309353df603e8009091536ee06f8c811efa31e41118c8906024cd4648821718fa03ec87f8bb5095613cc388864b1932038c0708dbaa1ff3df463c818f21fd454e24f8e5ea1ff4cd46488f7d18f2085c63e8225192a1804649861b094e15e457b4f7da66a324427980df190207fc7be8c7d01f643fc2c28c95044e08846448c7b1bde0c041b7808d1fe943fe99a8c911efa31f407d84f301be320403681ff22a6322410f8c7b011a465c87f90152022316424750ff81be320417a8c85266a32447be8c7d09e603ec2e990fea32f037c6248c80a2a74cd46488f7d18fa13cc07d80df19020c04624829a9efb4cd464884f301be320460f8215043608645da8c7b192a322407b85851ef943fe60a8bb49b7718fc3554bf5991e18fc45c485b89363232391c0df190207fc112822718f2178684a8c8887e31a3c64740dfa2c2037c194c0f901ea0c9e63e8c1f1769037e92481ff190e0ad41568bb5192e31fc0348723232e1c9c64a879101be322417b8ef1191e)))) (q (q (ReplayFast.packedGroup 6 0x41843a08c990f221ec464b84a90d6643041958c95083a215a81fc733031a095c5004d9b9b36325a7cec18d18f2023410481150d1a3fd26cdc1b30e6632340c68c79005200bc06f8a01062e095c6cd84ef09e6039c6488e3b21ce04440858c7d0e3e32147f78d6706d242a26cdc18d0e6606cc500831704ae18fc0c68c79041202343998c8d0d1a321c15a90b71769280674491cf0cbe1b3409a4733831a31e4035868d1b363e7481f87331902196c64c8c97220a31ec0468209229241843c88a011912453c64283f521dd28060c68c7900d640fc7ce87331902441463d82090d1a02348a490610fae325c32d8c990c7e037c50086a4a2933e743998c81054600a401780df01d20c9c07385091921441609881330ca91cce0c68c79006e1ccc108836d19291cce0c68c791b360dbc644868d1f3a18fc81f90bf06d2037c6438733190a109c20c4733806e4814194903f0e66326285fc30b06223214641832917dd425e7de8c80a07f00dc2778f729fcb063463c8029005e037c7438111191243741b78c809fb3011443f8d35191d3efe1ed8c829f571a3416b8c83011e3eea7cec0370931366e6f58515192a063463c84ef042214246488327022a1a342878c8f01223fd2290c521193133360da8ff694bb130c64b4a5ba29e3202491c707193119763ae903704ca11ee1b78292831b00dc23d8c990cba248c0c6847b19320c5c6408313190609943468a5b1892442252dc18d08f6326418b8c81025631ec18c8c890626320c1e682650d1a40fa32ec18d08f6326418b8c810626320c18c8c89025631ec31f909688f7063423d8c85060e0c246418c810cba1ddc52d863f2035296e32e8777031a11ec642830919020c1c641826514b606340728037226519760958c7b031a11ec642830b19120c1c64183cd06123204132868d1f3911ee23d8c8d14ba32040c680e5006e0a8c899447b94ba320423d8bb500d204ac63d818d062a3224194865d011a1a3428090610f22333420f8db4999b0ca48778c9688f704ac63d818d14ba320418a8c89061e320c1e68c89183e31f420f832908f60abc63f4c4f8652192c8648e7894bb00dc7ec865d06521cce5e38c968cbb063407280d1025631ec3468029005e02e4062820d0402082c64a8c7d191239fc60f831519322ed4640865d191a3f94407465d81be14863998c96831b00dc290818d1ee632320c6c18d193200bc01480df0a42039c074865d190204ac63d868d0c96140452e8c7d0402313a52ec0e9183e38ec345cc0b101e2ed20c6c5210d56037c095812d025e0634644868b191e18fc0c18ccd19191a2e345868f14ba1b4a666c02f0052037c29080e701d21974640812b18f61a3427c8c4f040231f460f8e3b18161c445da4c4f97764cb25f8c3cb1b352f9e1c18c8694bb0e546e0452194ba1974640812b18f604bc193825719223264284850b0a0e323464a85cd191e192c2db8be7176a03cc63e818b192615e42908b7497cf326460f8c7d01f232141938c910a120ae40ba8c7e94bb06346448be7190e0e0c52e4be789de1974640806d025631ec046868d20c240543a08fc520221ef45f88c99199a143c2838c8d1922192c5f384ef09161fa42538c4f176933360958c7b011a1a34277865d190201b43a087bd17e2323c64c84ef011a1a3403687410f7a405480890610fae33342db8c950a2a142c6468c910c9610f4352848b0a521342666c4ef006e008426a843b08da322a5f8c4ef0a2e14642898c8d192a3334647418d8cba3204036812b18f60234346820b031a095c5f884ef0a2e14642898741191a325464787bd199b16dc7df4bf1831a095c0958c7b04161974640808d025e04b434680df199a18fc0c18c8d212e320c7d5868f192a323c27f85b717e1425e3468265079a406c81fc7771f3b407c16c4f7d8b6617e2666c6ab0319248e7ce8c8c84af00a401780df01d20c9c073850d19210636014802f01be32640c680e9064e039c648850b1245063664c825703192ee68ed8490831b0634491c707192906364918037199a3234643865d1902192c036812b18f60234346820b202a40cc808818d17723df45da49238a0213f484b425799321974640806d025600dc49186c704ae3f6627b850119221e246464257993231ec10583e9011a1a3401b8021005200d439e8fe70ed61c1c64a82570a221a4c91082de84af082c08a8029005e037c07385f90bee16cc2fd8257038a31f41f7823a924704bc09689228cbb2ff432e47178a0230445da84ab0e2e3c8e3218c968cbb04bc096803505523c8c64686558caa19743694f23825e04b401a82a90ca6326431f812b18f61a3423a8fd91f7a2ed4791903f041a3254288850b191e32446158bbc9e4714041938c910a0e142c6478c95192e10f42db84b11e46122a81fc6531f7a2ed464c85010c7e023481f4fd9825e04b401a82a90ca63264014802f01be039c7ec8bb51822042c6484fd9805e00a406f80e701d204bc09680350552194c64c85010c7e04ac63d808d0d1a3f6481fcfe50e2d3f66017802901be039c1068201192a31f471d8e6917791a3601a82f10d1a3f6464c90bf055240fc63c812d025e194a81fc02f05e200a406f8fd9193200d434690bf05521a9c073903f191a030c08a9105010e445e06f842d02e632542bf85f71926183c306914f0225) (q (ReplayFast.packedGroup 6 0x4c40c68c790d1a045401a8491176a307c63e82030e2e326432983f105520da47fa47178e66304464644918e6632340c68c790afe324c15e8257192a0ab40168c7b0d1a045401a87170922080c1078c7d1912183c39d8c8f0e7e32643998c8d057a095c64a82ad006a325c5f9822b1856321239fc51922491cee28893808e2f095c64a802d18f600dc0488c8f0d23144432ec5c309b912460358ff50e82426c1b487b100120aa431f87e8857b095c64a82ad005a31ec3998c8d031a31e4035868d005200bc06f8c910ea2142c63e80e70406042c5da82bd0afe324c30685f10b86323c04887df0e3e439c64b42bd84ae32540168c7b0e6632340c68c790d1a04543d5873b012212946478c8b0b863d3a156c029005e037c074832701ce142c6484257857a320412b832922c1095e0168c7b055a095c1b48bd11906023c0c68c7904221ccc6468585056b1a3408a87aa84af0af464082ad062a063463c82110e6632342c2802d18f604cc098868d022a00d489c87570f62095c817808f0122004c6418c8f092218fc154869107261b4a12bc733191a095c32e42ad857a32043998c8d005200bc06f82ad056a03a419383291922321439183090cbb32647918716856b32243998c8d022a063463c82ad04221614346902f07e2248a156c2bd1902063463c82110e6632342c2868d06d2453c6428c8706520ad4156865d176a31fc021807d0e523eac7dd87b10c7e43f232ec2b5192e12c45da42bd8cba31f439f8c850e6632343f58c990c96063463c868d190e27bc07982bc93df08442c281c48cbb1fac64c873f190a19741858707191119763998c8d0fd63264325818d18f208442c2802d18f61a34014865d064e32447fe8c8f1caa32a23f5c73f190a063463c82110e6632342c2868d022a0c3412b87ab07e3023c04883f119050af615e8bb48f37192c0e2473f865219760c68c7904221ccc64685850d1a0cae62481c593de496c248402d8e6632340c68c7900d61a340468209065632040168c850f360ca431f81c5192a161427f87410f622ee20e2c02d0f360cac0c681b31d121ccc64681c509f2323c5db8664838b1cfc644802f005a321432e802901be0ca43f580e7031a31e4104808d00d61a3408a90871fbe28041b4841b079607145eac5b324e12806046832b1902063463c8209005a3214194879b0c7e1a347fb473f805a32141958c81031a31e41b7873e805b00b464c832b1902063463c8209011a1ccc646868d022a00a401780df061a095c3f580e7022232442798c87252e3fd464a836906de41ec64447eb805a32640c68c79041202343998c8d00d61a3427785130a3214343a08c8f192a32443d887ea8f3700b464c818d18f208240468733191a01ac3468c85065228043a087b10f36144c28c850d191e325464887eb887a161462c84888f3732140c68c79065632043cd836f19120da432e81b3006e0084014802f01be1fac0c68c7901be06cc0168c99190a19743cd8369065632041b78c8917aa325419482090d1a02340358a01210e3f7c08a80df08361a3c1e58f5a97ab00bc01480370042106c90e8ef307c928060c68c79065632043cd836f19120da4642865d005a32640d98733191a00dc0108029005e037c27c8c8f0d1e1fae20d921d1b811e6e642865d065632043998c8d031a31e4014802f01be1cfc644879b09de13cc5ea80e71c762ed43f58c7c8f37321439f8c89065200b464c818d18f208240468733191a1a3408a902f0b0a345c64a473f8cba0ca41958c811f3a1ccc646818d18f200a401780df09de13cc0738c91021638ec5da8d2918f91976194802d19320cac640818d18f208243998c8d0d1a045406f80e506320c4c6448c8306de0f3432e8f9d038a13fc2d98c4a805b0cac640818d18f208243998c8d0d1a192c280873f005a32141948a0106de42fc644402d8e7e03943998c8d06563204325818d18f2082408a80df060e0c2c6418c8904ca387c1e6836f1b1a15fc6588a01192a324c3bb83271fbe324401681c48e7f1ccc646832b1902192c0c68c79022a00a401780df0e7e1e6c074832706521c5c0738c91190a0dbc28585071912321c64a8c8f084e3edc5fc479b8e663234280832b1902063463c8209011a01ac34690611f8a366c6428c4f1a5a1e6c5da4d9b831a31e41958c81190e1ccc646850104121a34046806b20c23f1432582b720c631fa500c733191a14040c68c7904121a34046832b1902192c7fb473f8e663234280832b1902192c0c68c790412023434683691fee1c5e3998c8d031a31e408a8029005e037c074832701ce32442858507192a1cfc647432b8e6632340c68c79022a00a4017803501be0cac38b80e9064e0ca46488c850612437439191010552141c64c8c9506d2323c64b86430e7d1c5e0d9832b0e2e063463c8209011a1ccc646868d1402326464382b5192e2ed432190b6940302340c68c7904121a3403581b306561c5c39e8f6f022a00d418b82a906d205c238bc733191a0634014802f006a037c277850109fe326464a83170552039c1a581350ab249c2195c1b3031a1ccc500832b192206cc6cd8315207e063463c82090e66323408a8029005e037c2868c9701ce439c085871f1fde445a195c2a5229e32140d98d9b062a40fc31f818d18f208240468733191a01ac34684f30e2e) (ReplayFast.packedGroup 6 0xf6c730826118fd19fe2588710834705d45da81a30179181e0448175176a037c099830d1922039c19384c30a2e144c646833b991e430c3d88729062705d430342bb85f240520bacc191792325c1898c99011201c415d8c910216037c0ba850901ce31fc84b8c970d5e0bc41948c1f18fa191413091091f0240dc170878f1906352c1888c888627325c04480710576324408580df02ea142407383290636307c63e83130632322420f8bc920710cae19581d082eb0aec648810b192e022460f8c7d00e2037c646833b02ea326428680e7062e0c4c18c8c811906322480d90370f1e1d4c73c4175979231fc7de81748677042c64b808900e2037c32386431902326418b90488577425c19d82f50652325c60f8c7d04060aec64684f30952297a15dcc1f18fa080c64b83290f16321c5e382bb1932280c63f46678a260c34727465d89e6127c8834653863632642898c8f0a323254048806f064e13bc134827118fe320c1798c4520c242346ec45db990a1acc19485db04d209c463f83731905176e2878c8f0a2a325428b8c99065200a4154849121d21006261840089230844109867e880301a404882f909de1f3c7dd8e43007a11047b543f18d66325a1cbc45b14ba322c45c8045191e325c8a78c850d6621fa195c3cb08010ad63c9822906d23214194802901be2fcc644841f06560ad4643838707120df463c8c9b18aa3d52195cc891906025463d91e1079a4d4441c42b58f260da4194802907960d1c20087970f3240cc8028c9b072e31e2156c02901be15fc63c839102f900667f087a71a5a00646e1429b98f2083c2ed41cf9dbe31ea0d1c0f31b6902f60448329190a0c9c64880df00f206947a38c8d01e631f463c80bd0afe324c0d18c86817b31e40448329190a0c9c64880df00f206947a38c8d096202f405c80bb039e325488080751902191c73b8e550915073e63c8089065232141938c9101be01e40d28f47191a12c405e8257039e430403a86471901095e25887ad0f623dbc394842d000a02020d2cbb50652321405e830d06120c1c64c8c811906191480d8257191a12c40d24257976a03cc63e818918f20ca4642830919020c2c644836f061a326432283071906406c7f0871f0ef63dbc1938c91017205c40028081097a349c64541cf81be03a41938c9101120ca4642872319323d1c0738c8d0a0e071421e8c8e838b12c46e1418d840e3bc20bbc41f047504ce088872282434254640402d89de037c2fb816d180500a601b8733191a00b463d802909de13fc27c8c950cba323a014c02d18f6063463c868d022a00a401780df04ae32540e7812102ee32641f8851901ce04cc6488e3b222631f44548c848267048412b8c95055a073c0998c810e6632340c68c790d1a071463e8203065507163998c8d02663204605802f005205dc64c8257192a4ba46428c1f176a312484841778242095c64a8029005a31ec0bb8c85222632443998c8d0266320432582ad039e063463c868d038a080c63e8c1f0d1505de3998c8d026632043258257192a048415681cf031a31e43468029005e07141018c7d183e1d445da8be1192104860e7813319021ccc646818d18f21a3415a812109223264325829b19120c2c1888c8519062f2c80d8c910efe1ec478e89ff191e3d3c645412181ca073c0998c8104ae32543998c8d031a31e408a80b9064e0ca46488c851fca0c3418381771932320c3aa864b024112460e781331902063463c868d022a0c641898c891906083c1b790f2856b073c0998c8104ae32540168c7b031a31e434681150b86323c04882b50922326418c8c89041e433a248c02d18f6095c64a85c3191e16cc0e7813319021ccc646864b1e6d0ad607281cf04ae32540c68c79022a02e41938329192232147f281770e9e1ed415a41cf8266320412b8c950e6632340c68c7901be15fc64981cf064e0ca41568c91190a03943068fe5061a0c1c2f88c991906192c69586670569073e3998c8d031a31e42bf8c930266320412b8c95005a31ec08a8029005e073c101816f18fa307c307873f176a1cec64c8c8f0c9610f4248875119221fa43d68f6f2176321a248c0e52249073e0998c81039e32243998c8d189204cc640802d18f61a3401a8bef1b4a320a0e7c733191a063463c813319020dbc0e78c9907e2312434681331fee32020e7c1cf026632043998c8d0d1a192c7fb8257192a00b463d8029005e037c0488c8f0a22170c9a241cf84ae32540168c7b01be03940e78091191e0af62e185f8839f04cc640818d18f201ac3469015206e073c64c83131e6a320a0e7c733191a1a3432582988267095c64a8133061e320c047868d06123214194818d18f201ac18a8c89041e1d043de82b50fbe1d9407280df039e31f420f820f213a17c215ac02d18f61ccc64685b30b86346c64741cf82660c3c641808f0d1a0c246428329031a31e403583151912083c3a087bd01ca095c64a802d18f61ccc64681cf0afe324c307873b1eca323c2d98d1a839f04cc1848c850652063463c83151912083c1878c83011e0ad2099c257192a00b463d81330262063463c868d022a00a4017803501be0ab424882bd1932194c1f885190552039c1b4902f0406083c63e8c8924e217dc0e7825b082d0af615e8717176a1ccc646914f1779124615e8257192a0ab40168c7b0266))) (q (ReplayFast.packedGroup 6 0x2f463c820f003203a4014841f08fa427c0ed871f0e4a22ac7f7876b192a1fb42ec823a831302f463c8c89041e006407480cd02ea2ed40148369031232040d1808f0122003c6418c8f04e20694645932102e231fa0d4c60f0e7505c60b88fcd213d06960d1800f00060da405e8c79041e00640748175176a06946428111192212dc7aa807c834b068c0468c7b001e0da405e8c79041e00640ba8bb50052037c0d28e3b18fa107c0b890770eaa076c3cc832a834b0da405e8c7921b605d45da871f26e1068e1b480bd18f2083c00c80e902ea2ed403487df202a1c7c3b28ffb034a068c9b88c8a834b02f463c820f003203a40ba8bb500d200a406f8c911c76044463e8c851ace107c3738c7b1c22226a0d1c0bd18f2083c0ba8bb5003203a406680cb0052321c1be8389032231fc0218a5d1f7506461348cc0831302f463c8c89041e00640748175212a2ed205ec02901be05f466580bd191a31240c48c8505ea05d45da80bd191a00a406f817d035200640748bbb0e21062601480df02fa06245f38c88831302f4646802901be05f40d4836903123204624801901d205d45da8301021a31f41028111192212ac66641898052037c5fe817c817b064401480df02fa06a41b4801901d2034c0ba8bb5017a324471d811118fa06c4642838707060e2c1bf8c81191248fc17a82050c7e2fa205ecc930052037c0be81a906d2006407480d302ea2ed426080bd190a043463e81b105620e0c1c5837f1902322491f8301040a18fc66640bd82ea146c00c831b0312044a00cc1a5191a06d400c85151b76325200cc1a5191a06d400c8c79041e322411580df041231ec04a80770422325473f852080330994648822b034a323400c81a319020bd40ba8bb50052037c0be836904ae1c7c7f082930532001c31f88b90be6323c05e8c8a84af099464881a5191a05d45da9371184d06d61328c910456069464680190346320417a8175176a0ca412b8c8b008a12dc7dd81b501222fd212bc1a5191a11040d28c8d1ee60694646850f191e024424c863f04ad0a6e1018c7c84cb069464685090a75095e11580190346320417a8175176a0ca40348c0684570694646822b193213f4340422b84ae325400c81a319020bd41948175176a08ac14d8c89034a323403b8bda84af00640d18c8105ea0ca40ba8bb504560a6c64481a5191a01dc06f84f50a0613ec6488c99191e0c647ff422b8052037c12b41a58052037c11580c5034a095e0d4817c845705d45da80190652068c64082f5189219fc64b41a5834a324400c81a319020bd40ba8bb50652037c63c822b0c7e095c64c8c970a1a19fc27f8c95005a18442fb425782ea2ed400c81a3190231e40d28c9105ea0ca406f880f0a021e6c2578585192632543068198845700640d18c8105ea05d45da832900d208ac64c864b0a0211cc603422b8032068c64082f502ea2ed41948c970c8e12c48058c8f0d1e320c5e1901a834b00640d18c8105ea05d45da8329095613cc62487108347068c1878c83062e326400c8329192e1abc5e0837318fd068e03a80df034632447ff8c8f04560694646422b8346324403a80df0a1208aa0d2c1a3192201d406f81a5192a142c115cbd901cd06960d18c9100ea325c00c8175176a037c04480e70a1a326432182f91b76402a0d1c07500320c6c0ba8bb501be325c04484c301ce06942ed8c8d0456326432985190a260aa464a8c8f06d2124463885851bd24c4400287b10e52068a0d2c175176a325c00c83290052037c12b8c8d0cb614542878c99192a323c15282a102fa069420042578c7e05d45da84c300320ca41158c990a260cea0d2c21118f1006600c8c84834712ac61140198032325a05ec51b096e223c21d80679846019c38f401994b6006404480df0c8a191c64c8c8d00570c34872401982ea2ed4015807300ea01dc63c80bd1902323425881a3034a20cc1b78c89190e0adc63f8261008601f438f87a71fc200648848c99018e41ec8608c94834b00ac0ba8bb500ee32342588075190201cc05e8369034a31fc15b8c86834705d45da802b00ee32342588075190201cc05e846f03460da4377839f056e31fc0d2c2970086153a0d1cc870056068c03b80750cc605d45da8c8d096201cc63c907b192a13fc12b90c0834705d45da8075190201cc05e8c8906020a6a015c607193202240ba8bb501be09940158c810cc6068c86f80e719060694185808f2036322481b8fe10e3e42940ba8bb5097a322c22d8d4f1dd23252015c2650c0e32640448175176a037c86e802b191a12c41538c910a0e323c21e81c50f621ca41558c7f00860202153c32706262f3a015c4ef0612022401480df1e8e14542878493192232546478567007a3dac153802a8acf02440ba8bb50612022406f8f471922130c356832700d2308c43f87292066322c3e48d4d0a6631f42fe84691926159c32a818b18f208447dd8ae305fe3224641842b071a0f5c208426584ca296a189c175176a12c402184ef0052037c3b0807d191e1c7c28887a7192a123c8608c7120e109963038c99011205d45da80df0606068c86f80e71906069480d8fe10e3e099464685010cfd09960ba8bb51efe0c4a0d1c303011205d45da80df01ca13bc0d1867f191a3d1c28a850f1922325464786ad09862f142ef820d0426099463d8c891906) (q (ReplayFast.packedGroup 6 0x1b442a98555103d0ade19f92c924cd0ad609281d28563049410a81d28023004478782ad0cf619d45d642ad9e1e2ec4787927a854f0ef494a42a18aa6481a14dc33f074e05741b1429782060b1a149c59d0df50a464c489830a5625a2134c0990a22399a132cb750bb22e4212bd2451725093e34b920a84570d1c96641cf8d921b441ce41a593e612dc62e41a38cd61ad20c8ccf30b1633720c4c3790af63e420bad287034d05c633d863c8243089c2fb40df842a45e495d812523f9031e36786c7073502fe18c8e6a817b03e415d404383c6400a01ec11706de380a014c36f10323f449ad4019861a0cc2009c0fb0bad004671e8e5b1c7e2c6a007c05f2571001600280111902003c64482f722c1003e0088c81229e004c1b48011190205d45da8005190a0be4179800f1932320c6468c9705ae35bc32c9081191d004e0088c81017a31e40ba8bb5000a00640748013190a0bcc17b800f190632246468c9704e212c48528da50e3e125463d40138022320400280bd18f200640098c8321a62f3a009c0131912004464080bd18f205d45da801901d209c46d28c7b17ba41fa009c019022232440088c81017a31e40ba8bb5000a031c06180e917ba43ac38f8c1521b50046643800505f6320c1808c890606326400c80cd1ba2324417a8c85017a31e40ba8bb5002231f406380c301d2109c0098c7f0086427c39287290ed61f2464b84c3005241ec6d78c9518f618046a6907f217a3da2014c005192e05d45da801901d2004c63f909f0e3e3f841808c89018e034c1b4838506f60a5c2ee863f17ed004e00282f5056e3212008c0050032043464282f719120bcc64182f919320bd464080c7017a31e40ba8bb5001e3234008871f20760ab42c28c930e7e3252008c019021a32140078c8d000a0bd46408c2f13e9003e00282f719120bcc64182f919320bd46408bf30ef1001600c80050fb600140ba80130032044c0078c8f002243fa007c0bd18f205d427d800e802700a400280c5017a31e400c80e901a205d45da80df022231946488c9909ea004c64a8c81190e41ec2f04029800a031405e8c79003203a40ba8bb506d200a47e78c8080530da40088c8d018a02f463c801901d205d45da8bc118fe004c6488e3b022231f40b89005056a37bc3c88c9700523264016c65b1cc500a600c8013192204446428e3b18fa004464686af0a06352c64a8f771911004e0088c8d02ea2ed427a84f7192a326432d8396802302f463c801902ea13cc27f8c911c76003e0168c94800b02f463c8005053600140c4871f0f4e40f405e8c79042232541048c7b001e004c64081210022321401e838d0726068c646802918fe376405f8c828053006471d80bd18f203340658175176a00a40c88c8b262e324c5de873f1931068e00c8e3b017a31e41088c95041231ec0ba8bb5072e1d6c32a403d803200140c4871f207a02f463c820918f6003c0098c810242004464280e901a205d45da802901be068c641803d13e9068e76f824f1b5d00f6131836a800b003c0098c810242004464280bd18f200640748175176a01a47f5803d000a01140218ff5191631fc1b481a28243023c0468c8318f602fe1388da48027003c05e8c79003203a40688175176a00a406f81a518fe0984090871f0e4a40f47f0876b05260da46438013190a0dac64180bf083a10a463e820311363fb40ed808d039d02fe0ba8bb501be069463f8261003203a4068800f02421c7c7f0829306d240f40098c8506d6320c88480bd18f202fc6d78291041231ea0d2c00f017a31e400c80e902ea2ed403481a5083a048438f872504561dac63e820311361f7c04681ea824300640748175176a43ac0c48003024108ae2148c86834b004c642800f017a31e400c80d102ea2ed406f80bf02420824108820318f6325463e8e3b03121c7c7f081a5191a2f8464c885706d2105c79a8fbe834b006405e8c79040631f471d8211192a082463d80d3019a032c0ba8bb5005206941158c8b07e23f62115c065088200ec12f9109036b18fc2f941a5803202f463c820318fa38ec1088c9502ea2ed425b845b1915062600c80bd18f2080c63e8e3b042232540748175176a3d2c8528c8b1816116c64641218026321405e8c79003203a40698175176a01a43ef90151fd643b438f9037000e4294884847f0c7e216a05fc0bd18f200640748175176a023c04680bf190631ec3b98fce8027003c05e8c79003203a40ba8bb5021a31f41018fcf190e0da42138011011e02345f54011817a31e400c810d18fa080c0888c9101d2034c0ba8bb500d21f7c7f5871f008a429464584ab2399003e05e8c79003203a40ba8bb51912083c0909161003203a40ba8bb5017a31e4644820f0242062405e8c791912083c0ba8bb500d20064074800f0fbe1c7c0088c8b002600f40218c7f034709a400c80d1019a032c0ba8bb500520aa431f803b257211046478c8d2016325a009c0bd18f232241078175176a01a400c80e9001e3faa008c175176a0114009400f991202f463c80030022003c63f80130e3e3f8423d8bc11901004e00c80e902ea43ac5da400f863605d413d82c3003232240c481a318fa38ec0478c8305ae05d45da8013001e02f463c820f003203a484f81710e3e1c9c3d3879117c632641fa8dbc834705d45da808d18f60244647800f0006) (ReplayFast.packedGroup 6 0x22343688fa3014227d4032857092e70d0c446496b92d625cc2c8896c8fcf13843f349119232178c4884b918d5a1acc74b4b75952a19e453649c1812a44c21bfc37f138211744db4b3f973617545d24b259e862eaa57ac44101a63dca3ddc4a30f75297e7848f19093e3c9a52ecf171e4a12a47954a5ba5122af42c78ab2940733a478684e31df5280604690068b7f16fc288929a93ff46a40b940d581aa34ec20b448f8a02123a4facf3d0ae127ce23184ec93df10e4227c06f0a02404a1d3c099089e0e9a491c6d3117b15642ab803a889f113c96448b5877210ca452c04703c2385a44dc4f70d6214ca43fc11d20e921c6086842b0661216e7a08bab171a16345b7485781a6033c2fb482d8c1a14da002c07d0e4601040024809812e2022380c08d210513f62bd867e87b3087c1ec882c88e32b845928461167d1016075880e839f073c6fa85fd1bf10cee038805522e5073e2ff8df8833f016423841358366215c0cf81350b9e37b40e781a1080a0c6418a833b0e024ca426ccae70fc10cee36485c6839f06cc09a85cf033e041c10c8071109217242e3833b01321b2436880e7062a0f940e742c184ce2d020e7c18704b20e7c20941358366215c0c98071030e101406b831106321dd40e786cd0269073e0d98857080a0c4418c877509b2096406b81a1030e064c0cf821910b60b0427e80d700e2073c042929889fb01c4042887e858306cc12c9045062a0c64188830b01ca035c0d0819f04320fa4038808509fa1e0400882c110fe3e8c146825f114a21c444d48a580223ec44c4913b130d216e380813f0d964daa3bac62d09b61a4a26cc1b310ae101410c8319062a03940c981a11a82067c34385f70b8e1b24380866115ce136209ac6cf0c5e04d226cc0111e5510160c3819f020e086403888a504ba101426c819501cd136626c841b0b9601c4303877510b5101603891a7080a22f436885590aae370416e88b4917b13642e548b5810a3daa452c107043201c412c884901ce4b8c3688e45082d101620280e71c8a1b44971484989b22122343c6cd0d0e172a42bc1b310ad04d609a80850075226e7378cfb05c63a42447cf290d5e3a3a438ce7519b221c472c487f882648746b4487181e20b8c81688bd0d663b6a42dc0d909b217242e58e7f0d9a1a4a42bc71d03264342424c5eb0b9120e602080f321d5155604782f32029121e76b8e091d963ae42438e308aa71d14870931086cb1b442a9855524ca0d92419c5c11bb615b240fc5131c09204636f91fa9003007c9a647ed836e41323f5ccb510011fa601b802502d51f6e3ed8768839f073c18a86068fc3004476a47db9ff619fa3e7c3eb22791ef68c5927c85fb0c0417e8e1c8f4b2eac800892e8f370774893479987de412a3cbc12d21c51e4e1c385ca8f1f04c40eb478b87fa41523c3c3fd1f211dfe33d8ba28ef72dcc51e83fd233914860a7815f00750b4e10082d2821f043c290477984024b6a195c04506551dde07d88708ee712a440847618406226a3adc08f26b91d5607a90a48ea70964682475189ee43e2388c6cd0e211d1627c90b08e83137c84c44918222124219dc07106751cfe27991528ccf0264333473382220062391c03f26b11c6e2bc93188e2f077498740278066009a158c1ed0561076610e81d8820b04143c645bd8b5616f2388c5572581009e00f80268c570d2431546e795ea176458046b5914a0b1a346c1010f191a2e08088b48d0301847cd42d381da0b4a33fc209269119d627d84df0c0222ec939900888ef3fec81b8c2508ed1966171934a8ca701ac1079060890f121c3298cd4890f19d41308d2d206e192c181850101e23f042438ed48ca70984696877f0f62192c32e8eaf0ca619647614653887a194a33ac64b0d2a0a3c23a88488cb3017c221846c8ca740342548ed4890f030c3f084868c2b087c6fe447d860611f2303c6c9210906960d289f3095e129c2508c50834b069430384bb0966316a303cefb098231320d2c1a51df917ce220846c88e711cc1ea45e188263a921f3c5d907cd177e1da91a48bbb35dc68345db8b5633722ebc137249d174e34b86b48acf16bc1e487048a9f1bac7c645218a1a02fa18bc317058d06960d28f1289fb4d5429d8614893b1b441a3834903a24b7224ac14103cd1246286853e88b3098403682e70092022c3bb84590e5a1c6c389911b02720a1223ec5010c9640821d3c3a71f6a05747d1447b81460bba0d1c697034511ce04790408853184c815427985ba09e21e6ce1d079a389a213c315055110061af86cb0e010fc686b81a6873714ac35c439389e614c21c6c04b08ca1e94053437ba6fe18e2063c0c70cc101de18c822703f2146403b839284cf4964578845f164d01de03b826703f20e3420185c11a2e1bbc24e86d306f60e5e197843480ef07e41c682270a3217e403b8075044e0c640e5841b075a419c7fc8d16872717e40e5841a871b0c6411381f90a32105c0e585f8871713cc2e94389840608d2133c2671cfd06f62c981bc870f07440eb82210b890e1601f8049009630321c1c0b71ee50dfe4d6837d934a118c4d3437380c635421b5c10101650d8e1d68fd68677041c448432b89764c3481a9276865304643a2432789f63852189c1f900b607da0fdc06100ba07ea187c0910f0d0bee06580d504b90aee1de81610ada)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6dc44488fc928b2514826459187e2306436685e1076e305479f859098330fc460c8af3162a285c5368b070dc60ff42a3870d0baa2c3c12989f298330fc437d83b9182b162c1258159252a06c415c84348bbb094c7b385dd26f125168c68b0291f3285c5368945160d178646e8a108b232bcc58a8a17160e0cf437185470c610fc641283bd07e230542f086cd183e164460c81b7227a23e260ccae9160d17861de88250bc128368c48afe91f328348c48a0a8b23164447c4c15877a20942098ea50d9a162c60a833d19e63062611c46908a1295635386a901cd20964128a5513f10fc61de83f115ce16c460fc413182a295475043f1a4760d141de8159049a08fc0fb81d907e130665798b1523ba1b8c3184a55904a0ff452a4c1599e6285a4add1ab12b530462d582ba814305840504c0fa66e1bda606c1f30d25302e6058c0d09c2137c6674c0d9d5613946684c0b99a63b042718eac980f0bcc70e4c039f6607e25fec677161a3ea457e45958b2a2be2273c4e7161524ee5fe89b28d9b24ec5364317861a0c5a150c6cd05412ff6141895e97d3176c0ad85ab049a185c2e081f695b72b6c58148fb865e2fa22c8c9050b2223ea41bc1030165007600e88369013007440449c1803a2702491c01d124522f600e88bc874f00741d34681803a1a021b2c01d06c9148600e8520893b007424e410f803a043a30ac01d0c29177600e85dc8577007415d4269803a09a25fbc01d1bad0ade00e82b697eb00747ff400f803a003a5f9c01d19812fbe00e93208267007409940bf803a02fa5f5c01d25312fa600e90fa97cf00748dd4be3803a4bc25f0c01d1f692f7600e92e8838f00740e34249803a09220a9c01d02a52f6e00e92b8880f00742034bd9803a4a8a5e7c01d24c92f2e00e921c912300744484bc9803a437a5e3c01d1cd12f1600e8dfc978700746e245bd803a16f23cac01d0f29094600e82509783007473f4bbd803a3a1a5ddc01d2201039e00e80e68077007401d4bb9803a3cf24f9cae511062ee42af81370b1607f430e809b0a3627ca5dcc8830ac529c658d8ae5110629c45874bb79d0634325d6cbad16112ed636d8545067a18c48814bad9f522be258bc33f070529c62958f009437456457c497385060dea4a2cd0b120924ee534867714d523ae2c88afc91bb285433b8a1691a32a7c33b8aa0918b164457c48afa46a2baa449c59114c92236231916891072bcc9368b1490e7007445e9325007521be46882831201139e58b84e715c107ce00e81f290cb155c2e24861a6da2bca42cc14d10ab007493c4845803a0a24932862d124505461ed81d480e700740b1815080e348c41af401d803a01c41e2807100e6224a202c3030809208e21c846480e321cc671801d078601c497e48178772331a11ecc011876180461c4237847a02e411b40738b5e01c600e807300e209640d747f7823a01d62d981c0803b01d41d88075102e007441187f7003a208c8f28844902f0ef440b47f7a342444235ec0b900f918c6318855e84bb056495d40dd840e08d206dd2fb1ab101d603a80dd10e601cc0388ce3035d03360b385710da20d8203ac07501ba21cc00e885910aa339a03ac0dd10e6007403a882310de49ac46240758d7a114c03a80730c0e03342d5856a819b036c066825c8d7b211406e88650d7a01cc03a839907d208a421188448d7b21cc0398071181e06bc35e90570b5615a40ad88611b9208c43fb46bd8b161af2432c865003a208c0398071035a21bc06e88730dba215437c486f826e0584814881690cb007406e887324d6208a12ec80504b9215642a859d0b2e220a42ac8590b22215206ed08f01ba036c20c801d10c921ae9978d6090cb2194435801d10dd21ae457801d104621ac335807500e64d9241bc6d1117a1dce16e83e487cf018c91942778da60f7413b40a18ee616ac05083c31f460f9c41b888d0cee19f45088b090f162be2446c88d149a2e143c58ba2911b19ec50a8b0d0f162bf241bc3e707863e8c3b985ad0b56028441b888d11ba19e4529878b171923763b985ad142e2bfc374893a911b2c3c33c8baa906f1dcc2d68cb9051622343688bad0b5620da1f3c3c319720a2c44686d1175a1dcc2d685ab04f63e8c46e88eb07ce20de5d28b43130a2c5449591f708a615c21f3ccb905160f0c5d687730b5616b47d1894507ce245c4bb8aff166620dc5c049459282292451088e5106e285a1f3c0a10ee616b465c85ab04f624ec80c83e7167906f629381bc92771dcc2d685ab014223ce1f38b0e91d71aec31c8a4f0dd22e1a46eccb905160f0c5d687730b563e8c47586db0dba486451a8a0b143624ec46e88378a4e20da475d1ef0ee5132e2658c6f25fe3c52462c07100e606b23b9c161111a05c6368856c814305841dc8fa31f1e02840b885bd0b5623120b8c88d0da205840b8857089973a343b98c6082e325cc0b881611972019422983b91f1e29c45d6894514d2149c6cf88ea82e3058465c806508a625cc1dc8f8f111a1b2c2658171128e29b45d68a7323ee23b20b8c16119720ee47c7817111e6165453248f387723e3c0b08cb902e209ec4798a6a975b05841dc8fa321a2092c0fe89f59b6e0fc20b8c45304f605c24b9c3b91f1e058444686cb099632e413d8973151e27d45338a890cf6114c31e49f587723e3c43081611972) (ReplayFast.packedGroup 6 0x21621b2c6f306c9229607888a4913703f444d465981d61962583c0fb162521c607d8b06871703cc1c54151843e0542425c30b10e11e5e1c7879683131b840c4403d80da00f224ec4f110950d2e1a5849c861f01bc1874b418a323f720dfc20b037d1476025851c8fa708343e94b2581f23792009c2070025203e181880e962713cc7384b07840e4d7a028c09100a125ae4b5929e960b487c5f34af79d663af424f8ece94df1144364866494c73c2c78d84a518e9286e12881f6916f118450c447988c2117c53740d78de622da06ac0d701a9058e23c816282d305a45e78366806b0ef45ec8034911f2e444474a0d84a64b5409281f882eb0f0c1258174806b2f8401a885493eb06bc45790e290b30ef442c92ba93e70ef412c88171fb6088c97c49eb8516057465c48d191a2275a4e4c32308f522be0d88123035d0cf68c086cc84cb04745fc41cd839a172a0b3c2650baa45920b1c167067901ce0b1828b051201ca0b1c35f06ce058c5ec407380e62f641b04247848e22ba4aec3c312b918ae3158d4092bb056c125894583fa27d40fb47b98f722f5c62684b518b524ee9528c3909623ada492c24d25024a840fe48f988ba2d020cec197033a10c21c0c0d306610b0e1648381058523ae12c887911bb10c430b8bbd0c3922de2cf8b24915f17b430c459b8b3648a2207c99507de267a1ccc17b081e0e62449c3ad081605ec1cc47bd804202c2388cb83174235cc5b246cda3aa2e3a336c5ab20d118ae2a88793024a172a206c40d081e039a0b4c1690c55176e2209204872f17dc11085ca856f32ac2b642a1844e039a063c6f30022031c15b86f307620a9437788fd01121ef419f829b17ee22ba063c2b70cee19ec57e8397056e19dc063867b054a1bbc04483b111fa455c57885ab05424bac2b5815f17ee481c2208ff8872f0adc33b867b15fa031c15b867b0cda176c1cb466da30a0ada063c2b70cda19dc0638b891f522e9a063c2b70cee19ec58682a515fa0ec4063462b82aa00ea15bc8eb11f219f415b8af88a43100c21842b78a42231433e88dd0de6240436682b7160613a62a585e3116d0ade46e8893054a2314044871109d20adc5db93668a4319f457c86ef0cfa237454e82a50762148458185e31f7229a492a881c8a430a94388867d12021bbc04483b111fa0adc4d6915719e62bb42c58d651a8218ac0318bdb0a4246443c942b78dde0a941d888fd05360ada47ec34b25c1237646e88f98de60042479c43d089d237646e88eb970a471c58948dd912619f446e8aed0bb70a842ed48dd8cfa286a063c6ef233a433434a83e9018d23467d489c8918b100c1d591a4915f3fe405b920685370a2c14d48938de6004415286ef0c4e198434a8893115e19f48668af8915f1bbc31382a50cc21a548668b8491272c2433e8ba29113498468a8b4e8bc30c8c83c43659f6217841b2819111121ef433b91ab12b9222633b8afd01420e5e8ac936684b7096c1cb4833915e2b5a1b2c19119e620cc1b28bac8c6314ac6cf436590d20d922cac3c30bb9151e1e1887886cb0f0c2de419186ca0644818854711a21ef419a867707ea1b7437c818915f9151e54e89ad07ea0cd436e8f3f03122be20c8c191153a23447d84191854e34ec0c8836507ea0f447d891210cee151c7c98c111619151e2a3936687a30fd45898e4112b106461b283d10c623ec433b88d10b2a0644582459587ea19dc2ca463187a23ec431893668b2b165457e43d186ca0f445768889160606462a8819091130d9454e83f523122be2430c3fd25c920ce4628aec8dcf1c34275c6e70baa178c57b43f182b20ef40d542bb8b9e3e42153c2a70576285c53684eb120a1fb41f845958dc6461a1f8cb0707fa3e442e783f1227913ae15d82a714da285c37184eb160e4b1c4798afe89d70aec5368a1707fa28321f8c1b31bd90aee15382bb07e2303c36685e109d61ef489086770fda479c58244e98aa213a2275cc0f0d9a17841f882bb054e26b448087ed23ce2c0a274d2e70b5620cc68485ca87e3303c36685e1054e0fc45fe867707fa1b5c9638afd230e2c121f8cc0f054e22245f4859516110aee7d88089054e22242c582ba86cb13ac508433d86ca15b2153c2a709d22c5450b8a6d13660cf41f8886112760d621f8ca1707fa0fc42c58893160e41340d986e3162a2bcc38685cf0b8e150c573824d13e5224e1fe86e30e1a173c2ea8b0f049a185a1f8cb1507e22bca274c4e926ce3ec2274c4e91f6218c633b854791d633ca275c8dd1f6113a650883d1918a3cfa153c2a715e62c5458d8a1714da0f4416584e9120a340c34a86971632189c349926d15ca131c275895e89d32bcc82681b307e218c457343f195fe464c57242a7854e303c36693670dae0fc433b88eb181e4d9c15386cd0dae0fc433b85e1176a2bf21f8c5e107fa004458989010e161a54356862707a22b7c1658693098e13a44ac42a787e2151c60780890bc24d9c36b83fd111205641de923b054e1b441a28bcf11f2224c20948f99a32157474c870d08862492449c24b02b207dc0d9904c91133cfc2f0463182b2164612681f68a8f298c3668893244a27aa1f8c59107e2285c53683fd11f10fc62c883f11f621b342f093670dae0cf44a28677160a151c31886d70b360ff42c5870d0b9e44f447e8889160123f638685cf0b16)) (q (ReplayFast.packedGroup 6 0x2fa32fc63d118e118c5a240df86820f7c1f082db1b6e037c0d744a5894a095a32dc2570cee0cf2325c4db0f25191606388868c2f15945a9890d16b613a453e46078c5a1a4a2e3d2230b8d15065b38d99173113662318b6e89af20445af92e516ad129625281670cd64602252c1670cd61b3220dc365163644ec58c440791f22d9a1ddcb5d08ba2cea1dcc92b17362a443f68a4e876f355c74f836f1c5d01fe50a807f140d0e8e2348c2e8743187430b8111073f142c29d40a18fc642d4050833b098a12e425f8c50870f44fc742915117f109561c38255094a12dc77543879dc231042558edc8583045c98a92b481430cec05084bb096631ba050cc5709823c1202bc2c1184e0edc16080570142407415c92948143015c0508159076e0b0402b83a306ce0d8415c8345049610cc87181aa85830b0402b40a1814216c20b1c16308d10d7629b8a7086770eec19d84b5096e31ca19dcc6b097a3c9a18acb1b15ca14ac58742c1849605641dc426594de1a0c33142559886127c62340578142015a121c36512be2b948d18904835b4cd423d40bf8a461b5203fc52b141d01c66198c1680af0edc038805726460d9c1d08193184e066c03f843511ba136203fc071076e015c1b3835f0d9e1b2c0cd8c2726463db40c9841b07420d0c19d807f0a46110c26b84db0a760a9c0d6843310f2048457380be835b0acc237407f80e241141db805706ce0d7c0cd8c2726463db40c98343068a1b441d084350f260e1c153846905664af446e85ef0a6e01fc5738ed5035a311425a8ddf0cfa1dfa0d6ce1b1e0233dc4b08e6c817f297412b8a5f0cf219f459f405780e2411414482af0572015c1db8c2710f216c457381ad0a6e11a405f80990a4600d421b84db09d617bc7498f251e0e39347958f170d66191c279826717f502fe1db88790a6e309c05f80111e4e3c2446d888715c902fe04383b718320e8405f8034835b0ae41db8879184e2b9c2d881ad002233f429b84691e4e3c24272849f1e32398c44782c0835b0ae41db8879184e2b9c2d8808705120abc02b8c19074200d429b8469017e148c62440bf8c4e29bc249842f080e150434980bf086906761b88fbb01d6334a06dc0db0c8a191c75f40db9c56190c71b407181b60edc16489eb01b64c8c1d08f8517b20d0c36783b71eda32e4197832d257a11a4162807105520a9c0ce89f30a6e0694291865b0d2506760cb85b1102e099499a82270c31036e14489eb076e036c43c82c7033a16c457381ad116a0e8412a8243006a10bc132c62d062a109c0738a550926135c32f86c9184506b61db8289033a1bf4303419d875e200c3dc40db93d60edc155819d04ca0e7c12c824308562b9c0d6835d02fe192c06d83a1006a14dc3738365142d1b9e19787e3182249fc0088c1e8c973054303c01118490e7e1db8265115e4be4196832f051227ac21889f5044614842a0839f20d211ee29d850d17ea0364606439f876e09940d8835d25f210c44fa839506e60a244f588af162e04dc0ce8ae7227e30940638c0e84cb067419682ab065e0c6c144827b13d616c49c38817077211a40a6835d030a0e7c1d0803508f61074303801104ca132c1ba861884cb07cc835853b26ae20b499a850d09ae298c43982b50d262ff473083cb0dce306c6308bed18ce31dc5ff864b04c91b9e2528de71b5220ac675460783e6199436486070996148c0c184930d26101c73046078a764cd47a3850d0cc50e7e19682ab065e0a244f583b70a42224c1cf8607237a1504363809d006a039c26b84510dab398c349419da0d60a244f583b7075e200c5eb86ff0e0a0e8436486cb0d8e00d41b08197033a14dc62686d508d210dc228849b06ea398c27786931b4a171c2758c4b18761b9c07b90a49897483462546e79e063c7c6f98db11afe33e236ac3e90daa1b9a626cbd70a6e0edc4018b9124fe24ea625c71f0f66134476246e789b61b9a624cecb1d72127c7574c459e5e2d245b7928d175530ce71584ab1c5d11ee1b2890515ca11ec4af48b7916e2872617c4cb054d0eee7848f010986314a038c3bb00e12ff66f18da319ca20ac62b43b987722ff421841ad9f4606b2615cdfb198a0b9470e4c2787721c1437f819b0d963e620d6d2ed035930961db8ed4983f3c24639913f096e4d5c79348b5877221e445a85b113e9248e69d83411245304619682ab01ce124c33184910fc51996608866498330e8c19f86ef03020e7a60ac6ef20b5106e06880cf0212106c45a4c11816e3dac1c14b17867e2c5c05b8f6a981f2b9c57f8fa715e52176431905510b92ff61b08797034d1ee61638427085d08ee079823a89971ee42654bf99d0a45025f5c50b0c2d2e465c88beb098612d46194beb987a12dc7594be7970e178c5cd493b92762f9a22cc26108b24dda447c88f1e5a3a543588f2697cf30f476784ab1d79095e922825697af0ee443c813f0b5e100415c89f2979f149c5a4425796fe178c12b4bb7a0aa2bf25dac52908ba367a5d6c93b15ed2e467678c39097a3ab25b2c4611643452c31b4b1d9bba2fdc5f548db89be1394677479b8f321e6c82f43d393f6236c4f68a25036e0f4a1f9c45309d90de658e8b2082df0fcc0b7837894572abc55c8a9d245a2a92408ca27145620445124b4f8a5a2cea184c30905512c4e23f8ebc8a3b03ac28e48598682) (q (ReplayFast.packedGroup 6 0x90c32a82c708d200dc0c886d50d9a17144168b90848716bc37841cfa58609120e6c02f1f1e11a403f8f6d04f64aec0b38057039a36040c841cd9a76216401b80390682015c0e68387010e065499a853b0d9a141c2858864832b06548f682551e0a129c77f41cd8336132c99a860d039906460c8895f120a2b9455089c9163506561328a5e81bf18b42b085651b32150c22884db15b501fe01781671eda09ec69d8859006e00e495d8f8f0682015c06f819500fe126c1ba80e3039b21cc366407f8a6e11a409b824303361c0c36486c708a2131c17d829300fe073c0e682671d16139a133d25704ce118c6b9866b166107360e6863c852714dc149853714be16642c78255165a4d8453b42fb8a6e11a40db8af7052747b4132c7bb1e0212a477e42558966128478a424388d2132c0db87050b1615942b0854515b2118c57c41cf94562be48298b08839b197c43a846308e101fe49c88d9142201fc7888a06836f2bbc5788a9922aa28220cac02f01be3e3c7b6827b00ae00440ca85b10fc22d341f5903122ed065623c841a82d318f45d840df805e3e3c95d81371a76216401c834102ce18a406f86eb1ec611a429b89230da602dc2c5819b0996150c275856102bb20cc3028aea81bf00bc69d885900ae3db47c7834108d214dc2d88ae701be155c0ae833b055e021c0b485230306124c0b8c5570eea0b6c0e680e682d318a426d8a6e82bb11a41ae40df805e3e3c69d8ae70b6214dc234805710b218a47b6827b006e00e41a081670d9a17bc36a80df055e199413286570a46223c303825705963cac7838f25096a090a06fc0df043227d205ac89311462da201aca9117622b449478bae805f00bc6c082a702ce02d4017817102ba0a240b4803501122304149888a82d306dc0b48195077219f48d98a4c832b221c1dc415d805e05c40b380b506ce0d7c09b819502ba06de53d890b16aa1fb4514415d82ba05a62c7859d170d057617d91d0806b192c01a40b582d21c140178171016a0044153815d04f606da0d2c9f70b3a06920aec057054e02d4008802f02e211a40b4816708260d9c1af8137029a0d0c0ca815d04aa021c06b847b1dce12cc76741718b5605c20d2ca5707de0fd44f640b5805e05a40b88f6302ce0a9c23483bb051202d40ca8361029a101c01a8f6b01963dcc23d861d032606920dbc63d07d61bf20cac6d1068a1faa05ac27b00ae059c05a8413039e1dfc3608309032a0d843c781b70b3a49b431e8cdb1a3e367433c86f4832b09ec3bf86bf039e04dc0ca859d24da158a0cac77f0d820f4c0ca83eb8c7a40c444943bb80ae05a47b182a702e2059c1b3835f026e053436883330fd609540db859d24da47742b141b780ae0c241e981b7032b19ec0ca41b780ae1b8c3868a5b14ea40c43e78b5b036e2432184c9f70cf6167481883d284ab11a4153841305f627dc4498ee282e305840b84169805e16bc15385ab0b1605a413d81cfa26a1dfc44986bf0c7a157c0cac67916dd05a601785af054e16ac2c5816706ce0d7c09b814d0da21fac17d88930c2d059e1458de082bb0b2418482c481af0fac412402f81ae196c0178f6302d212640ae828905162f8404a809d0d0e059a0b4c0d7005e3d8c32d816908d200e43168693032a15040b3c27b01ae14dc7b1816908d2015c20985ef02ce135c0d287031dda1b2c8f68f991df23b9c0c981cf0775065606b802f080105761b3835f029a05743678343013a00ea017c65b01ae05a42348057094a18e4144828b235a2f8401780d91ee6065416782548c7311a41b3835f0f2605340ae834310ba00ea252c0d70cb605a42348057007200dc012862d016a1294167869304aa150626d855708a1095613d85370826075c0b384d704aa066c0d0818f055e32b4408886b11c5135e2758a1121122a720b3c6390d76059a252c65b004a035c0b480370b160d9c1af81370da21fac25282cf0e2244ec2a044a58bde015c2098469059e135c25288af1c1d135e41584d6915f17bc31a84a51dc9135e31b82672276135c83284708f270d9c1af814d02ba066c1a18f6b1ee614dc265465b81ae015c4128169059e0faa203c0370066101a325c037080f136c45e879281af015c06b89f7054e05a420984690a6e196c6228ef51dc2224c8bb40d780ae0a9c0b484130c96196c29b846901ae3b8c77a9135080e14b41dd48a388ba11845a1489388be1184594464b854e228c32540d7969a035c33e90308fd71e4c04c84db0069196e0b485b0862b3cbc18a464ba26a232a17dd135240215020b4c057082605847d2836105121b441a2865b22fe27dc17d81690c9646b43c78b790bde36846918cdf03c2245c8c4891e85f70bec3f546f583c224ba32dc16106c20d143688fa50512015c37986f502e2162c32d82a68deb35f432581688cb71b5c37a867b0cb6232c7d641678e1a18e430f816690571afc30f856109ad18e631c84a50e1a3e4437086df146d20a6157846e902f397473d82e319c120463dc8ecf0fc7127c77347b98952128c77046e781c21b5435a447983222a841fa8a1687d7232c46486e70c3e18dc414846108f228641f58aa282e305c41b0447ba66a14ec07282df08f51dfe31c867904ce18ea37ec45f116d1b9e464866f11950d760c8835c8c9700dc32546d581c2033c19846cd83a635a2349c49b256e) (ReplayFast.packedGroup 6 0x2e945d78b8723922ec2140c5d50501035e06b852b15bd0eee288861887730dd445c8499089617121d4c593259501ee022807a874f2db40a0892c874b3d2496943a392e20504467439f8bb21b848b18c630e190d0e008834282cb05941f38570870f10ac9c588fa870311844da43798c4e1a9c33485150a1218621b9c9e90cd6279a1b7c34708064e1429043618a6e11a42d8836086cf16647c44361816a2b9c18a8f0086bf16b47d04315862a2eac5e78b1a868b16b47b14343868a0d0c1a288c706be25a422f895e837b2c640de8ba8868b0d14413898686bf0a0c31989bb23be26ca0decb9d168e06f45c5435d8b5a227a1a2d0a1104e279a1a1cb1908be2d1a1a0c59b06f10cee1a38b1c862f4dd441141c9804207240a590d0861342e48524301809203b46e342fba58617e216ecfd508610b6607e80f5187105c61e18170859f417c2eb904a803b072c67f83130039071e16781c682c305a40b08fb2859f0b7458242c98f664362140c5d9121d08b6153822d05022cec7d48b2e850300bc11682a7136e09e4153822d154a241c14081cd14390a0681483f5026e05045918b2f0ff2462459b422d805e07341164267869a099a116c2fb054e0b246798301061208b419a82ce845b0a9c3cd8139106220bc526893f01460c8c2bb8e4119920bbc102822d07ee098c16c82810f0a407c38a90870992120428f869d0bca1412184cfb1146a41648ba86af17090c067d8899120b245d435789e085f70a9c16488d5054e238c19a891319e60b3e1fa8188859309e41538ab919e6165c54e42a385463ec2154c95b14250a2e30f926884f33ec467980c704f2167c1b2427985160aa41538fb119e60b241e182790166162c06389211676260452280a3205204dc6a085ef067a335a164c02f11a10aa61458889054f3ec406382a38cf60d9214dc61f0d2e193a149c61f1e990a2e0e6802f05160f0c13c866d073e4b9a145cfb106ca19ec33e89e116ce24a48a68a4c85130f0c12c85ab0cda4b9c285826f00e509e6043832f059109be085853a84cf18bc13c41cf86de073a12ec02f04dd00f6026803c848703ec614423f887612720f9c2091401073e180847683232fac30e417b81ca3eba0b8c24b086905863de816082d3094c42f41678336090a0b0c253141a300a0aecb29014625c202ec05d07f5055605a8eb2806b00d459e414d92ee028c59940b7974a24ac1188ad0806b1634599402f805e00d469d834103220e9437782a5237a3e8c1e7812305122fcc42a83a7016e073a06fcb6308c62cf206ac67916c900d60178057077a064419f86ef054a46f460a829b11fa05ec06a841717ee0c64330402f806a0ef4409802e81af14a45a7403582c20ef401a8f6d051634ec14480df06824aec42c814d09b62114439846906ea035a06fc03506820ef495d80df005e1bb47b682891a76216431691e30a860a2c0aa813f016e0dcc1d48537026e162c0cd8561099613ac0ae41559a7605545dc81f323c6064206fc03506820ef495d80df05963db409b827b047e015c0b080b50022059c12e81691e6226120b0c3bd1f1e00d205ac0b5110500d61de802f211e05c413d816100ae08fc01a4171877a0f3c0174035802205c443b88c7006905860b083bd1f4600ba132c4d91691097631d86bf0c3e158c5b6416782ce2b5212ac9711652028c486416795a2059c5594249818e1bda11fc191039b031c7d841b78d2e1ada0d2c8351139037e1f280df056906461de802e82cf2b4c4468aa882c7028c175415987be106406fc3df043e0f92066c0e5055101ce94e8fda805f01cc0178159049a2512039c02f04ba01ca050c1cb0aae136c2e5409d81ca460a039c02f00e60274050844d00721a4a04ec0a1005e095404e8493004a00dc01980390c0e0b7c06880e10199035e36486c708a102860128037006600e404e802f0142181c16f80d101c20394066c0b1032217dc43940a1814200bc066858b02ce1c0a066c537013a18b40509167005e110c06684db02c614dc02b80370826435c06b81a501be04dc11f41a5834a1ee476e84b51dd5069677787e31ded058e0668025006e015c26586e701be3ecc09b90d081bf037c0db40a1805e110c06685b101410276017809d00e70efc039409d813a058c28b82cf0935058e0178159004a027402b841321a21a1422080cd0a2e0a9c124801102c607347ac80b103fa06843f0896b034a205a124c0330a2e1aa42d88db704920fc212ac099089201ca122c66f1d4906460ac823e82cf1b2c1e0409d813a064401781671132056436886cf248611a4228921b17c5058e06880d30d550276017809d014314dc0b180a082e318f401a409d80ae00bc94a81591132064404e846910023e5c6db81710487435c96f4171839a069c23782a30d4e092204ec6cf0da211440b8809d00e505c60668170839f18a453741cd862e1aac1c086b4832300bc44c929502b202640398025006e144c8688db703221aac07084db1f65064601b846f09b60abc96781a682e314dc41483a281430654153407fa22a4da48bb402f805e3e3c03f81cd04861c141a08d3b10b202dc22584491eda09ec01b816700ae064437881830caa124c05080870a76073c0b886cc8143028499e82c6848701fc0e6802f068234ec42c80b70896112495d8f6d04f63e3c02b85af0336)))) (q (q (ReplayFast.packedGroup 6 0x24407687390e7a08cc13e82cd06420ba20acc29d04e605620b0c161135e19ac4d641618cf219cc4ef40d986e6278a04fc08f1c7100c606c832f078600c40b0809f03d2065486b91d908d107a60b3816182c2027e28a809f04f105861e1832f01b200c449d40d987860cbc06c80318062341c7af4031977a3d9c01840d981b207a412583c31802373c1b78dd30d5a0a646ea40d983d2092c1e180d902c230d4168827882c3036412583c306de058414ccfd700ef1a6403b41618786058428a8fd7044e414447d41619d6e3af43568ebe81b305840f483c303b60cbc20e8475087a0aac1a1933905321eb43d7876b1f8a08dc1968fc3040a080c06c8c30868711d41a182b30572036c7058e35201a3b6a1a1cc3f0c8630f214cc227065e0f0c0b082ab087a11d40f481db083a4ce43d687af0ed63f1411b8299065a3f0c10180d9077a2f7a06cc60305660ae41b7848701b2063c6af432d98723b4415982b91c5e418c7034299846e0da414c8fc318723b44159847d1c5d0a661b480c304060a6419682b306de38dc71780d98c061ab406c432d97be0e4460b42ab84963f5c5e0809300ed09e612583c30a2a0de447d416184f20aac1e181db083a3b0475a80fb0a2a3b1c04488fb03fe089c11082250466341c6cb81611aa909e60f482ab04f210740ed82370eda1f243b49011078630dc7608085056603ec279852f1d8e38b432390d709164764605843708d509e60f482ab0786076c197841d04f2355461b8ec104060acc07d823306de3b1c716876901121ab40e78ec917823a7213cc1e905560f0c61b8ec1031e180c76141e98556092c1e181db065e0cb420e807904f207a41a190a50e4a1dac1d08233040a08042028d971d3a02543a68bc10a2a3b2475a880f077a0e4471644058786092c13c8343214a1c943b5841d03b60e8411b85fb0466031410082050e3e1ecc7f081e9080a10f42f785b309a910162fd807907860ef41b481e70bee145474d8d9507220e542e0933f1c563cd472943a18786092c1558dcd0786092c13c8343214a1c8439681db0742386420284090a3223ec0498cb28813092c1e18dd4880b076c1e1824b04f20d0c85287210e5a0e8470c84051b9632cc28a809311f51016852871f0f4e092c1e1843d038a374a1dece5102e90e861e1824b1b9d07a603c824b07860cbc0d3815703d203cc07580f7016232ea0f4c24b078601e40d382790556076c19790a50e3e1c843d3872d03d20ef4202809503e223ec5e083a10a2a37342048e191b9d102665b843d038a32f2202c24b03f2092c1e18079034e055c19780b0877b4294392876b0786076c20e82330ec2080469c90a50e4a1dac0ed841d0ec207a4390872d0e3e1e9c12583c300f2069c13c82ab065e02540f888fb178214546aa83bd194a327421e81c519450ef601f80a709c2355a1ddc4e109a10e866f88cbf007e385c6fb43878d5a14c21bcc22708610d0e07980f71b9d0aae04c851111f609e611381e987863f5a0eaca53054629320b0c7671fbe04740e081558b6617ba06ccd5d031e3b52018c0d90a79007e2db87d280230eac017813f002200c400f8f67051a03640658099012600cc00f846d0a7608b46058880802309641d5843504b204fc13c840b075623ec2de8161026614241d0858b22e211a400886fb02a905861d582790b7a102c47d832f03d2096409f85fb03ce10744758619070e162c28a816108d202cc0ea8c0b05560e541c8818f06f22eb40088fb115c907a612c8279081610241d5843504b607a447d42ab88d20aac32280b485570da47568d931b92354c07d887e84f30eac66341e997ea0eea0f3c4030756331c1d584030862092c20183ab085e0ebc01781e7118a0d0c1de41e783ce0eac1a392c5118a362c16d80c703d24b0c6c28bbb11f6145441b827905560ae471a893b187a3b6c75e840519b107a606383ab1db1079e26481cd234e08a42e78493005e06cc1d7841d16f2228426581e902ba079c24a89ba899723842ec891683cf079c05183a3874624da264c3ab0a41124e3448d8a86df0dbc1af8b1b018e0d921cfd07d08f50dbe1af8fb116350d8e1e285af0bb90d7e1e4839f0dda124c1f484c9153e015c1b18fa106be26c4481836f15e2050482f8a6a89930e7c09f8b0d08f61764370849307d21bb41e483ef14d60d1c1ce816d0e06162c2d68af10a8a1622252d15f08f5124e1e4847b0e0a16bc82a8b0c873f28541cf831b09262a7c1e490890e0a11ec2d785d9161912762ec847a89270f24217887907d22edc586439f942a124c23d83c90e0a162c2d7839f1619124e82c8a9e8903415423dc48115f211ec57d8afd10ea0a0c4aa4481805e26a223dcaf912aa00bc4d4828308f6255401789a915f20a0c37782a509022a6c0e68aff07662bf4191904314ca466440e448195f2200c57f88ad15f911ee82e8a0a88f312ac002434587920d1223bc98b050624e2238c11718d111be2c58f88806b00d4594433b80de024427c9014815f02bc19d41fb83f61146135802f0519113618d842e88370a0c0178992882f056c7e4440787e249cc45d40ef81de1552200c5ad24861b2438143f189e2137c8044393893e0e4a1f5c7b311750f9e7f787a70b0a13fc41d842c87a7011403e937101e636fa1e7c0d121150f0628686aa877f38ac27f8e32877b) (ReplayFast.packedGroup 6 0x3442004c1831c62000c205810b1c5e03a406780ff020e33146dc8603001238a4272815103b6078c0ef8d111b0e0de415a8e2d0b6613c416488ba82a303fc662810b1c5e002471484e5030638c40838db90c060424710840b01d2384c39a87c902a214d2004c00915ea38aa004c0ff198a022c0838db9021238840c18e310006042c71780e9038638a400484e11c5a110c9a186910b66361c0ef820104721c5c0e08d11023a11b211cc4f300de180c3b18fe7223a1f2439e87650eee0c7c11c4009821638bc27981071b7203fc66281831c62000c2058b070f861f0480887b50e5a2254688839300121224264c57f08db06046a4439381fe3314083846d1b710e1e0ef85b304e70ad46c341c3820e36e407f8cc5021638bc2728b070f8640443d0931726124cc46a441838006042c71780e9030638ac1c38cc5038604240838e211b7209cc71484e5009638d435983930f821ed4396846d97aa1322139c1c3020e36e40848e21070e3314045810b1c5e060c71584f300de000c07480d300b211b42708e2d08864d0c348846b0b66361c2b482011a221c5c1398fe71c6e1cf43478c0688db070c1c38cc5030638ac00181071b72042c71784f3081603a442b85fb0a5e1f043968895033634420e1c003070e034c0c18e2b022644946dc4113998a305c01f810b1c5e13cc2c5840b01d208a426c81130e5e1d743b487b70f860c6c391871f08da38a40e1852f05a6138426bcd8707db317c71641c38116042c71784f300de03a42fd8f7b0b6613242708e2d0b86361c0ef82010466070c1f687de899303a40678895014e1d14243446d8e461c843b7871f0f4e00fc272873f112a3e9c4114387881603fc0808c171b72429c0858e2f0006060c71581011b72040c71084f3081603a406987270e521e443e483870a6617ec6a581211c4d0e1e0818e2102160544717432187d2107c5928433108d060e0c18111822233120c1c0d3000638d422d8e290816042c71780e909ca0c847108109182e11b41c38e3703063d621c3c4f7070d060e714810b1c5e1394001840b01d2060c2df8e2d09e214bc2fd88568643042c7178e350816090e359836e83b3102c0858e2f01d238d439186b31c19000e001810b1c5e38cc3008db9020e043416340039c66000c7158111198a07646dc810701de0eec71640ef820e305c01f8321021638bc27a840b1ed204347108107182e042c71784f5081613943478e291c3a03bc265878481df0b8c179806f05aa376412f8dfb17de132c077820d0422361c0958d4883b3022c037810b1c5e13d420580e9040e0764121901509b2305c08481511c410766190810b1c5e13d420584d7182e042471082f705e6389c70e84c90f861f0480887b50d1e38b421e84e126220c9c26785851b0e16cc6a483db03b1135e10383210d2a042c71784f5081603a406984d90f861f5429784e109ca38b47148e050d1e16cc17e910a88db13643e143219c6e11b47108109182e04346dc806f0816042c71783210d3e135c6a644d98816132a190cdb90116042c717840b00261c7c190446d811601bc0858e2f08160be4358889b04861f0c6dc9033020e0c820a8c6b31c69044608180ff058d000e719800302a238b42368cc502060442236ce3300060544716846d182e0424088ce2105f20bcc0888e3689af1f0c265d0330e4511b60858e2f09ea102c07480d309961ca43e4846c8997102c3914151821638bc27a840b098a1f0c3e090330f6a1cb40a88e21020604241908cc482a3042c71782f705e6389c70e84cb198a054457a8e2882a322ec70985b30b6e076c0a88d868997102c07f8755182d1316205810b1c5e03a429784e1198a040c2628e208007042c7178e3309ea102c0068cc501fe040c0808e21098a305c6dc810b1c5e102c07480690f861efc8198013000601f2264c40b02161314717400d821638bc71984f5081603a4069808b001a352403582110fbe1efc236c52f09ca11b2006c10b1c5e38cc27a840b01d2034c06880cb001a36e408390ad182e388401f807d0e521f24262cc131c690eee60b803f021638bc27a840b26dd0036045810b1c5e38cc27a84c50f66004c0068523077638b2262c40b021638bc07487bf0a5e138424ac5231c59124e8a18e2a890f344423ec3791c59102e0858e2f01a6102c71a84b508db450c714442f83c633d4979440b821638bc7158409895238d2202d08704060ef60c78d48874f305c71583a5896238d21d0c4bd1c690e462628e3486f3076c0ef8d87024a2f921b9c8ab1b0d0cbe427832d85c604463478e1c8217042c08882c686431c8c60b42d190062d7a167d14713d10b3610287de853b0b2c8e941bd853a2a4c0de8ad31766261c1918baf005e279c94187fd08420aae16583e924110a7614e9043037a2b4c1f78dad05560b844c342ab837a41e45694259a24e08a416741bd930e00bc4f381bd14a246ac5d741bd83ce2a4c0de881313ce410c9418bae837b06f40f38a93005e417c4f341bd83ce2a4c01789e7130e06f412c83ad125a04dc1d3875325d6411415541bd97662d1c19b892d175214ac1ab8d9f026e0e9c2298d2103790aae1d28620853b00bc4f3429981e644ba13ec8e5028228ba13cc57909421c6c3d6879f0b4909ce0f08119011a01bc28082f90e7a3f9c0f4c1c10b6613720cac73109f6)) (q (ReplayFast.packedGroup 6 0x33140458107182e00fc0868e21021638bc0078e3309ea102c0ce82f705e6389c70e83d705bd003606780d101a61e54662808b020e305c01f810d1c42042c717800f1c6613d42058dfb0e460674173872105f20bcc3968e371c3a1f9c3478e2c801316cc004800d1b0e01dc66281df03c236e46888107021a023c03082be811f000c2d98009001a361c03b8cc503c23444093800f1bda070a03bc00f00061b442d9800d1bda17346c3800903b6032c0808db903ba3444093805b109a136c5ec400d8012076c0858e2f001e38cc27a8003019e04c41ec81d11c4e0f741098e1d001a331407f81030202305c7108db90eb6180420f876b04750036001800903b60f647138131019e07441ee8e1d001e38cc109810b1c5e13d4074800d1c42042460b806909b234da006c0030012076c09880cf03a20f7470e808f07b2389c17e800f1c66084c0858e2f01d2003460b81071b72180408e8176801b042c717800f1c6613d4205803f06e100260858e2f001e38cc2058077198a02a46dc8107182e00242fe8e31001a062c6a480ef268e030c6c340ef89961d72061c10d1c42041c60b840b04ee3072006c00f1c66000c10682110426361c6a48e27071e36da004c0a91b72041c03b8cc5001e38cc00480c3001a0eec71580ef1c590026074810b1c5e102c0078e3309ea01dc66280a91b72041c60b810d1c4204b40a88e29000617a411c8d490f2e389c17b8008825b132c3ea40a980ee33140858e2f001e38cc27a8003081603a43008207025a389c3cb8d4902a238a411c80a90bd108e60078e3301a61614249415189ca497c709412d801e38cc103810b1c5e180403b8cc501d208d408ec00f1c66081c0858e2f0c02022c27a840b01d21d943b687c90a5e1c1c2708e371c5a1a3c17e800d0fbe01bc7154077821638bc0078e3309ea000c20580ff0206040460b8e211b7201a403b87971c4e107c43883210ec902a63ec876d046901de0858e2f001e38cc0808db90c0203fc0748d4907121da48198238801f000c205810b1c5e03a40548db903b2003c714825d182e0f4c022871f0e421c9488e872d0ed601dc6c381511c264c0411a8cc50bf6040c7bd8e210b66107c0e08e27023a04b20a8c151022101de0078e290816042c054825d182e0f4c38f87b300ee000c71780cf0262074c45582c882a3003c714840b021602a412e8c1707a61c7c3d980771b72000c71780cf03be05446c38e2d0262074c14bc5b31175097603b800f015236e400180cf01fe331412e81df03c6361c68881310906074c02a816b0336359212ec00f1c52042c71780ff198a01dc00180a91b720764709872b223a09743cb83d924e235243fb8d8684bb042403b80a90816097203bc1db001e38a40858e2f00ee305c2a4811080ef076c0078e29000602a46dc81d90816042c71780e9021203fc7108cc509ca384c39887350ed61f243a88e3700ee43dc713400f801e021c60b425d9c4236e4713843311dd076610282031c4e04b63cb8d48801f02a46dc810b1c5e033c03c812d1a92080c0078e310c0608e439287290ed61f2479c81d91c5a054414b8cc482a3078c0a841d9821638bc27884c482271de46c3400f815236e40968d49040601e40348003021638bc074845b1c5613cc08981031c42076481985551c3a09d412e8091011a38b46c38131001d09760018079015236e422d8e2b0226040c7108069025a3524101810b1c5e13cc07481d92066155470e82750da2097471380bd1c6e36945a0425d80f202a46dc845b1c56044c0818e21021638bc2798069164a1c7c11c412d80f201a40548db90006102c0858e2f01d2033c3cb812d02fa389c1a4825d1a2206c4020845b00fa38ac38f84f30226040c0078e211c5a0244592425d8006033c096817d067e0d241a387971c4e02a46dc81851a7a38c412e81db108618ac938425d840a042c39b8e2e81530de471480cb01a603445e38e21019e1e546628107182e000c36586d10816042c71787230e3e40f405484e11c5a110c3488d8704ba30740f08d11024e018c01d868104ea37ec6ec8e1c84bb000c06880cb05ce0b8c6fd8e1d04da01945e582de8153102c39187210e5a000c36586d1015237ec032825c86f3032c06980d1178e38840678795198a041c60b80030d961b44205810b1c5e13941bc8d870a92213c0f082e71a2237ec030825c86f3033c06880d30f2a33140858e2f09ca032c5e38e21020e305c2058277109d0b262d982c884ef000c36786cb0da203441718276859322ec716427784ee387211ccc1703b3102c85341c383b6060e017816a8013305c01f808b081603a47dd4003822208e406580d3000603440e18db9178e38840048c17030638c4205810b1c5e1c8c427872905c61f2470e906f1c6e1a3c0ec84f11c5908e606580d3000603440e18db9178e38840048c17011601a42e7840b021638bc07484e109ca38b471484430d22361c11c8e3709ee0be435887230e3e1f743ef86a504163e7a11cc10b1c5e13843418e2c8387002460b803f030638c4001840b021638bc30192770e421c94394872d0ed61f241698d87038638a411c84e107d908e6205810b1c5e03a40678895014e14bc68884f108f9070e0048c17030638c401f840b24ee1ca43e487210e5a042c71786030006033c2728e1307e22254243415186f2) (q (ReplayFast.packedGroup 6 0x38b427d843b09c609d413987b684eb13447164273a0663922136c523021908ee086819b182e07b42788494821b066c60b8e2b021a38bc03884f303da38a42b481ed1c5203dc09880e90bf600043c692ef198a110c3918e2d0e521384924410d9c5603a40cd8c170c1a38cc0c2810d1a9107b609880e90bf603fc9b890b9201104c60988cc500b7016c00080b082ef130c71a40dd81d61c8c0bb87251c661dac06e41e59c3a19647104131826238a40ad8468826303a409880ed04d904c607481ed1c6207946a4819b03b617ec60b85491c5e184c6dc8131071107960f681e4826304c43b441ed847635240f682730487361c07485fb09761c8c392876b05a605fc6dc41ed8476352409181db000208740f68db9048638ac250827509ca138c7178e2d17ea060460b832b1c66170c7d982db23d2394213ac04b047209ce0c08c16848707b46dc804b03b603a42fd8243014e1cac39887b30ed608d406282071c6634d47e58e2c847708ec2bf8e2b01d2012c0ed85fb0486029c398876b071209b61268db8848713942718e2f1a6238b211dc0e90b1617740ed82430f5a1cc411d8e131c5638bc284825d800214ea121c1db01d217ec7b7876b0cfe0e246c381ed1b7108ee21c84a1009617ec98b871b09124c447178e33018a140471686111c6e36e42428733065a388211cc72301d6115a0f8c02f1f0507960c28e308387020460b419d8f4e3fbc244801702e5065e0008e4682ef03ec39187210e4a1cb43b58e1905a6135a0afc0fb061105460c98c16829f01e40d7410b8a2a17d41108e2d052e17c2080c001017a0bdc71b8bc11c4d03fe00084e501df391c66240e981d203bc0cb8db881df03a40cd8c17020238a4077810b074203fa085c1011c5200047238cc509ca042c71740ff88f60404714814f087203fa0a7c0e90336305c0808e29008a03cc03e87210ede162c09b8fa708c903be074819b182e040471481db0a6e38bc0778549198903be07781db03e2361c046820106de066c07d8c1700d201149b893010e3e1c9420e876b046a14943ef82f1063e3aec7104131a066413c71a410b8002138c91e83cf17ea38b2074c0e902162b9c718410b9c620404714800102163d7c71784b308f604c42648e2b1ec60dd2098c5ef0b66305c9b8871f0f6622ec716851122464a742fb410b9c661bcc71881011c5204c40858db88263064c0bf8c171a9212ec08ec57b08f5042e0808e29000217fc13c8e2b0a4638b40858c17097613ac2d986751ea638ba085c1011c5206043c18d491c5e15ec259847a82030404715811d1c6204c47198579021504c608e80e91c6204047158453026e00047af8e2f094e11ec2bf85751a9205fc6dc86030ac62baa08ec19b182e03a40cb8db9030a35242d881011c560474717807107161614719835f1c6a1acc3568e211c6e0c3428c8d850dd60d4a08ec0011ebe38cc086ce350b0a12c423d410b815211ea080c063216a03a609b855b0a6e38bc0748e31021638ac0868d490222047460b8101088204c40ad81af11fe08a409685a10f961e7c7f787250cfe1c8c0f2412d8af604b2098c10b1c56040422085371c5e03a471885fd025b0db47194101823a305c29b8e2f01d238c40858e2b1c5235940808127a6e21ca43e483f10929047629b8e2f01d238c40888193024e38c47178db90c0638d409682b9023904b671a8e291bf618d458441278a6e38bc0748e31021638ac0888e350bb638dc356836e823b090c710410d81d238c429b8e2f021a044625f8e34821b03a471885371c5e042c71581111c6617f40ad85230219044622d8d651ef104367168e3311422c048b5931e821703a471885371c5e129c23d85790afe38cc6a4815f029e056c0bf82251ca236e430188630bde35942a8834b163a2c2c2fb85191c6e1a5c1b740cb8e461c94394876b0f92032c2bc857f1c6635240bf8db90c060b4c5838d8709c21a4471640cb8e461c943cf871f1fde033c2d08e2d0c0617f46dc8e3302fe1a440658d4882131cfc02584e5062d041e3018db88203180c2fe8db91f0e38ca07fce2b08761252077c4b70336305a074c5691c5214dc717855b01de38ac0cd8523182e38b425b804526e2137c21d80e881df15a471485371c5e156c000849f0872056c0cd8e47182e3314022937109ca03a644b872081a34df42d140cf895e02aa065c67f1b0d030e257857f015743c439140a9895a38d2047c05d058901de5e182c680c30c342898cf0809303c441e80a6802712d471a400f83163522006c4f709ea38dc5ee8e32801313941c640039c6e199c71640018222003c71980031b72042c717860109ea102c074808b001a14bc3e087bf0f8a1cb43b5800910e2029c0008049007e004c6fd8c170572388418e80aa8013018468880031b72002406781db03be09ca006c10b1c5e13940068e2880c3042c717800f1c66000c6dc860109ea102c074804703c60544714800d24be029a006c009021638bc06984e100ed000e0078e330006034c06780d10f2a04346628e21001a3444030875d011e0b8c13b8e1d1b0e083413a82df03c2046488c408f80c21cbc06780d101a61e546628107182e00240858e2f087e1f9c71480779c0a38b2030c0cf01a2034c3ca8cc5020e136460b400d8012003c71982b11b0e0834001800d04da033c06880d30f2a) (ReplayFast.packedGroup 6 0x61c6a4404989e601220cac1a11b710126272849f0091064e01f8d1103c6180406e4183807e34440f081190e3e1c8488e872d038200fc68881e1000208341058e331c4e14444488bc303c906066a4816d040600fc688822902fe38a427181b90bf605ca0bfcd49007e349c0d58e2b260e4bd20b9c0011ea63d7c97b416d840600fc688811700d6078c076804701220004979842f0e9e3fec7b785fb0e5a3f1c3b48895028e0514271855b1c5201642358f5f086e38cc0ca871882d74bcc6a441518a0e0972098c03f10723442092c03f1a22077408c8e31024a380460b81291c5102f60008bf50a0e00fc688875d092e02f47108bc906160f3205ec03f1a220464100875d038216cc0008bf5026238dc05e814f9eae38aa05ec201011a01bc28080bc82630c3418c8e2101fe389a094c44300b235b2092c03f1a22080473e8e2f01e64c341948e331c52116c7a78e2b0b6612bc3bc41238b663d3a08ec229007e432a087cd311c5503fe07c90f681df00fc688811909fe15e43e985b31e9e38a4074c71b24723802047c001012e2f04719803f1a22043c2868db90c2a03e41038d8703ba16dc11a93330e2d012e2bc8585077a38c2015c04b0882067c02584410bf638bc01f8d11182e010407b8f7301c613bc71a84c3202e00aa031c26d107d00ae04480010a66304c3568e21005638da02ac03f1a22089410d82211a9236e46c381dd0711012e2fd8e2f007e34447148063009607fc02a8c1726e203dc392876b011e13d4719860f044236e46c381dd0469023e71a8e2f182e4dc439487c90bf612dc8048c1309ca38840478cc480ab07fc71485fb1c5e00fc68885231c5a137c0d08db9031e03ec0dc80e91a91012e0318e290bf638bc025860f1c6613d402a81a1182d015600084b726e203dc06587291c5a1f2404c88b90a66015471a404b80c638a42fd8e2f1b72012c29183bd1c5238bc71684df01f617ec01f8d11040606e4074ccc5208a076c1c487670f6a1d02065d37121720fc2031ce291c5e38c4259803f1a2215742918e2d09be2b5a02ac6ad14aa38da025c127182d011600081e31fe6331201fc001026200fc71480451a92048c0258e2f01fe0604065404b809638ac2848f73009638ac01f80630262112c2b58196808b012c715803f1c52018c7188055006e04946c380ef01d2305c02281c30e3e3fbc096867e81d3015408e804b1c5603a403181930c3614546f5411d80aa00dc02587891c5503be01f8e2900c6033e0398e3080ab00fc71480631c620154039c4b91c6901560b6804b1c5600fc031813101d201cc0678c1700aa00bc0b5856b0d921b446c7861b0a2a0e0a067c063029d01ce01f8e29026203a400080731c66184471780ff0326032e60b817301dd01ce0398d8700c638c427e8f6f0e4a054409880ca80e701cc7198063023a38c2039c16d007e018c0988221115616d415a8e2d0ad616cc03981af00aa060a039c03f1c5203a42fd8611032638bc2038c1680b7011493b404b807e38a40318e31026203a42fd84a10096156c2b5812900b635242bf933b0f961e9c7f783e7262219fc71983731c59016e074804b007e018c6b28e291c62128409885fb000205fc8b58db91b0e060460b804501e601f4392876b05a603ba025c0631c6200fc71484a1026200047238cc500b638b4271804b1a92060460b851d0e46033c38f85790f6605fc71987451b7208941c3404b80b638b427c80010262391c662803f1c52138c025843900c638c425080e90bf615fc72f85530f521eb42d9876f1ede1e7c233867f0b4a361c1518125056a0e640eb405b800204c47238cc500b638bc23a80631c6203a42fd81ed1a9215fc03983bf0c2236e40f893631b0d07c63ed82d283db018c718803f1c5212840988181182e1c8c38f87a70e3638cc985824280e704c40318e31007e38a425080e90bf615fc72f87ad1ede1e7c33f85a51b0e08b409281f080b7018c718803f1c52128409880e90bf613cc07f80f103da14bc60b87c30302404498b8d48807f018c718813101d217ec000803f1c5601bc02d8e2f020a331404582731c5a13e413b8247182e1c8c07580cf0e3e1c942bc857f0ed638cc6a4850b0c2208946dc807305a6361c04a886d01ce103417882cd1c4d091e13b803f1c56018c1238e3084ef00fc715806304eb02a4718427380c6016c71784431e9e3424977405b807e016c9778131032f00bc3f440cb8e46065c662405b8262000402d8037088638b43c68cc509c205cc1398c1680b7156c7158273182e018c71884a700b6032c66242739c56018c71884a7048f132423d403f80c638c4220803f182e06046a4812d1a4e38bc11dc11108f500fe01f810d9a4e38ba01fc05b198a00fc086844100c638c407485fb09821c8c39487c902e6138471680990a1e3d5c11d883f048e38dc136c6ad1c69091e28d85fb000238d46098e21061a039c12380188477000427a84f71c6638dc2f68a55226505ce0318e3109821c8c39487c90e4a1dac075813101d217ec29784f509ee13c47198e371c5a22ac04c832f1b0e3884169800d1b710436098800101de11040918d49024a361c104811500c638c407485fb025a05cc7fd8f6f0ed21c941698db90326305c1c8872280c7043411d8e2900c642ba11dc0e90336305c02d8cc5047638bc3068e3304da))))) (q (q (q (ReplayFast.packedGroup 6 0x38a2045c0a503b60194224850f0116361c0598e33041a00fc68881191c6238043a1911d03d1029603a8cc500ba014c00080ac80cb01d4662805d00a6000405680b31c6638c47158579077e017401f8d110116361c08c81db01d238a40948e2f0bfa1f4c2d98e35103e036c331929116f901760598e330116361c03a8cc51c62131c0008c1700ca029407a8e2f1c42141c291805d1c5612bc05c81db179a03ba05cc579007e3444082822d1c521574068871a8167144401f8d110116361c08c8075198a38c400080eb1c5202cc05890d703b6009460b8e01065213743a180b90b6635d2075c075198a03760008f44817b061c60b408b80ea331400080bd1c66022c0ed88ab004202b2045c08b1c5e38c405e8e330a22170c7028e29007e344406e8d49022e38043a187a7262e053a06ec0bd1c6601d4662930b256201d4062d0d7198902f60458e2f00ea331426390d7014b305c07b8064811701d46628fd3000201d4662808b1c66131c0f78db921ae305c079806481171a4401280b080eb38c401f8d110136011c0458db901da078c06e80031c6601d46c385c31e9e38a42ae80a51a9235ec2fd85f4814b07f49854075811636e406e8e33007e34440f180031c620464100811d044a02943a38e01024a38a43b38f4f1fbe01d2052c7690179022e7188099007e34440458c1701d6148c71584af0e4602946c381e10652060c00181231c51029604584c7014a38cc2e18f51098e022c0528e330b86305c71885231c5612bc28880eb1c5e000c0ed930b1eca042c6a4408b8a4638c401f8e2b011638a40948e2f094e041a045ce2b1c62061c6a4857f007e34442ae84a1021238d47158439007e34442ae806f0452011c0458001022e15fc0878e330436044c836848d018a036c1608e6510120ce470e826306a9044e2ae87ad0f3e18242d0410fa6363dc438d41079c5638c401f8d111c5e000c07881db03c2361c0c38d4902161cec71985fd020d042e01f8d110bf6041c71985c3115600dc47441078afe045c279821107ce27fc3df87cb0a6645b42d240dd898e029401f8d111c6203b410381e30bfe000c11a81290ed238a4808871b021d029660b80eb00cb38c4716803f1a22305c02081511c5e13042fe84f500fa20fc38f87250f4e1e7c05280651c521c6c0938e2a814b1e9c2fe8e2d0a1e144c7158e370af21ab424786490dee1692032c03f1c0a35042344061807e344410b821d022636e202cc4b10093349c7154017802e37ec1738e21013630ac01f8001060e0cc401792d510dd005e29b80028013002460b82b91c42005c71b80198d5e0dba00bc0030012305c286826e8013000c01f8d11008e01e4391871f0e421c943d38fc70ed6411c0048d87023234940a2855b06a2259a004ce2100ca00fc68880091c6e17cc71581c5086e005c6108e2280130004286830d00323c844e0841d0bf608dc6dc400380b20b1c02c8c171c5e05dc02c8c170012000c032803f1a22012408c8d87012a045c6a4800b022a38bc0788047000208e439184e1206638b42218bdb0d2209ac7198e1d09ea064c6dc8061109638dc7138213013d0166001803f1a22012408b8d491c5e38d415c8e210d660dbc0c784bf1c61000e01f8d110092045c6a481191b0e0874717809b000237ec162805918560b9c71083070662107471a803f1a22063c0c38e311b7212fc301836f1b221ab4270800280b338d41628dfb007e344402481171a92005471780f1008e029439787710f9a0a14143813d031e38c425f836f0cee061c08385a680930024717803f1a22011c0248e3100b2110c06e810b182e1c8c3908fc7028e156c71182c482170164291810a8223110c6a18f56821738bc00480491c62016406e803f1a22011c715810b028e1d0c3a5911d0fa2044471985790bfa1682088c443007e344434893431b0e16cc38b8dff1b72082c09a8e268217002402c84430ab6067a06ec4a7014f148c7154059809238c471780f1007e34440238e2d09c2029c3978747028e0444004803f1a22011c7178e311c5a138406e8c1700b2156c07880a70e6a1f24278852f0b1a1df485a8e2a81bb130411c40499c5e03c401f8d11008e012460b80dd1c5a431c70c40dd8092305c2c580091c5e03c401f8d11008e026c2918e2b00e211e438f87211fde44747e3814701ba36e40858e33085a003a085c03f01e2026c2918e2b08f2110c04c860f11d217d40d740dd9c5e00fc688800908a6064c06e8e330bf617d485587171b0d01262c5800908a638bc078803f1a2201640d08db9031e35240248e2b09e6042c7168443037e011c6578d7a837f026471780f10bf6180471985110bea361c0df81c38a4e14ac1b741bf80d600fc68880470002029c80781bf05e20a84713410b81e2011c27080a7052a1cbc7fd92f30b06157a024c009034236e40c78d49040638bc01f8d1108b638cc29186011c5a13840dc40099c5e38a40098e2f1c52384c39587b30e5e1d1c2a48c1709ca00fc68880470136070c71880090ab6075c0a280491c5600ac291847b1c5a068445d8add11ee17440fa810b1c650126709872f0f42404439584e5011601bc02484390cba119c387827f10e9075e01f8d11022e0ef2004ce130e5e1d1c07880470012005c0a341c39c261cbc3a380f10aba380400b8008835f16cc0c18d86832f) (ReplayFast.packedGroup 6 0x5fc23d4019801238c400580051c5a00fc68881190b6e1de438b8c170eba3fec0c78d49085a0122004c00d0016081c2ff8009046a03b400bd2a1198900263b3872d254200346628009007e344439c8017001b00fc68881db03c60414662400b9c6600340028e2d001613e471584f11c5e0064718803f1a22116c714855d008e08941ba87891ec600dc2b78e3515e6031c0be4047807e08a40d540199c62116c0398e2880170034718800b1c6600640628e288033003471880730017011c71b80191c4e08140068e311c6600147168091007e3444000800b182e0104079927701721c9417e876b101201c402a8221198a180c6c38e2f03ba0ca49508e288017011c71b80191c4e00347198229007e0004068800b014a0bf40678808801700347188e33000a38b401f8d1100d6002c0378d491c560384717845b1c52157426f80b281c301bc7158e31007e344422d87891c5215bc2ae885281a338cc0068229007e03ec07680f91c5e331471080930266033e11281aa814b011c71b80191c4e08140068e31000a38b404880010fbe1d940388cc500a6408c10280051c5a02443ef8765225e03fc73e85fb1c4212447174071840a00fc68881e3011603fc1198e21083a1cca023c0191c4e081471980051c5a024401f8d110d2a0c140388e29014a331402380ed03c6033c05c845b1c5601bc21e844f0fca0d0c3b280ff1c4102e603480b8819f01c4714800d1c6238cc062c45b015238aa05ccfe924ed02960388e290032389c182800d1c6238cc22d8e2b00de0294053d2a11c5d029610280051c5a024400080fb0c0602948974071801a38c401f8d1108a6157403880a70ae6214a059c0051c5a10ec01f8d11009e11943ce87a30f661d2426781470b66076c0ee916b1b0d029e00680ce811b138c14a4071801a38c403980051c5a02440068e310032389c102830500b6305c03880fb01da38bc662808980a64312038c0051c5a0244102830500b6305c21d803f1a22157402790150f42119427180c480b701a425d80f31fd2016a00cc00d045200fc0d8803f1a22003471880891c52157471980051c5a000400c8e370d322f04662809509c60a5408c8d86803300fc68880891c52013c7198227000201c42858bc51c3a003411480051c5a0bfc00c8bbd012a024c6c381f5101a33143f784e3201d00667108e311c5238d425c8018811338cc113800100e2142c5e28e1d001a38c40028e2d08b638ac21e8e35011212b45e08bbd1c6e389406d8e211b861abc8874009801238d2038c00d1c6238bc0008e33011633140498bc11c6e01c407d8603011a38ac0028e2d087a38d43568dc320221f0c3bb408d8002024c5e08e37044e0014716851501ce0bc41858e2111361ac43e3823f0fae38a40da86a480e338c425984a71c52116c715400d9c6600347158071011a1024717408d80ee38ca038ce3300024c1401f8d111c66023460b804101e601f438f903300e20034715808b198a017c0598d490406029a059ce3300e2022c662805f012611ec0068e2b000a38b427c843d007e34440468c17008203cc03e871f0f4e122c372903300de162c04880a7040207641028d871c4e04ac6db8395088e00ec12f854d0e1d029e04980051c5a13e403780910fbe04041fd8e20814b076c3c6408d80ee0314045c03f1a22078c001407780024c12038c00100e2142c045853880e30014716800d1c5613e421e8e29011601c43e0872100ee122c0378229012238bc1e980fb1082305c202863f05e21a6c6768e36811738a40028e2d001a38ac27c803f1a2217ec3068e2f01f6137c065852f182e1f043e2872d0ed62254662904503b6063c1c48d4880ef0014716800d1c5613e43d490110f8601c42fd860d1c5e03ec26f852e80e30014716800100563d7c717402b8f6a055445d400d800200fc006845b0a2a3dcc22580710ae200aa038c5151ee6112c00283970bdd003628a860d0a7100160028cc5001a36e401f8d1103c60544001405d80d23524007c18f182d00160068db9000a38a40a88e2f01f60174277850f0a22144c7158e33001e38dc24f82070c0208d40ed9045182e19440af86971a990176053805d21ae305a02ec1511c5e0014714805d0b9e00346dc803f1a22131c9b8871f0f4e447439f80710bf617d46c381190402077479981c080e3054471780051c524dc4392876b09e601bc02e800d1b7203ec04c803f1a22000402a80e705e201c415e8d8680e3023410081dd053101760068db902a238bc07d80011c66081c300800f0c8208d2007c0a7000a38a43b4903326e2305c8088e3300961cfa006c05d001a141c214400d800a38a404c80011c5e01c460b806901ee4dc438f800f1c56143c00680e704d2270410c8e331b0e389c27a8701060a0bf43478e36801b026402e8e2f00e2003c715850f031635240028e29182e4dc481980e11c5e305c07b8069000201dc713820f058e00345e48d371c39003e02e800f09e6017403a80051c5201c460b93710e3e3fbc81980f700d200042168e330c1e17d41348d8705e20234104901480eb00fc6888117001d01c60d0805c80cb10b42c287570f62397a002c05d007e344406e8cc50a4638ac0a88e2f000603c40f181e11b72361c0d08c1700e2001438f818b1a920f9c0d48e3280bb00fc03a8cc500ba014c032808b0222)) (q (ReplayFast.packedGroup 6 0x15e471980470006066471740039c56004c718800b001236e40018187182e12bc01f8d110082085c2ba857d000a38b421e84f900de024407b804500fa163438f87210f4e3f1c99c800f02fa045438780330291003e71580131c62002c0048db90006061c60b84af007e344402080f700fa1c7c390872d0f66003c7148179003e00246dc800b042e38ac0028e2d007e344445284e11b0e4d043a240479c56004c71885791c66000c0048db90016001471684f90bf6184471784a7017a01160048db9000a38b401f8d11008203dc065807d1c521ca43e4852f09c2007e3468cc4802700246dc818b0015000e0048db90016062c0098c1703b600246dc8e2b1c6215e47198003049a00246dc800b042e007c0cc8cc51c5e017c0078e28800738ac71885791c66004c60b80091b7209347158e31095e00246dc800b042e000c005812f007e344402081db001236e410b80051c5a38ac21e806f0122007c662809303de06646c38e2f023203dc007807d1c521c7c222870f04be00ea001c1db001236e40008f5f0bde000c2e381ef198900ce31283390d89007e0048db90016085c0cc8002802700246dc8187001738ac0048db91a92004c005857f034238c2005c013001600147168e2b003e4c440048db9034209d200fc0051c5a10f427c911e8027352471580051c5a00fc6888c170082007c1d380132621007e60b800b1a9238ac2c2857f1c6638c41d2803f1a2201040028e2d1c5610f427c807700ce38ba007c0051c5a4dc438f800d8f661d02005c03f1a22352408b80051c5a38ac27c80091b72002c717800d1c52138c662800f0fe2019400bc7811c65004e3d687b11ede1ca435e92b4801f00fc6888117000a38b427c80091b72014c822868b0342076c6c38e31041212842bf8e01033a1d0a006cd49001638bc71580091b7200040068cc51ec238cc10880091b72003c60b81a11c6215fc01f8d11000a38b495a87570f6202a4988400f800a38b400780c31c61003e0028e2d001236e43098173074a02aa006c0a700170014716800109c2137c6628f451c510026004808b198a002c06e8e28801700240458cc5001638bc30080051c5a13ec10384df0196305c00980fb0a5e1f143b5875f0469002600f800d001238a40058207000a38b401f8d11001e005c66280ed09c62254025872f0e5617447fd818d25e6017200bc01f001a00240058207000a38b401f8d11009238ac019833b002e3fec0224017801a00fc68880091c52013c0058207000a38b4019833b202240cc00b400f801e00340028e2d001238a421d803f1a22013c00584fb040e014466280491c5600cc19d8047202240cc3da84cf08ba005e03e9311002e305a028c43b09c6225492e84ce80931e2401290c4808f00340028e2d001613ec103809100de00cc843400f807e34440048e29009e002c0028e2d008e361c08c81dd0b6e003c0a34047801238a40058207000a38b401f8d110a6e17ec0258cc5008e03cc0448c16808f14dc00f80471a92063c024404b89c606e2024c5fb001a00fc68880091c52013c0028e2d001613ec10385cf0122305c0348299202a076c819916b00fa17143f885570f11011e29b85fb001a00fc68880091c52013c0028e2d001613ec10380910002045c6bd808d0f56076c66285851c561e2401280ac808b1fc40c7804b02d500ce00f80091c520014716800b09f600fc68880f3182e063c6a48e35022e128c032401f800a38b40048e29001600fc6888e31003e361c023803300e611ea019c21d0b9e00142bc8db71c5614243c4849b089637742e2822a803f04640ee85b71c02003e6168716801b0024714800b0b9e0014716803f1a220004178800d001e305c00b8e2b0a121e2424d80330896039c00f8e31008e15bc7b1855d043a361c2e685b715d22d6a00fc00f182e003400b8e2b0f1200940028e2d031e060400cd0c51989005e025800a801f002471483a1001201e4178803f1c52002c1148001002e38ac28487890066039c00781a6802f02ec17880051c5a13ec23a86510c7e0f0406d8e34801f0014716821d263e0182006c0091c52003460b83a108f500360068d49001e388417880091c5200fc68880170232361c04a821d1e8e38ac23d84a1003d005e0068d49001e388415c8dfb018202ec0048e290016081c0028e2d007e344400080171c3a0bf417f82631c4e38dc028808309221dac04a80930bf6329c11a4017801a35240078e2105e20024714800b007e344404b80171c6e0c1471382231e8e38ac00c80e9003f063c7184019807e34440ed8044802f0014716800b09f600fc6888133092208742fd8d8703ba007a007c00105ee0bcc17c8e271c3a38dc04b8082801b0014716803f1a224bcc0068c1702da331400b800f1c41005e02983fa801f0014716800105ee0bcc17c8e271c3a38dc047850d179900367b7872502610026005803f1a2200246a4800d25e63dbc392800f1072305a007c0091a92002c00680051c5a05b400b400d8b0a0122004c009001a305c02c8e34801b01240c78e310152002600680091c6200646c3809500aa087400780051c5a002c27d8207007e34440008069008203cc03e871f0e4a1e9c3d9818d0ed60bc411a80e70a1238ac21e93110ba2135202ac00b007e34446a48055182e0104079807d0e3e0f9c02440558452) (q (ReplayFast.packedGroup 6 0x19e45c440b5805e272c4ba8973170501a6034860a81672ac44a58aaf005e266c4b98679153102ae5588a99015a2acc33e80aa815b2a645588567000614b49098aaa815740c44fd406f8ffe000a025c06f009502a60378e64801b01bc00640a780de44ba01ec06f00790296037909a813f01bc864409780de22a204ac06f20e5024e0378712812301bc39e408f80de1f7a046c06f2029006e037801a811701bc7fb40898a6e11a418a80b51d59020e91389b881032e1c5c689770aee08a419180450506245c1ad82ef026e026c0fe407d813a048203cc37d08be0e0203bc59916c901d634a932a80e726ec46b80a3126d01c60ab803a80df00bc3ac406990360e6a033c909155208c459e40658aa24352031c499093600e406640618cd619bc1b7405d805e002202dc6090c0a08a42c581fd0ae6026c1f940158bb21b842fd805d0a5642cc34b869d0d3e1fd4386878b0c12164c1ff822f1986018429b81db0796016c05181df1b6216e46bc86531fea423400a811f05aa0f5202dc4ed19f2016c8228c6c80c3076c1e58ea910ae01842fb85110a2a018c0ef84ed08a6016c4f78a03208a316a031c06300ca16e46d588f31b4d01966b888f31ad5018e2bf8ff51b4e04540e84061844208940308d3f00d621447fa81eb002a047c051847280c3076c0ee81df03e634047238ca080bf412c0ee905e80bb01748af806080bb0174401805e80c3016454b405f9f5217642fd8ae5062a484202ec05923922b8202cc59300b1012e1fa905908460c9402540598a5a47fa02ac6dd2455002600489e880a71ba40b74051878e3f5a027caa10646257a024c049153a013c5088051075e2c52028c04f039a2842027c05115da013c2e7836906ca2c540248a9d00ae26b419a912d120212744618b08809f012454e8057135a0cd4027890100a244b4576405180922a741b48365162a0dbc43483c70b5a153c23d85bd16224724584404f809e2c240248a9d06d20d9458a8f9107d20f14683404f8bf6012454e836906ca2c541b780d70c0a013c9268aec809f163423d404980920f445084049809200bc5848051068e013c0298231120244dc1f08b0303660e7a029c36f0aee2562028ca69094a2c22027c3e906de219c4d6842108460c9489d804b142201242408b0880970cd48ba908920ba0ddc2818207219101260e6813f1629011e4d58047133e276c02489d9126a19cc0db40479356011c4ee89c723f2000c8ae89d68093012c024899f126a276c995926f131d012e02489db0d2a267c02389dd126a45d44c783b31c820fa48d2840e8093011c40189dc808f275c15180c70dee1b6c4e340458506470a020ca6700822a3c8e38a7e8083299c5448041008a0ed45468679068a3d8c001858b16c901165448a67151a2a2c0198a7e8083011454583c9008222c402340418082011e0d28413048a299a022ca8d242e162c2d6800314ce035454440418b5a015c4ca83c7075e13344f88a8b14fe000c2a280c90c3e2a2201fc14d122d003e0078940806719e4149402b83ce0a8a00fc15d01464dca00cc02f1365005e13e89928027251c1f7894e801f106c527400d8dc217642a2858d22c63e9c8ff87090e1a081407d84f7060a21442c4400b83f20c4c8624009a51633ca002c9e501b1000e4b680050012000c55683af000b00140058b6305462d72005cb6100062ab4168866b16b90016513800520622d8a002c003155a2d8416883c50d2e1fcc89d4003805e26fc0018a2723562d72001c00514f200245b08323005e26fc21083e90bbe2d7c0018b5c801307345b14005800a410c1418b5c800b00bc4df40038cd60dec141896c800300246dc800f1c5e000400180168003002c71480010742305a001c03f1a22000460b80410102001471684fb0026000c0068f73006e002c714843b001236e438f87b3099e0c9c2d98d87042a074c12684ea8027003c7178003001a3dcc012800b1c52001471684e30031003e0028e2d001638a40008c1726e2032c38f87210bf61ecc01588bb0baa38ca006c00b1c52000460b8003000a38b428485151c5e38cc25b9371019611ec38f85d107d5002e01f8d110002305c02080030882349c7b992051c5e13bc28a8e371c66002c71885fd00c5002e001844100163dcc902927f001236e403a818b000614547198001182e349c71780f71c6e13bc31f803f1a2201040028e2d01223524108800f001a388417c909a801f08440008c1701ee38dc03480051c5a024401f8d111c3a027c17f90331b06421c95687d70f6a1a942f1852909a5003600185151c6635241088001182e03dc71b80e301ca01a40048db9000a38b4048803f1a22003438f90331fde447457184711c4e0da42158bd108222fc46c3400d8002305c07b803f21ea3442005c003021a38d40008c17098611ea000c003001236e40008e2f001638c40068441030e3524096823a801b002c71880011c5e0014716803f1a2238a4027843b0966137c2ae8465001a1e72005c009032900060048db90342000c69380091b72065c005803f1a2238c4714855d000a38b421d804f001236e40008e350972411466284e308ca1e747f7931b1ec238ca005c003001236e4000824d1ea5000e0048db90016061c7158c17074a00fc688804100060014716937b1c55000e0048db90016085c71580131c62) (ReplayFast.packedGroup 6 0x293c1a3913707c2490401540d7a0be2a42067c92b026e05043fc8b68819b2b441f79189170d02e601789e280ef2aec00c80cd156e14b455c8679017201dc05983450ba602d2066c56701732af402cc1cd054e016203ac2e122f501be2d58925082d016600c80590dba00648b78f3f0b2e2e1202cd1c7146901561e18cc680a34b9c11285ab07861fea019c3c30b2a4074683825b0062059c185914502d205d45e88157029606b2015c05100aa2b14028805515822ad40198ac30056014400c805500dd00ce028801900aa00cc55a4051817200ac02c807523f201440018ed3169501d605c80750056016400c824b078e10d418d80cd16e2200c05a8b770ce60e6a066c075245a006205cc02b06c6016203ac02b00b20d8c03a40ad975a006203ac05900562cd45958ed300a101be8ae834501590156017805500de26348d8802a80df00bc02a89d324de24ca02ac06f00920152037c0b900de015400c802b06ba2d648ae8b7680df015406a80b900aa0334015813f0032033c06b86370d7e01bc7c591d716e101be5ab807500dd035e22f8461163d033e34b916908c201ba066c02b076a100402c40b9948202e451d802b019e28fc1a280cd1449033e05c8a3b1ab6176451840b980560f2402c85af11863d8c2e78a411ab628fa02ac0b900b2015401580cf067a4222067d2430da216b41268be91186064417d405580aa033c5c7905316e5033e02a83f50056016415d88c280ab01540158567144a28ec066c00d1461031e3398018817328f402ac05517322e3c00c852d24262dca02ac13f005702e40e680b900aa2e6436c805500562904562802f013e274a02ac0d70172031c33b8a3d005e2744015804b158100ae01580cf150601545c780b901b2035a02ac0cf00aa004451e40558056033c541802f13a202e436b83fd00aa1be40668b7281b3031c3bd40cf854e02e2015c0cf017200ac5cb80d70ce22e62067c0b91f6202e446282a3019e2e6206bcfb1017300bc4ea8b39173625fc14183550d8218ec055c45f0031016605580b900b22e6a068c5290031016605580b900b2247c0688b9f008a25fa055c5670155034601780ab0172159c4ea40c98b1e006202cc059015602e42b38ac6818b118400c40b9839a02e2024c049013d02e602c80c5054628f2055c0ab01a202e45428059158a44a448e40b980b202ac05c80d114b223c400a8ab481730344055805901ae239c06c891f0192104c1f780b90bde0f2475140c98156034406b80d911ce0fbc02c80b90bde0324751801902f634cc296909281b302ac06880d711ce0fbc8ce890e81af46fc118912712850346017804700b202ac0208abf0f362462055c0ab01b22e4c02c8abf005e012c02340ab81ae036406d80d100b200bc0558807133902ae02c8335100e2b1489680ab068a2b0c8e48ab481b3035c0688a3b00b227f406c8a4081b7016406b80d101b629040628b9e81b7016406d8ac7018a27f206dc0db07ea03747c98b9481bb016406240db947603668df893c81af034446f802f11a60164478804b123903461a381cd01ae247c37680d101920e748b583e081a30fa406b805911e2034472088cc81af034402c81cd01ae25340e680d101ae25e40e680d101ae08c44bf897b0dda108c1f483b30bbe20744be828f0dbe19ac14d40d780b200bc06b8047237e267206bc05901b6035c06c40db958e46fc5ca40d986ba03648df80030282466c44f40d980b22b0206bc97301ab19e400c40d180b22b145c9891d0462095c5bb9215003103261d9891e80b3034406486d704920162068c3af00b103265cf897f005e275402c8b9b050621d482181bd118a2a1a02cc02f00b203244ea8a4323e62e6a065cbb50031032606580c8819f19f400c40c980b22e7c1518b9880b322c42d78019005e032406789c500b2274a067c0c9019e03445b9915b123503468fc8b54819f03248fc8019019e2d2c02c8b58819f032400c8461233e0d9c48740c9a3f200bc0238919019228ea066c6e10af61c32062c369054608b413d80c5005e41744d040cba4060062062c6dd0dee416479f83f5018a0da4151802f07ea1bcc004833503122e12064d14d0005031635784148183130c00c4097844e1062034c4b10031014e25e8018809f0fd41bb8053084242248ba830301f2179405340498dbe187c697917520520fd468790890846416408d86a30d42160404b401986de00bc0608069003226640278930803301241b7806906a2006402580c1127211dc7208f3106aa0fa414e8824803301a44a48019235646c44fc40c1a3620062034c0191162162c02b8803078a0dbc06289a5009205840608069008d030600c88b10b52030423d40c5818a006440180490552012400c836f1162162c929895122d2118c4a985a912ae11ec90791fe818b0ebc00c40c1803222c42c58057134a464c4d34019803207341b2404f9d02390200cc04f0031012e8aa804a809f03041b7804912be013c141836f01822a848218e4105d20aac53640c192be015c4d980c5018229b2062c04900ae26cc1b7895f12e646ac71f88c5142d030e09b85908183409402440bd869a1dca00dc6250c46115400d4035868200d205dca910506265a018c03102e102e61408910813f45d4844850307ea0cd4210842320ba0ddc07c8207013d02d65c180b508f6)))) (q (q (ReplayFast.packedGroup 6 0x3ce01780330056012400e8333068e038e04c91af01a7041c1fa810a8067079c01940c3a3560752054c0a904cd01c619180d50d710016004815b000a06da01dc02b007601c4069802f0185034e12981f9218a21ea061c3e107d202668c48089810201da038c3e503f60f8418883130e3a094c1208f5d0586106201dc02b2586093442f80d31ef900ae0b9816d017a00ec96283e107ca0c44344802b02f605dc0ac8071143500ee0b980bd02da1b441a7817b013200ec126831280ab00bc0854049811203d407d804901b6462490583e907ea1a5c07191eb02b5012601780d9009203cc0b9896300aa007407e846301861b0a044c1e70066012602480fd01ee258c00e924b01b50126024805b83ce2572024c96301ea04fc00e805b01c6012401780d880b703dc04480730baa016a044c01d01f603f423181a302b61bbc31380890a8625ac2af417188c621f20b6c17102f205ea0aec0f50246494c085415383aa00240a7905c824b03c407b9253008d0206040812882030754798810080e74b4402ac173014205ec05e816502f2054a015c17300550146092804901dd005e09d802f00aa05740848175005e0144008801707fa1b8c928807282c303147c4415d82c205d4017805102be007406290a101aa057202ac02f00a205d42a3831b00aa0fa40ae807f002e0584371870d0b9e01cc0a0811101a21ae406a801c82c301440ba802f02be151c0ae831b02420584068816d0d7105d6008813725aa435c0ba40658012034408e4051a5ce04dc33692eb00a201920d2c0d91b3e035a0cfd285013a14fa0cec0a10ad906460c88ece833300bc03a80ab0c6d01d608e897312c501ce0cc8073023a065c085851b09da4b9c03a4199832e45140854075823a01d4082419781b2002472080d900120c8c03982eb05960fa41f783f50212362408341959f1204120c9c04702523dd48b14019895200620c8c4ab0031063625b8018831312b400c4187894600620c1c52d0031060625c801882ff11fc00c417d8b260062015c5c9005505ee2e5802a82f3136c01541778bd600aa0b9c1cb005505c62ab802a82b3156401540a984e20562035c06b0151056614f815882df14ac08e416d89da0bbc31a801c82d738fc1cd8046809f0fd4027842282d340a40714167823a0a0c4b14163a426006202cc059124d007602c801c8177016405d407380b201ca040c0590101058602c8254802f016400b406780b2019a007c059001d00fe02c803e803f016400f401380b2004a0afc0590745057602c82ce82b701640de415180b20d820a7c05924e9053602c938281bf016406f414b80b20c520a4c05904c9051e02c8b74828b01643d2413f80b20a4209cc059255504d602c91f0826701645a9413180b22e32097c059147104b602c8a80825701645c0412980b2273a093c05914c1049602c8acc8247016456a412180b22ca208fc0591441047602c89ba82370164599411980b22aa208ac0591691044e02c8b3c82230164484410f80b224ba086c059119d042e02c89a2821301644cb410780b2264a082c0591385040602c8a0481ff016451740fd80b225c207dc059131103de02c898281eb01644a740f380b22052078c059175503be02c8a4881db016453940eb80b2251a074c0591529039e02c8a7c81c701644a040e180b223d206ec05911d9036e02c897681b3016449b40d780b2235a067c059122d033602c88e48173016448640b780b22dba02dc15b00b5029e1ed917c814315440154089868e1b4a03fc3ab0806331a037c15b00dd01d622e80188017093416e8d07044e087c005887a803b028403f801d15220224527878700fe029c568807517cd029e49580b9014e2da40a0801d01ad029e495801d1522029c01584e9170d029e4958985014201fc568866d0a3616ac6b284531b3e2d0a050c0a116850076053801d0055029e053892b170e178c4c2807f15a21b8438683e91f2a06cc1f182cb16860f0c2268162814f01fc5688b870dc201d412580db005601fc5688ba523f60fa41e1843080ff01fc5c38be70dc21c3403f8b87014e00ac1f483f5149e2ec48f5824f0379029e03f802b083a0334548401d96860074050cba5170e015e1d48018803b01fc56888c10142015c4f1801d0b7a0eb48e240a1970e2da401789e3003a02466b1801880ff028403f802f13c600740488b691fc603245c34091805e278c03f801d118240a45278b870aa200641a385ab0762443415b8b1d037a0ee41568b12803b0074067407f8796107400e892b117e2e9405b80a707f20fdc5c3802f13c6176437085b322c61824384858b00fe13dc2128d41027203f409b80910376409a053c01d174a3e4c49540a195220074495802f0f36278a00ecb8700ea2b4437080a1014e2a4400e83e907ea44dc527401d8396230438685cf101633fc36883e106222124128801c814f1b8403a8ad107de1c342f385e500ea2b441f785fb0dc2076c45f842308421c2c07c82f9014d02865c3807515a22e9406c905480eb036c4608ba500ea2a440e580a1017a092c0e483130075036e20e803301130044568407580ea293c3c58b8680eb26141e5881313c60cdc821808915a2259403a84208113204c5a189e30762417c09b85fb176214ac04490d72382162c8ff8b868113476404440d9974a10741f4896507ea) (q (ReplayFast.packedGroup 6 0x56c844800f054a14dc0a5814f1c9613b422c86b88013001400e800b01420024013802f00ea003400fc039008d003600e80ab038600fa004c02f0016028400e80090212491c075400980160284004880508a6003200ac01d023a059c821400d800a00d400e86370c7a1aec1f7870d0296012479d800c8013001401a801d00ea02ac31b863d0d760fbc386802b001900160058009004e00bc2d5801d0016001406d80fb12c60364086801f01aa03440558137033213b40ce86bf03c248da002c035003a001400a401f803a03ec4b180d501562082004c02f006a0074004805107de00cc00a801f0219002601a801d01b20194038800880a3007407580ed028e02ac8504035803a004407a8035004e049c0179025021500d6017801101ea042c00e828300160044070811923460b2c9238011001601dc36880a12312178c01a91b71f2901161f7812c807705f48b140398016491c07b4035802201dc07084e9024d00ce037800a803f017c2114005805e00441f4801d000a043c06b83ef12e6022406e91eb1c7d001600e80050506011401d8038800b0fbc00883e901a604248f58004802b002c00f81312312005200fc0110016390403b91890142491c02a40158142016a008c00b002a004414440158066005401a801f02562184097401f806600d400a801f01de0ff48c4401f826a007c0c1886103a900d600a813500a203a4020812d0306007a00ac015029600d400940158066002c0a580a1100a114c028801509da026c8ec40518296014201fc163007e13b2028c013004e00d2015c01d0506059c01581a4806b00bc00e803300b2014401a811d2356047a02cc02f003a011c07791ab01ed00d6017801d0066014401a80d723560332028c16301b500d600e80ab0c6100ce0f3801d005e00cc004814f208603a2019c02f003a00d40948033008d00d606a8035006625cc06d403581460102019c18302c5007e0be8604802b046c089811f0f1603b2009c13102c603c2006c0f70bb2036a005c00b005e04140948545003a047406488848017002c00a808101ed002e034800d002a002c02880130066000c05c8133239242cc0ad8695118a189c07f833506b2002c00a835100a2007c01a8c9f180a0bb2019c00b0131003600680150082039c0058032802b004c00a807f06a2004c00b835b001a02ec07540158026005c0b48013002e005407f833500d20d6200ac013002a005c02880910196046a00ac00b0026005c05c8091019d003619b800d06ae002c009801700b100360058337002a003489680ce802b014405c801502650206005835101fa057c6b980da80bb031c2e9400b8016014400e80d506f5002e013801300ba0f0c008800a80bb009c00e828301d603f407b800d01b5014605b8115005e0024057805101d20cdc00e814f06a90146013810f010204c2024c02f029d004e024805d003a012400980fb021e46e405b404980a203d4024801301c202cc8dc801c80a3029c02880130092026600e912b013221f2053c051002601241a8801d0506057c04880da80a3012400980b901fa011400e404980aa00bc0098196806f03140544013805e014401b804901d60364009825880a303d401bc02700a2015401b812680a3009c02880a7064610841f7813901da0c8c21083ef06a2007405d8170814f014401385e10179014602e802701d2045482f8051014d02f60178108801b1e2c0064033806635cc09640818282465201ac121006a02047d340af88c60072054c0d51641029e05b813110b6464c00e40a3a04a03da034c283003900660518069003230e2051c1911879026605c846302210226066804b01c102060908141022101ce055882680b700bc0794051804e005c09b824d03ee06cc07481230f32017201dd12b06b602dc09b8fc908a621f400e403980720d4407d801d0506410c0748027028a00ec1b591ad00a236ca01dc0fb022a043c051803b0762030a028c3b102a500ee0a5853719a500e607d801d007203a40f380c2807303ec01bd025003900ce06e814101cd00ae01d8046804f00bc019802b004e007401c8135013202241f4854b0b7606cc18983e104521b441a3816501a600dc0284039806600ac0138049003a05cc03983130452064c141803701be21f201bc0890bb2458c304885b0a5600d2013c027258a00dc0e383e9006600bc02d809902e60f94342932b010100de01392c5005600cc017805b007200dc0538073177204d405780891f2a06cc91740a780560542040c09d250a029c448885e804f00cc0138bcb010205cc0b6408180660d1c199802f0092038c00e405b805e016c13d801d02b600ac14680bd036605cc43a80f120fa04c202dc08101524b441a6805a815300cc96280a900b700cc017815b0056012400e80811772057409280f310ea016c0b340f3a48e0022040c02f003a056c30f8081029e052431d40818066056c015801d009238fc145810b023a0c8c0b5405b864638fc1cd403380b600ac0f38033023e04bc0ea852b23fe25745a6405b8056079c0778033803a01248d5805b006500ee0b78008806700ac00e802f1eea04a40a68194805700bc015801d006603cc01d81b3020202641f491eb02b60574083854b0101041e0ae85bb0bc60202080c0f3005e00cc0158049003a02641f480d307be0a0c82e82cb0201) (ReplayFast.packedGroup 5 0x355c68e8dcf0406013408b8025003a3adc21e803d012601ac74f874f0b0a0c2c40c8ecd06d2025a00ec00f004a005c0c78d57033634740d08dcf010e008c00e863f0052344c74f401d801e0094043801d0661009699380228033001400b85231d6e16b47678019030e02146a28eac8047001400090a3000a00841598e73002e06846e7818f1aae080c0cd8d1d022e46c400280f91c0e013476780170b5a0b5c0318e571d6e098c1798187061e3ab476080231a8e109c66980431d3d00860028c39002e16b4767805308d23ab200bc0051ec6005c765927f1d5a0604767401d81ca126a00bcecb1d6e06247674015a3620012008c00f01662d44511804b1379003e00283c5002e005400880c5004a003c019892922b62e12008c0170022060c015801d00410046008801716a200c40e18b26802b00440158033002a00945b5896f16ce01841454031806a0012012c0170056060c0108017003b00140c18034802b001400b800f1162162c00e80151f12245200ac02b03060054010c05d0169005600a8004803b001401988b10b163fc200bc005003a004400180171162162c0488565018a2dea00bc017001e00cc008841d0006050447040138dbe1b8405a400f8496007429b8005086a003c15c801110061bfc00c86c70042009485a8012804b02b422880be801f0014458800f21ae066c0fe400f800a00c400e8537100610d400781db0022107423480ad1172302c01c8025199e37247588385271100960c68024807330ec6048c01047a2efc1038300804b30e476680391b9d008600280210862055c0d383af21c5003e002810301623d140128803003a14dc0074039840e01ea019c005005e04ec0238803010600cc05a805d139900ce002802f002222c42c5803300723e244da4039800a04ec017804703860014017813b008e00d6458858b23fd00ce017801100f20dfa015c8030009009e0bf8586803f060c8ff401d8276001200ac46f1161004e0058c34802347e4002400b8032002c75e400f893202b2006c3450009002e0608eb6801328cc8aa8b7e800b003c005800520aa046a002c00b001a00440028027001201040179043008d00260138009003a0354002802f002a070c0094015802a03b2008c009003a035408a801d0012035400280f10056009c00e80090c6a003c0e1802f00ae13b409680db02520b946d6400b801e0074002800b0256462401780a1003d003e0198011001e009c002811b0226019c01d4033801e009c015c009003a0354002800d01e1003e0078035008a00141f780570081003e01a83ef01d900260178005001204d40aa8035003a01d405580730c7a))) (q (ReplayFast.packedGroup 4 0x72005c0170031000e00580050046000c0068029002600bc2c580110bb2007c8c78a2c802f00a42c58160801b0034002863f0a6e005c00081c30306008404f8a1e802f00bc29b808300010036014858b000a00340018031005e011c00b802c8063291c01b8a44802f000c0a08335002e00dc0258018802f22cc00b804f16fd00b60178047233600a2005c00b005100160028028805701840628826801f003c0cf40058b5e0012014c7050009009600780768047003c0594021801e2a9a00ec00f159d00660078ac8802f003c565400b8b5a0012003c3c90009000600291b1000a428c002800f002e00840c78d570342373c1018ecf001639cc014802b004a00042d7801909363b0475b84f90c8e2f4c01180068017001400e80170b5a0ae461c8ecf0016014c75684411c4500ae00784ef1ce600ac04e8e9e805700a4012800105ea01b400b802b011e023438f81cf1aae063c0c2818b1872347441c8dce8057005c10782051aae062c6e74029802e0b6407c81a11b9d001e012800105ea005c04a808b000e0edc052818f18710096007801d055e30e401282a51d9e002c029802d1d5a3b448a1845b013a3b343838e9e804b00148d882af00c6002a011c58500fa3b3200ec023051e0b1400780191d82381c011826100da005c0c7819b0342) (q (ReplayFast.packedGroup 2 0x240128011170a28d434b818307ea00041e7800f07823a9a008c02b01690026004802480170014001800d0052004c017858b001600440238017174e00dc5d0401782fe05840188ba3114e46d40638697036e050c09e905d00361932008c00b0052162c2ec8027002e414c525400b8052162c005801f02c2) (ReplayFast.packedGroup 0 0x38015000a0034001800b016a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36805 : (runProg 6 (evenMask 217) (s36805,get4 s36805 0) p36805).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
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
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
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
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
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
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h76 h84 h100 h107 h116 h117 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u120 := (R u126 (R u118 (R u117 Z2800 117) 118) 126)
  have u114 := (R u126 (R u118 (R u117 Z2803 117) 118) 126)
  have u102 := (R u126 (R u118 (R u117 Z2806 117) 118) 126)
  have u86 := (R u126 (R u118 (R u117 Z2807 117) 118) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u166 := (R Z3675 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s36805 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4116,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u7 Z707 7),(R Z5437 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1574,(R Z6783 u28 28),Z1574,Z1574⟩,⟨Z2463,Z7506,Z2463,Z2463⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),(R Z4548 u102 102),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z881,(R Z5557 u107 107),Z881,Z881⟩,⟨Z1776,Z6888,Z1776,Z1776⟩,⟨(R Z2691 u20 20),Z7714,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4996 u100 100) u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1146 7),(R Z5680 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1996 7),Z7048,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3120 u122 122) u128 128),Z7808,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z5292 u86 86) u114 114),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1372,(R Z5800 u107 107),Z1372,Z1372⟩,⟨Z2202,Z7301,Z2202,Z2202⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z21 65),Z4316,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z746 71),(R Z5462 u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z6816 u116 116),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2515 57),(R Z7578 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z266,Z4631,Z266,Z266⟩,⟨(R u84 Z947 84),(R Z5596 u100 100),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1820,Z6912,Z1820,Z1820⟩,⟨(R u63 Z2842 63),(R Z7737 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u1 Z405 1),(R Z5036 u114 114),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1196,(R Z5710 u102 102),Z1196,Z1196⟩,⟨Z2035,Z7139,Z2035,Z2035⟩,⟨Z3352,(R Z7835 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z590 76),(R Z5346 u114 114),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1392,(R Z5838 u114 114),Z1392,Z1392⟩,⟨(R Z2264 u12 12),Z7367,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4412 u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z788,(R Z5485 u120 120),Z788,Z788⟩,⟨(R u65 Z1689 65),Z6848,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2617,Z7618,Z2617,Z2617⟩⟩,⟨⟨(R u7 Z312 7),(R Z4688 u114 114),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5626 u114 114),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1836,(R Z6949 u28 28),Z1836,Z1836⟩,⟨(R u57 Z2946 57),(R Z7754 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z459,(R Z5220 u86 86),Z459,Z459⟩,⟨(R u121 Z1268 121),(R (R (R Z5740 u102 102) u114 114) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),Z7185,(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,Z3390⟩,⟨⟨Z621,(R Z5376 u114 114),Z621,Z621⟩,⟨(R u76 Z1436 76),Z6722,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2334,Z7427,Z2334,Z2334⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4486 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u1 Z814 1),Z5519,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1726,(R Z6867 u116 116),Z1726,Z1726⟩,⟨(R Z2661 u116 116),Z7667,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z330 71),Z4959,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1077,(R (R Z5658 u100 100) u102 102),Z1077,Z1077⟩,⟨Z1928,(R Z7007 u116 116),Z1928,Z1928⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7771,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u76 Z482 76),(R (R Z5258 u86 86) u102 102),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5771 u120 120),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7258,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3447⟩,⟨⟨Z657,(R (R Z5405 u114 114) u120 120),Z657,Z657⟩,⟨(R (R Z1496 u94 94) u125 125),Z6755,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2412,Z7465,Z2412,Z2412⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4211 u86 86) u102 102),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z716 7),(R Z5444 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1584,(R Z6796 u28 28),Z1584,Z1584⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z7527 u28 28),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z194,(R Z4567 u114 114),Z194,Z194⟩,⟨(R u84 Z892 84),(R Z5566 u114 114),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1787,Z6892,Z1787,Z1787⟩,⟨(R u118 (R u117 Z2755 117) 118),Z7720,(R u118 (R u117 Z2755 117) 118),(R u118 (R u117 Z2755 117) 118)⟩⟩,⟨⟨(R u71 Z366 71),(R Z5010 u102 102),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1161 71),(R (R Z5687 u100 100) u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2010 71),(R Z7072 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R Z7813 u116 116),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z5310 u86 86) u120 120),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1376,(R (R Z5808 u107 107) u120 120),Z1376,Z1376⟩,⟨(R Z2212 u171 171),Z7326,(R Z2212 u171 171),(R Z2212 u171 171)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4336 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z758,(R Z5467 u114 114),Z758,Z758⟩,⟨Z1638,Z6823,Z1638,Z1638⟩,⟨(R u121 Z2547 121),(R Z7589 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z270,(R Z4650 u114 114),Z270,Z270⟩,⟨Z969,(R Z5606 u102 102),Z969,Z969⟩,⟨Z1824,Z6920,Z1824,Z1824⟩,⟨(R u117 Z2864 117),(R Z7741 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5044 u114 114) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1205 u20 20),(R Z5715 u102 102),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2042,(R Z7150 u116 116),Z2042,Z2042⟩,⟨Z3359,Z7845,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z5354 u100 100) u107 107),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1424,Z5845,Z1424,Z1424⟩,⟨Z2280,(R Z7381 u116 116),Z2280,Z2280⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4447 u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u76 Z795 76),Z5492,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u65 Z1698 65),Z6853,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2630,Z7622,Z2630,Z2630⟩⟩,⟨⟨(R u7 Z317 7),Z4704,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5632 u114 114),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1872,Z6976,Z1872,Z1872⟩,⟨(R u121 Z2956 121),(R Z7758 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z5235 u86 86) u100 100),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u121 Z1276 121),(R (R Z5750 u102 102) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2091 57),(R Z7217 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3417⟩,⟨⟨Z632,(R (R Z5384 u107 107) u114 114),Z632,Z632⟩,⟨(R u84 (R u76 Z1440 76) 84),Z6731,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7445 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4492 u100 100) u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z840 65),(R (R Z5526 u100 100) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),Z6873,(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨Z2665,(R Z7676 u116 116),Z2665,Z2665⟩⟩,⟨⟨Z334,Z4972,Z334,Z334⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5664 u100 100),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z7017,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z3034 57),Z7776,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z486,(R (R Z5266 u86 86) u102 102),Z486,Z486⟩,⟨Z1341,(R Z5777 u114 114),Z1341,Z1341⟩,⟨Z2177,Z7272,Z2177,Z2177⟩,Z3471⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5415 u120 120),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1553,Z6760,Z1553,Z1553⟩,⟨Z2423,Z7474,Z2423,Z2423⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4236 u86 86),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z723 7),(R (R Z5448 u100 100) u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1600,Z6800,Z1600,Z1600⟩,⟨Z2489,Z7540,Z2489,Z2489⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4592 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z935,(R Z5575 u114 114),Z935,Z935⟩,⟨Z1791,Z6896,Z1791,Z1791⟩,⟨(R u117 Z2764 117),(R Z7725 u116 116),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z370 71),(R Z5022 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1169 71),(R (R Z5693 u100 100) u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2018 71),(R Z7097 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3318,(R Z7821 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z582 76),(R Z5321 u114 114),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1384,Z5818,Z1384,Z1384⟩,⟨Z2245,Z7347,Z2245,Z2245⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4347 u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z774,(R Z5473 u107 107),Z774,Z774⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z6839 u28 28),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2563,(R Z7593 u28 28),Z2563,Z2563⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4655,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u84 Z1001 84),(R Z5614 u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1828,Z6926,Z1828,Z1828⟩,⟨Z2888,(R Z7745 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5196 u86 86) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1232 u86 86) u120 120),(R (R Z5720 u102 102) u107 107),(R (R Z1232 u86 86) u120 120),(R (R Z1232 u86 86) u120 120)⟩,⟨Z2053,Z7158,Z2053,Z2053⟩,Z3376⟩,⟨⟨(R u76 Z598 76),(R (R Z5360 u100 100) u120 120),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R (R Z5860 u114 114) u120 120),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R (R Z2289 u100 100) u107 107),Z7389,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4472 u100 100) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z799,Z5501,Z799,Z799⟩,⟨Z1706,Z6858,Z1706,Z1706⟩,⟨Z2651,Z7637,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z321 71),(R Z4940 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1028,(R Z5641 u114 114),Z1028,Z1028⟩,⟨(R Z1894 u53 53),(R Z6995 u28 28),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u121 Z2963 121),(R Z7762 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z472,(R (R (R Z5247 u86 86) u100 100) u102 102),Z472,Z472⟩,⟨Z1288,(R (R Z5758 u107 107) u120 120),Z1288,Z1288⟩,⟨(R u121 Z2115 121),Z7242,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3425⟩,⟨⟨Z646,(R Z5391 u114 114),Z646,Z646⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6742,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2402,(R Z7449 u28 28),Z2402,Z2402⟩,Z3732⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4504 u100 100) u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z849 65),(R (R Z5536 u102 102) u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1763 u102 102) u114 114),Z6878,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨Z2671,(R Z7691 u28 28),Z2671,Z2671⟩⟩,⟨⟨(R u7 Z338 7),Z4983,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1129,(R (R Z5669 u100 100) u120 120),Z1129,Z1129⟩,⟨(R u7 Z1981 7),Z7024,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3069 u107 107) u127 127),Z7782,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R Z514 u12 12),(R Z5275 u86 86),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1359,(R Z5789 u107 107),Z1359,Z1359⟩,⟨(R (R Z2187 u110 110) u122 122),Z7278,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3491⟩,⟨⟨Z683,Z5424,Z683,Z683⟩,⟨Z1558,Z6767,Z1558,Z1558⟩,⟨(R Z2449 u107 107),Z7478,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4267 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z739 71),(R Z5454 u102 102),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1604 u127 127),Z6809,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z7555 u116 116),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4603 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z942 u20 20),(R Z5588 u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6900,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2831,(R Z7733 u28 28),Z2831,Z2831⟩⟩,⟨⟨(R u1 Z392 1),Z5029,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1175 71),(R Z5700 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2023 71),(R Z7128 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3323,(R Z7828 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z586 76),(R Z5340 u100 100),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1388,(R (R Z5825 u114 114) u120 120),Z1388,Z1388⟩,⟨Z2253,(R Z7358 u28 28),Z2253,Z2253⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4372,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z782,(R Z5479 u107 107),Z782,Z782⟩,⟨(R u1 Z1663 1),(R Z6843 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7599,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4675 u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1008 84),(R (R Z5619 u107 107) u114 114),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1832,Z6940,Z1832,Z1832⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z7750 u28 28),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z446,(R (R Z5210 u86 86) u100 100),Z446,Z446⟩,⟨(R u57 Z1244 57),(R Z5730 u102 102),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z7178 u28 28),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,Z3384⟩,⟨⟨Z611,(R (R Z5370 u102 102) u120 120),Z611,Z611⟩,⟨(R u76 Z1432 76),Z6715,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7413 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4478 u100 100) u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u76 Z803 76),Z5513,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1718,Z6863,Z1718,Z1718⟩,⟨Z2657,(R (R Z7650 u28 28) u116 116),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z326 71),(R Z4954 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1049 u53 53),(R (R (R Z5654 u100 100) u102 102) u107 107),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u117 Z1911 117),(R (R Z6999 u28 28) u116 116),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z3020 57),(R (R Z7766 u28 28) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z478 76),(R (R (R Z5252 u86 86) u100 100) u114 114),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5765 u120 120),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u121 Z2128 121),(R Z7253 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3441⟩,⟨⟨Z651,Z5398,Z651,Z651⟩,⟨Z1485,Z6748,Z1485,Z1485⟩,⟨(R u63 Z2407 63),Z7455,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3757⟩⟩,⟨⟨⟨Z141,(R Z4528 u102 102),Z141,Z141⟩,⟨Z859,Z5544,Z859,Z859⟩,⟨Z1768,Z6884,Z1768,Z1768⟩,⟨Z2678,Z7699,Z2678,Z2678⟩⟩,⟨⟨(R u7 Z342 7),(R Z4992 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5674 u100 100) u107 107) u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1990 7),Z7028,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7794 u116 116),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u76 Z522 76),(R Z5285 u86 86),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5794 u107 107),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2194,Z7284,Z2194,Z2194⟩,Z3501⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5431 u100 100),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u63 Z1563 63),Z6772,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7484 u116 116),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,(R Z4076 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4196 u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z710 7),Z5438,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1580,Z6786,Z1580,Z1580⟩,⟨Z2472,Z7516,Z2472,Z2472⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),(R Z4554 u107 107),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z882,(R Z5560 u114 114),Z882,Z882⟩,⟨Z1777,Z6889,Z1777,Z1777⟩,⟨(R u118 (R u117 Z2748 117) 118),(R Z7716 u116 116),(R u118 (R u117 Z2748 117) 118),(R u118 (R u117 Z2748 117) 118)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4999 u100 100) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1148 7),(R (R Z5681 u100 100) u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1997 7),(R Z7058 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3121 u116 116) u122 122),Z7809,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u76 Z575 76),(R Z5296 u86 86),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1373,(R (R Z5802 u107 107) u114 114),Z1373,Z1373⟩,⟨Z2204,(R Z7310 u28 28),Z2204,Z2204⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4322 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z748 71),(R Z5464 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6817,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2521 57),Z7582,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z267,Z4632,Z267,Z267⟩,⟨(R u84 Z950 84),(R Z5598 u102 102),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1821,(R Z6915 u116 116),Z1821,Z1821⟩,⟨(R u63 Z2843 63),(R Z7738 u28 28),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u65 Z415 65),Z5037,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1197,(R (R Z5711 u102 102) u114 114),Z1197,Z1197⟩,⟨Z2036,Z7142,Z2036,Z2036⟩,⟨Z3353,(R Z7838 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z591 76),Z5350,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1421,(R (R Z5840 u114 114) u120 120),Z1421,Z1421⟩,⟨(R Z2266 u12 12),(R Z7375 u116 116),(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4416,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u76 Z790 76),Z5486,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1692 65),Z6849,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2619,Z7619,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z314 7),(R Z4699 u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5627,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1837,Z6953,Z1837,Z1837⟩,⟨(R u57 Z2947 57),(R Z7755 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z460,(R Z5227 u86 86),Z460,Z460⟩,⟨(R u121 Z1270 121),(R (R Z5741 u102 102) u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2083,Z7195,Z2083,Z2083⟩,Z3412⟩,⟨⟨Z623,Z5380,Z623,Z623⟩,⟨(R u84 (R u76 Z1437 76) 84),Z6724,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2336,Z7428,Z2336,Z2336⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4488 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u1 Z817 1),(R Z5522 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1729,Z6869,Z1729,Z1729⟩,⟨(R Z2662 u116 116),Z7673,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4960 u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1079,(R (R (R Z5660 u100 100) u102 102) u120 120),Z1079,Z1079⟩,⟨Z1931,Z7010,Z1931,Z1931⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7772,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z483,(R (R (R Z5259 u86 86) u102 102) u107 107),Z483,Z483⟩,⟨(R Z1338 u122 122),Z5772,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7259,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3449⟩,⟨⟨Z663,(R Z5406 u114 114),Z663,Z663⟩,⟨(R (R Z1497 u94 94) u125 125),Z6756,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u63 Z2413 63),(R Z7466 u116 116),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4215 u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u7 Z719 7),(R (R Z5445 u100 100) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1585,Z6797,Z1585,Z1585⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R Z7529 u28 28) u116 116),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4568 u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z904 84),Z5567,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1788,Z6893,Z1788,Z1788⟩,⟨(R u117 Z2757 117),(R Z7721 u116 116),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z367 71),(R Z5015 u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1163 71),(R Z5688 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2012 71),Z7073,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R Z7815 u116 116),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u76 Z579 76),(R Z5315 u100 100),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1377,(R Z5809 u107 107),Z1377,Z1377⟩,⟨Z2242,Z7337,Z2242,Z2242⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4340,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z768,Z5468,Z768,Z768⟩,⟨Z1640,Z6826,Z1640,Z1640⟩,⟨(R u121 Z2548 121),(R Z7590 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z271,(R Z4651 u114 114),Z271,Z271⟩,⟨(R u84 Z997 84),(R Z5608 u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1825,(R Z6922 u28 28),Z1825,Z1825⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7742 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z424 65),(R Z5045 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1207 u20 20),(R (R Z5717 u102 102) u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2044,Z7152,Z2044,Z2044⟩,⟨Z3372,(R Z7849 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u76 Z595 76),(R Z5356 u100 100),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u84 Z1425 84),(R Z5850 u120 120),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u76 Z2281 76),Z7383,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4448 u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u76 Z796 76),(R Z5494 u114 114),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u65 Z1700 65),Z6855,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2632,Z7624,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z318 71),(R Z4724 u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1023,(R Z5635 u120 120),Z1023,Z1023⟩,⟨Z1873,Z6983,Z1873,Z1873⟩,⟨(R u121 Z2957 121),(R Z7759 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z467 76),(R Z5237 u86 86),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1277 121),(R Z5753 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2095 57),Z7221,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3420⟩,⟨⟨Z635,(R Z5385 u107 107),Z635,Z635⟩,⟨Z1447,Z6735,Z1447,Z1447⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7446 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3725⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4494 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z843 65),(R (R Z5529 u100 100) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6874,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2667,Z7677,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z335 7),(R Z4973 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5665 u100 100),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z7020 u116 116),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z3046 121),Z7777,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z491,(R (R Z5268 u86 86) u107 107),Z491,Z491⟩,⟨Z1353,(R Z5780 u120 120),Z1353,Z1353⟩,⟨(R (R Z2183 u110 110) u122 122),Z7273,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3472⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5419 u100 100),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1554,Z6761,Z1554,Z1554⟩,⟨Z2429,Z7475,Z2429,Z2429⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4243 u86 86) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z725 7),(R Z5449 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1601 u127 127),Z6803,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2498,Z7546,Z2498,Z2498⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4594 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z938 u20 20),Z5579,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1803,Z6897,Z1803,Z1803⟩,⟨(R (R u117 Z2771 117) u125 125),Z7727,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z386,(R (R Z5023 u107 107) u114 114),Z386,Z386⟩,⟨(R u71 Z1171 71),(R (R (R Z5695 u100 100) u114 114) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2019 71),Z7101,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3319,Z7823,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z583 76),Z5325,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1385,(R Z5820 u120 120),Z1385,Z1385⟩,⟨Z2247,(R Z7354 u28 28),Z2247,Z2247⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4350,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z779 u12 12),(R Z5474 u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1657 u128 128),(R Z6840 u28 28),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2570,(R Z7594 u28 28),Z2570,Z2570⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4661 u120 120),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u84 Z1002 84),Z5615,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1829,(R Z6936 u28 28),Z1829,Z1829⟩,⟨Z2897,(R (R Z7746 u28 28) u116 116),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z431 65),(R Z5200 u86 86),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1235,(R (R Z5723 u102 102) u107 107),Z1235,Z1235⟩,⟨Z2055,Z7159,Z2055,Z2055⟩,Z3378⟩,⟨⟨Z599,(R Z5361 u100 100),Z599,Z599⟩,⟨(R u84 Z1429 84),(R Z5866 u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2295,(R Z7401 u28 28),Z2295,Z2295⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4473 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z800,(R Z5506 u120 120),Z800,Z800⟩,⟨Z1712,Z6859,Z1712,Z1712⟩,⟨Z2652,(R Z7645 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z322 71),Z4944,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1044,Z5645,Z1044,Z1044⟩,⟨(R Z1895 u53 53),(R Z6996 u28 28),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7763 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z473,(R (R Z5248 u86 86) u100 100),Z473,Z473⟩,⟨Z1296,(R Z5759 u107 107),Z1296,Z1296⟩,⟨(R u121 Z2117 121),(R Z7249 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3427⟩,⟨⟨Z647,(R Z5394 u120 120),Z647,Z647⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6743,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2403,(R (R Z7451 u28 28) u116 116),Z2403,Z2403⟩,Z3752⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4506 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z851 65),(R Z5540 u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1764 u100 100) u102 102) u114 114),(R Z6879 u116 116),(R (R (R Z1764 u100 100) u102 102) u114 114),(R (R (R Z1764 u100 100) u102 102) u114 114)⟩,⟨Z2672,(R Z7692 u28 28),Z2672,Z2672⟩⟩,⟨⟨(R u7 Z339 7),Z4984,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1132 7),(R Z5670 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1984 7),(R Z7025 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3071,(R Z7785 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z5278 u86 86) u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1360,(R (R Z5790 u107 107) u114 114),Z1360,Z1360⟩,⟨(R (R Z2188 u110 110) u122 122),Z7280,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3495⟩,⟨⟨Z689,(R Z5425 u114 114),Z689,Z689⟩,⟨Z1559,Z6768,Z1559,Z1559⟩,⟨(R (R Z2450 u107 107) u127 127),Z7480,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4271 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z740 71),(R (R Z5455 u102 102) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1605 u127 127),Z6810,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2505 u128 128),Z7557,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨Z247,(R Z4604 u107 107),Z247,Z247⟩,⟨Z943,(R (R Z5589 u100 100) u107 107),Z943,Z943⟩,⟨(R (R Z1816 u100 100) u107 107),Z6901,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2832,(R Z7734 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u1 Z396 1),(R Z5030 u114 114),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1182,(R (R Z5705 u100 100) u120 120),Z1182,Z1182⟩,⟨Z2030,(R Z7131 u28 28),Z2030,Z2030⟩,⟨Z3325,(R Z7830 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u76 Z587 76),Z5342,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1389,(R Z5826 u114 114),Z1389,Z1389⟩,⟨Z2254,(R Z7359 u28 28),Z2254,Z2254⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4376 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z783 u12 12),Z5481,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u1 Z1666 1),(R Z6845 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7612,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4683 u114 114) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1010 84),(R (R Z5622 u107 107) u120 120),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1833,Z6941,Z1833,Z1833⟩,⟨(R u57 Z2939 57),(R Z7751 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z447,(R (R Z5213 u86 86) u107 107),Z447,Z447⟩,⟨(R u57 Z1245 57),(R (R Z5732 u102 102) u114 114),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),Z7179,(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,Z3385⟩,⟨⟨Z615,(R Z5371 u102 102),Z615,Z615⟩,⟨Z1433,Z6718,Z1433,Z1433⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7416,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4479 u100 100) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z804,Z5514,Z804,Z804⟩,⟨Z1720,Z6864,Z1720,Z1720⟩,⟨Z2658,Z7654,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z327 71),Z4956,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u117 Z1064 117),(R (R Z5655 u100 100) u102 102),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1914 117),Z7001,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z3021 57),(R (R Z7768 u28 28) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z5253 u86 86) u100 100),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5766,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2136,(R Z7254 u28 28),Z2136,Z2136⟩,Z3443⟩,⟨⟨Z652,(R Z5400 u120 120),Z652,Z652⟩,⟨Z1487,Z6751,Z1487,Z1487⟩,⟨Z2408,Z7461,Z2408,Z2408⟩,Z3795⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4531 u102 102) u114 114),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z864,(R Z5545 u114 114),Z864,Z864⟩,⟨Z1770,Z6885,Z1770,Z1770⟩,⟨Z2680,(R Z7703 u116 116),Z2680,Z2680⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4993 u100 100) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1141 7),(R (R Z5675 u100 100) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1992 7),(R Z7029 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z7798,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z5286 u86 86) u114 114),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1368,(R (R Z5796 u107 107) u114 114),Z1368,Z1368⟩,⟨Z2196,(R Z7297 u28 28),Z2196,Z2196⟩,Z3503⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5433,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1565,Z6773,Z1565,Z1565⟩,⟨Z2454,(R Z7491 u28 28),Z2454,Z2454⟩,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4203 u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z713 7),Z5441,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1581,Z6787,Z1581,Z1581⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z7525 u28 28),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),(R Z4556 u107 107),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R Z885 u20 20),(R Z5563 u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1779,Z6890,Z1779,Z1779⟩,⟨(R u118 (R u117 Z2749 117) 118),Z7718,(R u118 (R u117 Z2749 117) 118),(R u118 (R u117 Z2749 117) 118)⟩⟩,⟨⟨(R u71 Z364 71),(R Z5000 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1149 7),(R (R Z5684 u100 100) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1998 u167 167),Z7059,(R Z1998 u167 167),(R Z1998 u167 167)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z7810 u116 116),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z5301 u86 86) u114 114),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1374,(R (R (R Z5804 u107 107) u114 114) u120 120),Z1374,Z1374⟩,⟨Z2207,Z7314,Z2207,Z2207⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4328 u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z749 71),Z5465,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6821,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2522 57),Z7587,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z268,Z4644,Z268,Z268⟩,⟨(R u84 Z952 84),(R (R Z5602 u102 102) u114 114),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1822,Z6916,Z1822,Z1822⟩,⟨(R Z2848 u53 53),(R (R Z7739 u28 28) u116 116),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z5039 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1202,(R Z5712 u102 102),Z1202,Z1202⟩,⟨Z2038,Z7145,Z2038,Z2038⟩,⟨Z3355,Z7843,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z5352 u100 100) u102 102),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u84 Z1422 84),(R Z5841 u114 114),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2267 u12 12),Z7377,(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4422 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u76 Z791 76),(R Z5488 u114 114),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u65 Z1694 65),Z6850,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2620,Z7620,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z315 7),(R Z4700 u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5629 u120 120),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1838,(R Z6961 u28 28),Z1838,Z1838⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7756 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z5229 u86 86) u114 114),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1271 121),(R (R Z5744 u102 102) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2086 57),Z7196,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3413⟩,⟨⟨Z625,(R Z5382 u107 107),Z625,Z625⟩,⟨(R u84 Z1438 84),Z6725,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7437,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4490 u100 100) u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u1 Z823 1),(R (R Z5523 u100 100) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1734,Z6871,Z1734,Z1734⟩,⟨(R Z2663 u116 116),Z7674,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4964,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1082,(R (R Z5661 u100 100) u102 102),Z1082,Z1082⟩,⟨Z1937,(R Z7014 u116 116),Z1937,Z1937⟩,⟨(R u57 Z3032 57),Z7773,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z484,(R (R Z5261 u86 86) u102 102),Z484,Z484⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5774 u114 114),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7262,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3469⟩,⟨⟨(R (R Z673 u30 30) u142 142),(R Z5409 u120 120),(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6757,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u63 Z2418 63),Z7468,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4220 u86 86) u107 107),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u7 Z720 7),(R Z5446 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1590,Z6798,Z1590,Z1590⟩,⟨Z2485,Z7533,Z2485,Z2485⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4571,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z915 u86 86) u114 114),(R Z5569 u120 120),(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,⟨Z1789,Z6894,Z1789,Z1789⟩,⟨(R u117 Z2758 117),Z7722,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z368 71),Z5019,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1165 71),(R (R Z5690 u100 100) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2013 71),Z7076,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),Z7818,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u76 Z580 76),Z5319,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1378,(R (R Z5814 u107 107) u120 120),Z1378,Z1378⟩,⟨Z2243,(R Z7343 u28 28),Z2243,Z2243⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4344,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z772,(R Z5470 u120 120),Z772,Z772⟩,⟨Z1649,Z6832,Z1649,Z1649⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7591 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4652 u114 114),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u84 Z998 84),Z5610,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1826,Z6923,Z1826,Z1826⟩,⟨Z2884,(R Z7743 u28 28),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z427 65),Z5049,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1213 84),(R (R Z5718 u102 102) u107 107),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2047,Z7153,Z2047,Z2047⟩,⟨Z3373,(R Z7851 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z5357 u100 100) u114 114),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u76 Z1426 76),(R (R Z5854 u114 114) u120 120),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u76 Z2284 76),Z7384,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4460 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u76 Z797 76),(R (R Z5496 u114 114) u120 120),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u65 Z1701 65),Z6856,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2634 u179 179),Z7627,(R Z2634 u179 179),(R Z2634 u179 179)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4929 u86 86),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1024,Z5636,Z1024,Z1024⟩,⟨Z1876,Z6986,Z1876,Z1876⟩,⟨(R u121 Z2961 121),(R Z7760 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z469 76),(R Z5239 u86 86),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1279 121),(R Z5754 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2099 57),Z7232,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3422⟩,⟨⟨Z641,(R (R Z5387 u107 107) u120 120),Z641,Z641⟩,⟨Z1461,Z6740,Z1461,Z1461⟩,⟨(R Z2347 u125 125),(R Z7447 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3727⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4495 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z845 65),(R Z5530 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),Z6875,(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨Z2668,Z7678,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z336 7),Z4977,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z5666 u100 100) u114 114),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z7022,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z3048 121),Z7778,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z493,(R Z5270 u86 86),Z493,Z493⟩,⟨Z1355,Z5781,Z1355,Z1355⟩,⟨(R (R Z2185 u110 110) u122 122),Z7274,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3475⟩,⟨⟨Z679,Z5421,Z679,Z679⟩,⟨Z1555,(R Z6762 u116 116),Z1555,Z1555⟩,⟨Z2431,Z7476,Z2431,Z2431⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4248 u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z733 71),(R (R Z5451 u100 100) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1602 u127 127),Z6806,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R (R Z2501 u110 110) u128 128),Z7553,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4596 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z940 u20 20),(R Z5584 u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6898,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2825,(R Z7728 u116 116),Z2825,Z2825⟩⟩,⟨⟨Z387,(R (R Z5026 u107 107) u120 120),Z387,Z387⟩,⟨(R u71 Z1172 71),(R (R Z5696 u100 100) u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2021 71),Z7112,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3321,(R Z7825 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u76 Z584 76),Z5333,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1386,Z5821,Z1386,Z1386⟩,⟨Z2248,(R Z7355 u28 28),Z2248,Z2248⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4352,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z780 u12 12),(R (R Z5475 u107 107) u114 114),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z6841 u28 28),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2576,(R (R Z7595 u28 28) u116 116),Z2576,Z2576⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4666,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u84 Z1004 84),(R Z5617 u107 107),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1830,Z6937,Z1830,Z1830⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z7748 u28 28),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z436,(R Z5201 u86 86),Z436,Z436⟩,⟨(R u57 Z1239 57),(R Z5725 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2056,(R Z7161 u116 116),Z2056,Z2056⟩,Z3380⟩,⟨⟨Z602,(R Z5363 u102 102),Z602,Z602⟩,⟨(R u76 Z1430 76),Z6713,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2308,Z7404,Z2308,Z2308⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4474 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u76 Z801 76),(R Z5509 u100 100),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1713,Z6860,Z1713,Z1713⟩,⟨Z2655,(R Z7646 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z324 71),(R Z4946 u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1046 u53 53),(R Z5650 u120 120),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1897 u53 53),(R Z6997 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z3018,(R (R Z7764 u28 28) u116 116),Z3018,Z3018⟩⟩,⟨⟨Z476,(R (R (R Z5249 u86 86) u100 100) u107 107),Z476,Z476⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5762 u114 114),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2119 121),(R Z7251 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3428⟩,⟨⟨Z649,Z5395,Z649,Z649⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6745,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u63 Z2404 63),(R Z7452 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3753⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4507 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z854 65),(R Z5542 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1765,(R Z6881 u116 116),Z1765,Z1765⟩,⟨Z2674,(R (R Z7695 u28 28) u116 116),Z2674,Z2674⟩⟩,⟨⟨(R u7 Z340 7),Z4989,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1135 7),(R (R Z5672 u100 100) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1986 7),Z7026,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z7787,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z5280 u86 86) u107 107),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1361,(R Z5791 u107 107),Z1361,Z1361⟩,⟨Z2191,(R Z7281 u116 116),Z2191,Z2191⟩,Z3498⟩,⟨⟨(R Z700 u110 110),Z5426,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u63 Z1560 63),Z6770,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2451 u127 127),(R Z7481 u116 116),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4303 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z742 71),(R (R Z5458 u102 102) u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1606,Z6811,Z1606,Z1606⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z7568 u28 28),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩⟩,⟨⟨Z261,(R Z4616 u107 107),Z261,Z261⟩,⟨(R u84 Z944 84),(R (R Z5592 u100 100) u114 114),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1817 u107 107),Z6910,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u63 Z2833 63),(R Z7735 u28 28),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u1 Z398 1),(R Z5033 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1184,(R (R Z5708 u102 102) u107 107),Z1184,Z1184⟩,⟨Z2032,(R Z7132 u28 28),Z2032,Z2032⟩,⟨Z3326,Z7833,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z588 76),Z5344,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1390,Z5830,Z1390,Z1390⟩,⟨Z2256,Z7362,Z2256,Z2256⟩,Z3632⟩⟩,⟨⟨⟨Z35,(R Z4400 u114 114),Z35,Z35⟩,⟨(R Z784 u12 12),(R Z5482 u114 114),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u1 Z1672 1),(R (R Z6846 u28 28) u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z7614,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4684 u114 114) u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1013 84),(R Z5623 u107 107),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1834,(R Z6944 u116 116),Z1834,Z1834⟩,⟨(R u57 Z2940 57),(R (R Z7752 u28 28) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z450,(R Z5214 u86 86),Z450,Z450⟩,⟨(R u57 Z1248 57),(R Z5736 u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2080 u102 102) u120 120),Z7182,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,Z3386⟩,⟨⟨Z618,(R Z5373 u107 107),Z618,Z618⟩,⟨(R u84 (R u76 Z1434 76) 84),Z6719,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7417,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4480 u100 100) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z808,(R Z5515 u114 114),Z808,Z808⟩,⟨Z1723,Z6865,Z1723,Z1723⟩,⟨Z2659,(R Z7658 u116 116),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z328 71),(R Z4957 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u117 Z1067 117),(R (R Z5656 u100 100) u102 102),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1919 u102 102),Z7003,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z3022 57),Z7769,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z480 76),(R (R (R Z5255 u86 86) u100 100) u120 120),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1322,(R Z5768 u114 114),Z1322,Z1322⟩,⟨Z2151,(R (R Z7255 u28 28) u116 116),Z2151,Z2151⟩,Z3445⟩,⟨⟨Z653,Z5401,Z653,Z653⟩,⟨Z1490,Z6752,Z1490,Z1490⟩,⟨(R u63 Z2409 63),Z7462,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3799⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4535 u102 102),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z869,Z5549,Z869,Z869⟩,⟨Z1771,Z6886,Z1771,Z1771⟩,⟨Z2683,Z7706,Z2683,Z2683⟩⟩,⟨⟨(R u7 Z344 7),(R Z4994 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5677 u100 100) u107 107) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1993 7),(R Z7032 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z7799,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z545 u107 107),(R Z5287 u86 86),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1369,(R Z5797 u107 107),Z1369,Z1369⟩,⟨Z2197,Z7298,Z2197,Z2197⟩,Z3505⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5435,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u63 Z1566 63),Z6776,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2459,Z7495,Z2459,Z2459⟩,(R Z4088 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4208 u86 86) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z714 7),(R (R Z5443 u100 100) u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1582,Z6790,Z1582,Z1582⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z7526 u28 28),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z4564,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R Z887 u20 20),Z5564,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1782,(R Z6891 u28 28),Z1782,Z1782⟩,⟨(R u118 (R u117 Z2751 117) 118),Z7719,(R u118 (R u117 Z2751 117) 118),(R u118 (R u117 Z2751 117) 118)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z5006 u102 102) u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1158 71),(R Z5685 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2007 71),Z7062,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u63 Z3231 63),Z7812,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u76 Z577 76),(R Z5305 u86 86),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1375,(R (R Z5805 u107 107) u114 114),Z1375,Z1375⟩,⟨(R Z2210 u171 171),(R Z7322 u28 28),(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4332,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u71 Z751 71),Z5466,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1637,Z6822,Z1637,Z1637⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7588 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z269,(R Z4649 u114 114),Z269,Z269⟩,⟨Z958,(R (R Z5605 u102 102) u120 120),Z958,Z958⟩,⟨Z1823,Z6919,Z1823,Z1823⟩,⟨(R u117 Z2863 117),(R Z7740 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u65 Z421 65),Z5040,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1203 u20 20),(R (R Z5714 u102 102) u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2041,Z7146,Z2041,Z2041⟩,⟨Z3357,(R Z7844 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u76 Z593 76),(R Z5353 u100 100),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u76 Z1423 76),(R Z5844 u120 120),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R Z2268 u12 12),Z7378,(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4423 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z794,(R Z5491 u120 120),Z794,Z794⟩,⟨(R u65 Z1695 65),Z6851,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2623,(R Z7621 u116 116),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z316 7),Z4703,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5630,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1871,Z6965,Z1871,Z1871⟩,⟨(R u121 Z2955 121),(R (R Z7757 u28 28) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z462 u12 12),(R Z5233 u86 86),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1274 121),(R Z5745 u102 102),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2089 57),Z7209,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3415⟩,⟨⟨Z631,(R Z5383 u107 107),Z631,Z631⟩,⟨(R u76 Z1439 76),Z6728,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7438,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3694⟩⟩,⟨⟨⟨Z88,(R (R Z4491 u100 100) u114 114),Z88,Z88⟩,⟨(R u1 Z830 1),(R Z5525 u100 100),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1735,(R Z6872 u116 116),Z1735,Z1735⟩,⟨(R Z2664 u116 116),Z7675,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z333 71),Z4971,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1088,(R (R Z5663 u100 100) u107 107),Z1088,Z1088⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z7016,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z3033 57),(R Z7774 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z485,(R (R Z5263 u86 86) u102 102),Z485,Z485⟩,⟨(R (R Z1340 u94 94) u122 122),(R (R Z5776 u114 114) u120 120),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2164,Z7266,Z2164,Z2164⟩,Z3470⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5410,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R Z1499 u125 125),Z6758,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u63 Z2420 63),(R Z7472 u116 116),(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4227 u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z722 7),(R Z5447 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1591,Z6799,Z1591,Z1591⟩,⟨Z2487,Z7536,Z2487,Z2487⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4584,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z917,Z5570,Z917,Z917⟩,⟨Z1790,Z6895,Z1790,Z1790⟩,⟨(R u117 Z2761 117),Z7723,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z369 71),(R Z5021 u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1167 71),(R Z5691 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2016 71),Z7089,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3317,Z7819,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z581 76),Z5320,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1379,(R Z5817 u114 114),Z1379,Z1379⟩,⟨Z2244,Z7344,Z2244,Z2244⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4345 u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z773,Z5471,Z773,Z773⟩,⟨(R (R Z1654 u94 94) u128 128),Z6833,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7592 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z295 u102 102),Z4654,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u84 Z999 84),(R Z5611 u114 114),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1827,Z6925,Z1827,Z1827⟩,⟨Z2885,(R Z7744 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z428 65),(R Z5054 u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1225 84),(R (R (R Z5719 u102 102) u107 107) u114 114),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2052,(R Z7156 u116 116),Z2052,Z2052⟩,Z3375⟩,⟨⟨(R u76 Z597 76),(R Z5358 u100 100),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1427,(R Z5855 u114 114),Z1427,Z1427⟩,⟨(R u76 Z2287 76),(R Z7386 u116 116),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4464,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z798,(R Z5497 u114 114),Z798,Z798⟩,⟨(R u65 Z1703 65),Z6857,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2635 u179 179),Z7634,(R Z2635 u179 179),(R Z2635 u179 179)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4935 u86 86),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1025,(R (R Z5640 u114 114) u120 120),Z1025,Z1025⟩,⟨Z1893,(R Z6993 u28 28),Z1893,Z1893⟩,⟨(R u121 Z2962 121),(R (R Z7761 u28 28) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z470 76),(R Z5245 u86 86),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1280 121),(R (R Z5755 u107 107) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2100 57),Z7239,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3424⟩,⟨⟨Z644,(R Z5388 u107 107),Z644,Z644⟩,⟨Z1464,Z6741,Z1464,Z1464⟩,⟨Z2401,(R Z7448 u28 28),Z2401,Z2401⟩,Z3729⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4502 u100 100) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z847 65),(R Z5532 u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z6876 u116 116),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2669,(R Z7680 u116 116),Z2669,Z2669⟩⟩,⟨⟨(R u7 Z337 7),(R Z4979 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5667 u100 100),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1977,Z7023,Z1977,Z1977⟩,⟨(R u121 Z3059 121),(R Z7780 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z512,(R (R Z5274 u86 86) u120 120),Z512,Z512⟩,⟨Z1358,(R Z5786 u120 120),Z1358,Z1358⟩,⟨(R Z2186 u122 122),(R Z7276 u116 116),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3489⟩,⟨⟨Z680,Z5423,Z680,Z680⟩,⟨(R u63 Z1557 63),Z6766,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z7477 u116 116),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4266 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z736 71),(R Z5452 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1603 u127 127),(R Z6808 u28 28),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R Z2503 u110 110) u128 128),Z7554,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4602 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z941 u20 20),(R (R Z5587 u100 100) u102 102),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1814 u100 100),(R Z6899 u116 116),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2830 63),Z7729,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u1 Z389 1),(R Z5027 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1174 71),(R (R Z5699 u100 100) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2022 71),Z7122,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3322,Z7827,Z3322,Z3322⟩⟩,⟨⟨(R u76 Z585 76),Z5338,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1387,(R Z5823 u114 114),Z1387,Z1387⟩,⟨Z2250,(R Z7356 u28 28),Z2250,Z2250⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4364,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z781 u12 12),(R Z5476 u107 107),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1659,(R Z6842 u28 28),Z1659,Z1659⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7596 u28 28),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z302 7),Z4668,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z1007 84),(R Z5618 u107 107),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1831,Z6939,Z1831,Z1831⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7749 u28 28),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z440,(R Z5206 u86 86),Z440,Z440⟩,⟨(R u57 Z1242 57),(R (R Z5726 u102 102) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),(R Z7165 u116 116),(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,Z3382⟩,⟨⟨Z609,(R (R Z5367 u102 102) u114 114),Z609,Z609⟩,⟨(R u84 Z1431 84),Z6714,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2310,Z7405,Z2310,Z2310⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4475 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u76 Z802 76),Z5511,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1717,(R Z6861 u116 116),Z1717,Z1717⟩,⟨Z2656,(R Z7647 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z325 71),Z4950,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1047 u53 53),(R (R Z5653 u100 100) u102 102),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u117 Z1909 117),(R Z6998 u28 28),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7765 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z5251 u86 86) u100 100),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5763,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2126 121),(R Z7252 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3430⟩,⟨⟨Z650,(R Z5397 u114 114),Z650,Z650⟩,⟨Z1484,(R Z6746 u116 116),Z1484,Z1484⟩,⟨Z2406,Z7454,Z2406,Z2406⟩,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4508 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z856 65),Z5543,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1766,(R Z6883 u116 116),Z1766,Z1766⟩,⟨Z2677,Z7698,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4991 u100 100) u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1137 7),(R (R Z5673 u100 100) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1987 7),Z7027,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7789 u116 116),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z519,(R (R Z5283 u86 86) u107 107),Z519,Z519⟩,⟨(R (R Z1363 u28 28) u155 155),(R (R Z5793 u107 107) u120 120),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2193,Z7282,Z2193,Z2193⟩,Z3500⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5429,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u63 Z1562 63),Z6771,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R (R Z2452 u107 107) u127 127),Z7482,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,(R Z4074 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4308,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z745 71),(R (R Z5461 u102 102) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1614,Z6812,Z1614,Z1614⟩,⟨(R u57 Z2509 57),Z7572,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z263,Z4624,Z263,Z263⟩,⟨(R u84 Z945 84),(R (R Z5595 u100 100) u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1819,Z6911,Z1819,Z1819⟩,⟨(R u63 Z2834 63),(R Z7736 u28 28),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u1 Z401 1),Z5034,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1191,(R Z5709 u102 102),Z1191,Z1191⟩,⟨Z2033,Z7137,Z2033,Z2033⟩,⟨Z3351,Z7834,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z589 76),Z5345,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1391,(R Z5835 u120 120),Z1391,Z1391⟩,⟨Z2259,Z7364,Z2259,Z2259⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4404,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u76 Z785 76),Z5483,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1680 u161 161),(R Z6847 u28 28),(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨Z2613,(R Z7616 u116 116),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z308 7),(R Z4685 u114 114),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z1017 84),Z5625,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1835,Z6945,Z1835,Z1835⟩,⟨(R u57 Z2945 57),(R Z7753 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z458,(R (R Z5216 u86 86) u114 114),Z458,Z458⟩,⟨(R u121 Z1265 121),(R (R Z5738 u102 102) u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2081 u100 100) u120 120),Z7183,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,Z3388⟩,⟨⟨Z620,Z5375,Z620,Z620⟩,⟨(R u84 Z1435 84),(R Z6721 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2332,Z7418,Z2332,Z2332⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4484 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z811,Z5516,Z811,Z811⟩,⟨Z1724,Z6866,Z1724,Z1724⟩,⟨(R Z2660 u116 116),Z7661,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z329 71),Z4958,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1070 u86 86),(R (R (R Z5657 u100 100) u102 102) u114 114),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1925,Z7006,Z1925,Z1925⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7770,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z5256 u86 86) u100 100),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1336 u94 94) u122 122),Z5769,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z7256 u28 28),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3446⟩,⟨⟨Z654,(R Z5403 u114 114),Z654,Z654⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z6754 u28 28),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u63 Z2411 63),Z7464,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3818⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4536 u102 102),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z873,(R Z5552 u107 107),Z873,Z873⟩,⟨Z1773,Z6887,Z1773,Z1773⟩,⟨(R Z2689 u20 20),Z7712,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4995 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1145 7),(R (R Z5678 u100 100) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1995 7),Z7047,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z7801 u116 116),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u76 Z573 76),(R Z5290 u86 86),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1370,(R (R Z5799 u107 107) u120 120),Z1370,Z1370⟩,⟨Z2198,Z7300,Z2198,Z2198⟩,Z3506⟩,⟨⟨Z705,Z5436,Z705,Z705⟩,⟨(R u63 Z1569 63),(R Z6777 u116 116),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2461,(R Z7502 u28 28),Z2461,Z2461⟩,(R Z4100 u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36805 ok36805)
