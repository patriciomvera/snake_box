import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s29761 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539321) (lf 57349) (lf 57349)) (node (lf 2885984291) (lf 126455380754476) (lf 2885984291) (lf 2885984291)) (node (lf 97926090784102505085681668) (lf 6125012663782550487052) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15772475619)) (node (node (lf 81000833945388945089052676) (lf 1035927978913873974) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15772000427) (lf 136352327729216) (lf 15772000427) (lf 15772000427)) (node (lf 8634058123378647646346) (lf 855785094336987158) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 131407411994831)) (node (node (lf 14161240211) (lf 16644137080) (lf 14161240211) (lf 14161240211)) (node (lf 1482931) (lf 14362329174) (lf 1482931) (lf 1482931)) (node (lf 14295916739) (lf 936849888703545382) (lf 14295916739) (lf 14295916739)) (lf 3227913)) (node (node (lf 1269787) (lf 128653061865496) (lf 1269787) (lf 1269787)) (node (lf 12819259563) (lf 90164651393032) (lf 12819259563) (lf 12819259563)) (lf 121510733373595) (lf 3522871))) (node (node (node (lf 1597573) (lf 864774700399067160) (lf 1597573) (lf 1597573)) (node (lf 12148056227) (lf 116560312827956) (lf 12148056227) (lf 12148056227)) (node (lf 13758931077) (lf 909828289194442764) (lf 13758931077) (lf 13758931077)) (lf 61029808136231)) (node (node (lf 385055) (lf 1008916276754251848) (lf 385055) (lf 385055)) (node (lf 103915460059277) (lf 8634085142770878251080) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510062301325) (lf 720660607472500762) (lf 121510062301325) (lf 121510062301325)) (lf 1728691)) (node (node (lf 117110136316053) (lf 94568200896536) (lf 117110136316053) (lf 117110136316053)) (node (lf 828761849185206420) (lf 1117019159881777254) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 117112082825364) (lf 1071957878195994672) (lf 117112082825364) (lf 117112082825364)) (lf 3227925)) (node (node (lf 1279039888305586188) (lf 1008918473160097820) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 69823350956087) (lf 1071953475719790600) (lf 69823350956087) (lf 69823350956087)) (lf 1008927827197329612) (lf 3260743))) (node (node (node (lf 4630683653) (lf 136348502523932) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 7822338321638029361206) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874311) (lf 693635711173345300) (lf 57729796874311) (lf 57729796874311)) (lf 15638257865)) (node (node (lf 1695919) (lf 1008922873824018516) (lf 1695919) (lf 1695919)) (node (lf 7449468971) (lf 117661435084876) (lf 7449468971) (lf 7449468971)) (node (lf 7449731143) (lf 765699902281170976) (lf 7449731143) (lf 7449731143)) (lf 1117028512710705334)) (node (node (lf 118207768879251) (lf 105563317338136) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015642841239) (lf 747678904554258440) (lf 105015642841239) (lf 105015642841239)) (node (lf 135254830145686) (lf 122058139484230) (lf 135254830145686) (lf 135254830145686)) (lf 3490077)) (node (node (lf 10671579287) (lf 98967589650476) (lf 10671579287) (lf 10671579287)) (node (lf 175926222913568) (lf 936856480001851400) (lf 175926222913568) (lf 175926222913568)) (lf 122610245099679) (lf 3359067))) (node (node (node (lf 79791760533807327459983364) (lf 94567060717612) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15637880997) (lf 128655075131446) (lf 15637880997) (lf 15637880997)) (node (lf 127557309112516) (lf 936830091722801172) (lf 127557309112516) (lf 127557309112516)) (lf 130857656139978)) (node (node (lf 11879587985) (lf 1117012563415990362) (lf 11879587985) (lf 11879587985)) (node (lf 1369121227842879504) (lf 9150593983432754987092) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 123709085573325) (lf 747687702794911780) (lf 123709085573325) (lf 123709085573325)) (lf 1720444884563640414)) (node (node (lf 18143619768329) (lf 7896161310237346398232) (lf 18143619768329) (lf 18143619768329)) (node (lf 12416639129) (lf 909809593067159560) (lf 12416639129) (lf 12416639129)) (node (lf 8120868889) (lf 1071961172301365310) (lf 8120868889) (lf 8120868889)) (lf 3195179)) (node (node (lf 87046201075363972919787536) (lf 918828890439909420) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 9445602264933327044768) (lf 5903624713299868942348) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 123710025113761) (lf 3457387)))) (node (node (node (node (lf 548869) (lf 3359103) (lf 548869) (lf 548869)) (node (lf 12013838499) (lf 1116987274044571692) (lf 12013838499) (lf 12013838499)) (node (lf 112713432342723) (lf 7453178237092054122508) (lf 112713432342723) (lf 112713432342723)) (lf 15772442787)) (node (node (lf 774698310208405636) (lf 100064618856502) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1417261) (lf 112163608428616) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 1044936278686892054) (lf 44535388921869) (lf 44535388921869)) (lf 1076488969238724782)) (node (node (lf 46732801122323) (lf 900803493189877784) (lf 46732801122323) (lf 46732801122323)) (node (lf 12282388643) (lf 126458467762266) (lf 12282388643) (lf 12282388643)) (node (lf 14430134419) (lf 8191210143922015158310) (lf 14430134419) (lf 14430134419)) (lf 3178765)) (node (node (lf 10671579283) (lf 11543085084) (lf 10671579283) (lf 10671579283)) (node (lf 104466222563498) (lf 91264163037192) (lf 104466222563498) (lf 104466222563498)) (lf 120410684874907) (lf 3350935))) (node (node (node (lf 1335443) (lf 1008889888475185176) (lf 1335443) (lf 1335443)) (node (lf 1482917) (lf 119858847760436) (lf 1482917) (lf 1482917)) (node (lf 56630687899719) (lf 1071957875780075532) (lf 56630687899719) (lf 56630687899719)) (lf 135805324288167)) (node (node (lf 1187979) (lf 1117002667811340360) (lf 1187979) (lf 1187979)) (node (lf 846773498580123812) (lf 126457259802696) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 990906280989769868) (lf 828753601236353050) (lf 990906280989769868) (lf 990906280989769868)) (lf 8121147479)) (node (node (lf 954862087250813074) (lf 7527082313574408159256) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 34638307581975) (lf 666609712007053320) (lf 34638307581975) (lf 34638307581975)) (node (lf 5839151175) (lf 999895880608301104) (lf 5839151175) (lf 5839151175)) (lf 3277079)) (node (node (lf 4228128799) (lf 1053958868151468060) (lf 4228128799) (lf 4228128799)) (node (lf 11732696719070564040734) (lf 114361557975048) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 69825498701911) (lf 3195211))) (node (node (node (lf 11074183301) (lf 819749693805658123) (lf 11074183301) (lf 11074183301)) (node (lf 12282355879) (lf 8265096208204882935862) (lf 12282355879) (lf 12282355879)) (node (lf 57729259986953) (lf 828750302298767380) (lf 57729259986953) (lf 57729259986953)) (lf 16712016073)) (node (node (lf 2214731789) (lf 116557293273172) (lf 2214731789) (lf 2214731789)) (node (lf 11879702699) (lf 123158993305676) (lf 11879702699) (lf 11879702699)) (node (lf 16040730831) (lf 936849888300892192) (lf 16040730831) (lf 16040730831)) (lf 136905775456441)) (node (node (lf 118208171532435) (lf 7896107267041817853976) (lf 118208171532435) (lf 118208171532435)) (node (lf 7010591510958326464662) (lf 81368558239752) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5839167513) (lf 999910180299456586) (lf 5839167513) (lf 5839167513)) (lf 3244321)) (node (node (lf 14966579351) (lf 7822284272944942678060) (lf 14966579351) (lf 14966579351)) (node (lf 106115691389089) (lf 114354578571272) (lf 106115691389089) (lf 106115691389089)) (lf 1008928926708908190) (lf 3162463))) (node (node (node (lf 1138699) (lf 954862086109429812) (lf 1138699) (lf 1138699)) (node (lf 127555161342116) (lf 109964048269376) (lf 127555161342116) (lf 127555161342116)) (node (lf 58829979623499) (lf 7453178242589612261398) (lf 58829979623499) (lf 58829979623499)) (lf 876621)) (node (node (lf 1204243) (lf 15033171979) (lf 1204243) (lf 1204243)) (node (lf 11879702701) (lf 136353669906516) (lf 11879702701) (lf 11879702701)) (node (lf 123709085556881) (lf 1044936279626416164) (lf 123709085556881) (lf 123709085556881)) (lf 17249018049)) (node (node (lf 2214797333) (lf 8043744270026546003992) (lf 2214797333) (lf 2214797333)) (node (lf 106115288703129) (lf 720660604922314760) (lf 106115288703129) (lf 106115288703129)) (node (lf 8120770585) (lf 1044942872669372484) (lf 8120770585) (lf 8120770585)) (lf 3211569)) (node (node (lf 106113677861009) (lf 8634031084182186917932) (lf 106113677861009) (lf 106113677861009)) (node (lf 5033730115) (lf 6493920523659648335884) (lf 5033730115) (lf 5033730115)) (lf 1153045214564942032) (lf 3244399)))) (node (node (node (node (lf 286739) (lf 3506559) (lf 286739) (lf 286739)) (node (lf 12013887651) (lf 7527172400960118521908) (lf 12013887651) (lf 12013887651)) (node (lf 13758931139) (lf 7674566187574735667212) (lf 13758931139) (lf 13758931139)) (lf 15571108036)) (node (node (lf 918828891447050372) (lf 1008911876090232843) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 26941055082509) (lf 9150539933640156676168) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436448781) (lf 882787995034877974) (lf 5436448781) (lf 5436448781)) (lf 974899)) (node (node (lf 46732801187861) (lf 10200776728) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 1117012562812010586) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 1044926379994955814) (lf 1744981) (lf 1744981)) (lf 3162383)) (node (node (lf 18143888236565) (lf 954868679756480540) (lf 18143888236565) (lf 18143888236565)) (node (lf 104465551409306) (lf 1071947978161569800) (lf 104465551409306) (lf 104465551409306)) (lf 990912328639266970) (lf 3506497))) (node (node (node (lf 1089541) (lf 1116976279532273688) (lf 1089541) (lf 1089541)) (node (lf 11611185285) (lf 136351522422836) (lf 11611185285) (lf 11611185285)) (node (lf 98531217821735768226848774) (lf 909804095509413900) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1071984270166999206)) (node (node (lf 1695889) (lf 1053954472319729740) (lf 1695889) (lf 1695889)) (node (lf 846773498580074636) (lf 13422805064) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436465227) (lf 936849887898239002) (lf 5436465227) (lf 5436465227)) (lf 8523800631)) (node (node (lf 1237015) (lf 98966247473176) (lf 1237015) (lf 1237015)) (node (lf 11437512780695877238806) (lf 101164465094664) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 5839052823) (lf 999903583229689918) (lf 5839052823) (lf 5839052823)) (lf 3195163)) (node (node (lf 6375596059) (lf 1053959967663112220) (lf 6375596059) (lf 6375596059)) (node (lf 106115691372719) (lf 882809985133166600) (lf 106115691372719) (lf 106115691372719)) (lf 105785658228184424664121374) (lf 3244369))) (node (node (node (lf 73735) (lf 954857688062918700) (lf 73735) (lf 73735)) (node (lf 11879637157) (lf 8634040096878999814198) (lf 11879637157) (lf 11879637157)) (node (lf 4899512329) (lf 8560009907512451268628) (lf 4899512329) (lf 4899512329)) (lf 1925227)) (node (node (lf 3288473609) (lf 1035945571099918422) (lf 3288473609) (lf 3288473609)) (node (lf 11745452199) (lf 128656551526476) (lf 11745452199) (lf 11745452199)) (node (lf 1071978771065200842) (lf 8560172043696106668064) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 140754200477880)) (node (node (lf 7895918115861830975622) (lf 109961363914776) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653869361651826838) (lf 1044916484389896200) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120885321) (lf 1071971072872398928) (lf 8120885321) (lf 8120885321)) (lf 3309861)) (node (node (lf 35736342732825) (lf 7822320301741961707564) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115557105825) (lf 936859778536783880) (lf 106115557105825) (lf 106115557105825)) (lf 6510338129) (lf 3440993))) (node (node (node (lf 614411) (lf 12080734260) (lf 614411) (lf 614411)) (node (lf 1400875) (lf 116561118134336) (lf 1400875) (lf 1400875)) (node (lf 129206509478091) (lf 8191075027137100775446) (lf 129206509478091) (lf 129206509478091)) (lf 69826438324327)) (node (node (lf 10134659219) (lf 15436144742) (lf 10134659219) (lf 10134659219)) (node (lf 106114751766673) (lf 9150566962934502342742) (lf 106114751766673) (lf 106114751766673)) (node (lf 941365585509941392) (lf 1044925280483328036) (lf 941365585509941392) (lf 941365585509941392)) (lf 3187075)) (node (node (lf 101715094462613) (lf 963853891597418520) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953526425) (lf 1044919782924828680) (lf 12953526425) (lf 12953526425)) (node (lf 1794139) (lf 1044957166320730182) (lf 1794139) (lf 1794139)) (lf 3375413)) (node (node (lf 864779649745617040) (lf 8265105209906579554348) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 15235326147) (lf 666609715362562060) (lf 15235326147) (lf 15235326147)) (lf 1153045214430625952) (lf 3359091)))) (node (node (node (node (lf 1106053) (lf 83571943637016) (lf 1106053) (lf 1106053)) (node (lf 1315075282931302404) (lf 9150485879449511854132) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 14295834821) (lf 792710504929165324) (lf 14295834821) (lf 14295834821)) (lf 1892455)) (node (node (lf 253963) (lf 105562176995392) (lf 253963) (lf 253963)) (node (lf 97318390292645) (lf 9150548940839411433544) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793849541) (lf 1044917583901933590) (lf 121509793849541) (lf 121509793849541)) (lf 2023635)) (node (node (lf 117108257235091) (lf 7822194189957278826520) (lf 117108257235091) (lf 117108257235091)) (node (lf 103916265447573) (lf 1117015861346893920) (lf 103916265447573) (lf 103916265447573)) (node (lf 117112149942421) (lf 936842186350706730) (lf 117112149942421) (lf 117112149942421)) (lf 3293455)) (node (node (lf 10477894764999764770828) (lf 963880277192015900) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12953559221) (lf 882802288551657480) (lf 12953559221) (lf 12953559221)) (lf 14832853197) (lf 3195205))) (node (node (node (lf 4630585349) (lf 116557292929052) (lf 4630585349) (lf 4630585349)) (node (lf 10846928735012479320070) (lf 8265042165009354391606) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4899528773) (lf 6051207677487115059220) (lf 4899528773) (lf 4899528773)) (lf 1908841)) (node (node (lf 1433735) (lf 1117004866834595916) (lf 1433735) (lf 1433735)) (node (lf 4228259887) (lf 116561923440716) (lf 4228259887) (lf 4228259887)) (node (lf 5302214727) (lf 738678304516898848) (lf 5302214727) (lf 5302214727)) (lf 16712130743)) (node (node (lf 84023517438318590189256710) (lf 8633895965198249279512) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015777091751) (lf 675621309442588680) (lf 105015777091751) (lf 105015777091751)) (node (lf 135254830145746) (lf 909834889216999492) (lf 135254830145746) (lf 135254830145746)) (lf 3375389)) (node (node (lf 10805829787) (lf 1117015860944044060) (lf 10805829787) (lf 10805829787)) (node (lf 1581121) (lf 1044939574134423560) (lf 1581121) (lf 1581121)) (lf 123710025195727) (lf 3539285))) (node (node (node (lf 1237127) (lf 11543085063) (lf 1237127) (lf 1237127)) (node (lf 15637815463) (lf 123157516910646) (lf 15637815463) (lf 15637815463)) (node (lf 57729796874249) (lf 936849887495585812) (lf 57729796874249) (lf 57729796874249)) (lf 131407411962059)) (node (node (lf 5436219409) (lf 117656804900950) (lf 5436219409) (lf 5436219409)) (node (lf 16040452263) (lf 117661971955796) (lf 16040452263) (lf 16040452263)) (node (lf 12396576851988690042896) (lf 1044923081460072480) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2105533)) (node (node (lf 1253401) (lf 7896125281440327368728) (lf 1253401) (lf 1253401)) (node (lf 136901614297269) (lf 101165136265224) (lf 136901614297269) (lf 136901614297269)) (node (lf 8120967253) (lf 882809985267433534) (lf 8120967253) (lf 8120967253)) (lf 3260711)) (node (node (lf 53330676293657) (lf 9150485875051465343020) (lf 53330676293657) (lf 53330676293657)) (node (lf 141300197630113) (lf 1044957166320730120) (lf 141300197630113) (lf 141300197630113)) (lf 1585320401457250336) (lf 3457383))) (node (node (node (lf 1663115) (lf 900819990092513334) (lf 1663115) (lf 1663115)) (node (lf 11745468587) (lf 8634085138372831739968) (lf 11745468587) (lf 11745468587)) (node (lf 129207314800843) (lf 747680006213517334) (lf 129207314800843) (lf 129207314800843)) (lf 69826438291503)) (node (node (lf 10403111059) (lf 15704612970) (lf 10403111059) (lf 10403111059)) (node (lf 3691421747) (lf 1035945570495938646) (lf 3691421747) (lf 3691421747)) (node (lf 6107603027) (lf 855785095410728998) (lf 6107603027) (lf 6107603027)) (lf 3449251)) (node (node (lf 87971199107220) (lf 9150593950447406153752) (lf 87971199107220) (lf 87971199107220)) (node (lf 9150449853405433594008) (lf 936836688792256520) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 1558297154224209946) (lf 3522869)) (node (node (lf 8265006124671624741008) (lf 8634085127377715462188) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1613893) (lf 8559955859918876213260) (lf 1613893) (lf 1613893)) (lf 1892579) (lf 3408249))))) (node (node (node (node (node (lf 90117) (lf 3187075) (lf 90117) (lf 90117)) (node (lf 2886000675) (lf 128654404042796) (lf 2886000675) (lf 2886000675)) (node (lf 11953832472922519257092) (lf 6272586616372495335436) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 15504007363)) (node (node (lf 81000834017446539126980612) (lf 12214919222) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15772016811) (lf 7896125307828606435400) (lf 15772016811) (lf 15772016811)) (node (lf 8634058124478159274122) (lf 882806692101259286) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 131407411994799)) (node (node (lf 7748434236364146507923) (lf 1106046) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170915) (lf 1117010363788755030) (lf 12148170915) (lf 12148170915)) (node (lf 14295916691) (lf 999900283486847014) (lf 14295916691) (lf 14295916691)) (lf 3260681)) (node (node (lf 10404098780955983101962) (lf 136349643374616) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12819259547) (lf 936838887815544840) (lf 12819259547) (lf 12819259547)) (lf 122610245066955) (lf 3162431))) (node (node (node (lf 1204359) (lf 900803497418096664) (lf 1204359) (lf 1204359)) (node (lf 12148121765) (lf 954862085505450036) (lf 12148121765) (lf 12148121765)) (node (lf 14295801989) (lf 936849886958714892) (lf 14295801989) (lf 14295801989)) (lf 108203214782563847118798918)) (node (node (lf 647199) (lf 1008916277022687304) (lf 647199) (lf 647199)) (node (lf 97318390243469) (lf 123158724870216) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793800333) (lf 7453205266386399789082) (lf 121509793800333) (lf 121509793800333)) (lf 135255098540210)) (node (node (lf 117110136283269) (lf 9150359763266782461976) (lf 117110136283269) (lf 117110136283269)) (node (lf 846776247694688404) (lf 136355146301546) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 990909030104334484) (lf 855780690921766960) (lf 990909030104334484) (lf 990909030104334484)) (lf 3162391)) (node (node (lf 1302559) (lf 13690830876) (lf 1302559) (lf 1302559)) (node (lf 69823350956079) (lf 104465953177608) (lf 69823350956079) (lf 69823350956079)) (lf 1826911) (lf 3293511))) (node (node (node (lf 10000375941) (lf 8455946251) (lf 10000375941) (lf 10000375941)) (node (lf 11745419427) (lf 8265060179407863906358) (lf 11745419427) (lf 11745419427)) (node (lf 44535120453641) (lf 7674539170375017906196) (lf 44535120453641) (lf 44535120453641)) (lf 1908967)) (node (node (lf 7600842271574581133446) (lf 14228185172) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228243495) (lf 9150548943038434689100) (lf 4228243495) (lf 4228243495)) (node (lf 7449862223) (lf 792721500045443104) (lf 7449862223) (lf 7449862223)) (lf 2039929)) (node (node (lf 100615985504407) (lf 9150449835259330035736) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015642742935) (lf 792714901499052040) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510272597) (lf 127555697705030) (lf 6510272597) (lf 6510272597)) (lf 3522845)) (node (node (lf 12819095707) (lf 7822239236948668891180) (lf 12819095707) (lf 12819095707)) (node (lf 106115691421881) (lf 1044942872669356040) (lf 106115691421881) (lf 106115691421881)) (lf 1008928926708973774) (lf 3391835))) (node (node (node (lf 9740205138888510980100) (lf 94566456066059) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15637881009) (lf 136351656640566) (lf 15637881009) (lf 15637881009)) (node (lf 15570903236) (lf 999880487445512212) (lf 15570903236) (lf 15570903236)) (lf 130857656139946)) (node (node (lf 14027071633) (lf 119855828156506) (lf 14027071633) (lf 14027071633)) (node (lf 11215908654132681342992) (lf 126458065109076) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123709085573321) (lf 765702101304426532) (lf 123709085573321) (lf 123709085573321)) (lf 1720444884563640382)) (node (node (lf 2214797335) (lf 8265096191712208519192) (lf 2214797335) (lf 2214797335)) (node (lf 16711622839) (lf 936831191234035720) (lf 16711622839) (lf 16711622839)) (node (lf 8120967241) (lf 8560199081786545356862) (lf 8120967241) (lf 8120967241)) (lf 3244331)) (node (node (lf 106113677910169) (lf 7896161321232462676012) (lf 106113677910169) (lf 106113677910169)) (node (lf 9445602263833815416992) (lf 6051198665889813790732) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 141302345490593) (lf 3506539)))) (node (node (node (node (lf 155659) (lf 3383707) (lf 155659) (lf 155659)) (node (lf 15235063971) (lf 100067638165556) (lf 15235063971) (lf 15235063971)) (node (lf 117111478853827) (lf 7674539165976971395084) (lf 117111478853827) (lf 117111478853827)) (lf 15638225093)) (node (node (lf 918813498284261508) (lf 900825487650652224) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 26941055131685) (lf 7896161336625625464904) (lf 26941055131685) (lf 26941055131685)) (node (lf 42336231399437) (lf 855766397270605846) (lf 42336231399437) (lf 42336231399437)) (lf 131407344681134)) (node (node (lf 29139004497941) (lf 954846689523630104) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282388627) (lf 128657491050586) (lf 12282388627) (lf 12282388627)) (node (lf 14698569923) (lf 882796791127900198) (lf 14698569923) (lf 14698569923)) (lf 3195149)) (node (node (lf 14698143899) (lf 954862082686615580) (lf 14698143899) (lf 14698143899)) (node (lf 104466222563482) (lf 936839987327189000) (lf 104466222563482) (lf 104466222563482)) (lf 999920078253867210) (lf 3375425))) (node (node (node (lf 1597587) (lf 1035911486239457304) (lf 1597587) (lf 1597587)) (node (lf 1351813) (lf 123157382692916) (lf 1351813) (lf 1351813)) (node (lf 98530627489893313900199942) (lf 855760899712466956) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 131407143526567)) (node (node (lf 1187975) (lf 109960223506504) (lf 1187975) (lf 1187975)) (node (lf 792728653582860428) (lf 128656283091016) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 990904631520952460) (lf 7453250302382673575962) (lf 990904631520952460) (lf 990904631520952460)) (lf 8121147447)) (node (node (lf 7822230218758660702340) (lf 7822230218754297856024) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11437260579116744491030) (lf 675616911396012040) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6376054855) (lf 1044931877553094704) (lf 6376054855) (lf 6376054855)) (lf 3293463)) (node (node (lf 6375612447) (lf 14227767324) (lf 6375612447) (lf 6375612447)) (node (lf 12953575607) (lf 122058139484168) (lf 12953575607) (lf 12953575607)) (lf 69825364451415) (lf 3342667))) (node (node (node (lf 13221666949) (lf 864785695515344940) (lf 13221666949) (lf 13221666949)) (node (lf 15503646887) (lf 8634031089679745056822) (lf 15503646887) (lf 15503646887)) (node (lf 5436416069) (lf 7010483405318030360596) (lf 5436416069) (lf 5436416069)) (lf 2040041)) (node (node (lf 3288473613) (lf 116556688949259) (lf 3288473613) (lf 3288473613)) (node (lf 11879702695) (lf 9150593979034708475980) (lf 11879702695) (lf 11879702695)) (node (lf 14966972619) (lf 855771894828744736) (lf 14966972619) (lf 14966972619)) (lf 141303956185273)) (node (node (lf 118209782145171) (lf 8265042148516679974936) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925158) (lf 909808493555515400) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510272585) (lf 1044946176573243466) (lf 6510272585) (lf 6510272585)) (lf 3277089)) (node (node (lf 14966841503) (lf 8265006130714777223212) (lf 14966841503) (lf 14966841503)) (node (lf 106115691323553) (lf 122052099489800) (lf 106115691323553) (lf 106115691323553)) (lf 1008928926440472734) (lf 3277151))) (node (node (node (lf 106507) (lf 963869285364187188) (lf 106507) (lf 106507)) (node (lf 127555698213028) (lf 8265060184905422045248) (lf 127555698213028) (lf 127555698213028)) (node (lf 99739700883462732043010058) (lf 828750302432985110) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 876589)) (node (node (lf 1543675923) (lf 1117015861950873696) (lf 1543675923) (lf 1543675923)) (node (lf 12953460911) (lf 14228111444) (lf 12953460911) (lf 12953460911)) (node (lf 123709085524113) (lf 1071957877390688292) (lf 123709085524113) (lf 123709085524113)) (lf 17248821441)) (node (node (lf 1677893641) (lf 8265105198911463276568) (lf 1677893641) (lf 1677893641)) (node (lf 12416622745) (lf 84667093172232) (lf 12416622745) (lf 12416622745)) (node (lf 12691792315561036808216) (lf 1044946171204288582) (lf 12691792315561036808216) (lf 12691792315561036808216)) (lf 3244337)) (node (node (lf 123705863905425) (lf 116559775957036) (lf 123705863905425) (lf 123705863905425)) (node (lf 5033746499) (lf 828743704692031500) (lf 5033746499) (lf 5033746499)) (lf 1013431976714698912) (lf 3285391)))) (node (node (node (node (lf 548883) (lf 3539327) (lf 548883) (lf 548883)) (node (lf 15235113123) (lf 7896107282434980642868) (lf 15235113123) (lf 15235113123)) (node (lf 14295802051) (lf 828753600296828940) (lf 14295802051) (lf 14295802051)) (lf 15571108004)) (node (node (lf 253969) (lf 12886007872) (lf 253969) (lf 253969)) (node (lf 3288703013) (lf 8265105225299742343240) (lf 3288703013) (lf 3288703013)) (node (lf 114912724082885) (lf 909809593067552790) (lf 114912724082885) (lf 114912724082885)) (lf 679987)) (node (node (lf 83418980732527781374738436) (lf 1116976278524887064) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 169328347856932) (lf 128657893703776) (lf 169328347856932) (lf 169328347856932)) (node (lf 5704933397) (lf 792726997603581994) (lf 5704933397) (lf 5704933397)) (lf 3211535)) (node (node (lf 18143888236557) (lf 12885426204) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581245) (lf 792726996127137800) (lf 1581245) (lf 1581245)) (lf 999919527894007962) (lf 3522881))) (node (node (node (lf 872488965) (lf 83571944439832) (lf 872488965) (lf 872488965)) (node (lf 12148056197) (lf 12080627764) (lf 12148056197) (lf 12148056197)) (node (lf 98531217821735768159698950) (lf 936825693676290060) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1108013067185963174)) (node (node (lf 1302667) (lf 13691314252) (lf 1302667) (lf 1302667)) (node (lf 1433647) (lf 7896161338824648720460) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 882790194058133530) (lf 5436465223) (lf 5436465223)) (lf 7986798679)) (node (node (lf 30238650343447) (lf 7527091320773662916632) (lf 30238650343447) (lf 30238650343447)) (node (lf 11437512784544503480342) (lf 882782497342062600) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 52232641372183) (lf 1044939579503476798) (lf 52232641372183) (lf 52232641372183)) (lf 3244315)) (node (node (lf 4228112407) (lf 14630469660) (lf 4228112407) (lf 4228112407)) (node (lf 12819292335) (lf 104458302767112) (lf 12819292335) (lf 12819292335)) (lf 105785658228184424395685918) (lf 3342673))) (node (node (node (lf 188423) (lf 963864884028997643) (lf 188423) (lf 188423)) (node (lf 12416508069) (lf 117659958689846) (lf 12416508069) (lf 12416508069)) (node (lf 57729259970569) (lf 8781370836397368541204) (lf 57729259970569) (lf 57729259970569)) (lf 61030076801099)) (node (node (lf 5435957257) (lf 14362402902) (lf 5435957257) (lf 5435957257)) (node (lf 12819226795) (lf 136353133035596) (lf 12819226795) (lf 12819226795)) (node (lf 1712209) (lf 909815090625691680) (lf 1712209) (lf 1712209)) (lf 136905708339384)) (node (node (lf 7896026202252887867526) (lf 9150485864056349065240) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653868811560468630) (lf 693636807732150280) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5839069209) (lf 1044957171689521246) (lf 5839069209) (lf 5839069209)) (lf 3162407)) (node (node (lf 53328528777241) (lf 8265042159511796252716) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115288670369) (lf 1044946171204288520) (lf 106115288670369) (lf 106115288670369)) (lf 6510338081) (lf 3490145))) (node (node (node (lf 1155211) (lf 1116991672695062580) (lf 1155211) (lf 1155211)) (node (lf 10994466657705893576714) (lf 8634040102376557953088) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 120410282221763) (lf 8560009908611962896406) (lf 120410282221763) (lf 120410282221763)) (lf 69826438324303)) (node (node (lf 10403094675) (lf 15435874315) (lf 10403094675) (lf 10403094675)) (node (lf 12953460881) (lf 123159664394326) (lf 12953460881) (lf 12953460881)) (node (lf 1008921229322190992) (lf 828755801064947750) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3227907)) (node (node (lf 101715631349911) (lf 8265123213309972791320) (lf 101715631349911) (lf 101715631349911)) (node (lf 16711688377) (lf 101165807435784) (lf 16711688377) (lf 16711688377)) (node (lf 52232909840411) (lf 1071984262045827142) (lf 52232909840411) (lf 52232909840411)) (lf 3391797)) (node (node (lf 1008894837821472912) (lf 117659287601196) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14161633475) (lf 7453151215494289850380) (lf 14161633475) (lf 14161633475)) (lf 1859683) (lf 3391859)))) (node (node (node (node (lf 1138821) (lf 774702707851493400) (lf 1138821) (lf 1138821)) (node (lf 11611185315) (lf 8265060178308352278580) (lf 11611185315) (lf 11611185315)) (node (lf 13490495621) (lf 855785093665898508) (lf 13490495621) (lf 13490495621)) (lf 61029942616135)) (node (node (lf 385035) (lf 105561572507659) (lf 385035) (lf 385035)) (node (lf 103915728511147) (lf 8486484168583169130568) (lf 103915728511147) (lf 103915728511147)) (node (lf 112713566560397) (lf 1071939182068809750) (lf 112713566560397) (lf 112713566560397)) (lf 2023603)) (node (node (lf 117110136283283) (lf 7895981166252251250712) (lf 117110136283283) (lf 117110136283283)) (node (lf 101716973625493) (lf 128658296356966) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510330671253) (lf 936849889374634032) (lf 121510330671253) (lf 121510330671253)) (lf 3326223)) (node (node (lf 1279039888305635348) (lf 1053952271081603100) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12953559213) (lf 96761721257992) (lf 12953559213) (lf 12953559213)) (lf 15101305045) (lf 3162439))) (node (node (node (lf 1409392645) (lf 117656804573212) (lf 1409392645) (lf 1409392645)) (node (lf 10847144907794593103878) (lf 8633977046484216512566) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259987013) (lf 828744804740546580) (lf 57729259987013) (lf 57729259987013)) (lf 66527500755017)) (node (node (lf 1695879) (lf 1117004867103031372) (lf 1695879) (lf 1695879)) (node (lf 7449485359) (lf 9150539935839179931724) (lf 7449485359) (lf 7449485359)) (node (lf 6375989323) (lf 828753601639006240) (lf 6375989323) (lf 6375989323)) (lf 16577781975)) (node (node (lf 84023517546408279848181766) (lf 100065759117336) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015777091735) (lf 693635708220506120) (lf 105015777091735) (lf 105015777091735)) (node (lf 122060220809366) (lf 936856486981271620) (lf 122060220809366) (lf 122060220809366)) (lf 3391773)) (node (node (lf 10805829783) (lf 15704342556) (lf 10805829783) (lf 10805829783)) (node (lf 35738356162593) (lf 1071961172301299720) (lf 35738356162593) (lf 35738356162593)) (lf 123710025162959) (lf 3178841))) (node (node (node (lf 1368199) (lf 11543085067) (lf 1368199) (lf 1368199)) (node (lf 15637880999) (lf 9150593966940080570422) (lf 15637880999) (lf 15637880999)) (node (lf 7047028745) (lf 1044936278552674324) (lf 7047028745) (lf 7047028745)) (lf 131407411962027)) (node (node (lf 10805715085) (lf 117656200593419) (lf 10805715085) (lf 10805715085)) (node (lf 16040583343) (lf 9150548947436481200212) (lf 16040583343) (lf 16040583343)) (node (lf 12396644407632502292496) (lf 8560226086891635212320) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1810621)) (node (node (lf 18143619768341) (lf 8265060162915189489688) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953526455) (lf 855766396733407240) (lf 12953526455) (lf 12953526455)) (node (lf 6510256153) (lf 936853181466984510) (lf 6510256153) (lf 6510256153)) (lf 3309863)) (node (node (lf 87045020344130017658339344) (lf 7822338316140471222316) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 7121298999747529801888) (lf 1071984262045827080) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 123710025212113) (lf 3228009))) (node (node (node (lf 1155085) (lf 918834384642424843) (lf 1155085) (lf 1155085)) (node (lf 129204361732267) (lf 123158187999296) (lf 129204361732267) (lf 129204361732267)) (node (lf 129207314768067) (lf 8191102048734865047574) (lf 129207314768067) (lf 129207314768067)) (lf 13503516619794991923246)) (node (node (lf 12013723795) (lf 1117021359509012586) (lf 12013723795) (lf 12013723795)) (node (lf 3557187619) (lf 128657222615126) (lf 3557187619) (lf 3557187619)) (node (lf 6107619411) (lf 882806693175001126) (lf 6107619411) (lf 6107619411)) (lf 3547567)) (node (node (lf 101165338640532) (lf 1008889887871205400) (lf 101165338640532) (lf 101165338640532)) (node (lf 12819341483) (lf 999887084514967560) (lf 12819341483) (lf 12819341483)) (lf 1558295504352788506) (lf 3359031)) (node (node (lf 1008911880453030032) (lf 123156845821996) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 46734143692867) (lf 8781316788803793485836) (lf 46734143692867) (lf 46734143692867)) (lf 1925347) (lf 3424633))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (node (lf 11208532131) (lf 136350985551916) (lf 11208532131) (lf 11208532131)) (node (lf 11953868501719538221060) (lf 828747003226963980) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 15504007331)) (node (node (lf 112711552868493) (lf 12214255627) (lf 112711552868493) (lf 112711552868493)) (node (lf 15771984035) (lf 8265060189303468556360) (lf 15771984035) (lf 15771984035)) (node (lf 1679437) (lf 101165136658454) (lf 1679437) (lf 1679437)) (lf 131407344877774)) (node (node (lf 1220629) (lf 1032203) (lf 1220629) (lf 1220629)) (node (lf 12148170899) (lf 123159932829786) (lf 12148170899) (lf 12148170899)) (node (lf 14698602707) (lf 1044936279760633894) (lf 14698602707) (lf 14698602707)) (lf 3293449)) (node (node (lf 85232590831888008332066826) (lf 10201579544) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819194011) (lf 101166210138120) (lf 12819194011) (lf 12819194011)) (lf 122610245066907) (lf 3244351))) (node (node (node (lf 1597575) (lf 954846692946640920) (lf 1597575) (lf 1597575)) (node (lf 11611185285) (lf 8265105214304626065460) (lf 11611185285) (lf 11611185285)) (node (lf 7822338331541218279556) (lf 999900281742016524) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 128108608643239)) (node (node (lf 647215) (lf 13422878792) (lf 647215) (lf 647215)) (node (lf 103915728511117) (lf 9150593976835685220424) (lf 103915728511117) (lf 103915728511117)) (node (lf 990906280989769924) (lf 7674566195271317061658) (lf 990906280989769924) (lf 990906280989769924)) (lf 8523817079)) (node (node (lf 810731505810817156) (lf 774702707247513624) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 846777897163456660) (lf 15704506474) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 120960574849172) (lf 882802288686039088) (lf 120960574849172) (lf 120960574849172)) (lf 3211543)) (node (node (lf 2214846491) (lf 963886874261880860) (lf 2214846491) (lf 2214846491)) (node (lf 11732417495893667069982) (lf 107764488110088) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 53332690034775) (lf 3342663))) (node (node (node (lf 11074117765) (lf 810742499986800684) (lf 11074117765) (lf 11074117765)) (node (lf 12282290339) (lf 112162400469046) (lf 12282290339) (lf 12282290339)) (node (lf 7047028807) (lf 6051252713483388846100) (lf 7047028807) (lf 7047028807)) (lf 16712016103)) (node (node (lf 1187857) (lf 14227767307) (lf 1187857) (lf 1187857)) (node (lf 7449468967) (lf 119860458373196) (lf 7449468967) (lf 7449468967)) (node (lf 14027448523) (lf 855785095008075808) (lf 14027448523) (lf 14027448523)) (lf 206716307161192)) (node (node (lf 118208171548823) (lf 7527172385566955733016) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802505322647) (lf 101165002031112) (lf 135802505322647) (lf 135802505322647)) (node (lf 5839167561) (lf 130854232637510) (lf 5839167561) (lf 5839167561)) (lf 3178785)) (node (node (lf 14966579355) (lf 8264961094718503436332) (lf 14966579355) (lf 14966579355)) (node (lf 106115691421857) (lf 1071964470836232200) (lf 106115691421857) (lf 106115691421857)) (lf 8265145767599913156766) (lf 3490139))) (node (node (node (lf 9740205143286557491204) (lf 819754097288069172) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 101166882275492) (lf 12214845494) (lf 101166882275492) (lf 101166882275492)) (node (lf 15570960585) (lf 8560226080294565445652) (lf 15570960585) (lf 15570960585)) (lf 130857655943338)) (node (node (lf 14027202705) (lf 119855223881739) (lf 14027202705) (lf 14027202705)) (node (lf 1369129474381430800) (lf 128657088397396) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 123709085556937) (lf 792723699068698660) (lf 123709085556937) (lf 123709085556937)) (lf 1720444884563509310)) (node (node (lf 1677910025) (lf 116558433779736) (lf 1677910025) (lf 1677910025)) (node (lf 136901614297241) (lf 999881586956746760) (lf 136901614297241) (lf 136901614297241)) (node (lf 6510157849) (lf 936856480001867844) (lf 6510157849) (lf 6510157849)) (lf 3309867)) (node (node (lf 123705863954585) (lf 8265096202707324796972) (lf 123705863954585) (lf 123705863954585)) (node (lf 1597507) (lf 6124985642184786214924) (lf 1597507) (lf 1597507)) (lf 123709890896033) (lf 3539307)))) (node (node (node (node (lf 286731) (lf 3408255) (lf 286731) (lf 286731)) (node (lf 11476983971) (lf 7822284277342989189172) (lf 11476983971) (lf 11476983971)) (node (lf 13490495683) (lf 8781343810401557757964) (lf 13490495683) (lf 13490495683)) (lf 15235326117)) (node (node (lf 7527046280383705464964) (lf 954868683179196480) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055131661) (lf 8265096218100487585864) (lf 26941055131661) (lf 26941055131661)) (node (lf 5167996941) (lf 8191210135125922136086) (lf 5167996941) (lf 5167996941)) (lf 131407076245678)) (node (node (lf 46731190542357) (lf 1008889885857382424) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466531) (lf 136354072559706) (lf 1466531) (lf 1466531)) (node (lf 14698569875) (lf 936839987327451174) (lf 14698569875) (lf 14698569875)) (lf 3244301)) (node (node (lf 14698111123) (lf 12080021532) (lf 14698111123) (lf 14698111123)) (node (lf 104466222497946) (lf 999890383049900040) (lf 104466222497946) (lf 104466222497946)) (lf 999920078253867162) (lf 3408193))) (node (node (node (lf 1597603) (lf 10201653272) (lf 1597603) (lf 1597603)) (node (lf 99517413499013) (lf 126455917625396) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217785703672605851654) (lf 8560145011103226118156) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 135805726941351)) (node (node (lf 1302673) (lf 109959619084299) (lf 1302673) (lf 1302673)) (node (lf 846773498580123788) (lf 1053952272424058952) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 990906280989720716) (lf 792718201510559770) (lf 990906280989720716) (lf 990906280989720716)) (lf 8523800679)) (node (node (lf 954862087049461892) (lf 7896017195049270280216) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11437512784544503578662) (lf 693631310173929480) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6376054807) (lf 104465953243198) (lf 6376054807) (lf 6376054807)) (lf 3326231)) (node (node (lf 2080595991) (lf 116556688949276) (lf 2080595991) (lf 2080595991)) (node (lf 12953575599) (lf 127555697704968) (lf 12953575599) (lf 12953575599)) (lf 69825364451407) (lf 3178833))) (node (node (node (lf 13221798021) (lf 900814488306286603) (lf 13221798021) (lf 13221798021)) (node (lf 127005875298467) (lf 116560447045686) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535120437257) (lf 720657308937617428) (lf 44535120437257) (lf 44535120437257)) (lf 1908937)) (node (node (lf 5435957261) (lf 981902375571374166) (lf 5435957261) (lf 5435957261)) (node (lf 12819243183) (lf 1008918475173527628) (lf 12819243183) (lf 12819243183)) (node (lf 16040714443) (lf 882793492593016864) (lf 16040714443) (lf 16040714443)) (lf 140754200477928)) (node (node (lf 118209782210711) (lf 8486403077401597247512) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651925142) (lf 936830091722391560) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120967255) (lf 999913478834339920) (lf 8120967255) (lf 8120967255)) (lf 3326241)) (node (node (lf 1318945) (lf 105564659515436) (lf 1318945) (lf 1318945)) (node (lf 141300197744801) (lf 127550328717320) (lf 141300197744801) (lf 141300197744801)) (lf 1004422578034032798) (lf 3318163))) (node (node (node (lf 221195) (lf 12080701492) (lf 221195) (lf 221195)) (node (lf 127555698294950) (lf 112163071557696) (lf 127555698294950) (lf 127555698294950)) (node (lf 99740291179273090748661770) (lf 7010483406417541988374) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 630829)) (node (node (lf 1812111379) (lf 123154363039840) (lf 1812111379) (lf 1812111379)) (node (lf 12953460909) (lf 8486484176279750525014) (lf 12953460909) (lf 12953460909)) (node (lf 1008921229322191048) (lf 855774093852000292) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 141303889002688)) (node (node (lf 2214797321) (lf 117657945423896) (lf 2214797321) (lf 2214797321)) (node (lf 16711622837) (lf 909811792090447880) (lf 16711622837) (lf 16711622837)) (node (lf 12691900401952093700120) (lf 999913472794427462) (lf 12691900401952093700120) (lf 12691900401952093700120)) (lf 3309873)) (node (node (lf 123708011454617) (lf 9150539918246993887276) (lf 123708011454617) (lf 123708011454617)) (node (lf 13624713411) (lf 7010429357724455305228) (lf 13624713411) (lf 13624713411)) (lf 1153045214564941984) (lf 3309935)))) (node (node (node (node (lf 548899) (lf 105562176487435) (lf 548899) (lf 548899)) (node (lf 8338730055520019054755) (lf 8265042163909842763828) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747322053) (lf 747674508655378444) (lf 117111747322053) (lf 117111747322053)) (lf 15168209060)) (node (node (lf 385041) (lf 12885426187) (lf 385041) (lf 385041)) (node (lf 3288702989) (lf 8634040106774604464200) (lf 3288702989) (lf 3288702989)) (node (lf 121510062301387) (lf 936831191234428950) (lf 121510062301387) (lf 121510062301387)) (lf 1666396739890462770)) (node (node (lf 83418980840614172431630340) (lf 7084324427007554584600) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 169328347856916) (lf 136354475212896) (lf 169328347856916) (lf 169328347856916)) (node (lf 5704818709) (lf 1044936280029069354) (lf 5704818709) (lf 5704818709)) (lf 3244303)) (node (node (lf 15944730714125) (lf 1116998268757737500) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548469) (lf 93463186325512) (lf 1548469) (lf 1548469)) (lf 15101305051) (lf 3547567))) (node (node (node (lf 1409359877) (lf 83571339624459) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 7527172402059630149686) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 999876089399001100) (lf 1646665) (lf 1646665)) (lf 1108016365787996326)) (node (node (lf 1695883) (lf 13690830859) (lf 1695883) (lf 1695883)) (node (lf 3288719403) (lf 8265096220299510841420) (lf 3288719403) (lf 3288719403)) (node (lf 6376005711) (lf 936833390257684506) (lf 6376005711) (lf 6376005711)) (lf 16712130791)) (node (node (lf 47832447000599) (lf 8264961083723387158552) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107957927) (lf 76970511663112) (lf 101717107957927) (lf 101717107957927)) (node (lf 122609976631447) (lf 1071961177267748926) (lf 122609976631447) (lf 122609976631447)) (lf 3277083)) (node (node (lf 6375596055) (lf 1053965465221333020) (lf 6375596055) (lf 6375596055)) (node (lf 12819292319) (lf 936853181466918920) (lf 12819292319) (lf 12819292319)) (lf 105785658223678075989245982) (lf 3375445))) (node (node (node (lf 319495) (lf 981879282806915083) (lf 319495) (lf 319495)) (node (lf 15637733541) (lf 119858981978166) (lf 15637733541) (lf 15637733541)) (node (lf 7047094345) (lf 828753600833699860) (lf 7047094345) (lf 7047094345)) (lf 61030076604459)) (node (node (lf 3288604689) (lf 14362001419) (lf 3288604689) (lf 3288604689)) (node (lf 16040452267) (lf 13691240524) (lf 16040452267) (lf 16040452267)) (node (lf 53331750395977) (lf 936836688792567840) (lf 53331750395977) (lf 53331750395977)) (lf 140754200363192)) (node (node (lf 7896026205551489900678) (lf 900803496814116888) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106115288719541) (lf 720658405899026440) (lf 106115288719541) (lf 106115288719541)) (node (lf 8120885273) (lf 1071978769453793374) (lf 8120885273) (lf 8120885273)) (lf 3211559)) (node (node (lf 35736342732817) (lf 8633977040986658373676) (lf 35736342732817) (lf 35736342732817)) (node (lf 141300197695665) (lf 999913472794427400) (lf 141300197695665) (lf 141300197695665)) (lf 53332689952801) (lf 3514795))) (node (node (node (lf 1269899) (lf 98965107228724) (lf 1269899) (lf 1269899)) (node (lf 90068884478223274941366282) (lf 117660629778496) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129206375243971) (lf 738672806958759958) (lf 129206375243971) (lf 129206375243971)) (lf 69826438324271)) (node (node (lf 12013707411) (lf 15704580202) (lf 12013707411) (lf 12013707411)) (node (lf 864788446912544912) (lf 9150593984532266614870) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1008921229322158224) (lf 828759099599880230) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3252619)) (node (node (lf 101715631349909) (lf 119856968712216) (lf 101715631349909) (lf 101715631349909)) (node (lf 136902151184537) (lf 882793492458504200) (lf 136902151184537) (lf 136902151184537)) (node (lf 1558297154224275530) (lf 8560226109981379395658) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3424565)) (node (node (lf 1008911880453079192) (lf 9150548925446248644652) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 15235375299) (lf 7674512144379207122956) (lf 15235375299) (lf 15235375299)) (lf 7181492323) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 810731504870522904) (lf 1204357) (lf 1204357)) (node (lf 1351843) (lf 112162266251316) (lf 1351843) (lf 1351843)) (node (lf 14295867589) (lf 882806691430170636) (lf 14295867589) (lf 14295867589)) (lf 61029942616103)) (node (node (lf 647179) (lf 954873081225707592) (lf 647179) (lf 647179)) (node (lf 97318390292621) (lf 119860189937736) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301381) (lf 8191291199919214952470) (lf 121510062301381) (lf 121510062301381)) (lf 1859795)) (node (node (lf 99516071190661) (lf 8264916047727113371672) (lf 99516071190661) (lf 99516071190661)) (node (lf 846777897163571364) (lf 136354877866086) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 120960574963908) (lf 999900284157935664) (lf 120960574963908) (lf 120960574963908)) (lf 3178773)) (node (node (lf 1279039888305635340) (lf 13422362652) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12685058221) (lf 936845484885409800) (lf 12685058221) (lf 12685058221)) (lf 15101305037) (lf 3211591))) (node (node (node (lf 2483134469) (lf 1105948) (lf 2483134469) (lf 2483134469)) (node (lf 10847144912192639614982) (lf 109963377180726) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 40136939708425) (lf 675621312663830548) (lf 40136939708425) (lf 40136939708425)) (lf 197919140266056)) (node (node (lf 1433759) (lf 112158642372619) (lf 1433759) (lf 1433759)) (node (lf 3154468903) (lf 954875279644983372) (lf 3154468903) (lf 3154468903)) (node (lf 7449731147) (lf 747685503771656224) (lf 7449731147) (lf 7449731147)) (lf 16577781943)) (node (node (lf 84023517546408279781031942) (lf 8265006119719660945432) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107859607) (lf 720657306387382280) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568553951382) (lf 1044942878038360132) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3440925)) (node (node (lf 12819112095) (lf 16643981340) (lf 12819112095) (lf 12819112095)) (node (lf 175926223028272) (lf 107756837699592) (lf 175926223028272) (lf 175926223028272)) (lf 123710025162911) (lf 3227993))) (node (node (node (lf 40133852209157) (lf 11543863340) (lf 40133852209157) (lf 40133852209157)) (node (lf 12416589989) (lf 1008906380545622070) (lf 12416589989) (lf 12416589989)) (node (lf 128107132035269) (lf 8781505944386189901844) (lf 128107132035269) (lf 128107132035269)) (lf 131407411765419)) (node (node (lf 11879456909) (lf 14630469643) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 119860995244116) (lf 1450033) (lf 1450033)) (node (lf 12396644407632502259728) (lf 8781695102167609573408) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 17181671612)) (node (node (lf 13745439023113) (lf 112160387203096) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288719513) (lf 882787994900283400) (lf 106115288719513) (lf 106115288719513)) (node (lf 8120868937) (lf 999903577189695550) (lf 8120868937) (lf 8120868937)) (lf 3326247)) (node (node (lf 87046200935750735069642768) (lf 8265060173910305767468) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 9445602264933595545776) (lf 5534689831825006821388) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 123710025212065) (lf 3391851))) (node (node (node (lf 42334217805837) (lf 954863185621057590) (lf 42334217805837) (lf 42334217805837)) (node (lf 11611234467) (lf 9150593972437638709312) (lf 11611234467) (lf 11611234467)) (node (lf 8043708269824413548682) (lf 8560036930209727168534) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 13503584176538181550126)) (node (node (lf 14161207443) (lf 16644104312) (lf 14161207443) (lf 14161207443)) (node (lf 3557187603) (lf 1053959969005453398) (lf 3557187603) (lf 3557187603)) (node (lf 14430150867) (lf 101166210400294) (lf 14430150867) (lf 14430150867)) (lf 3178761)) (node (node (lf 101165808427158) (lf 126454038577176) (lf 101165808427158) (lf 101165808427158)) (node (lf 12819341467) (lf 1044923081459761160) (lf 12819341467) (lf 12819341467)) (lf 12765570287405265141786) (lf 3408183)) (node (node (lf 1335331) (lf 9150593961442522431532) (lf 1335331) (lf 1335331)) (node (lf 46734412161093) (lf 828744804203675660) (lf 46734412161093) (lf 46734412161093)) (lf 1859779) (lf 3449251))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 286725) (lf 286725)) (node (lf 11476967587) (lf 11543756844) (lf 11476967587) (lf 11476967587)) (node (lf 11953868503918762827780) (lf 693631313126834188) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 15772442819)) (node (node (lf 112711552835717) (lf 1116992772206690358) (lf 112711552835717) (lf 112711552835717)) (node (lf 8633859947400709554314) (lf 8633995070778330677320) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388921925) (lf 999900282413105174) (lf 44535388921925) (lf 44535388921925)) (lf 131407344877742)) (node (node (lf 29139004465171) (lf 136348502573176) (lf 29139004465171) (lf 29139004465171)) (node (lf 1499315) (lf 9150593986731289870426) (lf 1499315) (lf 1499315)) (node (lf 14430134467) (lf 1071957877524906022) (lf 14430134467) (lf 14430134467)) (lf 3326217)) (node (node (lf 10404368998033136959498) (lf 900814488306286620) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12013887643) (lf 882796790993436680) (lf 12013887643) (lf 12013887643)) (lf 122610245001371) (lf 3309887))) (node (node (node (lf 1204363) (lf 963853892201398296) (lf 1204363) (lf 1204363)) (node (lf 1417381) (lf 117659824472116) (lf 1417381) (lf 1417381)) (node (lf 56630151028807) (lf 1044936278015803404) (lf 56630151028807) (lf 56630151028807)) (lf 131407277777063)) (node (node (lf 81605370723245044590002182) (lf 13422911560) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915460010125) (lf 1008916276150272072) (lf 103915460010125) (lf 103915460010125)) (node (lf 936861435992506508) (lf 738675005982015514) (lf 936861435992506508) (lf 936861435992506508)) (lf 8121147495)) (node (node (lf 954846693886673028) (lf 7379508360984463310872) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1499191) (lf 16644030584) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 936845484885590064) (lf 1761367) (lf 1761367)) (lf 3227927)) (node (node (lf 2214846487) (lf 1008922871206674460) (lf 2214846487) (lf 2214846487)) (node (lf 11732696719620923834398) (lf 12348604424) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 69825498701915) (lf 3162443))) (node (node (node (lf 13221601413) (lf 819749699241558060) (lf 13221601413) (lf 13221601413)) (node (lf 15503515811) (lf 7896161326730020814902) (lf 15503515811) (lf 15503515811)) (node (lf 4899528713) (lf 6125039689778361270292) (lf 4899528713) (lf 4899528713)) (lf 15638257865)) (node (node (lf 1140957193) (lf 1117009264881107028) (lf 1140957193) (lf 1140957193)) (node (lf 7449600047) (lf 8634085144969901506636) (lf 7449600047) (lf 7449600047)) (node (lf 14966989007) (lf 101165807747104) (lf 14966989007) (lf 14966989007)) (lf 141303956299961)) (node (node (lf 118209782161559) (lf 7822320290746845429784) (lf 118209782161559) (lf 118209782161559)) (node (lf 135801968320663) (lf 882786895388639240) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120885333) (lf 936859785516154954) (lf 8120885333) (lf 8120885333)) (lf 3211553)) (node (node (lf 12819095703) (lf 100067101294636) (lf 12819095703) (lf 12819095703)) (node (lf 106115691389105) (lf 111055641034760) (lf 106115691389105) (lf 106115691389105)) (lf 1008928926708973726) (lf 3539291))) (node (node (node (lf 9740205143287027277830) (lf 900818890580885556) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1044936280432230564) (lf 8633977051981774651456) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1663051) (lf 693636810684973078) (lf 1663051) (lf 1663051)) (lf 129207784521898)) (node (node (lf 936845490254913676) (lf 15033491552) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 1369129474381414416) (lf 1053958869493825620) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 114912724066449) (lf 999900283352629284) (lf 114912724066449) (lf 114912724066449)) (lf 17249018081)) (node (node (lf 18143619751945) (lf 9150539907251877609496) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953526453) (lf 1044917583901540360) (lf 12953526453) (lf 12953526453)) (node (lf 8120967193) (lf 999906875724578884) (lf 8120967193) (lf 8120967193)) (lf 3178801)) (node (node (lf 123708011454623) (lf 8486457131592242069548) (lf 123708011454623) (lf 123708011454623)) (node (lf 4765294659) (lf 6272559594774731063308) (lf 4765294659) (lf 4765294659)) (lf 141302345375905) (lf 3162479)))) (node (node (node (node (lf 548875) (lf 3441023) (lf 548875) (lf 548875)) (node (lf 12013854883) (lf 105565196386356) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289283) (lf 720652910891106316) (lf 117111747289283) (lf 117111747289283)) (lf 15637979301)) (node (node (lf 918828891648401546) (lf 963875882433953856) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 24741897609229) (lf 116561655005256) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388872717) (lf 8560145016600784257046) (lf 44535388872717) (lf 44535388872717)) (lf 1076488969238724782)) (node (node (lf 46732801155093) (lf 1035911484024258584) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466515) (lf 14630764634) (lf 1466515) (lf 1466515)) (node (lf 8043744303020015894674) (lf 999890383050162214) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3326221)) (node (node (lf 981871590588432522) (lf 12214255644) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 103366039781530) (lf 1044926379994693640) (lf 103366039781530) (lf 103366039781530)) (lf 999920078253801626) (lf 3440961))) (node (node (node (lf 7158066364012550996100) (lf 10200743947) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148121765) (lf 128654940913716) (lf 12148121765) (lf 12148121765)) (node (lf 98531217821732469624815622) (lf 882782497476739084) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1108016365787996386)) (node (node (lf 1433745) (lf 981896874993221643) (lf 1433745) (lf 1433745)) (node (lf 846771849111306380) (lf 136352864600136) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1695823) (lf 7453277323980437848090) (lf 1695823) (lf 1695823)) (lf 8523800663)) (node (node (lf 954862087250813060) (lf 8264952076524132401176) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11437512784544503578646) (lf 720652908340805640) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7986667591) (lf 936853188446388286) (lf 7986667591) (lf 7986667591)) (lf 3162395)) (node (node (lf 4228112411) (lf 1008923970718318620) (lf 4228112411) (lf 4228112411)) (node (lf 12953575583) (lf 130854232637448) (lf 12953575583) (lf 12953575583)) (lf 105784551419033653416149022) (lf 3211601))) (node (node (node (lf 1105927) (lf 918828891312324652) (lf 1105927) (lf 1105927)) (node (lf 8486322024707295297670) (lf 9150539923744552026166) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047028805) (lf 7674566191972782178324) (lf 7047028805) (lf 7047028805)) (lf 16712016073)) (node (node (lf 2214731785) (lf 1008923973335646294) (lf 2214731785) (lf 2214731785)) (node (lf 16040468655) (lf 126457528238156) (lf 16040468655) (lf 16040468655)) (node (lf 16040845519) (lf 7674728328156437577760) (lf 16040845519) (lf 16040845519)) (lf 1153058410315186360)) (node (node (lf 6715326495144419672198) (lf 8633977029991542095896) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076626847213796245654) (lf 999880487445102600) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510272537) (lf 1044949475108126800) (lf 6510272537) (lf 6510272537)) (lf 3195173)) (node (node (lf 35736342749213) (lf 7527172396562072010796) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557171361) (lf 130849266253832) (lf 106115557171361) (lf 106115557171361)) (lf 1843297) (lf 3342687))) (node (node (node (lf 352267) (lf 12080021515) (lf 352267) (lf 352267)) (node (lf 127555698294948) (lf 8634031095177303195712) (lf 127555698294948) (lf 127555698294948)) (node (lf 99740291233317385788735498) (lf 720658408449245206) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1957999)) (node (node (lf 1812127763) (lf 123153758814219) (lf 1812127763) (lf 1812127763)) (node (lf 11879686289) (lf 119861129461846) (lf 11879686289) (lf 11879686289)) (node (lf 8265082710607389065360) (lf 936838887815823396) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3162371)) (node (node (lf 88520954929301) (lf 9150548914451132366872) (lf 88520954929301) (lf 88520954929301)) (node (lf 136901614280857) (lf 936833390257324040) (lf 136901614280857) (lf 136901614280857)) (node (lf 12691900407449786056728) (lf 1044949469739221062) (lf 12691900407449786056728) (lf 12691900407449786056728)) (lf 3326257)) (node (node (lf 123708011454609) (lf 954857687458938924) (lf 123708011454609) (lf 123708011454609)) (node (lf 14161584323) (lf 7231790286609372577804) (lf 14161584323) (lf 14161584323)) (lf 1153045214564843680) (lf 3482023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112159246352395) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 109963242962996) (lf 1351717) (lf 1351717)) (node (lf 13758963909) (lf 765688907164893196) (lf 13758963909) (lf 13758963909)) (lf 15570862244)) (node (node (lf 647185) (lf 1116998269764829248) (lf 647185) (lf 647185)) (node (lf 3020201997) (lf 117661166649416) (lf 3020201997) (lf 3020201997)) (node (lf 114912724082829) (lf 999881586957139990) (lf 114912724082829) (lf 114912724082829)) (lf 2023651)) (node (node (lf 99516071190675) (lf 7379472332187444281368) (lf 99516071190675) (lf 99516071190675)) (node (lf 169328347742228) (lf 15033417824) (lf 169328347742228) (lf 169328347742228)) (node (lf 1531270608053633044) (lf 882798990151155754) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3260687)) (node (node (lf 18143888187405) (lf 918844280247222300) (lf 18143888187405) (lf 18143888187405)) (node (lf 1548461) (lf 855780690384781320) (lf 1548461) (lf 1548461)) (lf 14832853205) (lf 3178821))) (node (node (node (lf 2483101701) (lf 98965106622492) (lf 2483101701) (lf 2483101701)) (node (lf 56628540203047) (lf 7822320307239519846454) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120453701) (lf 1044912086343794700) (lf 44535120453701) (lf 44535120453701)) (lf 1108016365720846502)) (node (node (lf 1302663) (lf 13691347020) (lf 1302663) (lf 1302663)) (node (lf 3288719399) (lf 8634031101774372962380) (lf 3288719399) (lf 3288719399)) (node (lf 7449747535) (lf 1044919782925189146) (lf 7449747535) (lf 7449747535)) (lf 16712130775)) (node (node (lf 84022336846697872777953286) (lf 8486322012608304431128) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107957911) (lf 936825693675814920) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804653068439) (lf 107764488126532) (lf 135804653068439) (lf 135804653068439)) (lf 3326235)) (node (node (lf 6375858207) (lf 15033171996) (lf 6375858207) (lf 6375858207)) (node (lf 864796144030826654) (lf 999903577189629960) (lf 864796144030826654) (lf 864796144030826654)) (lf 123710025195735) (lf 3391829))) (node (node (node (lf 581639) (lf 1053936880133685292) (lf 581639) (lf 581639)) (node (lf 12416589991) (lf 8634085132875273601078) (lf 12416589991) (lf 12416589991)) (node (lf 5436416009) (lf 101165002440724) (lf 5436416009) (lf 5436416009)) (lf 13355938164155175485482)) (node (node (lf 5436088337) (lf 1117010364392734806) (lf 5436088337) (lf 5436088337)) (node (lf 12819226791) (lf 8265105231896812109908) (lf 12819226791) (lf 12819226791)) (node (lf 101553310987325458780586000) (lf 999887084515278880) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2105565)) (node (node (lf 7896026205551422750854) (lf 7822338305145354944536) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416639157) (lf 747680004065902600) (lf 12416639157) (lf 12416639157)) (node (lf 6510256201) (lf 1071984267011932264) (lf 6510256201) (lf 6510256201)) (lf 3227943)) (node (node (lf 53330676293661) (lf 109962706092076) (lf 53330676293661) (lf 53330676293661)) (node (lf 141300197695649) (lf 1044949469739221000) (lf 141300197695649) (lf 141300197695649)) (lf 6510223393) (lf 3539297))) (node (node (node (lf 1400971) (lf 98964502642699) (lf 1400971) (lf 1400971)) (node (lf 10994736874783047434250) (lf 119859653066816) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 129207314784459) (lf 828753600967917590) (lf 129207314784459) (lf 129207314784459)) (lf 69826438291535)) (node (node (lf 14161191059) (lf 15704342539) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 126458199326806) (lf 1466419) (lf 1466419)) (node (lf 1008921229187940496) (lf 792724798580326438) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3318163)) (node (node (lf 828750302635278484) (lf 123155503644696) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 16711622809) (lf 87965628104712) (lf 16711622809) (lf 16711622809)) (lf 1558297154224275482) (lf 3506485)) (node (node (lf 1008911880453079184) (lf 119858310889516) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1017928978064244931) (lf 8191020978444014092300) (lf 1017928978064244931) (lf 1017928978064244931)) (lf 6913024035) (lf 3375481)))) (node (node (node (node (lf 1335429) (lf 819738704125280280) (lf 1335429) (lf 1335429)) (node (lf 11611185315) (lf 8265096207105371308084) (lf 11611185315) (lf 11611185315)) (node (lf 117111747289221) (lf 101164465569804) (lf 117111747289221) (lf 117111747289221)) (lf 57731273252903)) (node (node (lf 385031) (lf 963880280480464968) (lf 385031) (lf 385031)) (node (lf 95119232770189) (lf 8486511190180933402696) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 8781695096670051434518) (lf 114912724033677) (lf 114912724033677)) (lf 1859763)) (node (node (lf 117108257235077) (lf 8486276976612030644248) (lf 117108257235077) (lf 117108257235077)) (node (lf 846777897163571348) (lf 15436071014) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 120960574963860) (lf 1044936280431722544) (lf 120960574963860) (lf 120960574963860)) (lf 3195157)) (node (node (lf 1279038238836817932) (lf 963882476215304220) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1564735) (lf 1044931877552914440) (lf 1564735) (lf 1564735)) (lf 14832804045) (lf 3227975))) (node (node (node (lf 4630618117) (lf 229387) (lf 4630618117) (lf 4630618117)) (node (lf 10847144912193109417990) (lf 9150485880549023481910) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5436416071) (lf 8781325800401094754324) (lf 5436416071) (lf 5436416071)) (lf 16712016103)) (node (node (lf 1695903) (lf 963886877550231636) (lf 1695903) (lf 1695903)) (node (lf 4228243499) (lf 8265105227498765598796) (lf 4228243499) (lf 4228243499)) (node (lf 6375989319) (lf 8560036935707285307424) (lf 6375989319) (lf 6375989319)) (lf 16577650871)) (node (node (lf 100615582834835) (lf 8486367048604578218008) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802102669479) (lf 738671705165299720) (lf 135802102669479) (lf 135802102669479)) (node (lf 135254360342678) (lf 114361557975110) (lf 135254360342678) (lf 135254360342678)) (lf 3473693)) (node (node (lf 14966595743) (lf 1032220) (lf 14966595743) (lf 14966595743)) (node (lf 175926223028256) (lf 909834881834975240) (lf 175926223028256) (lf 175926223028256)) (lf 122610245099727) (lf 3277145))) (node (node (node (lf 9739988966106397196292) (lf 1116987274648551468) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637815461) (lf 1035927978309894198) (lf 15637815461) (lf 15637815461)) (node (lf 13960290500) (lf 882786895523250196) (lf 13960290500) (lf 13960290500)) (lf 129207851638955)) (node (node (lf 14026940557) (lf 14630871130) (lf 14026940557) (lf 14026940557)) (node (lf 11215908654132681342992) (lf 123159530176596) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 114912858317001) (lf 828753601907441700) (lf 114912858317001) (lf 114912858317001)) (lf 69826438225983)) (node (node (lf 1677910037) (lf 9150503878454858579992) (lf 1677910037) (lf 1677910037)) (node (lf 136902151184567) (lf 82468069883912) (lf 136902151184567) (lf 136902151184567)) (node (lf 5704851481) (lf 1044939574134489150) (lf 5704851481) (lf 5704851481)) (lf 3162411)) (node (node (lf 87046201075363972919820304) (lf 112161729380396) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 9445602264933595545760) (lf 5682263784414951669772) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 141302345490641) (lf 3441003))) (node (node (node (lf 80999653353768227677749252) (lf 963870384875814966) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129204227498147) (lf 128655746220096) (lf 129204227498147) (lf 129204227498147)) (node (lf 8634004080183119200394) (lf 792716002487304214) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 110621361574202983892762670)) (node (node (lf 12013756563) (lf 16643981323) (lf 12013756563) (lf 12013756563)) (node (lf 12282405043) (lf 136353804124246) (lf 12282405043) (lf 12282405043)) (node (lf 14698586323) (lf 909828290939273254) (lf 14698586323) (lf 14698586323)) (lf 3211529)) (node (node (lf 101165808427156) (lf 1035911485635477528) (lf 101165808427156) (lf 101165808427156)) (node (lf 12684976283) (lf 882795691481792520) (lf 12684976283) (lf 12684976283)) (lf 122610379350171) (lf 3424567)) (node (node (lf 2617548835) (lf 1008900882987483180) (lf 2617548835) (lf 2617548835)) (node (lf 11953868503918762827842) (lf 675616914617319436) (lf 11953868503918762827842) (lf 11953868503918762827842)) (lf 1859747) (lf 3473785))))))
set_option maxRecDepth 524288 in
private def p29761 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x236039808c88ff01e423f448180f21202127c05b049d0a1e03b8286829f01640a7415580b205520abc05902ad022e039808a811301cc044408f80e6023a0a9c05902a5054602c81509aff01d46bf418f80ea063a6bcc05b1af13aee16d8e3e9d7305b40ee4eb780b206ec0b9814e9c0f06ec02c816f1c0d3ad603680ed0322060a033c5d708ae019a303c607005d3ace24f84f09d631bb436e47018e021fd43b582e49c5b03447164eaf8d6e1b32171c2b901aa0b8a727c1af00aa0ca47274da18bc23682171c3bb05c51e1639387849d5b17242e585050b213aae07184f08f0f1f343c343e18dae1b6c1ee43db87c21b641ed47ab8f121eaa397c8030e5d3aa603580cb052200f403f4ea780ea071474f4ea581e600ba751c05b03760cf40a74ea18376030a38bc2d50d1d08ee02a823a814f1c5c0534e9f81ca3a7626380c285d70bac0614e9b8776076a74cc06f1c713a5e3cd86fc9d2b1cc43ce4e9382e607c2748c1f10bd9393672681e09cd70fac7354e179c2e029a6fbc2bd1bed3a3e0728e1c9d1b1e743d4c8050f51387603b82c901851e7e07081f28b6b1b7c2da4715814e387409c4711814e1c4438a88030fea1bf43cf8061001210aa742c0a70e221c5440187f50dfa1e7c742842a890701e42414e8b8f5a1372744c05b0596030a743c44d09ad019e0338e3d03c13a1600480629d070ca43ad4e81865238e273fc033010539f671d87629cf7034425c8e669cef12c402883eb1ced39e60288e77888610b273ac7ad09b139ce16a868a8e371c6c0534e718dbe0ea2737c0a70e22200c37e80629cdb01440b081389cd719542374d918baa3642734ce3b0f61399e22486f580a21bd2732c711014d398e14482e09bf337e411d4e6182ea049a3f9c8070fe61a5272cc0511cb1397e71d876a9cbb033c72dc05100cd396601b805e9caf058406782b70eb538961dd82e49c0b175426e475b80a238943e6875b047200440038e049c4b0144382872b1c49385e70b823e9cab1c9c39947658f9a1d923d2c7890f491c4e38980a69b23029c26e8d910e21394e02880c700fe0184728ce3b0e19393e077813684e701bc1394e4d8e4e1d22387c7b30f121c3a704c07301ba0a8c7044e4b83da17c2724c7fb0f1d391e35286c49c8b20343e1c8070f851fee3fe87fa8e331c6405347b7900e1eda721c6af0b521b92720c0db1c29202640588091bd91c7e38f88050dfd38fe26480c29be702b40598df28ebf200c3af47578fea1d5a71ec7491c771fd43804e2d80aa38b271cc053014e387409e4e37815e07c23b4cde90d891d863b0876905c138b601a805e9bd737ac362470b900a1c2a70dc8050ec1385e70d87568ea70154716470980e6037c04446f7834a064c05380810e22200c38446f18ea61d6c37886f70dfa1e8c70b4e358e2a029a37ac0a70e221c5437886f50dfa1e7c70bce1700c538ce053842d0e2a38c63fa879e9c5f1d6c3e687a29c5b080c11d4e2b87d614cc2194e2992fa261433889809c4f029c38886f10ece0b82712c05f000a04da3b4c8050ed1388e03c8e21898a030a70fce1d014d386670c80a68e4f1fd43934e1d8e4e386e3fa87149c331c5c6d881368edb1bdc3b64e17801210b270ac0731be51c8e40187229c27014c01b80cf02c2384602f8df5814e37d437e47358fd61cd2700ce010ea5383e0d681369c1b200c3a94731900a1cc23cdc8030f35382e3a281dc9c1301140444e0781e2053a394c7290fd61d62702c13700be380e3918e0190061bf26ffc7471bfb201438f4da980f236a26fdc6f70eb51f7640387dc9bf31d6c05386f70e3137de10182389beb200c3884df3808602226c1c6a51b0537c620a87818b3e147237dc6fb0f0137be0a3834e9bdb1a943724deb862a37a63fc8773900e1dca37cc7fb0df21e3c1de4de785fe0c7a6f2c6b90dd20d7c3684de38d260c526f0c209005d377e35886e49bbb07641df4ddb8f161dee405877a9bb3075c1df47758eea0efc37c878e9baf202440587709bab0be418a47c18f82202c39c4dd390161f026e8c6f90efe0cba6e7c73d1b9b1ff43ba4dcb85a20a1a6e4c59f083a12926e3c6e70d991f462cc8477094913de3fd87fd0fa113b627680b109ed371635883a10659370e00e802b084937061c5838f00ee081c16982869b7f05bc07881249b7b1b9c36a4dbb88aa2f5c2228bc89b730e5c1c7478390061e0a6dbc39b0db936d605880bf03e5115622a843f179900060048005000212cc21f8531085604e46d9c7a11b631fac3944daf872a0c0418e4dad837e17226d5c0b5017600ba104c20904161a8a6d4c4cb0905369e26780c29b4b16742544da38d2e1a7429e4da1898e367e0df85c49b3b1ba436a4d9b8d6a1b4a26dc4b109b51f2640187c89b3305bc07881269b2f167425641fb815602dc0fb41f583f602b40fa4d958bc2131c27a4d9387a2038417a4d9190061eb26c7c2cf0d1915062a086990a7536362f385e50db9362e2ef85db0db9171e1148616846701e41f682328b87171c05f85c29b1306fc2f084c70b9108ce24984c508f908861198221005d361e2ce86dc89d7138c27580c29b0b1a9431986370c7219bc6c1c6c50dc61fdc6c0c80b101135fe080818e9afb35f456f854715e535f62a6855915b135ee2808503005d35e610682d1049d35de2d284fb0ae9) (ReplayFast.packedGroup 6 0x3fde0df80c2901320243fb4ff580b215027f9cf3d08553fc60b28bdc9c8b39142bb4c9b81c6036c5fa4ba19932326c30e8c78866712cc2218ba108610cae195869106653fbe14582729fdb00cc7f5c48901013fa637386dc9c6f0f240de8e37076d3f9e0d680ef03053f9673484d89fc739fc3864ecd80823b327f0c07705a6030a38fc4510a2a1c7c0304fdf81d603bc5ef471f8e3e044a38ac0530e293f760758195035a060c72a81389cfb39f41394fdb851a3f6610182729faf01340174fd584020a3c1394fd38c063f4635e86a29f9f02c4057868a85e30bc41cd808505593f3615a8201051609d27e5c4c10c3610b27e4c1c101f2055a70fc1a71c3e04ea046c0dd01193f1e6e6878e9f8b0eac18383889f8716b433986e09f83133c6c74fbf86de0c7a7dec3731b39088e111831c9f771ba436e4fb98b361472097c5050b1904a6097801d02513ede20b86109f6b14747d9c69d0c213ec627f8df09f5f0b4c1db4fad89fe14727d5c6e906ea1b427d4c04709363e9e1f684249f4b1b3434b86129f471a7c30a4fa18b2e13fc28f4f9f88ee3caa2bec5ab0af93e7627f85229f3708bc191432586d20c927ccc66f0dc13e5e35f834c9f2b10647c9c4fd0a413e4620c85249f1f0e647c6c22906493e2e37585e89f130be41d0832e9f0f13f428f4f8587321b727c1c41d0c293e0635f814706993dfe1408db89efb17ec3304f7b873e0e2a7bcc59908ee162a7bbc4190c213dd62ff802e9ee7169c2bc4f718e9e1eba7b7c5990db93db62ff85fd005d3dae27f858a9ed30e5c36e4f679c920efa7b2c111033d3d8e14086629ec317ec3094f5f85020e227aec207050d3d6e17683dc9eb301b40358f5783ae06727aac4f90af53d4e02a87a31c6237ec71a800d04753d4603884bd0fa93d3e03980db01853d362cc85909e97011c0454ec181c63b027a4c3eb08922eee2168ba19d2e018a5cbcbbb172e0b1c5d04e9d837e038c74e4f4780a614cc3fa8db302793d160cb807e874b0ae41dd83a49e8700e4068845300c53d0615c83bb0e321e1c1d24bbb85760ae45dd4f3f807210f42168f3d9d2e0182692c44708a2349279dc5851afd3ce605880af1d8a3cde300868a9e6b186c33d45ef8bde1b5c2f54f339b3a36f40fb4f31838205c40a74f2f86c2055a796c1b3065204da795c5050b2a16dc2c54f2982fe053a793c0cd007e123c041476185161d82792c0c109e13c8e0dd83cb03f1181e30486069de30f441e980e11c82010c151808b1de2167c1ec4f21879607c278fc0e103e13c7615286dc9e371e942154e4f8652393c39482389e330ca40758df70e5204da1ecc3d907a21b7278bc4fd0a393c5629681389e2707fc72c8e0104713c4617f831c9e1f12d43ea4f0d81ba3852785c5e103f13c26019844d091e3c1e0308f059ca20202781c17102493c060e4814e9dff0b3c17a4efd8bf6184277dc16f03e13a8602c8ea09df3031c019805e9def0b0471a4ef58b3e1b721d7c3af01853bce16681cb1d3d369e0e58da69de3049c09780f506393bbe27e8df09ddb175c26b4eeb87ce10aa774c0f102ad3aee0e380591d753b9e2678ec49dcb0c9c11f4da785b6369a771c5fb0ccd3b86390870c9dbf18043194edd9cb639a426b4e3d9c7a077276dc48f01013b662cf851e9daf36942124ed586261dcc3c683bc9da7175c0ee4ed1839a05e238ec1390e461c72767c5330279382e3ea8e0a9ceb1f5473a4ecd8a2a044a729c1cb1ca53b2e101875f04ed3b2671d80629caf034422b8e569d8f183c1364ec585b61a32761c28901113b062f081f69d7f03c40a742a7808a036c15380889d471c8c7074e879c76396a73fce3b00bd39ee06f849f01191d8615a82010ec209d273cc793077d39b61f883ef0d4539ae0d887d49ccb017c7018e0e9caf12dc26c4e5385b60eda717c77b0ee138ae1a881509c4b05847074e179b1a13d21a8c6bf06950d261a4869b06a1384e717842c80cf01440334df980aa37e2702c0551c2d1bde06486f69b7701c473d46f180ae1bc2405c1a71c25201e0698e86900b12d47024803857238923fec0711cd516d626185b48feb12ec71547f180d6394a3f7c6391b751fb60d38e6c8fd7069c72b47e7896639e23f0c06b1cfd115622b845480c70144031405f80a2017a032c05100c901860288060830701b40c1423980aa08e2041c06b010509d60378274830b01b40c2418780da061a217c057085d10b602b842c80ff01ac03f446d80e211b2215c057085510ce02b84328863015c218423d80aa08f2120c055048108fe02a823e827b014c09e413980a604e209dc053027504de029813688d701c4235408180d6020213bc06f04ed11be038846e8fb705cc751477f8ffa1dfa39dc8070e75005e3fa80168fb31fd43ed47bd8fea1ef2390c7f50e411f564018e648ddf200c37747a790061f9a3cac8030f4d1e4e3ca87928ef31e543bc47438f2a1d0a3e9c7d50fa51f163ea87c48e831f543a047cf8fde1f823e6c7ef0fb11a5640586948f131e243e747b38f121eca3e5c7cd0fd91d463e687508f7f1fac3e547998fd61efa3a5c7eb0e951d3e40287988de720143a746958fe21a5200bc6f3002d1bbe37780169bef01546fb4e0f81de014c7074eb5834a3ad275ec6b70da1372e03b8dca9b2b038c6ca447d80f211f2048c0730121)) (q (ReplayFast.packedGroup 6 0x17840bc8c4d004a006481485b7084a2da424f8c4116772cec5f846f7888e1bda5a0c0bb015613c259dc19310311bde5a28b4f16862cec40f86b70dce1b3421f843916822d3437b8b46967743345a78b4316762d2c21a909521b12d2e02c90db02f12cee5a2843f088a10e45a68b51168e2d0437b88290ad223aa37bc435009e009400c85b72052436c119860f084a2cf45a58b3f090a127c5b4807109722ca437b8b3a96872d3c21a8ed1176e016459c90db21ba2cf25a0c05b16820adc1318b42a1bf1a543fb50dd82c614c441350db8bc2436621f8b4c9da32d3c02c8b39219a3b4459e843f0a622d342f088ce9da3016476850cd8b9e433286bc7a11c6236c471a800b027143562fc86128def00f437b50d38d3a1a5c29f50d19082075c44b50cf85863a0a866c81f0ac623f231ac6bb16f518c631a86970c61432e0198e10a193116c2238d42a18f10d484a50c5801e10ca85cc43f2172115c5d34ee1832e3b82650d0c51942065460750c5832e064460350c38e4604da85cc4572171430602c8c6f02ba313278ec4a31e3942fe27e8ed8a17b1a9437050bb88ee198270fc3290586387a85cc43f09aa207c2b185570aca175c2a588b911ae231c4188b770b3e05d47c3508d83fe4232235c3eb08d542de0d6900496d302dc011818e965f02e405b83c3076d2cb65968b2f032a2da2596c19703222cb2858c0b7015605640fc8f3e9dc302047708112a153193c4524bbb802a001c5dd503b80720184201874f0dfd3cfe02c90a890731bf43cd842a86bf1ae41af903a903f207c269883906ee42cc02c854109a63cfc8588b8d08ae2292858c89f087e350241ccf3f10721adc5db4f3f8c9e119276ac2f91da934261f38f3e993b016c21f84571711228645085430aae227a450c8a10a8a233a40fd0b3103d20e664e8bb716f620e264ec829176e208c5bd8557104931ee05d80b700b2172c85885c8976f2edc63d88cf0aca227a63dc54f0aa622825dbc8291046152c4134b7b80b2404a41cc8390abe156c45048399182159444e481f96f642dc02c881f193a2edc1bb8b8d00b2325c22380b7015607e4638816d107220a42a18825017602ac3278463082a13ca5dbc373216d207e85b837316f614c45c68165216e2edc1b180b700b6343c05c881f06520edc6ae4bb786ee42da5c6c05916ca14c45e54b7b80b2150485b80b9016e233c5c68c7b1a12223c5bd882706ca0edc5db887e96f702dc055815903b207e45bd4d0980b22d941ba835f104e21fc0b18bb707922dea63dd0b706e601642a088d9119e42dc05c80b7111e31ec684882706ca0edc43f83a11919342605b80ab00b205640ec81f918e131ee02c8541216e0ddc0b28826971b01642a088d9017202dc02d8b8d18f60594413837506ca223c1db887f0742342285bd0b3175642cc02c854100b635046438d03088e14c444f90b50d6a234430f864f1aa542d632786d2a16702ec05b80590b96172435b90b18a0a14fa857cb7300b242b60b18b58a15342948548b4500b242ae0ad8b58a15301648528b72a14f008c00c8126a14b42940b0816718754296624815d18d5428e12087290279428605b80ab03e52ede02c8b6506522eda79bc0bb0172016c35a86331e6e18d284fc05b00b21ae4183834ea13b0e846ef909b877a42663c988129073228441181d911151f063e08838a12f01646428ba702c2331a84ac0bb015613d2849c7030f42110c848c42b00120182847c65d0cbe18ba1d2c1a90749423615b8df88de31bc411d508b8d3a1a8410a5089850e421e1839085872e0e2a841c3e7087210aa840c2c504753b2626b8ec90f6141fe05880af0d1d41f624d907b87da11f283cc2bb019638d283bc573030d39c60db82c71ce141d60d680ef027941ce02981b50e3141c606d8088a0df141c1fa86a2a0db05bc0a8506b857a0902834c1b30279419e3348a44959f2b3c3368a0094072b443368a02a0cb19a4567506381c617b2830c6691571417e334895ca0bb19a44d1505b899a19641fa847ea0b319a45604fc587263f1282bc05920ab07b40bc483990322094088881c8f831f0441b810f10711f06086810b10d106763e0819ca0a70e4c36e505189fa413e35f86a29b6f1bac6db504d8d720d8c368504b837a3f82824c477095540ce2fc90329f4f184c308804d1f4d411e35f8538a08b0c1408d8322a087169c2ba5041881a106c017503f87420efa81ec047012140ee37486cea07310a469f503780e601dc11782aea06b106423150338c82184280fc0b5015201e4039901ea06307b41f148b189ca17c242ec66d1161215e03c80771dc62172427c84f00f201dc3348ee310ad40be17c810b062940b61b88367024940ae35d853ea053166c7c348b180f201dc33588b0a04b01e403a85972049409e3bc87b8a04b13fc2c8502380e601dc157502186ea3af27a4c4b91e9122c677188b090bb23e4335885c9ba33744407501f89ea12a280ec03300c239443f04c0b832e0644605501b8d6e406637486d0a02f380c09b5015828e404e27e853ea0231dcc14b83168427084410986a2a01f12e41f584331d1a11ba806c0e509e5402e02a81ff0ddd402625e83eb0c4210ca803c621086140160778714a00701c425d87d4a0030b0c0db8e349fff174c2eb8bd49ffb1ab43714ffb81c206f40614ff981c2) (ReplayFast.packedGroup 6 0x111c21c8ba486330f5418c85a31fea10d401280190bd616742cd84250046006437b812d024e0dbc64e88bf0aba235a37bc6f71692114462f46f7888e10e45a345eb8bce0f5418c85a31fea10d405d80ab00b213bc2cf86f7176e17ac0bc837503f51bde1ea84350bce02ec05584ef0b3e0c642d18ff500460064853812d06de17ae21a88a1193a22fa2f3c3d50632168c7fa8b7f1686179c62085eb0dee10d402c88a108a2115c6b28c950a3614b445f45eb8b46179c7fa84351142111c21f852b087222fc28d8bc08bcf008c00c85ef0b3639821eac31907aa2dfc5a185e7108e20542d18ff5086a10fc29585eb176e233c0ba8c4c8bd73fd42f548478fde168c7fa805917922d7c5e685d10a5a233c2f5c5e90bd61b2c0ba88d70ad2209a2f3cb7f0b463fd402c844708ae32540b2852d104e0ddc0ba88d70bde158c46743d58bce111c18c85a31fea016c02c83d5108e31e21eac31907aa179c43090c70b4610d405d80ab00b2013c59c8c3d18fe114422d8bb101a20adc6488c9904c236342788c7518de124c01b816d0356324c02f90030df92ce618c85a31fea211a597c0d1056e1f5438a86fd000a017a430c5e707aa432402d8451088e34dc30782648bcf0c642d18ff50bce33c45d345e7a18e0c642d18b3917620f547fa85e710c21b746c686e71719218602c8b2e889f2184222844f1779179e2d18bb11fea01646878b9b16be14b436e80b9016e1b2c37585e711ae223c5bb856907762e744134d0f8b463fd4678c52b11a5338634e861497631b6485785ec96730c642d18ff500b22d245d88b38986f02ec05584f50dd61b741e785ec968730dc2238b42986f43645a443d586320f5461b831b16fd31362e98b78986f1b642d18435017602e405584f50bda2f0e1cb8d9287ab0c642d18ff5086a02ec055805907aa2dfc5e18ba716b213d46c6817d185f43745b94bc396fe168c7fa8435017602ac02c84f5088e32142968165104e36340be4b7f96fe2ed622384571a7d0f561ea831a902b111c3f7843f17ad0f5618c86dd07aa10d405d80b90156098c27a825d05ea1b9c2f38289102a111c18c85a31fea2e325d8c53311a52e3618c80590a56111446b88d916fa2d9c72390dd0ff20dac1b0877310d6375443f4815815610d405d84f10b463fd402c8815165f2d7c423c52d11a520562428753093e116c02c8cd919e2326461b80cf02c200dc72c8e5101051d4e228845b1ad11bde2d18ff500b22ddc7ff8b5f0a5a233a18dc2dd04c6115418d8b8d17910c6e222844717ad0c6618d84470631177e1018df886331bdc626831b0bbe10d418c845108ae35945d88d3e8bb70af43a94319989a1bdc18d88150bc2016418c817d212e20b218cc31b08b6313437b88150bc2176c2ef831919b2211c36e8bb5165e357a5dac0591932069c0b080cf00b6433c6884847804600641b08bc30db9211635f901486330c6c22d8451189a1bdc40a85e10bb6177c5da8ccd0632098c692431980b2324402d8d0b0fd60ca46ac86dd0046006418c839706f6049442388451a2e0a346174bb5815610d405d84f1189a1bdc18d88150bb6177c5da86dc993b15442a288c6976b1bdc18c802300324332410c0d100b6338460a803705223f8c3f048158bbe10d46a0845108ae359c6b68c9d21b617b22efc815088e20845c685df1a52116c1318d70971b2cec13184571a4d2056223805b1042205468785df169d20866a084570bbe34fa40ac2b71042034422d816508ae20540d98e82902b1b9c37580b9016e20541db8b8d10120d844184b8d86c220ca410c059192e115c2ef8c94902b356c2ef8d5c8637313437b843500b22e3418d87ef16fe20545e48b5f179a112c5de8bb10dd61b9c2f1826316ee2e6c0b18821176a0eec4494bb5817202dc5cecbb306c20eda40acb7f0fde2e3421a80b9016e016c02c843f08722e2c5b18bd7178214c45d886eb0dce178c1318b79173a058c4108e1f102a2ed444b4e1f817202dc44c8bb587760d841db8bb4902b035402786a51c8e1fdc6c086e10dca13041dd88151c3d2086410883310620eec404c8091c8d2ec65d885f121b71b74857c175004600645e1c31902492ec601280190a362e662ce842496ff2e9c21f8ba8863731345c6805b00b2177c2f0831b174e2e145ac8b7302fa42bc22290dd1d7a20cc41886a51c8e15743fb88251b0218d4370862110550c6e21a80bb01560c6c2784861979a10e45e1484b872e211e055801901110c6e37b8c4d171a436c18d85df0bb6211c5de844f0dba2e0418c8397179a098c5cd80ab004600640928089166a0a4442248478bc2016421c844516ba2dd45bf8bc302c6098c5cc8d8b072e02ac00c884705220224599484790360dc41b08b2f10c2212c42383a117610c6e130831b0046006409690e19f663ee286dc6f7189a2e3401180191b160c64866c41d02592116422837706c2217c4238ed18d5635be3b48dd4999f008c00c812c971b3fd45c688d2993b009400c849d0a361092631cccd0886333a626d0cd11cd310605b80ab02ea07ca5a8c7731ba92d3e02d8c9d1a192d2e22b8cee9677115c22d8d6e8def1bdc5a48b3b1687115c6304b3b8dee2d246318059187a10d405d80ab218e17840bc816508a2317c5a188270a8a20947d08b691d66310459d8c4c96872d2402c8c3d02ca))) (q (q (ReplayFast.packedGroup 6 0x1bce5d5852b104d0fee02c827316b2013c18c810502ee30ba1bfc0bb01563aca18dc1b5051f14cc09c4273888e013e139831900b2013c642815d0636041421a8bb502f642542f08ff5166a3502027c31b04e60c6421a80bb01560fec3c3804f02d6115c22d8d271a5613c44508c19018e00d4242828f0dfe017a147c0c700b231fc02d8cf7006a1c2c040808304c206546728cad051e212c6898f13070a0ca4691404f8f0e0c6c18c8273006a2d040ae804f06fe22845a78e2d0dfe1bcc1308b4b03fe0a4c10c437f815600641bf808a809f2d04075815d01a2041421a80b700b6013c4108b3b10c2116c6888d6b056e38b437e87231e5a357c1e48ec1168635c2430c0250032124c1198fa1084920865a0815d006a10d44108b4f1c5a1bfc37982611696218422b8c3290c307fc1488218904302ec05584f1092612140ae80d1006a017c37e86ff0e461c2c1308821056e21846ca8b4890c3020404181950bce0a344308ca7070a338a5a4c04f186a30c45a1c1b520052d060688035086a016422b816b08b6325402f8c990dfe1c2c4508bff16821214041829104c231d2450c0ab0032127c045486180b231d467680eb1e591e1e18d827306321e1c1fd8d25086a02ec055805b00b205ac2288c911a1603ac71686fd0e4613d402c8c9100b6342c7968d591b1a17841be8d67196606c478a481784ba184a3c3c45708a235921fdc263086a02e459d8bc3017602ac70b437f9676127c3a9431b84e60c6c663837f1986116c1318cd8875306cc867437f8632016418d8c6f01d6016c65e8cc7020a09cc8608e2d056e1bf43af87231e5a332c1bf83a9181e32841c28fdb19810ea618c827306360414860805b197a38b4382876d056e034405580191cc602221bfc05918de03ac08290c100b632f471686fd0dfe1bcc6fe870b01a200d421a81130a220dfc66a83a9199a114c1fe83fb19b2020460782611972402c0388817092e334a1d4c02500321094242849f0102303a1bfc05b197a034421a80ab004a0064269844d08b2318c66c860f084a32e424281ff010208647618c0e863709cc02c837f16860c6c1d481a708ae32521d4c2730632059c067803500b601641d48d0d192a349c0758e2d0dfa228439185cf16921fb21d4c2730632059c06780350f0e218218dcb4304e6033c18c803500b20c6c3c38b6b075232125b5c31b0f0e09cc22c8b430632033c01a83a916d51e1e2e7878696d701641318c9886370dfc18d8d3e96870dfc139831902ce033c055805b00b200640cb81911686343464a8c33196a069c044828916d6382414e8cef1a3239640ff82bd1cf92dae02c8c9500b63434693884b1c5a3a0c37e8d5b0ebe0e147ec8d18839f073c16f4b5f8b3212a25a1c45704e5212e15b82c3057a348c1c28d128753069c450437f80b20dfc0d381a50352319c645837d06fe069c02c81ab192e362c863437f886a02ec05584f504e60c640b380cf006a0dfc73f874886ff173c139831902ce033c02d805903ba065c1d48c1519422ffc425837d06fe30ac78c8c1690970c6413983a9032e059c082805917fe362c61a81791fea2cd21d4c19102ce041405b80ab00b2008c00c808b093e125c42583a9031e3cac2288c911b16359c0bc8b358a5a209a1d4c451196509ce18c8ba704e60ea23c3c5d5217112860cb84a08e3b0a7c04444a1819202021d4c05916be10d405b80ab004a00640af84a10a22155c28a855d177a109438e83a90b3a07dc0f9837511d51c7602c8b5f02be041405b802302f22e34413882916d615042db818e87530ea436e83d703f6178c3738ff511ad0ea602c8b5f01d6016c5c480bb017230f409c87250e56386c3c38dfb0e3a2dac1be837f17662e5416183290752080c13b82410ce2194430c868f179d1c7602c8b5f004a0064212805b171202ac0368fdd166a3ea424f8089178e2f2415082a509622e6c5a180d92009128608280b700462e04250818f16d5128602c8b5f02be04145c0871d166a03ac05d80ab003206b409c87250e62022c0448b8d09422e7445f852520fa2f1c1cb90770dba2f2c2f18d9e973b01642a083970dba0f5c2f181fa894312842518bc908962ef25c6c05916be057c0828b7702f2064440c471d80b22d7c0758b6916d606b438e8c4c970301647d088bf0a82168c2db881f054f23042b188c684e70c6402c8b5f174e041421a80ab004a00645c68b9d1792057c22a852d0aa215142258bcb177a2e645d285f1176231045d9827316d62da47d08587072e022476b427380b22d7c075805b17123cb43928dfd1c360b0c0558019189a2cd4153808905422e041448b9503fe09ca626c03b032a044a620c37d16d601645af80eb015600641cb8089166a00ec0ca8fe702261c843994c3d80b22d7c0d981ad17660df45b54bb197321b725d2c0590d96178c0bc88309733009400c859b17312e7618c805916be2e345ce8b7702b603ac0828435017602ac27884850b3a05e42a288250a4a127c59a803b01923b825cec05916be17842968bca97271a742914b8d80b22d7c5a4c52d0a96154440f88ea968f016c35d863296870adc15e8b9296730ca43f548a182c2218671e805e908f1bf402f45e78522020a1eac3271c090c6621a80bb0156009400c83d50bce0c6437b849d084a166c27746f78bd62e9c2288d368bd7) (ReplayFast.packedGroup 6 0x1be637c86c49c3f0e8476a4e178ce21ab43704d95849636524e4c66b1391382630b861308423dd26f4c293077935b635e8d6c9bc722845b44dcb83da17b26e0c2f90625367e1c9830707560e2a6cac6bd16d1364e022808a9adb092c3194cc1874233026b4c50d031a16326b3cde30a2d357635d862e9ab739e44094d59844e0aa24d7c547135d34de6dc83890386063a5b1cb630a8134a605884828c6f1aec31b4c79873631e2693c483098a12b2692c0bf076d253e5508567129d348e03c851d0a3e0fb47524d1986b60d2268bc39b1f75344e07981249a1f00944544d0d873e0cb2273c4e70185342e0a3854099ef1ac41d086e2863317d4353831899e337a472343f587ea0fb43084c4d989a203a677c5590aba2a8a676c69d0d2e14e2672cdd70dc5338e20b903299a70d34665c1c1198f03e40c74cc381c613d2660c7751ba932f61fc85169973075c0d04c3385da30ca65ac6b70a7132ce3388aa8995b19c45714ca78a9a158c5454ca189f2410a64ec02f061e1fbe28486a288ab1fbc22a4c979baa3f1c1e04c9581b239d2649c3c11c921b12648cb4302f931fe2fa86710cad31e617682b098eb105c30a4c678c86184a631c42118bf08c430a4c4d8ff6391a620c9bd02222ba261ec1b90185219e0128866986f089c30b4c35844e184a619c227056130c6012889c985f193430b4c2b81e604b260cc1d71501305e2ab85590a862a6260ac54d12c1303e0dc81f697ff28b43388a3297af034c7644bd583923ca2033c0d300cd2f460699092979701ac83c4bc780aa40025e2c0cf1d710cce0698332978706d47a34bbf89823cd25ddc2c31c9d179e0708f22807b00f42f34753888e1d4a5dbc1b120ed2ed62cc9048976713048034bb1819a3b6a5d5c2cd1ff52e9601d8f448afb13ec2be4b9d819a3c22402c0d71009200e06a88028ffb12e43fe45b5836e16d23fac0570fe91fc601987f0909707144254b9b838a1792153d029054d128601d84a0973306ec8364b958742377a5c6c0f91e612e2e0df8ec08fc3031c3f04b87873a40da5c1c6e71d792e060e28f3a96ff18843784b6f815e02c4143802d08fd2dae26782d501852da6183834a96cb193c7de4b63a08e381a388c7110006003c7f94b61977608f25aec69f0c652d560b090ce96a703443784b4f8d420d3a5a5c301072a0e2a5a4c3e7085d2d0e0aa8ee902fd2d0606f808e96770a2c1714b37899a0b5432e86888de32eec3784b35899e072c2e44b33840641aa596c0490259242648589090aba244a590c59b0a3d1ace35986a90d5e2c823f7cb2d0fdd2cc61c782991b811156596845517ad2cb62238b3a965707fc161823891d713fc2c648cf8c0a00ba460c3b707260e3a450c20d1b9521860dd80db1df5212e26585870b9120a6010906f05fe0492343c205049d1a1634280c10d0d208614082a8903339540c34817808e022240ac44b091e00fc06684b307ce2054841879d1c621d3c3d884010ab6135a40ac44b091e00fc06685490a9e10047b884d68f0f15242a7855515c11bce0f98db703e117ae2f588c10a9a22fa2f5c5590a8e233a1bfc4f308bd0c6686f86c484e720a402c85430ab2209c41890b30a81013e3109080804b0c640278273004a111c02c8105086a02dc055843f08722d8c5ae886106fe2d8459590c7173217ac7fa8c3716ca14ac37988d70dce17b41bb81f08de7016405b80230aba2e044668573031e2d4a2f5c059020a17840bc8b5502d217aa31ac263102d17962c3818e89df069c06a8714884f02e4055837105e90096027844700490a9e02c8541017602dc31a4025809e0c64082843f087214c42138bc109de009446785630bc9009621a80bb016e016401280190a820a9c21286359f4217222f2c273086a1bcc5db44ef809e10e421f84271782205418c815f0a6210d4277864b1732041402c883111ae05e42a090290bc6210446386dd02220e5443944ef809e10e421f84271782016c5c588150632057c2228531020a02dc02c80230aba2e0427785412052168c412860f1192415c5c18809111a063c0ff83a31c9e2dba277c105017602dc05580590046006441388cd02f2063c5b78fdd166e41f4044808b17a20e5c2b98d870bc62f52213c31902be013c222853104e6041402d8059084e073431a84ef0bca178482b8ff5111e0ddc46b855d117e147c34c86a10f0e0efc1cf835310fe0e8446c47878f1e1fec72388d889df10d405d80ab09de0a9c46785630de70ddc46b42a780b2150485f85a3103e0a9c2ab855d11d518d602c88270a82168c2f08786884f057c298843901d6041421a805902f2209c2a085a30f0e16dc3798b75034e04e4392872d0e161e9421386348de70dfc5b486f28f0f20a440f856310611bce59688188c6b10e421a80bb0172016c5c38635105618843468bc48c6b02ec0558619086613c400483eb090a12845df84971665109e02c805b084e20ac31a86bb104a14fc2ae869d106218fc31945eb832e20621fdc0b7015607c2139c31904e6057c0278059088e2d62139cb7f009e17ac21a80bb015613d43c38485063209cc21a837f166200ec02c8b5901d61bcc5b983fb034e1284293870d0e4e04e2379c273009e0c6408280590bc205ec7fa86f28f0f09cc0278319020a10d405d80ab00b2009400c84ef084a40a41fd85e102f6)) (q (ReplayFast.packedGroup 6 0x448e44f85a9115544861e4912106e220c446b854f11cd44861e488d711ce02ec05b80590b96447488fcd410a62321a88ec9070b52235a88dc87f0b5222221ebc6b7017602dc1e78d0e87930f2401288a5017602dc1e7cff50b92106465a43c991ce0f241e783d6a23304b40bc43d780b2008c00c9119025a0f5c0bd51198ab220921ebc55906e220921e7c8e70ace0f2605d80b71fea172435b88e7118e333c1e4855b10610f267fa869b00b205e40bd83c9079e0f5c1c5857f0db9445e02d80590d3e1a5c1a75115970a18845d34f5f872e3d7a844cb930c29084e16a8213211130ce1cd8c3297a312cc5e8511182b64442410c397104100f6065803c974b03245d2412f8b2a04ba889c3951f192e660788b989c33014c70c4f4183523d02765c2bd1d95435e02990d69c271884709804ea223069c524510f889a00e403050b78eb21c0c02f800704753fce0b08bd1088636c43f68013000a3fca808c06d216d39fe14a90111cfd44362cd85f084470e74111510b8c22393c820510980961092883c0e31c7d3d9e7b386c4a20b0b3c7fc5103828e05ea880cb230cd22b4a87fc07300f212aa87ec14b21a543ee0a5853ea1f3052c1a750f7951a1fba87ac6990d36040a879c41d0c2143c62fc8d6ca1df17f42098610a1db17fc10e824506120852875c5ff043a091410a50e98e621bfa73cc62d0d45145e27c8516946f168c2f6496b946e25aa583c5ff043e184a578ce7915e22c1a57cc5c309a1296e1838a5a8a0f1afc28346b38d662be2855c567156904be2db812e9e533ca44fe50a5a14a2dcc8558b44a1cf104c2808522a1cb01d403b838ea19301e486450e383960e2a86fca8d209d437626385caa09f141482750db85920b3c33150d9838205425d8c03f176143360e080f9029d43261f6802e949303ac09c43f387e611f251bca490ac628da3bac775062513a605684e89e6b3cd42c850c785b61a3a7c4c6b11f11430629990b6a173150460b4e2f85fe413a715c473094928fe7158348947337047178f88946f28dc51c8559147d3c6635e8a8d0d453c5678c8f14a1670d3c803c0fd0d453dee2208459174d1fbe35f87ee860b0c0c182802e951b0c245464e7b808e39ea4ecc9d913fa155c4f64f45839205f2546c30b005d252e4a589470ace2a324a5c5610ab2252a597c055165d2bc62d48af095c33dec7a2900715c123b68228323060600ba471c8ed11c6169446c50479192150c46c4def8d7e142418586a294b71afc6f74973a08e1afc350834a92d7296c527496992d225cc2d5896a8e23015c38850af8efe203a853c0f501ee1a8a84dc0b1017e07e257cc6a715f1313662690bc875f0eb41d749d18aaa25924b3c9672136157c2a48a98922f27442ae8561122d27464e88569123125862ae856912c12a4654885470ac2246a548c9e30aaa24624b3cadb12ce154c548509b92a615144b749f593da27d42a48922a12f14fc7808538a12b1a94849c6a91601299635286ab14c94206373904ca0f302bc05683b6a0ef121c5eb506f84420c72836c3a10779391606780629ab70e846ad8cf6919f1abc2d584fb1c8a1b82274c0b10b99138627484e10185180e30188ce848f1814123506b8b5615da716c40f0a4515de3fc87f70f86360471685769ceb0d6c1d58e74a0af15342ac89e28c67180c31950498e1e135a81bc5610a8e25aa813d0270a2d40ce26385c4a043029c3df85ae9ceb0c1c73a8b68a02b0ddc369500b8b4e16a45774fc7972a375c6e049698b4e16a44b4450f9bba3f1c18a44e789be139a016c02d0a1d401e2b28a90997b13e41918615020a32f2802d00d01ca030417a500181fa054a6cec0251149141e28386a286eb0dd46ce4fff8dd2150c2ab855b152e40844a846cf86ee1b3a7fdd0410c213f9e1b186d29f5f0e3c7d7838a9fc7132c23f4fdd8bf23572123c2470c653f6e1038dfe956f0d747c049e986e205fa4edc9db0cda19a44f449db956e19ac4ed4fd18a6a1a8a4fcc5f91fa127764ee89f89fb308ac30b4fbd882218527bdcf7b1e893eee2ac855d0ac2252a7d6cae50cd627aa7d4c4171df53dee2ad855f1549296e52d8557147d3dd617c86ab06593dc6703853a949329242ae8a389e8b25e44a9855712cd3cd626585ca994f00944114c179e8a305c6538f349e8f3c241c44f459ee23d1c7a24f7195ae2b842a88a8c9e8f151c2ae8a929e8b2a942a28af49e770dc40be4f3595b6152c5484a5f8d4a1aac3538a5e9e6317fc10e8614944b3cc4497855514493cc62b3854d12593cb61c5838d00ee3c22794c9230a9e27d2791c07500ee0e3278cc5670a9a158c4a44f159e2a15542b48a929e2b252c2a8896a9e130c34187802e9a4f349c2554dff85920a1a089c1131bfe077277dc64d0c213b861f6847e964b2c943358a069407280c334866b13bd3b6e26a8aaa9daf2c2c33589f69dab2c8c3358a049d9319a45624ec38cd6271a760c6990d993ae61cf8eb3a1361b8a752c5ab21792776335866913b9366e33589fa8c8b19146cd4e7f8f1a0f02629c1f518a5378e7e283ab1bc532d62cb8fac958f13f465a49f9958e19b44fc4a958a9a158c54a4e7d821607446604e798b56169c57a4e7591420e22731c30720a1324e0eb8c929cc31a7c1c44e55820a3752727c5ff043a184a71ec6bb0d4538b66f681811ef5) (ReplayFast.packedGroup 6 0x467e1cb919d04fa3d1a8cec02f031a3cb28cdc5fb00560a041878f631dc636e4266818d08f9466603b80791dc5317e2118c5ea32f0a041cb8821232b0abc06e808aa32717fc10f8f8285fb0e1c351410785fa041c18a4ec5899a3b128c8ce510fc145e6518917915d108f60ff823ca31f1aac3b48dc0a31b1e6c3dd518b9d2e23428c4c2811f89461e74b80648f2f1e6c3cb517788c611948bb9185893e3d2a887c0d3221d460e2448bd6998f331c7d74f678d563d9a8c0c5590ac225da8bfc56112f945f61b09102a2f704c40bd5179821e260a8bbc0df08c92236020888ca2eb1804331517383721e7a8b8c0f3173545be0688e588123010c048516d820a3e1a8b5c59f083a147287bd0f7005d44162679104a1c7071487151698a0a0fca897c0d1225d077e2ea81dea2cf014406882b5014d397e72f8e58a2cb1afc0a3853ea17b169c85e411381d6069c08951638b2a063a781c4fd1f0e14740258f02a2c340a42cd915f809614728aec07705aa441a11fc2c3047d456e32e828696ff13045bf5159818e018a8abc1a901ae1c6a84cc59f0a49418e84c903e8bd3418c2f44edf8d163b7c3464e13840613047095155806e0182856c16d2159454e3759052a2a300a4092514f806601fa8a6c0ef0271452e7c28124a293132c2c3907aa28f132c83d51458ae2063a16fc28d056a0b7a72fce5f05bd450e298856a9e0703c4781514187d612e4216513f8066018289ec0ad017e13c289dd0290dd6166c0bf85ed02f2147c1ae81c9227303f40ab5137898a3b8289ac1c902a944ce0268413005d300e037806d180539360d38e4d026d44c60ad8beaa25f0ad4172512d87260f7a891c49309e1447e375859b20a5447667e83291a5942d635c83632169436637385f09da7035c76950d18bf218fc30950b181f2436284ecf53085a420e0079047802a37e2776c43f1dd93eae335867a98cf17e4633467f898619fa7a6c4771e9905c60b8815381e2054a783c4b109b13b3e3738eae95231adc369431f860a00bc08b831e93fb0e5419149ed899611f248cca91123a156448c492393da27f42ad89229523159c2b089e493eb2a444fa4e7385ba09b26f6c3991bd939be2fd8c669c430e641148dec9bcf142429f435586aa379a6f6c3551e2137466d485389b0b01348644d7780b23cb407c802e94731ac451c4b53856e2d4a66bce9d0a7131c60dc807501c63882637c1f303e216741ec4c4b81b213625e2c0511cdd2d4606c82e109b21ecc3b748fb806a03b40c880cf030a43a403048eb836a14b452448e3897e420a470c07705a2030a468c4b907d610aa466c0ed034a061244cc45109163c1a44bc5d303562f1238fc0f917350f3601a871e878b0f341e286dc911f06d4767488d87ce10e428a840091171974739483b81be131424b808b004211f241bc64d1ec1204632687d38bf630d2329c5fb0cc517ce2cb88ea8bd7034403144f7842e18e413543cf8c023d8a1e4c6af1ba2390a139c37f11ce01641e4827302f60f3c27b854f1062449440f44f780b205ec46b88270da21ba485843cf80b205ec2a68567104d09ce1e782730d4a239c01283c900b215342f58567113e3e8441388cd02f2073420c846308be18e426986c509ee1762139c8e7079e09cc2d4881f11f909ce47383c911ae207c4668fa1117e156c1bb8272879f0f3c2f98377120d17ce1eb88d8879f2364473854f10650f261e483cf11b2239c02c854d0a9e241c419881f02ea14b429585d318dd0f3e1e488d906fe239c02c854d0a9e241c4198fab03f605f21e4c023003204b405d80b70b960dfc473805b0792233440f83cf10d6235c2f9887f0fa6194c4718d028fa704146f68b511019194e2f991290ace0dc441345f380b601642f98653073e0c1c1a94653804a227c6f688090ace204431c88270fa611941ae84d31076223c0eb85d88be7016c02c8d411a060d2488b839f1012361430f88d0879f0f24466881f079e0f5c470881f11ce17cc2a788308be702ec05b85cb111613ec47386af103e041441b888705f237543b88d811ba61a543708d770be6194c33784670cc223ea445c059223d20de40f88e702ea0d74868889887af153447343cf903e0f5c47343c987920f3c46943d78a9a21ca1e7ccb511ce153440f84191a1d0f264738cb5004a1064891437f86fe02e405b83c90d720edc35b881f119a239c2e9805903f60f3c0bc8fa1224a411c3e0854f2252312a1e7c3c903f60dfc02c8023003204941bb817c86ff0f2447380bb016e0f5c2a685590ac60dfc447888d079e222a1bfc8e707ae15341bf83c903f6239c1eb85670ac6156405d80b70046006435f8ff50b9220dc09282a7104920de7fa85a300b2008c00c8179025a32d444b8837083221e244bc419115520de02d83a1172a4274404881305ba18e43c98269106e085c7e343d78792239c86888730792225c42081fb07ae226646b88e7017602dc02c911d0b9631c42988cd687af1afc443890719820f5c08888c6912f239c44b881f0d6e223c2d48898906f376441b5129911e0e8443f512188ce19821e4c3c922524482895c65d08fd44a6473854d06fd449e0888dd486ff009444f8699017602ac2f58df106fe009420c889e91c701641948c86919b239c47185a90b4e2332892c8330b52209a890c3c911ce0094890881f16ca)))) (q (q (q (ReplayFast.packedGroup 6 0x2d565f1825f17d10a3e1718be5051e033c5f081bb037206f45ee8bdf17da0ca49128e0f177636c4003870324550a3e5aa82e317ca068c5f8861f089242741618bed24520a3c7018e5aa45306f40e38be102c22f725aac09716aa2fdc90cc4bf17e12d561718be5034607240e581bf17ba2fb45aa8be0a2df3fc459442e39652489490e82e322b7034459442e3a45a068c05e8beb04a62ca45f1805122de48a43828bf70eda48bc5f682b920062fcc90c8bdd03762f841dd8b3b05c6487c5f3828917f608348ad5219a45e48a45fb922d0e4648645f081b91fbe0c6c5f8522fa45a1c8c5f8828f8346071c0e181cb17ba3f7c1478bf6a45b1bf48b78b28a43f0aec172516fa43e2fe412c825517d245bc5f1521fa43a034490f8e5aa457487c0324e0f837606e45ee8e0f17bd47468e88beca453072c0df921917c1489e5a48bee8f7f1efc3d052259fe205b40dd8be0a447096c5f252218a6610c290fc44917e1487690b8be8a4373cf45fc428b96522fb41dd82b9019e42445f180371cbe0a241458be7041a35e41438bf10c3219747a48bf2a4332ca40678bed242e2fa4401876b212238ec72c8be2a42f095c5f551878c3611248c38430a2ab034c5e242c185822fec15a8be906664552909c449014a0254159805b10ae0fac90986191af2093c3438be700522f8c15a803717d2018c37e879b0856149c90a8bdd0a6645546d38bf6a42b071c0ab5213812a3d2401b91fa96c3112430f8b60a4230384750520f89620fa4236520d84b22fa2851cbe90483098c5f540118366014c19490a31c6a38e43ab80110481428e005800d214541d616b8fab17c91ca615982cb059a2f945f68203065209043949074a41748140f0480b97ba0d0c5f6433396522fc43138bf9018a00dc22480630dfa1c14199876d17d20b8615a82e0866703945fa91eb01c22f840728bf5018a02c405687230f3600dc30c806f17e2110c19987e723ae149c00987030e96202c05082bf05822fb45fd862b0c5a48245ee81610a6604dc5fb83271ca6172c1dc85cf03c148261a18157200f03ec803480b80a2202c3ea8bdd034a06a45ef8bed06863f22700ce0100c545560728bf523d62fc40708be1165205840d3806f00a203945fa80c508863fcc299915517ee1bf471d87d523e20b045f68ee717f5481e1e38e52a40b05640b0814f17b93fbe15a8feea3b3149c29991d8a3c7478c59447ef85ae00a407f92050d461fbc35d824ea40b00a416b862b23a2093a901c79b23a235e45f886190c4e10c4900c44917f1364625a8d90a3ff05b472d51fd839619748d585cca3f72fac1298be2a3f3004c00a81390e5208ea8fbc7a10f4636c46fd8139002208ea8fac44316c2186434651f383520ae43ea51f180de0afc71a4f2f9e5e47be0b98bea9d1f0adc15e8be91d1e2f9a8f6cbf523d712cc5f84f2f828e04fc0a18f2e9faf39b47eb51e997d60cf45ee51e786862f928f2c1c902a1478e21f8be901b200dc03186fd0f363eec5fd84cf099a2fdc5f9852b11a147861458be6a3bf326c59491dd887e00dc8eb51db806e3d228ecc15717b90f4e1e98beaa3af034c03151d581b21372170c28b05c1474e19e8beaa3a30ce45f551cf80aa1c6c6fc87ab002a11ba2efc06f0bbd46f65f39137870a2f7a7d5cbbf16513a0e31084c11c621d5c2168c4b802a013a5dfc0d9058a110c5bf47d997de1e9e24991368edf2f747f88e828ecf3b9c5f681af03662f7c38f8bdc8cfb384c5f5463d8576036433e82e10c3612cc31e87e91f5518f630d84410fb218f233ec61b08820aec06c84b30ed61d9c3b78e310f4e1ecc7e58431177e19f462584dd07ca0fac2d48651090a2fcc7f18bf69f772fa415d80d908862dfc5f28fbb2123094c5f54fbb97d23eec5fc8443057612cc06c8be3006e018c37e87070f4e1ecc5df866918953eee15d80d908862dfc5f28f3d84b62faa79cc447165138de16d91bd218d384e7098be11d6e05cc07c8bdf035e38dc5f64e13834a06ac0d48bdf17ee2fb48668fc902b2149c5948bf1088e384c7188e3b2121384e1c28be70ec6384c5f2825304ae2f8c7dd8be89c273f241c28be717e2433459484470a4e056429a853700ea01647098bfb1b4e0e0c79c86a29c27384c5d980091e7947360278bf0a39718841f384c108653eee1008fee95c32b844a5c94b1f7615a42b189629b73242c486855912252dce343826e94132dcc0b28c6a93ff28244ff855913dd248e1cb8db89233246449151c9951a3e5a8e3c16102754076063901ca38b010c09651c3809604b2783c4871e0d1c3e069845709ba39a403044d98e1e13628e0c71521ae46fe009842a9b7336e40e1838883cb07942f751bd8d3e196c46051bb83b2356a71ec4fd1c793cbe0bf8f2f02f146e61148c66916f22dc33488f8a36f01f408881a0871b01e403b8075071a0e4436d86a10b21438620c90e0a1ff167c20e90fea36b106478b51b38b363e42831d063172943961c990e4a3631a6c34f862e998b33140b08c809fcf1ae47f351af860e43925e7c61f179d46b603b8075060e36e242bc07700ea18e442b8c350d3e36e25aec69b16b946ae2e585950b2146a603c80770ccd469e0c981dc9d5f1b5c7574f5b87363d6a8d2c07700ea0e5c1c651a38fea3a5674a8bb6a34304640a0817a9727167c20e8b931f05) (ReplayFast.packedGroup 6 0x1884260859317c206942f34593818a326c1eac43f16fe2ca207ec0a70d1a0a3c07c80fb01fa0f545f6868b0b262fcc30c865b17e1164e32c865d0b261a8a345c0a70d15196e0138023051e029c06180c504262f9407c8bdf013e12e42f381a517c2326c21f86f11651179e79c909c8b270d1446040a7814e0f545f6821317ca03e45ef80fd1c1e16d45fa8bfb098e13145f88bf70b262fcc3108573165203440678be917c214ac223922515da2a6c0a084e30bcd029e25783d517da027c0538beb0676384a053c4af04262f9402a80f917be01b404f80a70e3238d439a8dfb1c62196c5fd86f5098a2fc45fa8621189612bc21f842c8deb03e45ef806d013e12bc1098be500aa029c39a865b17f638d471880e917e62edc5fb84c717e22fd43108e771651196e07486f487ab03e45ef80e907aa1cdc39a865b0deb133c266837b17ed196e39b873507aa16d407c8bdf035e0e7c1098be500da03f407d809f00520a3c3e5861917e22d545f386f50cb6194432e8bf717e612fc2b991ce96ab06bc04f80e90056080c2ef85db030e12e43aa857117e6386c241865104ed196e37a865b0cba1a8c35d91ab0a6e17323e5c68d07a91efe241847f0b32163239bc0fb07aa03e45ef81af00da027c1098be500aa16d405384af0eb20e7c0148bf109722fcc34686190bb62f9c32e86f48b6b008c013828f018a383c06184c917e90f5607c8bdf04262f940118027051e2fec1ea80c51c1e030c5fa84c7098a2fc45fb8bf30ae614ac80487bf0b690f565fd80f917be06bc1098be500aa01b404f92351c6a38c41ea852717e2188433fd04708650f5607c8bdf00da027c0d7821317ca015491a87190f960f545fb867f0c422fc233fc6df013e19fc328873687ab48d45f8821317ca188402a80f917be01b404f81af1c6a38ec71883d5226a056479c8b5516510f561098be50c4203e45ef806d013e06bc1ea473781f22f7c0d7839f04262f9407d809f00521bd45f392350bbd1bd684282868427474c109468f89822ca47dd844304b21bd430d8bf884272fc407e80fb0052093c3158bfb0c3203e45ef809f0d1e2ca473c821303622fdc26584c717e62fd439b8fba9cf313040748e0f01a22fd45f484c5098e09645f98bf717f20fac2248e950859084e3158b2917f6130402b861900da084c73c468f9652009c011828f0186031407e80fb0052093c3158bfb0982015c30c80f917be01b404f82130d1e39e637a8e11089200dc5fc87ab84aa2f8a347c02700460a3c06181b1034a2fdc5f08c9b1ff23eea109c62b17f6130430c806d051e05640aa86bb0d4618945fc84490cfa1bd204fc0290566027c3478bfb0f56093c1098bdd01f603f43154213804e0acc011828f04261a3c5fd8029013e1eac12786810186189c5fc861917e2029405080e91cf24744594844923b604d40b0843117d62f843d282530e0e477c5f151db8a6204e28e8c531027939e601382b300460a3c109868f17f600a404f87ab049e1a04061862717f218645f880a5012a1cb46d887a50e062cc4220853108612cc664d8be1165205842248e5a8f57027c90b8be90572474239bcbf1049e094430c825917c62ca48ed8bf88d1f1a3c04f4213813e084c5fd868f857648721bdcbb717e50d1e1a3813c8427027c15980e900520dec26484cf099a2fd45f88bf717e61a3c1278327087e084c5ee8533111e0d1e6d988d0842700a404f82b30d1e093c07c80fd068e0d0c5f6821324651a3e1bd8bf1099a2fcc1f584cf17ee13245fa809f014a03a4015801d0046009c30c862717f21104216879d0e623c245db862b02022f7a1bdc0270566008c04f802b003a3c241bd86890c5718ac73c437b80560acc074828f01fa1434080850917ba120c5ef8bf30d1e18645f891a30b9a2fda04fc2b317ca0b145fd809f0d162f9415e8be705862fb41c2802b004e008c00e8f09013e0b145fd8029051e196c1bd8bf708de142464e8537020511be8fe850d0b990dee5f282bd17ce0b145fd865d17e619441618bed070a2f7c05280e90ae62edc39b87ab08de0fac5f8409f97ca0b145fd84cd17e62fc41f584cf17ee008c15e8be7056e2fa41618bed014a027c04d80e9005600740138f09070a0dec5ef8573176e1ccc39b87ab08de19445988be303fe005c01b8b289d1f0b145fd828f09923a3a91dc0a1036e384c19d8beca47339a48ea52378ba212d43874d91835636428f3c05300aa479c5ee523589822fc2919c2bf17cd48c60d980531c1e1bf400587d505860ae490e8be4a45f18643f38bf0a45b00dc915c25117c548a64028bf69c7f0b3c71f52258cde090431852198eba38343d286fd085a002403250d7a1ae10aa599cdfb1665428e38387b31009383e0698b2897772cdc5f94b5580c200242164437886e3baa595c53117b90b8e30f8bf0851f2ca45f88b2b17da070c5ef806d037a2f8406781cb17ee071c5ee8fdf24520a3c5fc82e317ca068c25f853306362cbc6d88be90e0639645dd4b2b851e2fe4851922516562f740dd8be1019e07245fb81a307762d542e981e096ab2cac5ee81bb17c2033c0e08bdf00da07245fb82e317ca0b0c02a81a30e8a48643ea4b2ba44a0b8c5f2832905860a3c5fc8b2b1c1e2f840678b391e262d525ddc25f17c52cae3958dfb05c62f94194828f17f2068c8678b2b01a2)) (q (ReplayFast.packedGroup 6 0x2fe42248b2888df11bc5f08bf10cfe2fec31080a717ba027c39480cf16511ca60da853306f511be33f8bfb08de2fa45f880a717ba03a439482cd17da0ca47388785111d1ca62378be901c22fc433f8bfb0c42029c5ee81b50a66061c5ef809f00460a3c3948e0f15362fd41948c7117da2fac5f983c70fea07c40ac91f68e532fc433f8bfb0c42029c5ee81b50a66027c1bd467f88de2fa40538bdd036a2fc4299809f01d20a3c16785b50b261c5471c867f02b20ca45f08bed07963c7a2c9c18717be00ac2c9467f88de2fa416785b5014e2f740da8bf10a66027c074871502c22ca2237c46f1651177e310837a874b1e141d2446fa2b6029c5ee81b517e214cc0c38bdf013e00ac1bd862117f611bc2c9c06f00e22f9c5f984cd0cba0634241446f814e2f7404f81b517e214cc1e1c0e91fe21c521bdcf53210610ca0c3cbf1014e2f74029809f00da06b43aa8be508de2fa41bd915b0c32061c5fb8533097e1c6c3d2867e830f1ca45f6802708de2fa42c98023051e456c1e180c30bbe2fec3aa8be5014e06045f88bdd005600740c384b909662fcc64d8b2917c21fac193888b16a9061e013846f17d2164c011828f22b60f0c06180a717ba06b4036818100a6027c074802b003a1c4c3988f09030e040c2b887ca8e5311bc5f4875517ca029c5ee83290e5111be2ef8bfb0eaa2f940538bdd035a01b45f8809f01d2008c013828f059e16d41e180c301c203945948be117ea05842598beb218238645fb83270652481c5f643c38bbe2fec0538bdd035a01b45f88053013e12bc26684cf09921c6c5f98bf717ea1e941e1437b8bbe2fec0538bdd035a01b45f88053013e2fa48ad8bb70e361e941bd84cd099e13245f98bf717ea0f0e1f58533087e10aa1bdcbe9014e2f743aa8be516620ca45f683270b260604015801d0046009c1478b55014e2f74147818121ea177c5fd8be90b262cc4193875517ca0ca45f68beb07862fdc01380230186456c0d6809f00da014c5db87130e6203a483f865d06f50f0e0138023018600ac00e802920fe394c71b83c31e123274237838e976f029c5ee875517ca2cc41948bed064e2fa42c985df17f606045f8802b003a008c013828f095e12e40618bf320fe19745aacf0911812cc65f485930eaa2f945f880a717ba008c013828f166212bc25980c319362ca43f58be096632fa43948bed22b6177c5fd80a717ba06b40368bf1013e03a471c853315db3b9c5fb47298b26456c3aa8be515da2fc40538bdd0046009c14784af0966030c64d8b2916722f822c9d15b0bbe2fec3aa8be5014e060487a8bdd035a2fc404f80e9051e030416d82d517da2f9c194859315da061c25f857117ee379c2e645df8eaa2f940538bdd035a2fc404f862109822d543948be922b62cc419485df17d91ca65aa8bf10eaa2f9431080a717ba0b245f385310e512d565f8875517ca18840538bdd01d2008c013828f16aa031470780c317ea131c2628bf723462fca5aacbf109821d545f28621014e2f740d6806d00a6027c38c871b1bf61e94598804f165200540038433026a3842598cbf10982029c5ee81ad013e01b43aa8be50c42381254dcbf1014e2f740748023004e0a3c0628e0f01862fd426384c517ee2f0c5f9475597e2029c5ee80e90046009c014828f0eaa2a6c0628e0f22b62fd45f482cb1d1238fc74f824f098a2fec5fb832704b22fcc5fc861b17852a6e0c087551662029c5ee81ad00da2fc404f8a9b17f62fac12d8bf91652186c7334a9b80da029c5ee81ad013e06043aa8b3117e203a401482d9049e0c9c54d4b3197e2029c011802700520a3c25784c1097e2fec5fb82d9049e030c18581030a1a1f2e28484e88eab060405387cb1e7a1d523e5cbb717ea06043e582d716aa029c5ee81ad17e203a40118027051e189c264910717f2030c5f08b310dfa2ca4391816123b52ede125921717d206043e582d716aa18640538bdd035a01b45f88053013e12cc34787190e362fec3b687a50c4e2fe4220922105ca2fdc1dc8e5296ab029c8ad85b517d209643aa47cb8f96486a576cbf1014e2f7403681ad01d2027c54dc5311c711f2e0c08bf1014e2f740118027051e18e43aa82d90b6a1f2c25784b301862fd464d8b3101ca2f8437e8be916521c8c7128161064e0a2a3e5c0a7030218e43aa82d90b6a18640538bdd035a01b45f8809f1cce2ca23aad0f5236218bc34e81028bbf0b341698be917ce456c2ef4737814e2f740118027051e3bcc0728bed1d120ca45f24735870a2f9a37ac09f1af22f9c0378bc48cb7196c031468b8bd6196e00382388cb3485c5f245e79fe2396a2c9c7330eae080c109c3290471029e053821317f60b5416d80f901f60e42109c2130eaa029c2f38be905962f941648592842703e45ef80a70bce2fa41648be705962f9410182130182027c074802b1c361cc413b81870ca219542b8848317e5179e5f885e717ca2ca402880f917be029c16b8bed22b6084c057806d013e0a3c26087190eda19641dc83bb17c23a4c5f54659a2b6487a2f3d23522b62ca4109805501f22f7c036809f1c6a2fc42238e828b272f9c10191cc8427029c05780f917be027c0118027012606c40d78bf717da369c16b8bfb16522f945f880fd888e2dfa053cbf101fa2fec0138023051e029c06180c504262f9407c8bdf013e) (ReplayFast.packedGroup 6 0x1dc16a915d1d4200945ee8bf11fe214c472d8e9711a22fcc59b865d0c321e9c91342d3851e016c31388e104aa1a245f38be30ca23f32120c24117f10b2e0678be123de215c8ad8be91c1e2fd414782c917e2112406280591c7e2fec30d8e9f019e2f849088639002205440a782cb21361afc29c84eb0d3a18bc4a6406597e22f742988ff117ba215c8ad8be91c1e2fd414782c917e2112404b8093012a01945fb8e9f00b62f9430f91f923ee10b2032cff117ba0b245f88449012e019409e922100b6187c5f2406588921e843d28db10e0e0c6c00280648597456c5f480cf07a62f82164cb2922b62fa404b8011051e0b3c16582c917f62f945f3861d0bb61d743d28bf108922ecc90c852702b205447f8413d851e03147078bf510ae456c5f48e3f17f6030c5f884c5027a0fac5f9428b80a235e43438be717c601bc15f80371c21061e3af828b030e2f9a145c4bd241a01dc038915b051635e41a191e717ba1f540d6913685170b5c02d879b00e20a3c30c86250c522fc402b83eb08661f54216852724122f743fa81a717ee2f8421f8e9d17e9061e32a920d1f9a1eaa09ec4491f9504ce0d59002814f039471f405397c22ca40b0809701460294029805b014e2f945f48beb02662fb490383270eb504ce04b80a300b6027e8678be480a7027c1478053059e3a7a04fc079013d029e0b0809701460044147805b17ca2fc43f58b39097200941938bed17e6396c729870307722e6c3a58fdf17be482c2e7813280a72f845948be902c2025c05180a717ca04f45f683bb00a60c9c0c385cf1c9a078400287491c762fc42238e44830f0c9c5f08b29014612bc14785cb0b920b4c29385711fbe2f7c40c91c680a72fb41dd8b2900a6058404b80a5051642445fc8be30c4e397c6bc91e0827b2f8459480a717ca014c09e818705a7212c04f4187851e3f7c0998bde827b2f845948161026212bc14784e109d605e4773862d17e2111c25c853112922fcc8b4853e814f058404b80a3014a004414787eb16720c9c5f68e530772029c7ef8bdf0266173c9058ee70e96186485b4133814612bc2e58b350a4e15c440c87ec814f00445cd809f97e612e45f8405385b20b6c5f28b3917d900461478027004600ac0538bdd17e2061c5ef8011095e130425f84b909662fec5fb8bf317ea161c23e8d8910962f8427082d9059e0b6c5f28be917da2ce45944011830e2f7c0538bdd013e03a40118027051e11bc5fb868f002204f45fd8593099e030c0298bf519363a9c5f08be9165205842774053802211bc5fb85b50d1e2fc40538bdd00a62f847f98b2880a7004409e8bfb0b2611bc5fb85b50d1e0f0c5f28bf1014e2f74029809f0046009c882843f16522fa474282d30f461e946fd87070d1604cc72d42d397e20f0c5f2843f004e008c09e8bfb08de2fdc8828be916522d4c30c80a717ba027c029868f002216d42c98e8511a21d9c5f9413d802211bc5fb8023030e2f7c09e8be91d4e2fd45f883c317ca16d404f83d4827b2fc41e18be50c4211bc5fb80110b6a1a3c0538bdd013e008c013837b034e2f8474e8b29177e2fd2008c68f07862f945f880a717ba027c274813d0c562fec310801117da0b341698be917ce41d42ed8bf50eba1e9480491cb17e608cc5f7413d81821a3c1e18be508de2fdc5f880a717ba03a40498e0f22b62fd45f48737059e0b2409e8bfb17ce1cac3108b328c571a3c1e18be5014e2f7404f80e905b60b545f68be703660ca474c44e98d1e0f0c5f2846f17ee061c5ef80a717ba027c074858717e601c4274862b17f60b6c5f681b31d0118ae274818717be11bc5fb858717e615c434783c317ca2fc40538bdd013e1884008900f17da19541698be689d30304347846f17ee029c5ee80e90126383c8ad8bf517d21cdc16782c9027a2fec5f387250f52061c5ef8bf10ae2161c3fe8bf28787029c5ee8bf10a622ca427482cb17d2456c0538bdd05ae2fb40d982d117ce01bc04f83c289d311bc5fb818717be040407f80a717ba027c0748023004e00a414785b50d1e19fc5fd862b0b26133c12780c3064e38e40d98bed0fde0634274467f8cfe2ca45f892171f751a3e5f880a7165519fe2378bf70b6a2fc40538bdd0046009c5fa8e9d17c2069c59481610a6211bc5fb818717be2fc40538bdd013e03a438a871100e210f45f98bef0b0e08ca2dac023004e0a3c0628e0f0186131c5fa446f88de2f942da915b243916d60c38bdf0dea16d4193802908de2f9416b824f020203fc315838517ce01bc5fd8619014e2f740da8bf10a66014c04f80e900461c5438d868f0f4a2fd491087f50cfe2fcc8988c7117c116d62378be50dea0b5c0538bdd036a2fc4299818717be027c07485b51c7201bc39a45b597e2456c2da8a9b17d21d545fd46f588de2f945f88023004e0a3c37a8729018a383c8ad8bf517d238fc1658bfb15361d5630d825917f11ca65f6872917e203a40538bdd0dea223c39687a50e4e11bc5f281b50a66061c5ef80ff00a6027c0148e3923e2003c5f3843305a218642c9824f17f63e5c36f88da8e531bd45f880e9014e2f74447872d0f4a11bc5f281b50a66027c12b867f17d210ac8ad800f1c711bd62378be5014e2f740da8bf10a66027c193921717d22fac8ad82530cfe2ca45f1803700c61c1c37a8bc50f4a1864862467f84b6))) (q (q (ReplayFast.packedGroup 6 0x10fc09e868b00123c6c3ae4241809e0314594805106f608645fa8443048108fe008828f047e474c0a742419d0a000c09e423f97e2056402780c5165208fc37e8e5917c609549008e5a847f04cc0ac8be90a4e013c0628b2900221e6c5f587db1e72094c07388d117c62fcc72c828b0c3210c45a484c117de2fec3d383330cba2f9a101c619086104ce008828f0265013e0278bf0830f00e422691d681fb00441478159029e0cdc5f5404f80220a3c02780a301fa080c293813382a23cbc0ab404f830e2f940998bf50432013c15b8b2922b6111c37841ff898a07fa10cc6210431080e07e8059047e12e41018bf2847f04cc5fa804f030e2f9415b915b06f6177c10cc61f00aa2fea101c13317ea2ca41478e23088e04cc5fa804f030e2f9415b8b2922b62dfc5fd805505aa187c5f385db0eba38343d286fd085e00242f540fd82662fd4027818717ca0adc594915b051e2f74101861901fa2fec02a84c90c72215c22482cb097e2fdc02985e10a6208645f68da70b96434c5a34219865208fc3ac8e0d1b621bf483480050bd503f6594804f030e2f9415b915b01f9080e5ee804f030e2f9415b8b2922b601441018bfb0c4213042ef88f31bf238143ea8007026a211a101c13317ea013c0c38be5056e2ca48ad80550c3e11246dd8bf3166e2f9c2ed8e0d0dfa179a099c04f030e2f9415b8b2922b60a3c5df83d3088612cc5fd86f10c32080c5f3807705aa030c02c8bdd043204cc02887d51c6a2f1474286fd0eae001c72d8135047108660d9824117d9080e0c38be51652013c15b84b322b6110c3788619177e2fec1e9820304322fb486383d50ca21d8c13b4241836a2bb211ec57f031d08660c38be5040601bc2598b290886013c15b915b00a2004414782190faa38d474286fd0eae149c72d823902b20ca40a88bdc843312cc5948443009e061c5f282b722b6004414781b317ba086411c875d1c1a1bf42f58e5b001205640a885271e3508660d98bdd009e061c5f282b722b60c9c33e4187809e0b74594818705b22fec10c8bf51f762fc210cc18705a22f9c16c8bfb009e456c5948f3d17f242445f1876105c2194432a876b17e638ec3d38f4317dd061e02d828f047a2fd47118bf317e208f45fa805b051e061c5fb84c711c2030c5f3885700aa2fec32a885700aa2fec5fc84c7009e2ca422382d30f55061e5948447097201c411e8bf500b6013c8ad8b2904322fe402a8bfb0576061c5e280370f55061e5948011051e0cf40db81b517da2f740c3814f0dfa056472d42198972013c8ad8b29051e215c06184c917f6186c15d8dbb04322faa11ec05b009e2ca41478f3d17f2215c22c80c3047a2fc431e8bfb097a133c266824f17ee2fcc193833d23d214cc1a388d1000a1e94383813c847b2fe45f88619095e2ca422c804f22b60a3c31e8bfb099e13343408bf717e639dc3d18e310f4a1db43d8870723aa201472d85cf17c205640fc83b9225e0b9c5f382891141086691d81b517b9013e0278be883ff1174891413d8886475a027c04f0481029e9028be080cb07fc01b91d704321d44382404f8cb20b8c59480a700b2016c5ee806517ca2fc4224813d047a22041948bed17d609745f181ff006e018c37e879b1c1a013c11d8bfb014a481c9108bf6847b029c5948bf10892016c5f2805900ca0c9c11e8be304ba2faa09ecb29014e2fc4224805b17ca0164032863916ba04f419386bd069e09745f1823d847a00dc700413d97d6029c09e80b9051e0f1c1db413d9652016c5f2805900ca2fb416183c2814f19640538bfb10ae2ca414782c5027a030c1648bf109820b2a09ec2c516520304257813d17e20b2e22486f0827b2ca4008828f00ca04f416587a302b237ec772814e814f215c594828f014e0b3c5fa80c31c1e116425784cd099e2fc45f98bf71cee01c43d18e310f4a37ec3838f49006e2f8c1288be5165200441478bc716c2396c5f68327240a0edc1e58be089d312cc0d38163087e14c4274800f238113a60b1843f034e14c486b43d397e22f9415b80571c1e12bc008828f1f562fec26684cf17e62fdc03883eb087e0f4c38c87d51c6a37ec37e8e3108564764193865b16510f4e008828f036a2f742958b2911a21e8c3d28dfb0e0e396c32d815907a512f616e820523c62f8a19ec1b5036e202a19ccbd517ed0a2e1298be30e0a1db437e875f00220ce45f684bd17ba0cf43ed828b03522f8225ec6fd0ebe0ce45f6825317c61c143b6872303660a2c193813b0a622fc2145c0c5015e0a2c6bc91eb17ce326c59d8be0867302bc1298be30672093c6bc81fd1fde2f9a237c037018a018a216c011051e149c2988bdd0686055a027ce0d0f36013c00a8fca87ab0adc8ad8011051e38ec3ab8e5b0d1605647f883d3864e053a1e1cbdd03661dba16dc5fb0c290b4e01b82bb22b62dfc0318be50dfa016c3af828f05763f345bf8be711c22f92099cb3700e22fca02acbeb17f2488c5fc824117d22fac1698be122b6015415b826116522f8c0ff816d1cb21bf4382875f1c1a1db411d88030c322fb47738fef17ee2f9c0998bba85a7038c8ad84c907860f4c5f386fd0ebe0b6c5f282d905a50f4e59483d300c600e401b8bef0c1e2f8a1e9c44717e10b6e0088e0d0bb637dc30c83271d6e2f741948bed05b61a243288eca87872ca407184c9051e) (ReplayFast.packedGroup 6 0x255c4ad855912bd08e6183823884ef1a64350834c847f0d2412c83da8473332c1a683490d3209641f083db0372063c1c980f307ba1bac28f8ccb069a1ae45704219a15a2822109c4fd22d5083620984230a3623b2102c415213104ce34b8f7681fb13ec83540e78cd627c2053c32f0a5a377a052c2810ccd027e23b866680bb08b4091832280ab022405780df0fa20a1a029c69f0d2e0d2a027c22718cd00de25a81b70fa900c6079818e802b035c787401187320d52004c6850d1a13343334005800a00545f2800917da0ae490e4009802a2f9490b8031064e00545f2800917ba2ca40088be102c20014052804f018a2fa407382bb056a2fec5f38bf100aa35e490986390c3218b45f98d09211e1f62018c00917ba2ca40088be102c2001402780c500622fa407382bb056a0ae45fd8be717da2fc402a84491cb60e1437e8ea317bd00c600a8be5000a00245ee804f00622f9c160922a806300c45f6801517ca00245ee8b2900222f840b0804f018a0e145ef922d1cc900c602780e517ea00545f2800917ba2ca40088be102c2001405280a1018a48b402f86fd2462430a00acbeb000a0b0c5f682c517f6013c0558e8f17ea0adc5f4800917ba2ca40088be102c2031400a8be31cb21c1c3d9826317f211640189207245100c600282b717d2098c5fc800917ba2ca40088be102c2013c062801517c6396437e8e0d014a0c9c5b08bf0802b001415b825d17d10046002804f01c22fa415c8bed056a2f9c15d8bfb056e2f940528b2917e2004437e842d2405004602780e117d22fc400282b717ca477c8fd4005800a2fc40048bdd009e12cc26084bf17ea326c5fd805317ed001e18089fc800b03f400281330dfa1d7c0048bdd035a2f7c02e800717ca027c00a8be9070a2f9c8fd82011fdd001602e800717ca027c00a8be900122f7402780c5165201447088031000a00e401b8e1917de2f8c1938010800f00245948ff1009e03140538be9040a0ee4380804f018a2ca402f81330006001a102c0a717d201740048bdd009e2ca404f8007035a06d40d38bdf17ee2f8464d81330dfa38345f88bbf17f6394c1938df70e6904ce027800917ba069c5f08c9b018a2ca422b8e5a800f029c5f4800917ba013c0628b2900a21f5471a8e11165e1bf43ab80071cb608ec2148bf0814f017400a809f80de01b48de401580122f7402780e117c2069c0728bf5018a2ca402887d50dfa005202ec00917ba013c0628b2917da06cc02e8be901c22f840b0809f243a017602780c5165201440048bdd17da06cc1068e350eae1f5437e80a717ca0ca4867868b047e017409e8bf0814f04cc0048bdd17da06cc5948051009e031410687d50dfa029c5f78213006200dc5f18011840a013c05780ab16520044127861921922fcc12a8bf11b762fe2109c13300122f745f681b31652014402780c5041a1f5437e8011051e38449028be117d6094c11c8be2814f2ca401c80a6841b04cc5f6800917ba013c055801100de01c4001800d17ce2fcc1068be3040e36145f780a70dfa3834109909117c9029e02780c516520044147818700be326c053420d80122fb402780c5165208341e18be4841b013c5f68133041a2f8464d8b2900de2f9c0078003018a35e45f5825b17f2116403186fd0f3648ba106cb2900da2f7c0388bf3001600245ee81b3009e0314008828f02c20eec72c86fd0e062e6c3c187230e962fdc3f6920b0b520e9a099cbed02662f9410c827717de00440378be7041a01c45f9804f015636145f1800b064e00245ee81b3018a2ca47f88136847308e40274137826e380c72c42778432002c001832700122f740d9804f018a2ca413b8be901ca03845fa8be1089a058480b806084ef0864005832700122f740d9804f165209dc64d8be102c20e9409b427785ba0c9c0048bdd009e031459484d3089a039c13b8723026e056414587050e0e1db43d991d505ca173c1dc81f48517061c594427796521bf40c34219864e00245ee81b3009e031459480510faa1bf411f8219030e2fba11fc04f018a2ca40288bf5193603945f08f4117d108660048bdd03662ca4028804f018a1f5437e80ab01520044269921701ce2fac19a833f04322f8c11cd1df17e108661028fd6826700245ee8bed0366013c0628b29219e03f68b78009809e2ca400480e117c205b413b80fd1c1a013c00480e517ea031405880af16520864193823f17ca04cc1628bfb23ea2fc2099c23f17ca03f47068219064e37dc5f3804f001204cc35f827701c22f840628b2900a23c4c11c8be3001a09743ea8b69034a44da13bc04f001203948f642418baa16ca11fd1d30433002432c8bf101fa1e6c027800901c22f840728bf50266149c0628b290022110c2598bb311a210c45fd8bf30c322cdc5f382bd0e2206ac709833881fb1bf4027800901c22f840728bf5018a2ca400ac45723fd00265f88be9047e2f9415b81330a4e002437e879b1c1a3ce407e82190476005421740fd8266149c00486fd0f363ce45f4823f17ca0adc0278e0d00222fd407384b30856005411c83271d6e2faa004cb29009e0314008828f0012053c0ac8f391cb500265948be9047e2f940998527009e031405580a900220c9c35f800917ee14d4223846f00c6396c5f1803901fa08247eb8bee80130adc594804f097e09040d58be11936)) (q (ReplayFast.packedGroup 6 0x18e43784bed89fe35fa5f5c37117d301640bd4be78c92106436686d71f69093635b824c97cb429c28c875093cb415c4f8854713c91f8624487e097c72f8c0ca8193189d2f8e002819118212f8603a8c3c97bf2c546778ade97bb0e5c1584bc9a382003c86b458380d601c460443f38b06132c1f94431898210c25e3c39707112f0e35f853f21a61a841604bc19af6148a160c50721ed0a3e160828e977f015c2608e32977b206429044058a2a01042024bbb80562e6a5dbc50d0a1600ba5dac5311a592ece82e89ba96ff00ec0ca8fea89bb12dc26e4b7b99ba33643108cbe96e7128c7a54b6b814a13347b14b638ad215444b64b339afa2c5457f854315d11ea63d490e916652d860ae823693a3151c4e84b5d899a44aa5aac07716d52d4e0368e6a969f14b439a4b49818e2dfa4ecc0ad017e13d24e9c9d913d615742ac89d28a7b141429e4911821a24440888930968b12dc64a4b3b9e123eba204c4090ec12cde6d98734966700d4067816700bd2a9603782b51c69254e2938f15154a153c4a9462d8c5a2c9a598c46b1d1a2342597c2810ca52a6678a896f1532159457a48178a5614b464544a98952205c2524b2b8a0604922c9c593077d05ce0b981f49653051c1b08f969633190486a4b11a0c22b92576c5f90c292b6e20b82da95af133423e48ab804a21e483188aa855701cc1554a9b877e39247234a8b8cd2287251fc1d11379251e3c29029024a03c44a34a37804e0492504c1290f0a04924fec02b004204b24b0c019004625824b3c2e11bd5258e5838ffa92bf257c3a44961825a05ea112c06d0ae612ec810421b84360894017495f8e4e1cd24adcdc32385253627e902a929313f47dc49478d7e404a2f4c5e91d2123ee0e68a3685970b2c4c148ed8ac242aa475c3631d79238e2fd88e18c9630d2161c08702490afe16182bf19e523361bf8b7a916325dc4a081d71221223e58a8c1913790b666bc824f05b2194a445c69b0a7d211e07d921490732bc45884829816a3c2240cc119023e00ba39bc1a50e6d0cce1858332885f0694217480b897e4882274c0d709d10b7e06582de900701bc8b347fd837e3c2a3fac1ed227511ae25c846a8fdf121c907432586ca0c9221bc4b3086d01761ce805c8fdb039477f47eb8b3e38b23edc5fb1df51f66063913e8fa300cc8ac46338d7618ca3e5c15f11d51eae29588e28f53064446646b38d861aca3d1c5971ed51e1e0358c028f0b13f48b0476f81be46123b5c6bf10511d9e18590b280cf05b403347618b3238aa359c6a50d650af615e89668ebb1674458475b87263cb23accb7304d91d5606d8f4a8ea301246f047378192469a39ac1ad22991cae146914e847b0714079823c8e53161c6d442d585aa19747ae471b8d322d3a38cc719088e10fc21c8bc08e331c64228844b17911c666b2845717791c5e2ce84e5082e1292380cf3319211bd63bf832c8da316a436846f18cde3132368c1d720c509363259014842b093410a468f8dce1b42197c64d065d1a2e205851c8d13105c343c64d186d19fe326842c8cfb089c32dcf830d3a45aa32cc59d1ed119561bb8dbc8c7b0e6c1768d588b6b16d46bc83888c5f04440cd462d963a19c45914433998a2e8a11bc06b00a2031c865413b818e00cc02f86fd0e461e6c0358051036a12fc18d85331c22004c09d8237086518ae51f814e8c53199c330862785aa1a3215ec2bd0aa2258215ec2bd0aaa1584545462596c617ba2f5cf710bd9179e29f80f1212d177e14282148bb732ec63b8161170916d616b824e86b30d6478845b38b363fa22c9cddb065913ae1d583071f0112f62828f78895b12cc7f9446f834e07720b4c1691da511360b48ecc885f059c47d429f81c231ba02ac5fb013e0b6c5da8207008a0a7c02a442d882e185a1eac0db011d0f4e25f85d30a5610ac8c6856a812f1e7437f842b012e01821e6c4c508f90f1e07683cc827b04f4259883887870e5c140919b1a6d0e9638b90c707110dee7b6822f0c290d561ce822f11d908fe079823e8697036c1a3c0430115083611786db041a3e8c191433d8cce0abc266907c86732bc458c433785020cd61cb82ae86670eac6cf80f906b60d32197d10b1c9e3db48208fd8864b1ae436942e79b82375c67b42e5873a0c1419142e387320c92170c6a5161d0b4e1ce8f9a85a300ac0108124821b0b44086810f13190b464d5810b14410b063c382c10ac2159c56b42cf80f2132c7fb42cb937a042c51842c18f0e0b0457a42c989ca365a160c7870ab62b6a11fc1b9031d07be11f82b703dd09262d28b00847f03cc0f7818f0372086211ccb0520162c3a0f7c1ef01e60d2413b818f03720e4c1ed83df0dae09446f6812522be04a20f7c23906be0d2402d8277049207bc290823f0dd60e4c7e283df05a231c4231845512a60af64a48547128d08fe13b81ef0a42092411c835f051d07be124823903de08fa124c3071f2d07be119834900b609dc3758b21049216747c585f1038a132c0f788e11f890926119907b228e119405f8f8b1b86458a11fc23304720d7c23284551e2a254a11cc34900b608e41838f97069a1ae411f81b90492096463883e1031e00ac079839307ba1bac0f98db501b611f42568415056e0a3e1478982856f0adc61d816b16b10ade0b2815f16890a3e147903712c50a3e2ac8c148517) (ReplayFast.packedGroup 6 0x7b479d43298652230c0fdc8e70ab223f202dc05b0172008c00c837117d204b481a8d9c80b702e402d836903f5098637581ed07bd04ae09582610172016c1b8826c84c323f40958261206a10cc4164261825621a402d8023003209b4687883310460494153417786e202e2095c8fd0c7221a405c805b0256085c0bb82610f820994419835b104e21b410b805b04ca02e41ad86c50ff21dcc6ea888284c302e402c837112c105de095821710d205dc1bf826100b620ac132437f80460064380412b90d205dc011801902560dfc380c125054e09cc2cd87f508ba14921bfc86904c220ac38d837e84c32fac05c412b90d20064011812d01720164095837104c21f0459f8c3902ca20b2095c019004604b402c8961056e1f0440e882502561c02434c0b906ce016c114826490cf1bac2cd8f8482ef05dc432c64d08c9209e35586a70c8e220240fc63908c905de40f8177104e343c3fad02901721fd44114827903e05dc2cd80b90dd6008c00c85f103da452a411c8230ad2154441348239046155444f482b8172008c00c902c82ef239c0bb8d0f01720dc42b38ca682ef207c4158865065242840bb4865905602e47c782729057343c40f882b004a0ca44738567104520ae40f802504e602dc0558059024207cc10c8822903f343c40f8d0f106620ac011801910ca1c6c09348659a1e239c43285591139219605c8d0f106620ac667839900b21c6422a860f063a20f6350888a906702e461883710ac2329a415c05902f6016c02c82b7104609b413288178c1e1c62194c329054d1a6634c83228ffb042c6f5471b817201640f6817c8e0322ac413854710491a663508b208c6f165c7ce46319b8e1a645904427896610aa1ebc57108f904ee2b88184817701c40368c688173009409d80b9114a191c47840b9884e016c31883d7004a224c05d80b9016e02ac02c8edf1e6e1af435d83b70c6e22a44188907110e235c23283a1026a2d6c40b816d191a1ff4636463787ae02e402d863101763b7c35d8593905a155446944f7845220da213c8f1027713dc09d8593084d04ee1b1813a8b271c6c38084f70172186405d868d027618dc1b685928c6f0f5c05b80ab00b601645bd81f91d9e18dc4158c7d0c42327a415c0b9016e0edc0b2853116962ee231bc05b00b22f340b28ba08b2702e405b83b70c3202ec3468893120621b444186ad05f20e842c9861d0c6d1c6e38080b90c3202ec346805b00b2109c0b18ba102da2d9c30f8b5689ef13dc47e470189ee1c0447e46378c3e358227bc3d7004a20b4452864d08c61064219c5611185109e41683d782760d8401288a507ae109c09d8261206a230a213c13b00b60164011801908660dac3268269084e1a1c20c9118886704ec05b80ab02ea07dc8d983d711850dfe1bf805904e631ec2a043fb882e1f6a1ebc13b06d6220c1eb83fb0d5610cc31c86c50ff21dcc6ea886c8867144400c8023025a01640bc84651716150441543fb907a04444364093812601821ebc8fd06ee04ea194c121119907ee114826a82770fec416883307ae016c02c813b0e360ca409d81fb00b20f5c0be8be9039a041444983a910fe330446c43a98b3646d20fdc3d717d204842cd91b510d504ee19481fb0c6e22fc52d813a86530ca402c83d702fa073444981fb0c6e016c1d48869119210cc43e8349073e0e5454d863917dd0ea6194805907ae2fa402d812110ea10cc38d8864865307ec354805907ae05f40e68be9020a0c444b0832909ee0ea402c8c850a56321a27bcb8b0832117a1d4c4f700b60fec298852d174e33f46a08b8b1a7e034c1d444f780b22ed464043299126016c1cf84f683f718dc1948059118e05f40fd886711ae0ca431b88c707ae241c2198b47110d219e02c817d17d20ca40908873039a04144498a5b120e33044434637865218dc47e483383f6219a31bc3fb105a156447385111066151c09dcbe90c6e01640be813b111215045a5488991122d2e89488d891130e7c2db823f169504ee0e683fb07ae224c02d805917e232046968cf91746222431c917708ca306c5c5813b1a61222654d8f6711112fc605c80b7076d2fbe6c684649067296c415c54711a518de02c896082573fd42d1805921a60c44288896100b6008c00c812b1066315c62a86371056188430f8c4c968f016c02c871b8e3610647dc4433912602e405b832707420edc21943fb80b208640ac83fa915715842aa88be90f3016415b486780b205f21ebc8930652343c012805b00b221e41a4871b073e22ac5f78b47108a227c35483d7039a016c59081050242219c27bc3bf0f1a1e3c3b987fb062e13dc3624b4797de0ca443c8059168e343a5f7c3fb11552d1e6188b4712c122ae02c88aa968f445c02c805b0e3600947178547113d21e602c8879115705f410c8ca690f302dc05581f1004a21e40e6805902f62d1c1948d0f1126207c7fa85a311552d1e08283291a1e1aac449805b0242219c17c8deb192e18e4739417780b205dc8528ca68867016421985311901207e40f855d0aa222fa40fc89f0a8e2272194d09f06511c0601290a88867016c02c8b46865336743278893017202dc055805b00b20edc6de8a9111ce207c88d8701224a07e40ec85db08660ca46354701952202dc0558700968f44746454a5b80b6296a378c4190fb518de02d8b470c6e))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc848788a2c864308a432d8320945b285c31d8a2c8c3f08a45de415b8c72056c2fd8c351dfa18cc20e84190c3e18ec4eb8acf8cda2a2230fc63902b617ec61a88571dfa18cc8778e4f17561074567415b82b618cc30f8bf30c72056487088fc910318ec5f4415b97e6187c440863b02b52fce3198bf308323bbc3438a0297e7220431d8bf315552fa65f48aaa97e718cc1098be89103187c44085691551187e3198639206a187a5abcfb90c2e140443ec5031785187e188888110fa2fcc44086850c66215c1b08b570c762aac54b8ab10ce22fd421184130a9a3514551861f1a0e09144784bf596ae18ec54b863310ae2ef4115821d04ba15347dc8aa296af22043198b1b16ae10748324b5791022ef41138a0090fb18cc35f84fd17ea10647ca887d16ae14fa5fac633108a2fce4be863b12a12fc65178687178128763368a1c978319ac4e04953822e2102319c63917823bf42fd8c35110218cc57189eb0c762a3c20b866d157118ce5e0863312a618ec31c8efd0bf630d45f884170a8e2faa5f8c547152d254e440863312a52fbe3368ad497d727cc3368ac097832204319863917822fac571863b151e11845884beb8c72254c31d8547152e2bec82c8461882e13942304be98cd22a2243fc87f0b152f063198d7c910318e487846338c66089c5f4463397822204319863917d618ec5f78561151e10b45884bef93022544334842d12b92fae8bf8ae297d32f044408fad0ac22f964c0866b12412d665ac8a1c97c3460456f856712c92f0635f88570c723d8477e8b8b1c9e0c1c4364881828e215c5e0822b043a22025efcaab0cd6275a5e0c1470c72434c30946338c7217e412586331bde2f025e1c22b043a00ba5e0c8570c72319c727822b005d2ef631c8616976f17f42ff88f494032c6c3358a00976b02bc06084f2975717e42118a8c9747158c5ef4ba191ea0d525c5c5fb1bdd2af63368abc96f715642a38abe96cb215c31c8701108218425adc41910f9050e0a183b5069126be4ee855913b5171e4d789a6864318e4727885706ae0bfc11485c70c260c842fe88f52211265e35f90fa930f261c336899696b319a45174b5781e204940248b54855b364c156487d8c7243bc42b86110d3a17fc43e4b5590ae18e430b8613084621025a5c41d1f6645aa5a4c8570c721f0630b84110f812d1e05880bf03ed2cfe2ca86dc96772e641a44a9989fe1a8a546c25d10bd296e1d983b501851c6e4b1871a91eb048c47a4a198b3e284c28f851d081e2062509c59f0a02097440c841f0a49258e8af851e92c315842ae892692a7151c57b49078aaa2542481c3070756334c6cf48fd91fa2bcc2aa897691fb159c2a6896c91eb046c01748f184ba239e40c8b2091b30eac8964353a1620d4a46bc3ab06b63652469c0f1069d2336079812682b7155454b411382b6044a2f5c4fd0b3617ac81448c98b6e14f21e4c1350791231e2cd8db691871bac81846818d021a0c06148bf99960d4a45cc2f7165106760ce857a9167097428f48ab815e3c92454c2e905de030a452c0b1017e07c244fc89f114a12242438c1c914b34e42478c20913f308c6a3848b1a75227650c89270aaa284a449c9510ace2a8a175c2f305d5222e06e808e800b00145f24889800a2f02443c00516a9220e0028be0910300145e1487f800a2eda160c005058121f60028bbc8ea300143a8421b800a086a40cc00510311d6e002875a90f3001459d4829800a20a243ac00512c50d560028354841b001410642e5800a0b921bdc00506f50b3e00282ce8c0700143014873800a388a436c0051fad21ae0028d8490d300148e44867800a467a42fc0051e312146002919c908300147b64833800a3272175c00505d520c60029132905b00147a3482b800a335a18fc005063d209e0029104865f00141974825800a4322411c00521bd0ebe00283ae860b001418244e1800a138240ec0051519139e00284e69037001478447f5800a3cb23e0c0051c111c6e0028d228e0300148204607800a412a2c9c0051c3910ce0028ff8873300147f0437f800a2eaa1b4c0051e9d0ca60028e9c854f00146d34273800a3a7a110c0050441030e00280c2805f0014017425d800a35ea111d0b106990866180836b044500b6014802c82ef0a0473080a4826f0dac6d7412b82560e147a6412b88ee027c33286011dcd02e67bc869d0b3211dc04f83850b1d02de002860681570014837405b92a62a6202cc40f0f0100960688136804703c40a84019a00e0542002cd9d000a2d9405c400580b620b405c800506ce016410c805b0046006400280b906ce21e409380b70156219c0f94005800a19ac33688f5116617ec7d48d9c800b0064011805b024a001409580b905da217c40d8561054e2142002c1770032008c02d8025024a09cc055812b01720bb4044883110be2104439810b000a01f445c859d04ba0ca4131842d1a1d0ca602d88791061097609580b904ba0f6479f402581720d9c1cc8f8d004a388405c42e3858a2d22012c05b00460064093851101720d9c055812b05da022402c802502ee20c442f884111ae221c6878135190a2d645fe80330fa201f437f88b90e9e105464181fb87ce10020bbc59300b705dc194805b025602e412f81fb05c6230c090827283f705dc0fd42e385c609ca0bbc1770e350ca605c80590652) (ReplayFast.packedGroup 6 0x19fc60b430595b21544547430381a60182169d0ff23262862161d0ff083a45ac7988a12841b107431b405d841a2e1c117805d05a6439c211830482bf283c35586c50ff21dcc4c9912714e1048e5e18c6681cf039c09189390aaa15a42b0856714a228ec52583a914ad048e073898101ce08b42b0812314de26a40e88f6707422b9a091c1230ace15a407386ab045a057c36288010f260b0c1d4899b18062ab2161c6ab045a1b143fc8773136a2a848178eef145e0b0c4ee415f81ce299c1d48a788247155407386ab045a29cc36288010f2626c40e8903f15f9039e073881f01ce048c0af82130cd224ca0afc0e717f5048e073881f0ace15a40738bfb0426048c2cd91b513a9048e10986691485039e18180e702461aac116815f0d8a1fdc6c083190cd6245c4928cf70cde19c460c891e8633039c09186c30cd627d20afc15f0607039c09186ab045a158418186c50fee360418c866b06390c662b08318863b245c4f78cf70ce219bc60c89e68633155433589e28607158407381231391039e09180e717c9057e091866b1229039e09185550ad2159c073859b02be084c8da89ce82bf048c2aa866b13e5039e073821313b9048e0af830302460c6418f831d06ab2ffc4a8431f8d860af4334868912b90c6611786c3129619a433f828a8247057c1ce812302be0e74361822f00ba104c21183550a363ac2181c15f06060c642b085690aaa2b64547831d845e2e1c1ce8301000e1934197831f18690c0e18c815f073a048e1178b8718361a6402e83030246104c18e8ba104c609f4154431982be0c644a58669085a23b218cc5670ad2057c1178bb7058619a454242c3845e106402e415f845a057c3fe82c3063224ac33489610d1224a218cc6ab0d8a1fe43b982f9231e375410b8319224e259218cc6c31212242c58c85130632243a161c89d0cd224a416189270aa2084c496489d8d5608b42cd82f91bd6041481485252366107433489590aa225123fec15f0d861aac11686c50ff21dcc3fe8db912ca449c49747fd944a167c82f415f845a22743fe85610d561b14400879302be262c0e8903f1445057e2b086ab0d8a1fdc3bd87f90ee60be46f5902f02be3e244d647fd8ac21aac50687fd132122764d385690aaa1aac11686c30b361b143fc8773113a40a48da8213020a3754508489d969222748178998934f159c2b086ab045a28544d387fd143d28562b386ab045a1b143fc8773142a167c3348a1b205e26823fec2f90ff924be2ac892e986309743508c3104fa08d46868bc6944b30e44978a250ac613f449384190a3930e635586c50ff21dcc6ea81050a4a3e1c20c8f149527087c30a4a158ace15a42aa8c57142a30e45494c57a36a3e4472a8a24989b10443b04c4b8bf238f261ec8e91eb220fa61dc1d1183904f61f3813c987345b46ea4911922204344b242a3854633dc5194c378cd62732216c64d045210b2618c25d04fa422a610cd7904c92ede7c190ff176e2e4a60ec99303b226da02ec39d208a0dec30a869f00b9306e5c390ef160e185c2118ba0905703044154899818e22625bfc64d08c1191e3238d6c89bb03345bf40d981b21372395c0c70e55090625a82409813035c60441df81ae077a256c0cf095930663208fdc82ef0e5c0bb41e58b7a0792099c6490265160e0368582908f0d0442347eb8a021faa053c6af014d0cf619e86628ed700ac3b54c158982461a5a2c2bb168920ae05a882a913300fc44c413d888604f21aacb8706a90f1e0b583c690a303548f9401583560052120c1ab04810e361c688509823034472f4c0989663bb20efc1ab03bd26967918d76841b2e1c106437b970e0dea433d1a510cd20b6791882c8b8f171c2ac854d13490c7e07980f1063d300e0e8903e97471b0c5d14bff8aba15a44b2402986d60c140144bf9844e0bb4137431f9b4616f47d740ab844e280a014c31f005202aa5fbc12120510a8e5ff8a2e811b0a8c046481f949a158449d46338dd6392a116c22d103e18ca3aec6eb03da1d724e8c9d115b215844b64bb3962215645fc4b4b82222eca116cc030c722d2c3198c0309ca08b45fb8fad0ab2366a601c22d14052ff62ac8a4c93d307b44f44bfb94a6155449d4bf9959219a45894bf795ca15645894bf594561564510422d845a1a24319422d845a18cc5a4c4190d0d08b65608397009e056c31c8227186a33b411684c71b164032560cb110a8e2a1e560866915f51ea60bf80f102f9140e1cb8fae858710542cf8df1040a3ec428085030586349a345c51f0d162062116c2691af20aa20c4c5730f510526116811d000d040e1878509029206240814a358f4e118a500c1cb038e1502440c561151d18ce51a86390c66280411388810c2d17ae2db85ea8c6718e45008a87151e089c61a8a350a8e15844a8863316922a5c5dec14121a50ab615682a8950f28d431d855d15c528065ef863b146a2802508c669142128d60278bbc93ab19a451a49cf950e273c33489d4950f19ac3368a8697e719b44904bbd940618e45de85f921e523d62b4856312ed0c0e209830311e92fc67bd8ba9089234fa5f4c66d14852ef60278fad0aba2f7a5d5c7710ef63712516c0f123c9141e01788410a0d220620e86339102187e8328b1a864314244cb415b8c7218cc19084190c3e056c20c8efd17e10c860ad86330c72)) (q (ReplayFast.packedGroup 6 0x8b22aac5551601246e48d8f289267248c0c7408d808a0232497cab90cda27aa48ec9c70cda2912106c92f1595045e1068116923724742b3854d1235247648e855513e124be2a18ac2925b18e477e822c925713dc50249278cda25721e6c4e50799245e2708da49217108430a4879883230ba384c0771af202dc49582648ce709fc48744f78cda2b4a114d19700860cda003c229000d0e565f9895c86db19cc1c54007800e36ba182c3050a8e157454b436b899e18a21abc7090949001e1ab8006863b07440cd428782c60efa093c90b024e07644dc4243898a19820e1cd790485049e4a1890b132902f605e82870385001e8dc831d06da0d9c003802915022c9c53183a106d6260c3168cf710261e4c51f83be823700a48804007922e17ec27b822906ce0c741b6836b072a0c04003892d024e2abc4c18a8114c62c9c4de804b03a2356c3378f7d104a046c2af8ae8824f13dc18e836b024e2ac42b48984824f0d9c18e836b122e08a41ca85fb060224b41b68927000e012c18083951ec218e48cc8127000e012c1808395233217ec3378f7d104a0fb407990a7071621e436041279b060e7c1c580f3005e104c093492d8bbe0a14121c243071d0ede8668faf038e0e2a164c04b00860b221c7c389076e070e1c481c3071d244e1488a0491f323e4489492ba1b60bd2494cf451921249e1148e6e924b0304692491f95d632b4572491784520b6a48ac0af01621a3237ac6b10dc61bd440741eb83d605f2487d1950551213e42e884e9217074c0e88a7c92131a748d4825c91f325e40eb89429193150415e489d8b3a3fa243cca0110f120e66ff88a104d9207e3168d548c9f0f7412883488b4b2cec1ed435f8c9e0d7a2c6cf350b190ce657883391072169458147fd88ea3b8a3a9c57317a5113e3a9844e8feb41ec3144699a1a6185233acd9f075619ce85883488a4314845c2431d845236ba02dc31d00b50b961728aaa863b3c5418e46658b3e12aa301c16518ed171e8aa8bc5018e308a1bdc37b1712186c5c8452199fa110c68045138012198a281c6630cca01e405b437b8c3a2f3a1b3c22906ce36ba093c02b0042049a191c0af017a07ca14cc2991fb5078606781e0863f131c2f6424997e2092218ec31d0aca152c4b7431d92f2154c57a4319883a13b2124cbad1a9e110c6a14239849208e2172ccb315610a8e26a8ad284732bcc58b85ab0471092680582490471086677a8a0282bf33bc0af41e58d7e051c464415f97462a3a09bc64d08322d5a08ec841103a414208bcb9321fe10742cf90e71a4e01144449193011202c406f84831b91039e272845e80bb3f4c301885e805300a4530802901ce047402e81171d8504760148ec30052057c08e813701ce08b40f28a4d0aba28f20f2d06719c6105c2728a5f05920794362807b0ff2263c5268a0b0e7604447b28deb03020bdc281415f80520474526854714a5052687f8b931f06046408f8840826f00a452c802917fa04760148ec301ce0b4c02ed0670053039c09b805d00521aac1168a2f05f204748c786c51bd6085c3fc810517261dcc7d6912713750476501805d81ce086402e80290d56039c1168a2f05f20b4c6f589bb02222b9202ec0e704321aac11686c50ff21dcc0148a2f023a0174355822d0d8a1fe43b98029145e3754082859b16421494211822d231e085c35586c505f21fdc3bd88f9186101761168029145e1aac36287f90ee6017408ec149224e2c4202ec029045a28bc8c782170d561b143fc87731baa041418f811d1f26108c209839702922c4c355805d045a1b143fc8029145e463c10b88010f261cec6ec8c93073e0b74158807b1eae06043fa4149805226ea08eca95162504265c9841d232608c4444405d94fe00a60738319023a00a402e821302b204dc1168fad0d561b143fc87730212449c5e041098a4e04244c6402980ba039c1cb8029045a039c0ac8319023a017410986ab0d8a1fdc6c0815f0a4e042402782a282131aac36288010f261fdc3bd8d810ff21dcc6ea9127021220fc4df83a120da2a6c67b8f890cea05220afc52713561aac36288010f261fdc3bd8d810ff21dcc4628aeb14420e848368a9b19ee3e2433a8107029319cc277411d986e039c02e8149022f0e5c014cb8702be047408b837b082200a20afc22f0646057c34f8fbc82bf08bc5c3832305ca1a7c631414986320174116821302bd048627e878080bb280c18c80e700ba1aac11683970d8a1fe43db812117ee2e1c117831d0cd22c4456283010292001c4a98cbc82431aac11686c50ff21dcc18c805d0a261aac11686c50ff21dcc09090288a2719a42898a8a863b36bc09785b70a822e34003405d9406039c18e805d17650c765d98669159208b435586c50ff21dcc18c86690ac62a247ca8121820a3754545405d8242017218cc0e7063204de11481368633039c18c831d058628842a38a26863b2a2c18cc6ab045a1b143fc8773231e085c18e865b06322dfc18291270aba267218cd18f042e0c6218ec6ab045a1b143fc8773063a19a4289cb11224e268a18ec22d063a1aac36287f90ee6375408291b30cd210b6543855115110c7635586c50ff21dcc6ea8105231e085c18e85c70cd2449c1d4cab50a9a2aca18ec669063a0c7e20c8ce10a410c7618e85630aa22afa18eca830a9a2a1218cc65b0d86) (ReplayFast.packedGroup 6 0x97634e8c5f04b90c2e35f830a904b166c478825d082614723fac81d13250d7e326835f08c224aa327cd9f07560e4c858864e8f2f1f6c41b8b8b081a2f0a3b0c28f08321f6c76a45138bf6144a38dc04520e11c267cc8f7c8d0f230c65a468382920d4a30fc4730c3d0fde2fd841d0b3e0524798822b04ba22241fb88188d03016432d887d22d50c96324832484470c1c111838a8ccb1044210881c8c3f142c3b0859921ba162a302cdcf03410c266f186bf06110c2e18590f88be305344344555a1621632164c20505921552151cb1505462aba1abc59f06ae19921d4cb7b075111d66658f3b047e05ea121c3070485103e3cb81fa87ef103c23a83f685570eac5b4407780ee0aaa2aacdf1165608121e7c41501cd0ebe30086811ab90dae1b5866085172eb44c38c2684ef1b0c476828a82ef42f413b9042817311dc05281770d3a02e2178c2811ebe2dac17883ae871f0a041e78683071d0c361868554814f36043bd80a68bbf180442f458f8c02191a198c2f91baa0cc4082917a8aab18242ef42158c0a085202cc50100b104ce0998be6844b06c4112442d81ae3642095c64d206902e609580b884530a048cb8337045200740108637085a1a7c4998f7e885b02945b5847c883715544c243f380ea01e42c7435d8dd6372a1a9c0bd009e02f47378a02868725bc4f0433b904a21fa18fc30706a60e2a17ac31f0be109de3379120838719b456240bd817a09dc0e188790685070e05e82f504ee21e405e81c3108a23d43848669129d0bd613b80bd0386001c17a833b068710b43348a870aa22aaa19dc41919c23ee217ac845128d09de05e82db083209dc4bc871a84ef070c2fd80bd23320b6c2098423103a414420c8907038617ec05e919905b6104c211881d11e2090e12285de817b090c05e89791581090e05e824306aa1a1c05e81c3235a0c1c1218355072e106c487827d0e0243f41604243838602f44bc800704862c4430f868712721a9c36287f90f6e1dcc0038b5907f22d2c6b3424384b618544ad917c817b280c12180bd106e252a121c83704ed02f641b86c304ee0af405e824304ee070c1d9830705b617ec361904f0fea02c42dd82f511920cec1a1427785b6001c4ad81c322fa0c12121c1c3017a09dc16d85fb0d860af418386bf209e1a8c3fa80bf114a35fc1c586d90db617c4264824284ef070c18383611f020c1205ec88110f202f45f080bd04ee22040e1835d0c9a2fe44d7436d8d7e0db205ec3f3017922061f98880918713f44cb842308260472440c8d90386230c46c81c3000e22044a28f1509fa1afc1ad83e307c214fc1a1c34304c92516003888111b2070c4a38906910309dc0e1888113ba158c4e7488186ba220246cc9450386001c36188d915c22656375835b07563d6a46cc39b11b2305c4cc81470d31251613b894487e70bb41f94309860e0e4c1d58fc511420db210ac3090429230e1cd82b107560d6c1f083db0eaa0d2c84448818726230a1f1c4fd1f0e258c4cb812486670e4c73a40bd87c609dc0e186170c2a1a7c34b85ff0179096e0a390d2817b1bac1c983ab066602f44a1888104b60f721f1c6eb03860f8c1f948d986ba230a05ec3070726454c6cf80bd22c50fce501827798ce23640e185fb04ee0b6c2098423083226543fa80b11e9631e438d427791b2070c361883706b62b8460b814722ca42e4282827707e62cd47be419b833624bc088890893332b8460b895b06ba440a4cac39307563f14142838c91b3447c46c49938d7e3f447cb43e386b60e6c158875507c5236616d81c3106e0d6c6e186eb22a6367c46c81e722c5264676d8b1292c3001c484ca1d1381224e54e83f909f217ae0889027224d070e44981c30bd60bb4027863d1af209a4326826506e20d52449c1c30bd60bb4027863d1af209a4326826506e2231c360c8f5112517ae50188370e36070c4c88007038620dc36086c305b63d8432185eb1b86256c2fd87f5017e16ec4f4814f119117ae37585eb12c11b0636189931ec20b6c41b8c170d86190c36085fb2332104c211881b1211264e7b086c3106e0b6c0e180071322190c2fd87f512c202fc4ad8dc3057a055c82a49918726250a4b0c59b082617ec3fa89611efa08cc4f68f8a92c313242678f8a920f2d8c4838a96838700a416d8961038617ec19e898d88ee029219ec39705020cf24c3d1911df125e619b82da92c300a416d81c3066f465c0238336838700a47b08643038520ce35d88328387070c003893912f225820e1c1c300520b6c8cc84130846206a4c0cad512df19b450341c380520b6c0038939038625bc20b896194be1b143fc877312c215744ce8a17224e28f24b0c6c50ff21dcc4b0496f8386297c003893912f21b143fc8773125e157448e8987224e285a0e1c02905b6106421185fb1f06001c4c081c30e3725bc33687099512158c56441c38b3640a40e187f5018202c42dd85130a8203c478187088387166c27e85eb1e5604bc36c871b0386177a4c0c6c300521b044844979906e00a24b7c9fb0ac6275a4b0caeb13d629345108a710742370414986f892bb11dc85d8629122a13242544959958a19b44fb495395c62b642148a8e92131a8c54c89090fea0a140608512917f119c3378f7c910322fc842435586aa2ffc4404945939e15744ed49438dd62cfa49cc6391ec2))) (q (q (ReplayFast.packedGroup 6 0x367c1d5805302f624ac0f78ccb1a3209641288f6082f7018c46b8fc11ef9014e02982f300c60d6c1c9830721ca235c7e282832312367c1d5815b02f6438c7e08273031e15fc254888b06a6094412f8d0504922eb46ab8d4305c6309a0c7cccb1f2e170a0bdc15b06b6367c1d58d5304be09641a9834903de332a029c06306b60c1c46b8fc50506367c1d58de50b4605ec128825f05260d240298ab719961e8c330813708ca305a0bdc5a306b646246cf83ab02f606e48b981590496056c1a9848503de332c0c78d19003a09648388ce9184e0a5c14541ef80c60d6c46b81ee84970c1c1d58d9f22e62adc2d1806306b6235c8c48de5067224ac0f7c599028613220bdc5a305e6018c1ad839311ae3f141419189075637941ef86d70286198409b84a906a624aa0a1c69d0d2e162c481406383de018c0bd806306b60c1c8728d9f0756050a0bdc2591ec1018e0f78d9f060e43940bd86eb10960d6c0038fc5050646241d58de507b6092c68c8f9700c607a4441847108f2023c1a9833919ce34744898c2483df367c18390e502f61bac425835b000e3f141419189075637940f783db0e36092c68c8f9704aa018c0f4888308e211e411f887902b624aa125c17b0dd61b5c7e2865f060e0a0c6cf8ccb209e162423c824b03d2220a0f7c35b060e43946cf83ab04a2050e14983490286332c23c82ea82f70eac1c9835b07be367c1ee830721ca06e41758479047e332c0bd81ee85270eac1c9830706da0aaa135c04f0c7a0bb41138c2084cf0a4c1e0410f821e2672111c2710cad043e314810f155e088c1a98a890cda089c4eb4223821e2abc111839f04d62a3c088826706aa0c147688ab1147a1a9445c8dea84cf043c557826b02b608b451e8a6504cd09ae0878aaf083a24b420e859f021e2abc13582db042e084c2928a97020a1aa443f426b914e0b945ef4223914e088c5ef826b05cb464c12e916a84d7043c5578223045a2f7c4538a8f0ac204444a88ed1060a28f412d8c6315621a9442f8deb05ca0bdc1608215843e0852111cab10bf6043c5578223083a3e0c8798055042e18e454e826b231e28f2135ce63101216ac54b42238446275c0878aaf0d4a2a3c0888267147a056c2ac8e4715461fe4400859d22a61dcc3c98a691bd20c5a133ca8f0222043c5578d6f0c72057c1828efd1f3e224a111c8a7029b17ec631839701720a047b180a50ffa20b440d8ec51efe0bc4491838f1afe177a0a5c59d0bd9043e422810e826b1ba4133410f947a052c16e810f14d2001c50b8135029a088c133c64b0da9088e2d18ab10dce2a8c2d485a7152e2a7435b85050a71053655883a105f204d41968fc7046a085c3258266821f043c4a8864b06e9052e51e814b0dd20e4c0a689d720a619b4544859f1b0e2a3c7ff8aa2829b089c51e814b026a4344327809f0d0a0bb4690409f8bf60a0416d833d013e0cda0a5c007142e0be45588a690742387c1de82170f1e1dfc6e28235026a192c135410f8c522ac431f8aa307923794534810f073e37743c58d811c862a5c29e85f90bf62aa41728ffc821f18fc55181590792379453481d9062204d4453814b151e043c09481f51891052e35c8307069a413436c8223071605340a58687031d0f2631f8aa3026a2ac451e867507920e84534901b0a9e2a5a1e4c2f915620f2454b901b1d7a13f453486d70a3e04142874675947a2ac431f8aa3026a2a3c0878543152e1adc33a901914d10cb6358832d215e377a33ac2f90742143a31fc1350c9636f209ac363026914f6731855b151d04d65588a3d0a7a04d454b863f13ae0ddc4a8864b11c60dcc76782e514d246ec551464f8cde2cbc172463f8c7e0ddc4a8463f826a2a5c31f8a8f0ab62a8c3258ece8c7f04d454b8213159d04d629e8ab1147a001c50b837712a204d4325837314d23e2451c86fb042e204c7b082e519ed14f635a863f147a1b3435a8007142e2ac437486e721a229a455182171f8e28e42d185a90b4e04c454b853d153918a60038a168aab0544411814e89ab206c1c8420d841a2aea229c6a3041203fc435443b983a074c61d8a7a82cb058c0b28b7c86bf0d7c21d845316ed13262cc898d12b9129e20b82db0bf6338c3148ee30162137c25380450e3912fe3758d86890f14d429b82088197032c55244618962121c403431b8e461e6c29984bf237e0c6a203c97b126a0e8449e435f999a11245ba42df92aa25fc2148970849706ec2aa424585a2049440e88d28433277c26a89fa826f132434640bd86b6018c33a40918cfe02f2031c21906be04a41ad864d17f210d412582450772144409b84190fb620e4230815b057a2eb468a8d3d04a200e468f80d100c61bfc382874f0eda101c16f84850122309a230cde50ec10d7e10c888102510af605e828f883a185a10cc35b057a19345fc821906be0d6c6f2864d051e1bac12584610c9e02f21afc35f1bca0a3a10cc35b057a19345fc824b048a10643ed88d9119208ac44486d70db6086246cc4190fb604dc31b824b1bca0d6c40f42bd9bca220415e48c9972602f2440d11f1bca016a43fc769062d207e34285c30472207a43ccd331a3e2eb46a18d53184e322462d82b9097e06dc5b0486999fa12fc681485f82b6360a422c64b1fcd17fe2ff825d1f71085613e8214906f2f8c6528be31816310a2ffc5ff1525) (ReplayFast.packedGroup 6 0xdc5a98187036a33e46548b8501c631dc01987d919fe03e41058159090a123c0a790b119f60d148b4820910d5000e67e80571a06037c0028d0101ba036c67a8cbb000633fc038800f1a0e0aec216400f99fe2e140028d011a06037c14b800f19f50a5e25a803920ed003e67f80dd170a0014680800f1d8e061e5c291dd19bd003e0028d010dfa1e6c0078e768007036c65d81ab01ba33d402b80051a0212d406f80c500061bf43838e3b0f361ecc552818709ae036467983e5090a2d74683400381ba33d40028d01096a037c00191d4830f037c0028d0101ba33d406c8d07170a1f9c007c6191229000e06d8cbb170a015c0028d01096a037c06287b10f5a38c40c3801500062d4c00781590bb632a421585272161061e06e8cf5170a001468080b105760ad46838cf30cba061c23f8b6f07ca0a843f386190749061e5c280051a02126c0c3428b9c761f42141c1931951061e0c38cfa800701443d887ad1c7600540018060839f05ac62a40e3970a00cc0028d01096a460c06fc0050a41028e21f8cfc8143315403fc29b19fd001606f8c13170a073c77c8b85000a00b62238cfc800b1bfc38586fd0f361d7c5c280df182600cc0718cbb01ca33d4062802d0142028c0d581a9034a069c6818cf9195231dc1c2871f19e6082c67f8fd50916337c67d800519f900b6381874b0dfe1c2c37e872f039e2e140718cbb01be304c0728cf5018a00b462a819703b61cac1dd8cf319f20e1475a8ca8805b1bfc38586fd0f3600b46838b8501be304c01980e31976039467a80c5015a0a0c67e810f052e117467d87ab1a060a6c03f8ea90e560a24145429b832632a407985e4852f1bfc3858e3b170a01442318a35046619746798aa50e5621a40c9858719510a4e5cd8ca8851f407401e8289051a0a2e66f82d519e50a0e67f8cfd0dfa1e6c0168d07170a014406f8c1300d6038c65d80e519ea12e4468914110a214ac30c8cf91dce340a0e7cb8501c605b465d402d805a33ec0728cf505762e1402880df182600cc03580e3197603142288e450dfa073c68184c303561f520e7c0e501be304c0718cbb005a33ec5c2803308a2391471d805119ea0a0c65481a5039e2f2a141c6ff0e161bf40168cfb01ca33d415d8b8500a2037c609803300d6038c65d80c5039e21443ea8cf9034e31dc105848b0e3e33fa105c083051a0e1467941cf898233f2016c0e519ea0aec5c2805101be304c019806b01c632ec0628cfd0982111c72286fd0dfe1c143cd88510faa1c2c3b68cf9035606940d38d03195231dc0028cdf1d520a440e7400581f2038c054800502fe2f5485886bf0682121c436400581f202a400285270a6e14d421583e50ea1001607c80e3015a02a45a18847068a21b4736820b041200142c2802c84ff008c62a426199762e142ed81671d7e315212cc6ad1d710956116918e828b089c1a940b583924372032c217127100261cb82270012185c05a8c350d3e0a3c5838689009e0a2436e8d87093a0514032904d15c10196003812903ea16d44888065038f10ec4584065988a313c6238b3d18a211640324145844e00248118d87186a1a5c3678227051e1f0461a8689038d02d61cd82ed0169002634482270c9600240a2839b1866361c77a9023010e210460b8bbd15c1071e5de8c16828b3da42cc83971b0e089c0e381490c960024305869f0d12305c34c8147028a331a0e3c659072e192c3448ef515c10026113861500120e5c05a414b988228c205ac6dd09460ac2004c397044e185478e82e904c2095405a80bf04b2052c00484111f06318c34484850dba12740e34273903a0d420e3c0b51efa098c176864b009e0a242688c170fea071a12cc917054a361a12ac2ef044e0954454859300e60cd212ac04f0d12089c30a8411029609840048f7d04c60bb47c18c630c9612141448659182e0e5c36e84a3038e02cc2f841c784b2098c0148b1d04aa0564570414b844e3e0c325868904e6071c0de81cb029642e2139c273044e22a41cb902284e70024130825904c6089c30a841118c620a4139827f069e1afc1cb8f691b0e166424e8af884ff0bb4492427384b2098c176892518c6089c30a841110520d143b38dab04fa43aa004c689044e185420882ef04c60ba41768f8318c6192c0278d8f00121a1405a80bf053609fc6c3802f03ee1ea45704261844e185424c8f6884ab09545d789871851095688a8987183e1884609425183521f52125d0db0559092639e87411b9a1e441338316846f0c1c59441d3821640bc0e9860483df014c199419b819e382a0c7c58713d9007e00f915082f701bc77b4143975e186c3108bad04b22e1209bc5710b85018e26585ee80a70c1c1c983ab21ca001c1ad806300a6098405e86bf1e56240a029c30700c60d6c46b8fc5050646246cf83ab00a60f6c1f0814302f63df41a9815b06b60f6c1ea81b9039a001c3378137122a1a3444381f3095e056455b86b30d8a1fdc6c0818f033634bc68d8c23036e0ae411b8ba88337092436287f90e7606044c081ef0335092644f860f1a961224613419b833626842d4899e83df1e8c11c418f9a9a352461286e109122b520bdc3ab06b6014c1ed918907c2050c6f2892a8287018c1ad830721ca235c7e28283231205ec33086970286240c1948b5f01b612a20bdc137122a12a2029cde52312)) (q (ReplayFast.packedGroup 6 0x1c3405680af01620da46098b850066003c0028d01018a3c9c3f0808319f633fc242907a807b00dc62a80ad015e02c41b48c13170a037c71d816b0fb100de00780191a0608fc65481b1000602b405780b106d2304c0358b850066038467a80051a02006468184b501be171c15c82b519f20e04679400f8ae2003c01b8ca9007a304c0c9819519763154070807f0092099203fc0030ae2003c01b8ca9007a304c0ca8c5501ea00642f98240807b00640018571006e17cc654800f01b632ec0c88c5501ea0c048e24037800a340400c8d03096a000c056838319f20e1c18381b719e600dc60980dd01b62e1467a8cbb100617541dd874b03c20564130403780060e1c679806f070633e415f80191a0606dc5c280051a02006468184b501be00cc8aa400f800a340400c8d030ba200f465d80371826006468180e319fa003c67f403d800a340400c8d03096a000c06280ad0baa06ac01e8cf900fe31dc10585af0f121d340b181dc841700642968d0283bf123c8248bb0807b00646818037182600f444b8b84807b006468181ab000a34042ea806b096a037c06287450e9a1f243d985b109ae1b7c2448d071f9e33fc32e82bf0faa015c67e4037800a340400c8d03096a000c06280ad01ba036c5c28cf5197601442ea803d00fe33e41ed83bb0572077c3a280370bde224203fc0fb0356211c1a08527029e16bc0ac87890e9a077201ec0051a02006468180db197617540628c770bb611bc3a48e3b00fd00665c2801919760014680803d18ee019c67e4187832e082a033c531095900f60018067015a03ec18381568033019c001869f0d3602b45c28019030e33ec05480b1015e10cc67a80ad06d2304c5c280030d361a8406f80051a021f6437e875f007a12142448cff07da063c7f18ca90ca209fc3f8819518aa03d4025802f0ea2084466f8fcd19e509fe00180a90522337c026881a807b037c3ec86ff0e1600cc00180c50152407401e8081027a337c654804d032a206c209830113fa31520c3c0a9016202bc2198cf5015a0da46098b8500061a6c35080df000a3404062848f030e32a413f8b9d203a06541488c5519be03d43a883e5207509fe0568b8500ce000c34f869b0033056400c8602830f02b405780b106d2304c0028d01091e02a42198cf5170a000c06f813d203a09fc301413d80061a7c34d86a1051a061a033c52700ce33ec0028d01170a33f401c813c80cf0014680801500cd061e17e8cf280ff2e1406f8e5c80cf019c0018b8500fe05b4301816b19760d047038c5480ff019c293800301be00146808b8500fe32ec2eb818718ee0d0407d8bd519fa012c5e887990ad61444120c0070259061e03f8cbb01be061c6d887031cb9061e2938187000501fe293800301be02c405680af06d2304c3ec86fd0e4601fc63b81878e6a0e0c654407f80060d0407d8f0103d241e2033c52700061a7c34d86a101be001468080b1015e02a467c8067182601fc65d8433170a33d415c8241035e06cc6548c7719fa09fc3ec86fd0f36109c46883e519fe063c2298485030d09fe0ac8307219909065c2803300d6037c0628bc480ff33e45c281a900ce304c035800301be001468080c500a200cc2eb816d1c8a1bf438187d50e960afc39b83871951019e0028d0101ba036c5c28cf519760eec0d48066802b12cc67e40038006304c5c280db197605b406f8e5d000a340467e84b30006304c06d8cbb0bae037467a80df2471000e0028d01002a33ec0018023902a33f2001c01519f6028405480b1000602bc03f8cbb086633d45c280df000a34043ec901d0dfa1c1c1448291051a1e543d98cdf19e6395c7ae8d070ca219743f78cfe802b028405480b1000602bc03f8cbb086633d45c280df000a340401187d9203a1c1c1448291051a1ecc66f8cf31cae3d74683865d002a032e2588cfe8047028405480b1000602bc03f8cbb08662e140028d01015a0564301816b18aa008c07885370a6a39b43a8818719f9028600284911a0101fe5c280330006037c0028d010bae39140b686ff0e061c1c385874b0f661cdc65480a119f601fc2428489019501fe06f80051a02031405684a10102135c62a84b100fd02865c2803301be391438387b30dfe1c2c0028d010bae000c056848f1762118425080a084170a6c62a4209832615c40fec0311951061e67a8cdf030e394401e40d99952032e8a48cfe800700146808d030ba2000a00ac0df000a34040628fe50fa1000e6818cfd0006304c00a8cbb001e038c67f400f970a00cc00780051a0212d406f8bd701c233d45c2806b00ae001468084b501be031405880ad0152121424780d920b633ec67983ed20f60ad423f865101961d8c70d87651c761c4c83987d9030e06c463b8159009a32a407c855481970a3415a805704ea3f340fe8cdf10d60a2c06581b1036a32a407c8c76802b00545c240d9890a123c5ae83ed19f500560028d01096a037c06280150f62124426b40158066037c71d8e44801f341c0078cf5170a038465d805701be001468080ad002a20143d887ad1c7603643e487d90cf209040ac85db02ce149c13f40d981be02b47188e3b0862202c3ec852718ee05640b3827e802b2e140198cbb00d6001468080df002a1bf4722400f80d6015c0028d01096a037c06280b1015a0aec06c87b10f5e1eb471d870b0faa) (ReplayFast.packedGroup 6 0x1d2c0408fed0e6e121406c400f9a0212d42e8813d19f6012c0418019001e32ec6cc8c7702ba2e1421a801102a1057629681b500221c8c3e48b4f0b5e32a42b8823e82a3034c37e8e5a801f00640a8800f039a05f20aac01900222334141890c82a304f467d805d803203c402e40e3a21e1c1c3d980e3100d04f61fc845f010504be5c280111d0d03be59b843681c7000c242848f01bd038617c8bab1ba9020e0418cfb170a114408740dd8022127c2498c13015e33fa041c08300960064120408399fa006400880f101e6370c63b8ca90106149c39a8db1170a1c0c008844717a21f64680849f1825020e00c80f118ee33f460b8531152e11143258d0480bb001c8e1401999fa0064680800300ba03742eb85d11976340c0df816f03e50176041805d0a4e00646808c77170a019e0088bd100ce36c465d8735047e32a2041c05d0a4e0064680843f096600440019025010631dc2a085c10b7e030c15984e919762e140698711202206cc6548cf9075a303a041ccb50096409402e80191a02000c06e85d70ba232ec68181bf02de381c2df81f90106030c1d8827281bb017429380191a0210fc28880110ad61e645e88b8480bb0064680843f01ba2a5c2958531018a340c63b811f02322e640e48ee91976175c45185c309fe0c1c02e8a9f0b962a9c26584cf1a0e19c47be8aa081bb006422f80dd086a00646808511000610542058b8519fa011c06fc3471825011e00887d90e061c1c3a587b3008e14ac2988d0318ee2e6465d85d70e6e30246548489031e33fa023c0110fb21c0c3cc86fd0e4602bc2b58cff0bae174465d8d031732063c0238c7681bb006467e8eef0a4e10d468085110022000c1a38c1301ba33ec2058b8517a202bc6d8879919fe15ac2eb85d11976340c0df818f03e632a40b7873518ed037621b803f091e103a062c52b0a62340c5168c76817b1f645c24023800602f200cc0190006008c05ec4c509e5008e0118b85086a00640018cfd0a2233fc05e8d03098e13ca05ec3eb002214ac1e980af197602d61a58c12815346342b6402389da006667e84850a2200440118cbb015233ec3c08cb508720f9c27e83d30032340c26f85c5034607140e48ca918ee03bc29881390e4a1d3c1ff40a9804632ec2888011093e124c6098cff07d602a45c28447015e0f4c29380b51a0502be223804c8153124c67f8023197612142888c77015202b62238b84815314c41f5801107a623445988d030f4215c426385c91b620714023c7351951008e0088023093e105428c8493182633fc023816f170a31dc050c4470a6201368c587d8808f00440018b85088e07cc0dc81bf037625542f98d030a7625a2011c01119f61e0465a84fd1b4208fc5cc8d03195231dc2968b370f55006667e8439152e14c42958c771a06072481940118006056400c8cbb002234045c2860302d606ec62a8b991c0e1afc011804703f2379457084fd1056330a023c01919762e14301816b18aa2e640018159037603c40f883671411008e00c8cbb170a180c0b58c551c0e00446808003008e138c026802300ea296a011c0a119ea006465d8b850c0606ec0088d01008e138c001804d073233cc15a85e11a06173c0b58c551732149c70380231826031c0288159195204bc1128cff0ed60f32026c0111a02006465d804d008d028600c8cbb170a180c0dd81590006011c79080111a02006465d804d8bc22e14301816b18aa2e644b98e06808f006465d8b850c0606ec0ac800303e5009e094812501ee1472011c01919762e14301816b004e3152008cb85008e004400c8cbb02b2000c01181f30b3a0d1c0e7404782b2000c00c8cbb0046011c0f84023803232ec0dd8022808f01342e78cfd096600442698019197605640f38b850a42034c0508e4107aa41c462a8485003a011c0ae84d719f631dc3d883e702a238c4293842a8143000c0ac8019197601340f386f2809b33f400c8cbb000605640f981bb18ee06fc6818533037232a403681bd19f2068c6da81f5064612cc02b801109a62e1429080d302ba31541a58ef1090a33d45a282b91a0e38d43468e310405009e021886106ce36fa008c0110047180c5c240118022056400c8cbb0376054401381550006001c05e81f0802300440268019197606ec0ac90cd029e00ac00e800300461d6c0f840238376053c01383cb124a0dfa008c04d0046315400c8cbb03760564001879f03e22e0c814801122f2056c682825f053e0d4a011c30b003232ec0dd804d004633ec0ac8003009607c409283cb05fe18aa041c04b07de0fc47178dbe80ff033426c8080809b008c67d8007003232ec5c28265009a180c0b58dbf18a9008e0118c12807b0f9c67e4037896e12d468388271a0500660b68b84801f001c09440058912135a001c0a9015a000c34d80371976003c6098b85000a05640b3826118aa0bfc0218244800b2e1400c8d03006e32ec0028d0101be428c72e400f8032340c01b8cbb000a34042ea84b501be031405084d70f5e1c2c007808100662e12007c03d18aa00dc65d800f015a064c0fe403d800a340400c8d03006e32ec2ea84b501be031401d819703be33ec01e9049010100f600780051a0202c4242848920f633fa01bc0191a0602c405680af06d203846098cf5006e315401e873300fe04f465481b1032a03b40c1407f807a)))) (q (q (q (ReplayFast.packedGroup 6 0x65c03f80ed034a0134390844d007e33ec3a382330e6204ea01cc079000231540088b85018e33f422387d900be32a40ca83c700ba01fc01c8cfa80bf2e140088cfd088e1f6437f874f08ce017c681800118aa161c066823319f60f9c20240cd88ce017c6818587170a33f422384cb018e340438f8dad18ee14c425980110006173c0668d03059e178c2ee82b3179206cc36e837d19f10336259831b1d150316233805f970a031c011ccff000231545c280350022008c91b8d0080472e1400184c500be13cc262800118aa00d40088003090a125c24a8493182633ec228806100461bf437f8197032a1e0c3858cbb1952220c60782b307720f641e28cf519f20a3c0db83a70dbe341a02fc00118aa2e1401a801100be1bf43cd87230f921f2c63b80c519f6032e3d58cfc818b173c5c282330ae2168c03c800118aa00d4008800303fe341467e88690a5630542d78d07036e3aec67c40bd8002315401a8011098a33fc67e84470a5602d68c58060815b2e140008c5500760044011866d0fe101fe68084911a0233f425980a30002315401d807e8107000c7a5405d800231540ca80ed0dfa1bfc397870b030a000462a8195000606c40d78d0319f2132c303837f00b902060008c5522221c94385848d094100fe0008c55032200fc5c2404d800231543998eb4807f000462a81a502d2340406783c719f608cc67e8571088e10ba01cc571046500de06a8e9a8063000462a8011039206fc0e28c77197632a40c8846e8033443c73484608003000467e40158d361a3a009c0391c8900060098cfb0002173c0088439002a14442cd851d01ee006463b853122861eec3cd87230636234439a8d03052633fa00cc001002a004c65a89490a2233ec21c85cf0022000c5cc8ccb197632a45c28039019e018437f87030e9e1d2c0fd8737090a037a00ac0371826006400a8c7680330064000801319f610e4298803101ce2a5a018c5310262000c01b8c131c2a004c67d8001002215042db85bd072e00c46c58ca901de340201bc019002633ec21c80010b9e004401b8d0109ca00fc63b8531152e15042db85bd0bc200c465d8081195100fe00c8001002601ec2ce804d095500660098cfb0872004400183471826006467f848b007e31dc5c288990fb202bc37e85270a561e545cc8d0308d632ec0e48208807f006467f84b900060d1c609801319f6122c01f83e7087214c4775879d0e9e100a00cc003068e304c01b8d010002173c008804d18ee14c400c88690bc232ec0409171195102064af8736809b00dc680801319f610e40008011170a1f6437e879b0f56340c2f081c90e3e32ec0c3804c8033004c67d84390002173c00885311dd61e846d887990e6a15bc654835301e6006201bc01319f612cc0418b84802700042e78011000633f402b80131a021dbc609806b006e33fc25c8047170a1f6406380af0dfa1c0c293852b0a6203143a58d0318ee131c2f081c9197624a439b8ca900ea030c52d82b304a233e2023c0ad19f900de67e8b85088e004c6808b8507da124c3d380790ede304c67e804b00221f6437e87030e461d2c3cc80370a22442422e8f61008e03c40798c77195214c439a4047844204b201bc0010b9e00448a1856b18ee149c29580f11732340c5cd80b4802733f40088003087e004c3d88e3b008e33fc01b80bd182500de24d8346802733f401b8081087e12cc26980010b9e00445c280d30196004c26b8c1319fe12143ec91090e0611943a587990c1e0d4c2b785270a5614c46818c77031e2e6405acca90e6e32ea040c00713f9004e00085cf01a6032c00984d6808f10fc00085cf002238c471d88d10a4e14c463b8b8517321f6465d8081182500de001804700560fb402c8cff1e96304c24480371709011e2888cfd087e03345c280d3016a034c21f84b30002173c06584d71826121402340cd8a32144467e843f0966134c00085cf0022149c2b587bb0f7a1e6c3d888d119fe18942db84cb13da41f42428c13019a135a01bc01108ae1f6438387b30e061d2c37f870b018e00042e784d7096a12dc2588d031a0e33fc5cd8079051e32a467a8737006e32ea065c76f1a02000c1a380010b9e034c22b8066816b04bc3d840838002173c00880e280cf121424d80cb09ad0176679872b19e90136654803f0002173c008845100462e7444c87d9090a340467f8703098a1d2c39b8cbb0bc2381c5cc86bf22d214e2011c7d9018e3c12000c0010c9a020a00cc0071659005607880072389001615980c280030004231808280030004041843500222e1467e805d18ee14c40028cff009a003e3b78c12800b2e1467e8c770a62037401140018032340409e8cfb009600042eb8cbb1b3231dc68080010bae32ec0078d03010610d40088cfd0a622e140338bd10ae236c439a8ca90b0e33fc598804d090a02d2000c13d19f6340400c800501b231dc00a800081b3012c6cc4001800200ce2988cfc800300140078d03000633f400081b3035a33e46548c0f047a0f12009c489182500066808083086a004400080130dfa0c0c5c240138f361c8c2158013027100166808cbb01ae003c681813d19f6012c041843500222e140408c1302aa1f64019817d0e0e07243d9829b19fe12c4002408181ae00440018347090a126c67f84b11db900ce06b801100661f6437f87030e16) (ReplayFast.packedGroup 6 0x13ac60b404582b2208434282890c5a33ac6908d35057230445d7404181b606e40f9868517da1a2c50c835309da0a8c3168d50802f005c04f403f8b3e042201ec63b021d00ee31d897c80733364668843d16f900de73f81a0806b3e0c1a9403398f21bb2013c4190b3646cc02480268063358c6478bb9185a02846af402d8d5a3aca015c5fd0c29008e6958d11193233646af8b39179900465dd818e800b00140088a2f003b089c04f401995b60d4a002c00514421574087801916fe2422008c011003300145fa40118ca208b40028a21002228a427c801900520c1c5e083971466391c07e8577144e168c2b08d0b126100661c986eb1b0e2a2a00bc5fb014a087c118919b08f600ba008c01700220d4a00bc01708ee0014510855d17ea1c5c0874017800a28842ae8bf50ac2151c0878931144e1d740f28028802716648a983071b3e3f141d5818d031609f400988670a0e104430f40138462021c63c4011844e2422002c005121200140a2400f9a4e02246948356800b10744968a3304264254513841d0d8a003c51780051781003e3fb8d810ff21f0c02a8a290b5613ec75288bf0ae9001643882e48007134c6264001800a33f400b8cff0002315400880031a022e14290803501a602d2001c005002e33fc67e83eb000231540088003170a00d405784471826234404b876f0f421d3c67d8799111a1454242856d1b260d4a002c0051976003c0dd8cfd0a4e14ac681802300264374680401399fa003c0028cbb00462e14223800118aa00d400181bb03e607dc294852f0a4e005c67f83eb0972015c03880110026034c00c8cfb00c215342a186fd0dfe1e6c3858dfd228200ac0ab8fc9003a03a465486ef022a13742fb82fb18261a543f9875516e641c43b8877d1a2e0cc452791391db100ae67e800f000a32ec0118b85088e005c67f80110002315401a80d300c21bf43cd91410c321bfc3858795097200642a68527002633ec00181bb03e607dc1f5813f1bca00ac6098755090a11ac23685710ca2207a015c0051976003c0dd8cfd002e33fc0008c5509ba1224654914508d5008e67e852b1a06001465d801719fe12e42e785e11a0210fc5c28019800a32ec00b8cff00023154008803501a600640308cfb0e0e1ecc26b848509121d54609400f98ee33f400b8cff000231540088b85006a008c023800f11a1008e0198c768027005c67f8011221e034c38387b31e0d003e3d087a51b621c1c0498a48800b000c0028023182600ac67d800f090a3d2a007c013000a340467e843f002e33fc1f58e31000a34040078426802700140098d010baa035c00b8cff0f62136a015c005002634042ea801719fe004400c8b84800b00ac3dd800118aa004c0028cfb0a2a174c0088037005a15aa015c00519f6004c3cd80ca801f14ac0094005800a31dc0008c55002614b488887270e9200ac008800f012a11bc2e78031086a005c67f80811826127c276400f8026001463b852d00023154075801719fe12ec0d580710022003c38a400580562e1401c8ca900ea07040678051002e33fc00984bb035601c400880030ba602f4002819a80732e140008c55002e33fc0c48012806f14ac67e400f8192003a018c00100723152015c00118aa065c0074013802e33fc00984b919f9004e02380131a0e00ac67c81a91a06005c67f8071000231540018b85006a033c722803d0dfe1c0c15c82bf0e161d2c67a8887006e00c40e28c130bae32a414e8d0103220f1c73d8cfa806f06a40008c550022065c0118ba5006e076c1448cf507721fb2009c02b19f206a400b8cff00e2000462a80110cde0b1c0098c13007603240cb8047007a33f402b83eb177e3d440a18745006e33d201ec0510081004e0098cfb007a028c01f40419bea391201ec01319f600ac67c82c719fa015c01e803f8ede340201ec01719fe01c400180d70bae455c3d980671e9500b621c8cfc8027005c67f8071005633e40d482c7170a014422880cf1bea004a015cd03039a005c67f800118aa000c0e5802b098e0e64679802d19f6010428a83e9170a05fc0288451019e004c37f8e3b0e9e10042458c1300e60a9c683817b034a069c6548c7701f2296c780402d970a00b40008c55005600e63b78c13032e02b2015c00118aa004468085d7170a00d43874023800231540cb807e804315c42414017802e340c01c8c1308ce2e14011804d01a2340467a8497011a33f4223852b00023154008876f06a633ec28a80a90f55005e0008c550072304c0088017090a125c24d8d0119f62e1488786ff0e9e223467e40178072304c001808f0002315401f8cfb0082132c0158ca901da01b401c8c1300060a2402e8021008a11f47f18b8519be15c4328805108a210bc65d82cf056609ec679820104ea1d8c01e801680bb00e46098003011500fe01c8083182500ae01c8c1300f2000c01f8d0100ba340c2658587038a030c83e82b319f6112c5cd801d005603fc04580890e523d7c2428289054e0b346838cf5096e2d4202ec467007e3404026cb8501a6008a01fc0391826119c0018497007e340c026858116822e1401180d1019e33d465d83d9054a3634607404d807220ec609403f8b0e20ea01cc00118aa00ec01c8cbb0192065c062807f1a0600fc6548587046633ec28a871f18ee044c2e7884a807f00e465d800118aa)) (q (ReplayFast.packedGroup 6 0x4c1dc86c30016027404c86ab0d8a24141d08cf7172a19bc2d1800d0c3218747ba832b125a3df4329852d1af20004041815902721cb43c4903f039a174c2d7808d0ae208cc2f7400d804a004c3c6877d007a1944006800b013a026404d867b0fd21c9c3ab823b065614b41438138804b031406487c30ee601b4038803f004a01a40378217062e0c4c08286930c6e01ac336857b115d01ae036807100d501be01280b880d3009401f800301920d4c0018773042e18346e0841901a6398c068884d0aa2214a012c0c9083a03243b98025042e0c5c08287eb00d2167c43e8522804b032401e8025083e0b6a035c57b10a9009606480590ee6032401f80d9172601a401e806f050a00bc17c800b013201b4038810501e603c418b806b1c823c3405b8ca301762db46578161004902de01e80030cbe00d2035c069007a0a1401780f31032004c1dc80030d8601b40358583180a197432f8083181a2a3485388f3067e033c600406f800600f40348b9300de036c3c380f3016e00d2037c03d00d201b4038806f1956199c07980b681b700f424d82da81b303243b98315020a2e4a01fc03d0ee6032404f8217062e0c4c08282f7007e005e00b83c281932314003806d0e7601ac064886e81730d4c001403d91ee000c00983b9005200f43ef87fb017103360018ce3042622b42ae88ca807b000c00983b9005200f447986bd00da01c448285f9008e1fe43e1830713f2033446e8f550afa231462588d4819b000c2828a9911aa151c462403d80e201bc63f89048027000c009803d11ba03347238904819b001c437800300da01c40ad8939125a221410b822710b637043368771116a374c20e80dc807b000c44a80690726250c01e88e911e6153463386430bf2235410e822b0c2215644198413118900f600180cd110a1aac44a83930026250c47485670d8a20bc2ac803d16b62312066c013000602e602389048027225400387f90f861dcc39d8013000601b4035886f01722212064cf65107d02e66e08dd5042e04141a98b93107e3d94462401380a621bc47b866b10b6004c10b883f00da01ac7b28317118a041401f80cc80270e4c001806900da01c41a984bf11d2241400980d8810f0a040a68086802b089c02040038192225400a800310b50056003886f002a23a447f8845110a20fc7ac87410f221cf46e681d704ce370200ac8ff002a032c4174015818a20fc47f806d00d6074408581990e7a373481790811109000e00188ff019201b4038806b0172036c4728843113623bc06f88cb1eaa13e43e3819d0e8607447b2819f106a21dc082839d06de00547df40df91fe02e406d88ef0dce037a06dc0b911d223fc471800311ba23fc37380db0fc61f1403680711eaa231406fc59b1ed103767aa88c481b723dc038806f18fe013c47940b9907e032400188ff00da01c403580b911ca226c7ac81d70e7206746e984f909f615e446588db0b462b1a06ccf7311b902e6036807101723d6439c8dd31ee6000c46e40b981922252001c9050006005c05c8003800623dc066c6691169000e064889511fe16641cb8fe90006143428580cc8007036400188ff0b320e5c7f480c9061e06348718faf06421632001c0d90b4623fc2cc83971fd220fc4748c3d019a075c3a187d70006176206cc8ff0b320e5c7f48d690b1611cc066c8ff00d201c403788f7187a1cfc3e78c7f0436033206bc66d1179034e424866d10f5034633688b4819f188460340cda1a223ca065c64b0ca9032605188fe818b001c437401b803628da021c39712921e1410984130086466c05ed199043619cc01740438012084c08d4033862e0172004c0bd072e13f411380c908461e1400486dd0a46010c0194009817a031436b859f00124402064c397044e408c18390510bfa0c8408e40bd817a0c1c1cb90510c1a408c46140c78cc62b5c33340c5860e17ec82840bd9e2e1b5c47540b5824e23e2057c1290a360f8a054c165015102b65c089631a26147a054cb6702da31ca052c07d03a5028e1b98134814313f484b853f01f614247c9860b0d45025e2a2810e812b152c0874093889e043a048c455021d01d604a809100ea2a1c007c2d3001d01d62a88093012a043c1e788b700ea280a04ac30501262dfc5604093812635f2007c59f00b2045c20e811f196a003a049c007045a024c082809515f6025c10b8078812b02440498105000e08b403c8217012e19ac04a40978a9a1aa443f8a2a812b2a1c16989f28127024c03c8117044e2772049c5630a9a2a5c1028a86812323f420d89d100f2085c11686c31c8e1fe43b989072366041418b808f800e0172046c0071455022e27e85e681131bc401440878bf6198c28989150495020e00383788103056c36240659b9a1fec6e080650d8901fe1ce822f06b101e632d83528097012c092860b214d00e61af8038802f466400b4077a3321e5a03ac4190bfd01ce029830880cf1824121406198ce024201fd0ff007d017e87f868080bb0014518405787e60cea02aceaf1f0d01263558e1f0742085c024405186a64402026c217020a319c4644009844e00241a9404992721be2023c15b1c8d01165c082fc80830bb403b882107360ee46f28d9f1f8a235c1d5835b04f209f41ee83e107b631e437580db037201040f9804506a6021c02384e708ea1024433404786b6) (ReplayFast.packedGroup 6 0x3eb402b8067021e01be1fd892e80cf17ec05b91990aa22934037821706a60b6c332806705822b62037c0810ff21dcc2fd80b72332001418982f715b203bc16040578bf602dc8cc80050d4a0c9c024806507421e3c40783bf19ee2e540e681ab01aa19bc15d85a309863df42f78001042e087451c918f01c6058c0378639125a03a41fa87010466015c24c84248003018400040ef850a43b2014c03d005103ae23384a681a312f400540cf83da0322063c58b001503162f9800a80ff1b0c067407587fa043a01bc1d1021600da020ce7f049232e201dc075060e00ec0208435018e2b7c0278ae30bea01fc574822d01021a9c3fc87ff0fee2bac48f87dd0f9a36046c1854d0c4642f41cf86691662088c5e3407f8076013c0638adf00fe379453883250d0a247c06240c781de013c01d8ae3060e2ba411680810ff22bac48f87dd1b060e7c5888bc70e2e09c4055c46718fd010603a803b072e043c003801514e2010402780ab15d208b404087f915d6247c39d8d830aa20e7c56c89ab210e08dc0c0896512220c72055c89d20c1010601d80150082013c56f8a71000e1a1448f80ab018b25940ec805081570d9412689531a890146094891118a5010656f839715d2020402787f715d6247c3768b111b0242f47b7800a8077089c02080b9235a00ec04e825d00120e5c5a480c505ba2114055805104c618d412b82bd0d2e2c745408b270c5a096418f40519692211408786f7083a0142062c0c50c960d8c13740c5a35a027412e916b00a102ae08786830292239c1b08aff163a0a8c276903880eb2b9403a809d84fa43b203ad1ad04ba45ac01d8009072e01d409985b316362bec087842915a213b44c883631a7d01d60048075164500ee8d68307013a27e201ac307002d00a611380008027017c0098001000e043c2b489310052085c11380d08053043c2b48035005246640098639007643bc4838123189603d4814403580261b02014c05f0051004e00990ff07ee004c20e812100e900a605580008027004c2768001018a183c0484013800200d488f80292332004a062c035000201e42cd89490a3a32d434e850100ea46640638207104901e62768719021d00d61158001821e24e403c85fb006a1b0c003805d01d6299436287f70ef620043c98d810ff21dcc16d83531da2043448885510aba026c18289ab15d616747cf810700022b8c07b8a7119ee01247c4903f0cee031207bc35d0c6608cc1b5400195d61864000915314e103ae2ae8a4c80f301e40148353021e013404d80991f59039e2cc800a81af41b448e40d38b3a454a023c81b0d4500fe06b838c804f0be41d08774804b1594087401987421dc43b98d810f1a2e5447d83be8017002c58680470196009a005c03f1366034c56e815b01ce011c012855d042e043c1a9800b00321c5c34e86970bfa374403a4027804e25d2069c0d30cfa034c023802706a608c410f88df104a25d2069c959004e0b0c4ba4027808e001c0ac80eb021e034c07b82c9004e0d4a07bc0d30ac22b72077c6490d72371a075c56901a72c344d980f7008e039c8408b0f1cfa2952035c0d500d5011e582800714522c3c02380ef1366034c075864b14ee0be40eb83a10eea085c7b08b0a81ef03ac53b40ef9366011c0038a2901d629dc07783a1161d03be0eb83bf0cd21e345628773205e449c4ba82c315b9011e0238a5481a7034c075804700522c32069cb0d160a237c2ac801d0ace2b744fb897507ee070a023c0d3008e2c341b1864b1521034e5828047161a2bbc04a832512ea2c142a78aee808f2c143618047235a0c1c06980eb0dda0e5c2ac8b0b15ba3bd47644047808e2c1476b85fb1cc6153457740eb81d6014c76b80eb132a2c14075805301de03dc58540ef81de173c11c40f781d6028c58680810fee36045878e1711ae2c22077c0eb0d7e0d6c48140ed86e209aa075c0a3161a00fe073803f06a6085c52a918f0c7208b43e98958807f039c52a89b3007e24b420e841715ba01362ae810e807f0be4026803f15b9039e0038a2881c71abc29686e481bf130c03840dd94da33dc56a40db88b6043a06cc445021d029e1d082f9062a029c3b8404da31e013476840d7850a0e22067c9e50cda033a05bc22b016d026e2ae809a81a7053400b40d1a31e2472002c0070009033e1d4820c819b19ac4dd40c986e21ea45e140c58cf201c2006c37b0019015e6b48056817717ec8cd82811dc621d47d3400199ee2e5426183a105f21e4c3bc86fb077a0efc6e08dc501aa06ac00040b9882600aa05bc90b06a5027610a825c813316746db408182b6391c04c90930101026604c8213013200240ad8e470686056c7238bee8137158c56f409981021a9c0ad8e47163e013c04086a702b6391c58f809902b6391c3008aeb0aba191c558409982b6391c592408d8cda2b32000c001211901c600084ee80df000438a406d800238e2035c0011c4d01a61278d79041e2302023cb050ab22b7201fc11112cd00f61138060804b044418b82e10ed1004e10e8824801b2e3c5e6862117b5002e63a83528007157c08740018016000c01287f90002020435388f30d52011c46d80cd01ad002e00180250ff200040238863000600943fc800101021a9c47986a9008e00f446d8009119615742c788ac80032214012880d0ff21e343be803d0006))) (q (q (ReplayFast.packedGroup 6 0x4485f8088804b004402a9029025642fc04684ed01ae20dc5a3802502e6022c2a04025984632c40ca8c588023084c02a8089044e084c00880f11079004602a80250022010c044401180aa03c40128009025613b404680b500f23c5c2098119023e004c4a690d300124664017854106d603bc18682850022037c0348390816b020c0fa80b51991009602a802500020024076c0ed0111009606980550256009402640f181e201e400484fd01fa0e5c05c8113083a052416d90cd1d7e3c046f980bf0f7e12aa089c0fd072e028207ec05501fa107421180f10826044c05ec0bd0025044e02a80fd083a022207ecf1700f3146c2cf859b025601e2050c0550111022e0df80fc80ab1adc004824d0116028402a408b849a1adc0458009908a084c0048088807702342768c22801f019c02486510a22018401d80471cfa0004007801281ff0b6c15782a905de3d2a062c0c50bd903be01782850a06199c26683d6818b0bd407f400b807a03140058fb901de3b8206ac0d51b6d034e0698113022f028c00e802a8227028c044410f97b21d4c5b8410b8216335466d811116f1042e0858117021e2df2085cb7702263362057c639001a042c35a8dc7015d042e20e800d009e0222063c0d7018d036e83c892509e9003600680af88320c62006c4190c7202bc32a80af0c723b3c006897d02162bda006c0af014618e46de86e70b36107489e800d0bc217a2006c6e705ea13c448a86391f4a094c06d800c815f02bc20e8065118e19b402b40af8c72046c06c8001000e108c2cd88570106393c45980af021601aa08dc42310ae18e4727882481b3046c06d80d9174d046e5d681151a85043e220810e822f110c0874115888e043a089c459021d0446224810e8217154c08741098852043a083c557021d03fe2b885cc81fb15c42e440f98ae21202005c591001503de23b800a81eb062c00540ef8b72002a071c5bf0015037e2e0800a81bb063400540d78b2e002a06ac595001501a616b8068819f46641fb40cda3320532013c5f90d7a009a01cc039021d02ee8cc80ba800300044c140b5800202d2064c001029502de0008b1c813f0004620409b800213da046c00105450226000892a81030004447407f80020b2a03bc0010c5901ce00088ba80df0004480406b80022bfa033c001150101960008ad280c300044de405780022812026c001162901260008b26808f0004531403f80022ba2015c099002500a60008b22802b000476a401380024402002c4110055000601480050cda268c1a9822b043a085c002801301021fdc6c087f90f861dcc01f8001008e0c5c1898015020a1a4c3368fa10016260442e8a03104a17ec0bb8ac8808f00fc4b0401586a6085c002801301021fe43b983170216249a009c01500020224009400580020014009800100be011c002810f06a613b440b803f0002280c2fd8e63000a011c276810f0432056c3618d4f06c2246a023c0810ff21dcc01f8001000e00a41a9884f1212085c10e822b062e2094490810b131100fe0148144807b13fc005402980be0002013c3070d4500561c98001000a004c8d7835b002a014c1d58fc51b3e0c1c0398f8111421a0c1a4821d053204fc66588310b4a18da002c12b0003000401e804d000200a4113809f0075000600286c30092015c1938001042e018401389d3231e01bc11640278092018456f8057064e000410b8005231e026c2b3822d021e0fec013866d12ad009e024806100ae00141938001042e463c42b821d0136043c496870101d208b41fd8adf0ace153401f8a71004e2af201fc04900ae0c9c0008217000a026c087918f10ae08744968701081a08b41fd85fb0c7208ac1b880c903d2078c03f83af0a120b64023826d0d360f441ec83cb007e1682030c057000a0c9c000821704aa015c00283270002085c6e087770e8215740879199065e03a41fd85470ac215640248061004e26dc0338065139619b4535406780921b0c13b866d123101968cc864d1dfa10341fd80c9039a2b248db89fa80c3157408783fb0ab20124361808d13fd015e030805702b6270c024822d0d8619b452083fb12d5018602b804902b608b4361855912d627141fd8be880af015c03380810ff2018410b80650ee60334002406180c20192033c0570092019c03b83fb00fd019e026806580923eb449783fb02bd015e5268001042e0124002898f0222156418b8cf114b9012602b804d01aa0124029806507f62472032c0d50092014c000919900ae019449685610aba043c1fd840d019e0e52032c0d50092014c0008217231e0012024c067000a012472387f90ee601941938dc1042e0002032c0670092391c3fc877301aa015c002806500c203742fd80b72332085c10e831305ee0b0406b8bea80cb151c02b404980ce00140ad8939042e0194035402785ce012451c80df004d01ae4e689c710b20b9c0248a39004e3f1c26182bb036a01aa032c05702b6035403280dd923a035e1fd804c80cb019c02b800502b624e410b86a50ac2151c33680d50c72393c2fd80b700ca15743c7880f021e0fec5b28a6d01ae0374074903f1472037e7e382bb01bd0356033822d1c8e1fe43b98057000a035410b80cd862e044406640d580ae0186030804c819b03344c44067964a015c2ae810f07f6260202bcaeb00ae29c4069892e80af) (ReplayFast.packedGroup 6 0x1c002802f0026258c28f81371a26004c0958005005e004428e80910056003c02d40058256005400280d7005e015c28e800f8926003a00ac011002a00944328090802b00242e58031002204ac4ec8037002900c601780130a3a012c28f402f8022003403040198b360034004810905be00fc00c893680434434006c12b001a014c01b803500a20056034810a801b003401b803500a2014c0268247002a01a401c401580a61b5c276901f00b200244ec90dd00a2107c0578493005e22cc00280f300b500360048001006e005401a805100a6024401084ed01260034249849f015200c4037809512d900d601b803480ab24c42a48a26806705c4019405180aa00ca026c04d0065012e095841d0066001c0ba806d1d560244028804a80b7043c08a805a806f00dc019403580a600d2039c55b1499016e6b58d710ae632da01ec0530bd900ce0008011007a01dc019805b0d2e01cc7db807510c901de00880d880eb2ed403a875880af00440484047808e015a010c02101b501d6010900480032114000407391c20002037c021080d01b601088a480d718c400040698042071a033cdc700010196767800080c7008483c40619d82000202ec0211ca5016e6de800080af1b3400040558d960002029c6e7000101463648000809b1b1c00040498d720002023c6b5000101160108a748087008453840418042250201fc021127d00f636980008077008453d403786ee000201ac02103e9005e00b898a806719140004025817e02c406084c7004900ae31c80af0121009e6b9811517b5005e00b802b004e2bac0108a7115be1b44526402795d600040658007005600845388027144100ae000908100022b7c00b90b50129005e000802b002e21145234017800200ac00b83631499005e000824d0c963b3c0038016805700845388029005639f4575402b80022b6412689648053001c510402792ca39f452640178042244400b402590e60012010c0a30001005e00381f5038e04a462440158026054c800851e8027167c2cd800f0002004409980908023192c000400f800204cc276400380021b9c86c913d01890006007800100060222007c003001e004a001c05f0005003e00186f100060024069805b001e033c001400f80a603b4001800901a6016a002c03d018d000e00180890002001406a804d007e041c001881100250016000803f09f2000c032801323320e6c00b80bb006a021c0308301008e190402e80750bd5000e00280030001001600880048007001400880990d12000a002cb33000a00a4335805700560002002c03f00d60fec04b4003809a041c01f4001811e003c01f8015060e0094188801300c2027c0338049006e421c5e3827104f2009c000806b0006150c0264003802600a400187e5012e338c38b80ab016d000e009859d030201841cb91af06221d0c3bc862f1eca00cc0e6807b042e00ec2558005017e008407a400180ce018404e8397235e0c1c02085f90d0a01dc11b800103a2000c028404198c60b02013d08703020c4404e8397235e0c9c01483f90822108401789a5185603a408080dd004e145c05b868500ee1ed43dc86ad187e31744678d810e8606cc1d18fc30c5e07540364037804a019c04f8061002600fc00a809d072e46bc183839f076a0ecc01b83bf039a02040e880010076108420b809700d6096c160403b89c216746cb84a5010a018c061403780920c443c6878b0ee61edc6c08033062a359c10b869107f21b8c5768076802b0c4400a40258622033401a8015802a00fa007c01d001e00a200ac04900de01741cb801500520a04066808722ea03fc033866f042e0b9c02340158a220174328809f00ce011c053806b0012017404f80670092011c02783a10d62375403b8ce4800700040018011002a0024003812900020e5c0128083006e02cc081832e806f0adc1db80fb029d00960088397235e0c841974015822e004601d808f0012027c0308047004a015c00a80671baa1dcc3c687770e821dc43bd8d810a4e00dc04d8049198203841d086b1172a33dc7c4801103aa0ef42d682c5052a40440cf4025872600943758d870111009600a808f011200ec0238009013e37543b88dd3009a00fc0248025194203ac083403b811e0c4400480c90d7e07bc02b808f007601bc0308067008200040e88249006d0106183814706c207ac7cb8a5b0b76342a01dc06100ce01340408040804b02242fd80d101ee039c06f80e31d5a3b8c1b586bb0089004606880f70b461c22004c12b00aa004481490bf09da023401280091f0e3e4c06b84230826010c7b08613007600a407c8bbd1aea210423480728087004485f8227014100ee00480250c262ef45aa40098256002402a803b01060d9c0128011205242fc04684ed00fe2d34632811118c100ee0958055002240a485f808d09da444c03f8c58804b00447c38011004a183c7c94025804a004485f805500c900960348025008601540958011000e42fc8148009008e017401d8c7900ad00ee026807d014a00041b8803a80d30154030404380223e4c02a8011217e40f41148012804b015409580110db602e481490bf011a13b400480b51f26108c0308025207a1d540bc8141017900960128043001201540089029025642fc04684ed016a035c6118c59032e33240dc91a12289010e1318bdd00aa)) (q (ReplayFast.packedGroup 3 0x24001800100e50026032800500022962002c003000a010c2a4855b008a019401d40059baa1dc43b9877b0f1a001400485490ab62c5c0328b008013000c6ea87730f1a1dc43bd8aeb000b3e241d0828680070034008804702560034002859b00620bd4010805f09e203940088031000a019c024800900d600cc010802f1f7202bc01b80a90256003c01380070b36258c09280e9003e00f40568931020a003417a84f1000622ac031800b049e3d840118217022a130418b8b6716fa2e7c5cb801900e1003e0188005005e00dc003801100d6006c2cd803d015a0b44033804912c6003417a805d0c4e1352002c0370012) (q (ReplayFast.packedGroup 2 0xc005800512ee25945f2839507f6041a005c005130a001c4988009000224ec027801d044e0be41d0897d1c5200b437a82dd046a09a2004c041000b001c001810d0012000c00280071456156c00b4009800a01940ac8003000e015401440058016002400280010a92294a005c005000600045264009800a) (ReplayFast.packedGroup 0 0x4401b80010006002c032800512da26140048007126224ec48880a68017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29761 : (runProg 6 (evenMask 217) (s29761,get4 s29761 0) p29761).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h56 h64 h68 h78 h84 h93 h99 h108 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u50 := (R u114 Z2560 114)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s29761 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3864,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u1 Z817 1),(R (R Z5304 u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1734,Z6919,Z1734,Z1734⟩,(R u121 Z2544 121)⟩,⟨⟨Z269,Z4350,Z269,Z269⟩,⟨(R u93 Z1058 93),(R (R Z5650 u56 56) u120 120),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1922,(R Z7248 u28 28),Z1922,Z1922⟩,Z2863⟩,⟨⟨(R u65 Z431 65),(R (R Z4724 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R (R Z5815 u56 56) u120 120) u127 127),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u121 Z2117 121),(R Z7592 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3353⟩,⟨⟨Z599,(R (R Z4898 u56 56) u120 120),Z599,Z599⟩,⟨(R u93 Z1484 93),(R (R Z6799 u68 68) u99 99),(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2330,Z3579⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3998,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u114 Z899 114),(R (R Z5379 u56 56) u120 120),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u114 Z1757 114),(R Z6995 u28 28),(R u114 Z1757 114),(R u114 Z1757 114)⟩,Z2632⟩,⟨⟨(R u7 Z314 7),Z4486,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1110,Z5689,Z1110,Z1110⟩,⟨Z1965,(R Z7300 u99 99),Z1965,Z1965⟩,(R u121 Z2963 121)⟩,⟨⟨Z482,(R (R Z4781 u56 56) u120 120),Z482,Z482⟩,⟨(R Z1338 u122 122),(R Z5868 u127 127),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z7696 u28 28),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3415⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5005 u78 78),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1560,(R Z6838 u68 68),Z1560,Z1560⟩,(R Z2396 u78 78),Z3647⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4114 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z943,Z5454,Z943,Z943⟩,⟨Z1824,(R Z7061 u99 99),Z1824,Z1824⟩,(R u114 Z2695 114)⟩,⟨⟨(R u71 Z332 71),Z4562,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1145 7),(R (R Z5722 u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1996 7),(R Z7427 u99 99),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z3069 u127 127)⟩,⟨⟨Z523,(R (R Z4835 u56 56) u120 120),Z523,Z523⟩,⟨Z1379,(R Z6735 u68 68),Z1379,Z1379⟩,⟨(R (R Z2240 u99 99) u108 108),(R (R Z7751 u28 28) u99 99),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,Z3456⟩,⟨⟨(R u71 Z742 71),(R (R Z5205 u56 56) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6858 u68 68),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2440,Z3733⟩⟩,⟨⟨⟨Z163,(R Z4250 u127 127),Z163,Z163⟩,⟨(R u84 Z1011 84),(R (R Z5503 u56 56) u120 120),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R (R Z1867 u68 68) u99 99),(R Z7153 u99 99),(R (R Z1867 u68 68) u99 99),(R (R Z1867 u68 68) u99 99)⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨(R u71 Z368 71),Z4642,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5772,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2058,(R Z7494 u99 99),Z2058,Z2058⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z551,Z4859,Z551,Z551⟩,⟨(R u84 Z1428 84),(R Z6758 u68 68),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u44 Z2258 44),(R Z7781 u99 99),(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3519⟩,⟨⟨Z783,(R Z5267 u127 127),Z783,Z783⟩,⟨Z1657,Z6886,Z1657,Z1657⟩,Z2489,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3880,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z845 65),(R Z5312 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1739,Z6926,Z1739,Z1739⟩,(R u121 Z2551 121)⟩,⟨⟨(R Z294 u78 78),(R Z4366 u127 127),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1076,(R (R Z5660 u56 56) u120 120),Z1076,Z1076⟩,⟨Z1928,(R Z7255 u28 28),Z1928,Z1928⟩,(R Z2874 u120 120)⟩,⟨⟨Z450,(R Z4739 u78 78),Z450,Z450⟩,⟨(R u121 Z1276 121),(R (R Z5829 u56 56) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2125 121),Z7602,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3372⟩,⟨⟨(R u93 Z637 93),(R (R (R Z4934 u56 56) u78 78) u120 120),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R (R u93 Z1495 93) u125 125),(R (R Z6811 u68 68) u99 99),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,Z2339,Z3613⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4022,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u114 (R u84 Z905 84) 114),(R (R Z5394 u56 56) u120 120),(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨Z1773,(R Z7000 u28 28),Z1773,Z1773⟩,Z2648⟩,⟨⟨(R u71 Z318 71),Z4506,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1124 u118 118),(R (R Z5699 u56 56) u120 120),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z1974 u118 118),(R Z7322 u28 28),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u57 Z3021 57)⟩,⟨⟨(R Z489 u78 78),Z4788,(R Z489 u78 78),(R Z489 u78 78)⟩,⟨Z1358,(R Z6713 u68 68),Z1358,Z1358⟩,⟨(R u44 Z2191 44),(R Z7715 u99 99),(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3427⟩,⟨⟨(R u7 Z713 7),(R Z5017 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1579 u29 29),(R (R Z6843 u28 28) u68 68),(R Z1579 u29 29),(R Z1579 u29 29)⟩,Z2407,Z3663⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4195,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z948 84),Z5466,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1828,(R Z7072 u28 28),Z1828,Z1828⟩,(R u114 Z2706 114)⟩,⟨⟨(R u7 Z336 7),(R Z4586 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1158 71),(R (R Z5735 u56 56) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2013 71),(R Z7448 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3106⟩,⟨⟨Z532,Z4840,Z532,Z532⟩,⟨Z1388,(R (R Z6741 u68 68) u99 99),Z1388,Z1388⟩,⟨(R u44 Z2246 44),(R Z7756 u28 28),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3471⟩,⟨⟨(R u71 Z749 71),Z5237,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1638,(R (R Z6864 u68 68) u99 99),Z1638,Z1638⟩,(R Z2451 u127 127),Z3750⟩⟩,⟨⟨⟨Z194,Z4274,Z194,Z194⟩,⟨(R u84 (R Z1019 u68 68) 84),(R (R Z5595 u56 56) u120 120),(R u84 (R Z1019 u68 68) 84),(R u84 (R Z1019 u68 68) 84)⟩,⟨Z1879,Z7182,Z1879,Z1879⟩,(R u62 (R u54 Z2780 54) 62)⟩,⟨⟨Z387,(R (R Z4663 u56 56) u120 120),Z387,Z387⟩,⟨(R u84 Z1209 84),(R (R Z5786 u56 56) u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2071,(R Z7529 u28 28),Z2071,Z2071⟩,(R u126 Z3303 126)⟩,⟨⟨(R u44 Z559 44),Z4868,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1432,(R Z6764 u68 68),Z1432,Z1432⟩,⟨(R u44 Z2262 44),(R Z7801 u99 99),(R u44 Z2262 44),(R u44 Z2262 44)⟩,Z3546⟩,⟨⟨Z801,Z5273,Z801,Z801⟩,⟨(R u1 Z1666 1),Z6890,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2501 u108 108),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3885,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z854 65),Z5352,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u114 Z1744 114),Z6941,(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R (R (R u114 Z2607 114) u118 118) u122 122)⟩,⟨⟨(R Z298 u78 78),Z4443,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1088,Z5670,Z1088,Z1088⟩,⟨(R u54 Z1940 54),(R Z7265 u99 99),(R u54 Z1940 54),(R u54 Z1940 54)⟩,(R u57 Z2941 57)⟩,⟨⟨Z459,(R (R (R Z4748 u56 56) u78 78) u120 120),Z459,Z459⟩,⟨Z1288,(R Z5837 u127 127),Z1288,Z1288⟩,⟨Z2136,(R Z7616 u99 99),Z2136,Z2136⟩,Z3382⟩,⟨⟨Z653,(R Z4981 u78 78),Z653,Z653⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z6817 u68 68),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R Z2346 u125 125),Z3618⟩⟩,⟨⟨⟨Z35,Z4042,Z35,Z35⟩,⟨(R u114 Z909 114),(R (R Z5415 u56 56) u120 120),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1790,(R Z7016 u99 99),Z1790,Z1790⟩,(R Z2662 u99 99)⟩,⟨⟨(R u71 Z322 71),Z4540,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1128 u118 118),(R (R (R Z5706 u56 56) u120 120) u127 127),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1981 7),(R Z7357 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3031 57)⟩,⟨⟨Z493,(R (R Z4796 u56 56) u120 120),Z493,Z493⟩,⟨(R Z1365 u28 28),(R (R Z6721 u28 28) u68 68),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u44 Z2198 44),(R Z7738 u28 28),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3443⟩,⟨⟨(R u7 Z720 7),(R Z5025 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1584,(R Z6848 u68 68),Z1584,Z1584⟩,Z2425,Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4214,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z997 84),Z5477,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u44 Z1833 44),Z7080,(R u44 Z1833 44),(R u44 Z1833 44)⟩,Z2719⟩,⟨⟨(R u7 Z340 7),Z4602,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1167 71),(R (R Z5747 u56 56) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2024 u99 99),Z7466,(R Z2024 u99 99),(R Z2024 u99 99)⟩,(R (R Z3120 u108 108) u122 122)⟩,⟨⟨Z541,(R (R Z4846 u56 56) u120 120),Z541,Z541⟩,⟨Z1392,(R Z6746 u68 68),Z1392,Z1392⟩,⟨(R u44 Z2250 44),(R Z7762 u28 28),(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3495⟩,⟨⟨Z770,Z5248,Z770,Z770⟩,⟨Z1646,(R Z6869 u68 68),Z1646,Z1646⟩,(R u44 Z2459 44),Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4304 u56 56) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,(R (R Z5614 u56 56) u120 120),Z1023,Z1023⟩,⟨Z1900,Z7199,Z1900,Z1900⟩,Z2836⟩,⟨⟨(R u65 Z415 65),(R (R Z4698 u56 56) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1222,Z5794,Z1222,Z1222⟩,⟨(R Z2079 u120 120),(R Z7550 u99 99),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3318⟩,⟨⟨Z575,(R Z4875 u127 127),Z575,Z575⟩,⟨(R u84 Z1437 84),(R Z6777 u68 68),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2295,(R Z7830 u99 99),Z2295,Z2295⟩,Z3563⟩,⟨⟨(R Z805 u78 78),Z5278,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R u65 Z1695 65),(R Z6894 u99 99),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2506 u108 108),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3974 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z887 u20 20) u50 50),Z5361,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨(R u114 Z1752 114),(R Z6985 u99 99),(R u114 Z1752 114),(R u114 Z1752 114)⟩,Z2613⟩,⟨⟨(R u7 Z308 7),(R Z4466 u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1103,Z5678,Z1103,Z1103⟩,⟨Z1955,(R Z7276 u99 99),Z1955,Z1955⟩,(R u121 Z2956 121)⟩,⟨⟨Z470,Z4774,Z470,Z470⟩,⟨Z1326,(R Z5852 u127 127),Z1326,Z1326⟩,⟨Z2171,(R Z7668 u99 99),Z2171,Z2171⟩,Z3388⟩,⟨⟨(R Z673 u30 30),(R Z4993 u78 78),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u126 Z1539 126),(R Z6831 u68 68),(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R u126 Z2382 126),Z3633⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4082 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z938 u20 20),Z5447,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u44 Z1820 44),Z7039,(R u44 Z1820 44),(R u44 Z1820 44)⟩,Z2666⟩,⟨⟨(R u71 Z328 71),Z4546,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1137 7),(R (R Z5714 u56 56) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1990 7),(R Z7404 u99 99),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3048 121)⟩,⟨⟨Z515,Z4809,Z515,Z515⟩,⟨Z1372,(R Z6731 u68 68),Z1372,Z1372⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z7742 u28 28),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,Z3451⟩,⟨⟨(R u71 Z733 71),(R Z5040 u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1606,(R Z6854 u68 68),Z1606,Z1606⟩,Z2429,Z3715⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4241 u56 56) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1003 84),(R (R Z5491 u56 56) u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1837,(R Z7132 u28 28),Z1837,Z1837⟩,Z2757⟩,⟨⟨(R u7 Z344 7),(R Z4618 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1174 71),(R (R Z5758 u56 56) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2053 u56 56),(R Z7472 u99 99),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u126 Z3203 126)⟩,⟨⟨Z546,Z4850,Z546,Z546⟩,⟨Z1424,(R (R Z6754 u28 28) u68 68),Z1424,Z1424⟩,⟨(R u44 Z2254 44),(R Z7769 u99 99),(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3503⟩,⟨⟨Z777,Z5256,Z777,Z777⟩,⟨Z1652,(R Z6881 u68 68),Z1652,Z1652⟩,(R (R Z2478 u46 46) u64 64),Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4322,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u93 Z1051 93),Z5634,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1911,(R Z7220 u99 99),Z1911,Z1911⟩,Z2843⟩,⟨⟨(R u65 Z424 65),(R (R Z4712 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),(R Z5810 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2089 57),(R Z7588 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3333⟩,⟨⟨(R (R Z594 u68 68) u108 108),Z4887,(R (R Z594 u68 68) u108 108),(R (R Z594 u68 68) u108 108)⟩,⟨Z1443,(R Z6788 u68 68),Z1443,Z1443⟩,(R (R Z2319 u46 46) u61 61),Z3570⟩,⟨⟨Z809,Z5294,Z809,Z809⟩,⟨Z1712,Z6899,Z1712,Z1712⟩,(R u121 (R u114 Z2535 114) 121),Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3866,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z823 1),(R (R Z5307 u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1735 u50 50),Z6920,(R Z1735 u50 50),(R Z1735 u50 50)⟩,(R u121 Z2547 121)⟩,⟨⟨Z270,(R (R Z4358 u56 56) u120 120),Z270,Z270⟩,⟨(R u93 Z1064 93),Z5654,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1923,(R Z7249 u28 28),Z1923,Z1923⟩,Z2864⟩,⟨⟨Z436,(R (R (R Z4726 u56 56) u120 120) u127 127),Z436,Z436⟩,⟨(R u121 Z1270 121),(R Z5816 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2119 121),(R Z7594 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3355⟩,⟨⟨(R Z620 u29 29),(R (R Z4901 u56 56) u120 120),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u93 Z1485 93),(R Z6801 u68 68),(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2332,Z3606⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4002,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z901 84),(R Z5381 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u114 Z1758 114),(R Z6996 u28 28),(R u114 Z1758 114),(R u114 Z1758 114)⟩,Z2634⟩,⟨⟨(R u7 Z315 7),Z4488,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1114,(R (R Z5690 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1968,Z7301,Z1968,Z1968⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z486,Z4782,Z486,Z486⟩,⟨(R Z1339 u122 122),(R (R Z5869 u56 56) u120 120),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z2187 u122 122),(R Z7698 u99 99),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3422⟩,⟨⟨Z705,(R (R (R Z5009 u56 56) u78 78) u120 120),Z705,Z705⟩,⟨Z1562,(R (R Z6839 u28 28) u68 68),Z1562,Z1562⟩,Z2401,Z3649⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4119 u78 78) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z944 84),Z5457,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1825,Z7063,Z1825,Z1825⟩,(R u114 (R u84 Z2696 84) 114)⟩,⟨⟨(R u71 Z333 71),(R (R Z4578 u56 56) u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1146 7),Z5723,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1997 7),(R Z7437 u99 99),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3071⟩,⟨⟨Z525,Z4836,Z525,Z525⟩,⟨Z1384,(R Z6737 u68 68),Z1384,Z1384⟩,⟨(R u44 Z2243 44),(R (R Z7752 u28 28) u99 99),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3458⟩,⟨⟨(R u71 Z745 71),Z5212,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1633,(R Z6861 u68 68),Z1633,Z1633⟩,(R Z2448 u127 127),Z3735⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4251 u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1014 84),(R (R Z5506 u56 56) u120 120),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R (R (R Z1868 u68 68) u99 99) u108 108),(R Z7155 u99 99),(R (R (R Z1868 u68 68) u99 99) u108 108),(R (R (R Z1868 u68 68) u99 99) u108 108)⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨(R u71 Z369 71),(R Z4646 u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1206 u56 56),(R (R Z5780 u56 56) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2061,(R Z7505 u99 99),Z2061,Z2061⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u44 Z553 44),Z4861,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u84 Z1429 84),(R Z6759 u68 68),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u44 Z2259 44),Z7785,(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3521⟩,⟨⟨Z790,Z5268,Z790,Z790⟩,⟨Z1658,Z6887,Z1658,Z1658⟩,Z2490,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3881,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z847 65),(R (R Z5324 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1740,Z6927,Z1740,Z1740⟩,(R u114 Z2589 114)⟩,⟨⟨(R Z295 u78 78),Z4422,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1077,Z5663,Z1077,Z1077⟩,⟨Z1931,(R Z7258 u99 99),Z1931,Z1931⟩,(R (R Z2875 u120 120) u127 127)⟩,⟨⟨Z452,(R Z4741 u78 78),Z452,Z452⟩,⟨(R u121 Z1277 121),(R (R Z5832 u56 56) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2126 121),(R Z7605 u99 99),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3373⟩,⟨⟨(R u93 Z641 93),(R Z4942 u78 78),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z6813 u68 68),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,(R Z2342 u125 125),Z3614⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4030,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u114 (R u84 Z906 84) 114),(R (R Z5400 u56 56) u120 120),(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨Z1787,(R Z7002 u99 99),Z1787,Z1787⟩,Z2652⟩,⟨⟨(R u71 Z319 71),(R Z4510 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1125 u118 118),(R (R Z5702 u56 56) u120 120),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z1975 u118 118),Z7337,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u57 Z3022 57)⟩,⟨⟨Z490,Z4789,Z490,Z490⟩,⟨(R Z1362 u28 28),(R Z6714 u68 68),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u44 Z2194 44),(R Z7716 u99 99),(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3428⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5018 u56 56) u78 78) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u93 Z1580 93),(R (R Z6845 u28 28) u68 68),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2413,Z3670⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4202,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z952 84),Z5469,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u44 Z1829 44),Z7073,(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R u114 (R u84 Z2707 84) 114)⟩,⟨⟨(R u7 Z337 7),(R Z4587 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1161 71),Z5736,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2018 71),(R Z7454 u99 99),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3115⟩,⟨⟨Z535,Z4842,Z535,Z535⟩,⟨Z1389,(R Z6742 u68 68),Z1389,Z1389⟩,⟨(R u44 Z2247 44),(R Z7757 u28 28),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3472⟩,⟨⟨(R u71 Z751 71),Z5240,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1640,(R (R Z6866 u68 68) u99 99),Z1640,Z1640⟩,(R Z2452 u127 127),Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4278,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 (R Z1020 u68 68) 84),Z5601,(R u84 (R Z1020 u68 68) 84),(R u84 (R Z1020 u68 68) 84)⟩,⟨Z1893,(R Z7192 u28 28),Z1893,Z1893⟩,(R u62 (R u54 Z2781 54) 62)⟩,⟨⟨(R u1 Z389 1),Z4666,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1213 84),(R (R (R Z5787 u56 56) u120 120) u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2074,(R Z7530 u28 28),Z2074,Z2074⟩,(R u126 Z3306 126)⟩,⟨⟨(R u44 Z561 44),Z4869,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u84 Z1434 84),(R (R Z6772 u68 68) u99 99),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u44 Z2264 44),(R Z7821 u99 99),(R u44 Z2264 44),(R u44 Z2264 44)⟩,Z3547⟩,⟨⟨Z802,(R (R Z5274 u56 56) u120 120),Z802,Z802⟩,⟨(R u1 Z1672 1),(R Z6891 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2502 u108 108),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3886,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),Z5354,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u114 Z1746 114),(R Z6961 u28 28),(R u114 Z1746 114),(R u114 Z1746 114)⟩,(R (R (R u114 Z2608 114) u118 118) u122 122)⟩,⟨⟨(R u7 Z304 7),(R (R Z4458 u56 56) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u54 Z1089 54),Z5673,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1951,(R Z7272 u99 99),Z1951,Z1951⟩,(R u57 Z2947 57)⟩,⟨⟨Z462,(R Z4749 u78 78),Z462,Z462⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5847 u56 56) u120 120),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2140 44),(R Z7636 u99 99),(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3384⟩,⟨⟨Z654,(R (R (R Z4988 u56 56) u78 78) u120 120),Z654,Z654⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z6818 u68 68),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,(R Z2347 u125 125),Z3619⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4046 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u114 Z910 114),(R (R (R Z5416 u56 56) u120 120) u127 127),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1791,(R Z7017 u99 99),Z1791,Z1791⟩,(R Z2663 u99 99)⟩,⟨⟨(R u71 Z324 71),(R (R Z4542 u56 56) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1129,Z5708,Z1129,Z1129⟩,⟨(R u7 Z1984 7),(R Z7370 u99 99),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3032 57)⟩,⟨⟨Z499,Z4802,Z499,Z499⟩,⟨(R Z1366 u28 28),(R Z6723 u68 68),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2207,(R Z7739 u28 28),Z2207,Z2207⟩,Z3445⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5033 u56 56) u78 78) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u93 Z1590 93),(R (R Z6849 u68 68) u99 99),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2426,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4219,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z998 84),(R (R Z5478 u56 56) u120 120),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1834,Z7081,Z1834,Z1834⟩,Z2731⟩,⟨⟨(R u7 Z341 7),(R (R Z4610 u56 56) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1169 71),(R (R Z5750 u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2030,(R Z7468 u99 99),Z2030,Z2030⟩,(R (R Z3121 u108 108) u122 122)⟩,⟨⟨Z543,Z4847,Z543,Z543⟩,⟨Z1393,(R Z6748 u68 68),Z1393,Z1393⟩,⟨(R u44 Z2251 44),(R Z7766 u28 28),(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3498⟩,⟨⟨Z771,Z5251,Z771,Z771⟩,⟨Z1649,(R Z6872 u68 68),Z1649,Z1649⟩,(R u44 Z2461 44),Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4306,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1044 u29 29),Z5621,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1902,Z7200,Z1902,Z1902⟩,Z2839⟩,⟨⟨(R u65 Z418 65),(R (R Z4699 u56 56) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1225 84),(R (R Z5799 u56 56) u120 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2080 u120 120),(R Z7568 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3321⟩,⟨⟨Z578,Z4876,Z578,Z578⟩,⟨(R u84 Z1438 84),(R (R Z6783 u28 28) u68 68),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2310,(R Z7832 u99 99),Z2310,Z2310⟩,Z3564⟩,⟨⟨(R Z806 u78 78),(R (R Z5282 u56 56) u120 120),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u65 Z1703 65),Z6895,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2507,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3982,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z891 84),Z5366,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u114 Z1754 114),(R Z6992 u28 28),(R u114 Z1754 114),(R u114 Z1754 114)⟩,Z2619⟩,⟨⟨(R u7 Z309 7),(R Z4467 u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1104,Z5682,Z1104,Z1104⟩,⟨Z1957,(R Z7277 u99 99),Z1957,Z1957⟩,(R u121 Z2957 121)⟩,⟨⟨Z476,Z4775,Z476,Z476⟩,⟨Z1328,(R (R Z5863 u56 56) u120 120),Z1328,Z1328⟩,⟨Z2180,(R Z7692 u28 28),Z2180,Z2180⟩,Z3390⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4998 u78 78),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1541 126),(R (R Z6832 u68 68) u99 99),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u126 Z2386 126),Z3642⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4086 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z940 u20 20),Z5450,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1821,(R Z7043 u28 28),Z1821,Z1821⟩,Z2674⟩,⟨⟨(R u71 Z329 71),Z4548,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1139 7),Z5715,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1992 7),(R Z7413 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z3058 121)⟩,⟨⟨Z518,(R (R Z4810 u56 56) u120 120),Z518,Z518⟩,⟨Z1373,(R Z6732 u68 68),Z1373,Z1373⟩,⟨(R (R Z2237 u99 99) u108 108),(R Z7743 u28 28),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,Z3452⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5051 u56 56) u78 78) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1614,(R Z6855 u68 68),Z1614,Z1614⟩,Z2432,Z3725⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4243 u56 56) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1005 84),Z5492,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u44 Z1838 44),(R Z7135 u28 28),(R u44 Z1838 44),(R u44 Z1838 44)⟩,Z2758⟩,⟨⟨(R u71 Z362 71),(R Z4619 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1175 71),Z5759,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2054 u56 56),Z7481,(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R u126 Z3209 126)⟩,⟨⟨Z547,Z4852,Z547,Z547⟩,⟨(R u84 Z1425 84),(R Z6755 u68 68),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u44 Z2255 44),(R Z7777 u99 99),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3505⟩,⟨⟨Z779,Z5258,Z779,Z779⟩,⟨Z1653,(R Z6883 u68 68),Z1653,Z1653⟩,Z2482,Z3795⟩⟩,⟨⟨⟨Z247,Z4327,Z247,Z247⟩,⟨Z1053,(R (R Z5635 u56 56) u120 120),Z1053,Z1053⟩,⟨Z1914,Z7224,Z1914,Z1914⟩,(R Z2848 u56 56)⟩,⟨⟨(R u65 Z427 65),Z4714,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1244 57),(R (R Z5811 u56 56) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2095 57),(R Z7589 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3339⟩,⟨⟨(R (R Z596 u68 68) u108 108),(R Z4888 u127 127),(R (R Z596 u68 68) u108 108),(R (R Z596 u68 68) u108 108)⟩,⟨(R u93 Z1475 93),(R Z6790 u68 68),(R u93 Z1475 93),(R u93 Z1475 93)⟩,(R (R Z2320 u46 46) u61 61),Z3572⟩,⟨⟨(R Z810 u78 78),(R (R Z5295 u56 56) u120 120),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1714,Z6900,Z1714,Z1714⟩,(R u121 (R u114 Z2538 114) 121),Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z840 65),(R (R Z5310 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1736 u50 50),(R Z6922 u28 28),(R Z1736 u50 50),(R Z1736 u50 50)⟩,(R u121 Z2548 121)⟩,⟨⟨Z289,(R (R Z4359 u56 56) u120 120),Z289,Z289⟩,⟨(R u93 Z1067 93),Z5656,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1924,(R (R Z7250 u28 28) u99 99),Z1924,Z1924⟩,(R (R Z2872 u120 120) u127 127)⟩,⟨⟨Z440,(R (R (R Z4727 u56 56) u120 120) u127 127),Z440,Z440⟩,⟨(R u121 Z1271 121),(R (R Z5820 u56 56) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2121 121),(R Z7595 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3357⟩,⟨⟨Z621,(R (R (R Z4902 u56 56) u120 120) u127 127),Z621,Z621⟩,⟨(R u93 Z1487 93),(R (R Z6808 u28 28) u68 68),(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2334,Z3609⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4010,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z902 84),Z5383,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1760,(R Z6998 u28 28),Z1760,Z1760⟩,Z2643⟩,⟨⟨(R u7 Z316 7),(R (R Z4502 u56 56) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1116,Z5691,Z1116,Z1116⟩,⟨(R Z1971 u118 118),Z7302,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u57 Z3019 57)⟩,⟨⟨(R Z487 u78 78),(R Z4783 u127 127),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1340 u122 122),(R (R (R Z5870 u56 56) u120 120) u127 127),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R (R Z2188 u108 108) u122 122),(R Z7705 u99 99),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,Z3424⟩,⟨⟨(R u7 Z707 7),(R Z5012 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1574 u29 29),(R (R Z6840 u28 28) u68 68),(R Z1574 u29 29),(R Z1574 u29 29)⟩,Z2402,Z3651⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4190,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z945 84),(R (R Z5461 u56 56) u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u44 Z1826 44),Z7068,(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u84 Z2701 84)⟩,⟨⟨Z334,(R (R Z4579 u56 56) u120 120),Z334,Z334⟩,⟨(R u7 Z1148 7),(R (R Z5729 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2007 71),(R Z7444 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨Z526,Z4838,Z526,Z526⟩,⟨Z1386,(R (R Z6738 u28 28) u68 68),Z1386,Z1386⟩,⟨(R u44 Z2244 44),(R (R Z7753 u28 28) u99 99),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3469⟩,⟨⟨(R u71 Z746 71),Z5215,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1635,(R Z6862 u68 68),Z1635,Z1635⟩,Z2449,Z3739⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4254,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 (R Z1017 u68 68) 84),(R (R (R Z5507 u56 56) u120 120) u127 127),(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨(R (R (R Z1869 u68 68) u99 99) u108 108),Z7165,(R (R (R Z1869 u68 68) u99 99) u108 108),(R (R (R Z1869 u68 68) u99 99) u108 108)⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨(R u71 Z370 71),(R Z4647 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R Z5783 u56 56) u120 120),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2067,(R Z7515 u99 99),Z2067,Z2067⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u44 Z555 44),(R (R Z4865 u56 56) u120 120),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1430,(R Z6761 u68 68),Z1430,Z1430⟩,⟨(R u44 Z2260 44),(R Z7798 u99 99),(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3524⟩,⟨⟨Z791,Z5270,Z791,Z791⟩,⟨Z1659,Z6888,Z1659,Z1659⟩,Z2495,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3882,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z849 65),Z5342,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u114 Z1741 114),Z6931,(R u114 Z1741 114),(R u114 Z1741 114)⟩,(R u114 Z2596 114)⟩,⟨⟨Z296,Z4430,Z296,Z296⟩,⟨Z1079,Z5665,Z1079,Z1079⟩,⟨(R u54 Z1934 54),Z7262,(R u54 Z1934 54),(R u54 Z1934 54)⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨Z453,(R Z4744 u78 78),Z453,Z453⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5835 u56 56) u120 120),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u121 Z2128 121),(R Z7613 u99 99),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3375⟩,⟨⟨(R u93 Z644 93),(R (R (R Z4949 u56 56) u78 78) u120 120),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z6815 u68 68),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,(R Z2344 u125 125),Z3615⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4038 u56 56) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z907,(R (R Z5409 u56 56) u120 120),Z907,Z907⟩,⟨Z1788,Z7007,Z1788,Z1788⟩,Z2657⟩,⟨⟨(R u71 Z320 71),(R Z4511 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1126 u118 118),(R Z5704 u127 127),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z1976 u118 118),(R Z7346 u99 99),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u57 Z3029 57)⟩,⟨⟨(R Z491 u78 78),Z4790,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R Z1363 u28 28),(R Z6715 u68 68),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u44 Z2196 44),(R (R Z7734 u28 28) u99 99),(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3430⟩,⟨⟨(R u7 Z716 7),(R (R Z5020 u78 78) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u93 Z1581 93),(R (R Z6846 u28 28) u68 68),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2415,Z3689⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4207,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z958,(R (R Z5470 u56 56) u120 120),Z958,Z958⟩,⟨Z1831,(R Z7075 u99 99),Z1831,Z1831⟩,(R u114 (R u84 Z2708 84) 114)⟩,⟨⟨(R u7 Z338 7),Z4590,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1163 71),(R Z5737 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2019 71),(R Z7461 u99 99),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z3118 u108 108) u122 122)⟩,⟨⟨Z538,Z4844,Z538,Z538⟩,⟨Z1390,(R Z6743 u68 68),Z1390,Z1390⟩,⟨(R u44 Z2248 44),(R Z7760 u28 28),(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3475⟩,⟨⟨Z758,(R (R Z5244 u56 56) u120 120),Z758,Z758⟩,⟨Z1642,(R (R Z6867 u68 68) u99 99),Z1642,Z1642⟩,(R Z2453 u127 127),Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4302 u56 56) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 (R Z1021 u68 68) 84),(R (R Z5605 u56 56) u120 120),(R u84 (R Z1021 u68 68) 84),(R u84 (R Z1021 u68 68) 84)⟩,⟨Z1894,Z7193,Z1894,Z1894⟩,(R u62 (R u54 Z2792 54) 62)⟩,⟨⟨(R u1 Z392 1),(R Z4670 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1219 84),Z5791,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2077 u120 120),(R Z7532 u99 99),(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u44 Z564 44),(R (R Z4873 u56 56) u120 120),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u84 Z1435 84),(R Z6773 u68 68),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u44 Z2266 44),(R Z7824 u99 99),(R u44 Z2266 44),(R u44 Z2266 44)⟩,Z3550⟩,⟨⟨Z803,Z5275,Z803,Z803⟩,⟨(R u65 Z1692 65),Z6892,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2503 u108 108),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3923,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z859,Z5356,Z859,Z859⟩,⟨Z1749,(R Z6964 u99 99),Z1749,Z1749⟩,(R (R (R u114 Z2611 114) u118 118) u122 122)⟩,⟨⟨(R u7 Z305 7),(R (R Z4459 u56 56) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u54 Z1092 54),Z5676,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1952,(R Z7273 u99 99),Z1952,Z1952⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z464,Z4771,Z464,Z464⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5850 u56 56) u120 120),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2151 44),(R Z7650 u28 28),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3385⟩,⟨⟨Z657,(R Z4989 u78 78),Z657,Z657⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z6822 u68 68) u99 99),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,(R u126 Z2377 126),Z3620⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4047 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z917,Z5443,Z917,Z917⟩,⟨Z1818,(R Z7019 u99 99),Z1818,Z1818⟩,(R Z2664 u99 99)⟩,⟨⟨(R u71 Z326 71),(R (R Z4543 u56 56) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1132 7),Z5710,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1986 7),(R Z7378 u99 99),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z3046 121)⟩,⟨⟨Z503,Z4806,Z503,Z503⟩,⟨Z1369,(R (R Z6724 u68 68) u99 99),Z1369,Z1369⟩,⟨Z2228,(R Z7740 u28 28),Z2228,Z2228⟩,Z3446⟩,⟨⟨(R u7 Z723 7),(R Z5038 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u93 Z1591 93),(R Z6851 u68 68),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2427,Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4223,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1000 84),(R (R Z5485 u56 56) u120 120),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u44 Z1835 44),(R Z7097 u28 28),(R u44 Z1835 44),(R u44 Z1835 44)⟩,Z2735⟩,⟨⟨(R u7 Z342 7),(R (R Z4611 u56 56) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1171 71),(R (R (R Z5751 u56 56) u120 120) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2041,(R Z7469 u99 99),Z2041,Z2041⟩,(R (R Z3123 u108 108) u122 122)⟩,⟨⟨Z544,(R Z4848 u127 127),Z544,Z544⟩,⟨Z1421,(R Z6749 u68 68),Z1421,Z1421⟩,⟨(R u44 Z2252 44),(R Z7767 u28 28),(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3500⟩,⟨⟨Z772,Z5254,Z772,Z772⟩,⟨Z1650,(R Z6875 u68 68),Z1650,Z1650⟩,Z2463,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4310 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1046,(R (R Z5622 u56 56) u120 120),Z1046,Z1046⟩,⟨Z1903,(R Z7208 u99 99),Z1903,Z1903⟩,Z2840⟩,⟨⟨(R u65 Z421 65),(R (R Z4710 u56 56) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1232 u120 120),Z5800,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2081 u120 120),(R Z7578 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3322⟩,⟨⟨Z584,(R (R Z4880 u56 56) u120 120),Z584,Z584⟩,⟨Z1439,(R Z6785 u68 68),Z1439,Z1439⟩,⟨(R (R Z2316 u46 46) u61 61),Z7835,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3566⟩,⟨⟨(R Z807 u78 78),Z5283,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R u65 Z1704 65),Z6896,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z2518 57),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3986,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u114 (R u84 Z894 84) 114),(R (R Z5370 u56 56) u120 120),(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨(R u114 Z1755 114),(R Z6993 u28 28),(R u114 Z1755 114),(R u114 Z1755 114)⟩,Z2620⟩,⟨⟨(R u7 Z310 7),Z4474,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1105,(R (R Z5684 u56 56) u120 120),Z1105,Z1105⟩,⟨Z1961,Z7284,Z1961,Z1961⟩,(R u121 Z2961 121)⟩,⟨⟨Z480,Z4777,Z480,Z480⟩,⟨(R Z1336 u122 122),(R (R Z5866 u56 56) u120 120),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z7694 u28 28),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,Z3412⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z4999 u56 56) u78 78) u120 120),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 Z1544 126),(R Z6834 u68 68),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u126 Z2388 126),Z3644⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4110 u56 56) u78 78) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z941 u20 20),(R (R Z5451 u56 56) u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1822,(R Z7046 u99 99),Z1822,Z1822⟩,(R (R (R Z2689 u20 20) u50 50) u56 56)⟩,⟨⟨(R u71 Z330 71),(R Z4551 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),(R Z5716 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1993 7),(R Z7416 u99 99),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z3059 121)⟩,⟨⟨Z519,Z4831,Z519,Z519⟩,⟨Z1375,(R Z6733 u68 68),Z1375,Z1375⟩,⟨(R Z2238 u108 108),(R Z7746 u28 28),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3454⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5054 u56 56) u78 78) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z6856 u68 68) u99 99),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2434,Z3727⟩⟩,⟨⟨⟨Z156,(R (R Z4244 u56 56) u120 120),Z156,Z156⟩,⟨(R u84 Z1007 84),(R Z5493 u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1856,Z7144,Z1856,Z1856⟩,Z2761⟩,⟨⟨(R u71 Z363 71),(R (R Z4639 u56 56) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1182,(R (R Z5765 u56 56) u120 120),Z1182,Z1182⟩,⟨(R Z2055 u56 56),Z7488,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩,⟨⟨Z548,(R (R Z4856 u56 56) u120 120),Z548,Z548⟩,⟨Z1426,(R Z6756 u68 68),Z1426,Z1426⟩,⟨(R u44 Z2256 44),(R Z7779 u99 99),(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3506⟩,⟨⟨Z780,Z5261,Z780,Z780⟩,⟨Z1654,Z6884,Z1654,Z1654⟩,Z2484,Z3803⟩⟩,⟨⟨⟨Z267,Z4330,Z267,Z267⟩,⟨(R u93 Z1054 93),Z5636,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1919,Z7225,Z1919,Z1919⟩,(R Z2850 u56 56)⟩,⟨⟨(R u65 Z428 65),(R (R Z4722 u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1245 57),(R Z5813 u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2112 121),(R (R Z7590 u28 28) u99 99),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3351⟩,⟨⟨(R (R Z597 u68 68) u108 108),(R (R Z4895 u56 56) u120 120),(R (R Z597 u68 68) u108 108),(R (R Z597 u68 68) u108 108)⟩,⟨(R u93 Z1476 93),(R Z6791 u68 68),(R u93 Z1476 93),(R u93 Z1476 93)⟩,(R Z2321 u61 61),Z3574⟩,⟨⟨Z811,Z5296,Z811,Z811⟩,⟨Z1723,(R Z6907 u28 28),Z1723,Z1723⟩,(R u121 (R u114 Z2541 114) 121),Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3875,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z843 65),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1738 u50 50),(R Z6925 u99 99),(R Z1738 u50 50),(R Z1738 u50 50)⟩,(R u121 Z2550 121)⟩,⟨⟨Z292,Z4362,Z292,Z292⟩,⟨Z1072,Z5659,Z1072,Z1072⟩,⟨Z1925,(R Z7254 u28 28),Z1925,Z1925⟩,(R (R Z2873 u120 120) u127 127)⟩,⟨⟨Z446,(R Z4730 u127 127),Z446,Z446⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5821,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u121 Z2123 121),(R Z7596 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3359⟩,⟨⟨(R Z625 u29 29),(R Z4925 u78 78),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u93 Z1490 93),(R Z6810 u68 68),(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2336,Z3611⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4014,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u114 (R u84 Z903 84) 114),(R (R Z5387 u56 56) u120 120),(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨Z1771,(R Z6999 u28 28),Z1771,Z1771⟩,Z2646⟩,⟨⟨(R u7 Z317 7),(R (R Z4504 u56 56) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1119,(R Z5692 u127 127),Z1119,Z1119⟩,⟨(R Z1973 u118 118),(R Z7313 u99 99),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u57 Z3020 57)⟩,⟨⟨(R Z488 u78 78),Z4787,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1341,(R (R (R Z5872 u56 56) u120 120) u127 127),Z1341,Z1341⟩,⟨Z2189,(R Z7713 u99 99),Z2189,Z2189⟩,Z3425⟩,⟨⟨(R u7 Z710 7),(R Z5014 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1577 u29 29),(R (R (R Z6841 u28 28) u68 68) u99 99),(R Z1577 u29 29),(R Z1577 u29 29)⟩,Z2404,Z3661⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4194,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z947 84),Z5464,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u44 Z1827 44),Z7069,(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u84 Z2702 84)⟩,⟨⟨(R u7 Z335 7),Z4582,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1149 7),Z5734,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2012 71),(R (R Z7446 u28 28) u99 99),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3104⟩,⟨⟨Z529,Z4839,Z529,Z529⟩,⟨Z1387,(R Z6740 u68 68),Z1387,Z1387⟩,⟨(R u44 Z2245 44),(R Z7754 u28 28),(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3470⟩,⟨⟨(R u71 Z748 71),(R (R Z5219 u56 56) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1637,(R (R Z6863 u68 68) u99 99),Z1637,Z1637⟩,(R Z2450 u127 127),Z3741⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4266,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1018 84),Z5594,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1871,(R Z7181 u99 99),Z1871,Z1871⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨(R Z386 u68 68),(R (R Z4662 u56 56) u120 120),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R (R Z1208 u20 20) u56 56),(R Z5785 u127 127),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨Z2069,(R Z7528 u28 28),Z2069,Z2069⟩,(R u126 Z3302 126)⟩,⟨⟨Z557,Z4866,Z557,Z557⟩,⟨(R u84 Z1431 84),(R Z6762 u68 68),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u44 Z2261 44),(R Z7800 u99 99),(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3545⟩,⟨⟨Z794,Z5272,Z794,Z794⟩,⟨(R u1 Z1663 1),Z6889,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2500,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3883,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z851 65),(R (R Z5349 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1743,(R Z6939 u99 99),Z1743,Z1743⟩,(R u114 Z2602 114)⟩,⟨⟨(R Z297 u78 78),Z4434,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1082,(R (R Z5669 u56 56) u120 120),Z1082,Z1082⟩,⟨Z1937,Z7263,Z1937,Z1937⟩,(R Z2877 u127 127)⟩,⟨⟨Z456,(R Z4746 u78 78),Z456,Z456⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R (R Z5836 u56 56) u120 120) u127 127),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2131,(R Z7615 u99 99),Z2131,Z2131⟩,Z3380⟩,⟨⟨(R Z647 u78 78),(R (R (R Z4963 u56 56) u78 78) u120 120),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z6816 u68 68),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,(R Z2345 u125 125),Z3616⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4039 u56 56) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u114 Z908 114),(R (R Z5412 u56 56) u120 120),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1789,(R Z7009 u99 99),Z1789,Z1789⟩,(R Z2660 u99 99)⟩,⟨⟨(R u71 Z321 71),Z4523,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1127 u118 118),(R (R Z5705 u56 56) u120 120),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1977,Z7347,Z1977,Z1977⟩,(R u57 Z3030 57)⟩,⟨⟨(R Z492 u78 78),Z4792,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R Z1364 u28 28),(R Z6716 u68 68),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 Z2197 44),(R Z7736 u28 28),(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3441⟩,⟨⟨(R u7 Z719 7),(R Z5022 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u93 Z1582 93),(R (R Z6847 u28 28) u68 68),(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2423,Z3690⟩⟩,⟨⟨⟨Z88,Z4212,Z88,Z88⟩,⟨Z969,Z5471,Z969,Z969⟩,⟨(R u44 Z1832 44),Z7077,(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u84 Z2712 84)⟩,⟨⟨(R u7 Z339 7),Z4594,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1165 71),(R (R Z5744 u56 56) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2023 71),Z7463,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R Z3119 u122 122)⟩,⟨⟨Z540,Z4845,Z540,Z540⟩,⟨Z1391,(R Z6745 u68 68),Z1391,Z1391⟩,⟨(R u44 Z2249 44),(R Z7761 u28 28),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3489⟩,⟨⟨Z761,Z5247,Z761,Z761⟩,⟨Z1644,(R (R Z6868 u68 68) u99 99),Z1644,Z1644⟩,Z2454,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4303 u56 56) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 (R Z1022 u68 68) 84),Z5613,(R u84 (R Z1022 u68 68) 84),(R u84 (R Z1022 u68 68) 84)⟩,⟨Z1897,(R Z7195 u99 99),Z1897,Z1897⟩,Z2825⟩,⟨⟨(R u1 Z398 1),(R Z4671 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1220 84),(R (R Z5793 u56 56) u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2078,(R Z7547 u99 99),Z2078,Z2078⟩,Z3317⟩,⟨⟨Z573,Z4874,Z573,Z573⟩,⟨Z1436,(R Z6774 u68 68),Z1436,Z1436⟩,⟨(R u44 Z2267 44),(R Z7825 u99 99),(R u44 Z2267 44),(R u44 Z2267 44)⟩,Z3551⟩,⟨⟨Z804,(R Z5276 u127 127),Z804,Z804⟩,⟨(R u65 Z1694 65),Z6893,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2505 u108 108),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3931,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z864,(R (R Z5360 u56 56) u120 120),Z864,Z864⟩,⟨(R u114 Z1750 114),(R Z6975 u99 99),(R u114 Z1750 114),(R u114 Z1750 114)⟩,(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,⟨⟨(R u7 Z306 7),Z4462,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u54 Z1095 54),(R (R Z5677 u56 56) u120 120),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1954,(R Z7275 u99 99),Z1954,Z1954⟩,(R u121 Z2955 121)⟩,⟨⟨Z469,Z4772,Z469,Z469⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z5851 u56 56) u120 120) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7660 u99 99),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3386⟩,⟨⟨Z663,(R Z4991 u78 78),Z663,Z663⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z6830 u68 68),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R u126 Z2380 126),Z3632⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4058 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z935,Z5444,Z935,Z935⟩,⟨Z1819,(R Z7020 u99 99),Z1819,Z1819⟩,(R Z2665 u99 99)⟩,⟨⟨(R u71 Z327 71),(R (R Z4544 u56 56) u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1135 7),Z5713,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1987 7),(R Z7381 u99 99),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z3047 121)⟩,⟨⟨Z514,Z4808,Z514,Z514⟩,⟨Z1370,(R Z6726 u68 68),Z1370,Z1370⟩,⟨Z2234,(R (R Z7741 u28 28) u99 99),Z2234,Z2234⟩,Z3449⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5039 u56 56) u78 78) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1604 u127 127),(R Z6853 u68 68),(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2428,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4240,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1001 84),Z5490,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u44 Z1836 44),(R (R Z7130 u28 28) u99 99),(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R Z2745 u61 61)⟩,⟨⟨(R u7 Z343 7),Z4614,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1172 71),Z5754,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2052,(R Z7471 u99 99),Z2052,Z2052⟩,(R u126 Z3202 126)⟩,⟨⟨Z545,Z4849,Z545,Z545⟩,⟨(R u84 Z1422 84),(R Z6751 u68 68),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u44 Z2253 44),(R Z7768 u28 28),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3501⟩,⟨⟨Z774,(R (R Z5255 u56 56) u120 120),Z774,Z774⟩,⟨Z1651,(R Z6876 u68 68),Z1651,Z1651⟩,(R u44 Z2472 44),Z3764⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4311 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1049 u29 29),(R (R Z5629 u56 56) u120 120),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1905,(R Z7217 u28 28),Z1905,Z1905⟩,Z2842⟩,⟨⟨(R u65 Z422 65),(R (R Z4711 u56 56) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1235,(R (R Z5808 u56 56) u120 120),Z1235,Z1235⟩,⟨(R Z2082 u120 120),(R Z7581 u99 99),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3326⟩,⟨⟨(R Z593 u68 68),(R (R Z4886 u56 56) u120 120),(R Z593 u68 68),(R Z593 u68 68)⟩,⟨(R u84 Z1440 84),(R (R Z6786 u68 68) u99 99),(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R (R Z2318 u46 46) u61 61),Z3569⟩,⟨⟨(R Z808 u78 78),(R (R Z5289 u56 56) u120 120),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R Z1706 u99 99),Z6898,(R Z1706 u99 99),(R Z1706 u99 99)⟩,(R u57 Z2522 57),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3990,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u114 Z897 114),Z5375,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1756,(R (R Z6994 u28 28) u99 99),Z1756,Z1756⟩,Z2623⟩,⟨⟨(R u7 Z312 7),Z4478,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1108,Z5688,Z1108,Z1108⟩,⟨Z1963,Z7292,Z1963,Z1963⟩,(R u121 Z2962 121)⟩,⟨⟨Z481,Z4779,Z481,Z481⟩,⟨(R Z1337 u122 122),(R (R (R Z5867 u56 56) u120 120) u127 127),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z7695 u28 28),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,Z3413⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5003 u78 78),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1553,(R Z6837 u68 68),Z1553,Z1553⟩,(R u126 Z2391 126),Z3645⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4111 u56 56) u78 78) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z942 u20 20),Z5452,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u44 Z1823 44),Z7052,(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u114 Z2694 114)⟩,⟨⟨(R u71 Z331 71),Z4554,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1143 7),Z5718,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1995 7),Z7421,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z3060 121)⟩,⟨⟨Z522,Z4833,Z522,Z522⟩,⟨Z1376,(R Z6734 u68 68),Z1376,Z1376⟩,⟨(R (R Z2239 u99 99) u108 108),(R (R Z7749 u28 28) u99 99),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,Z3455⟩,⟨⟨(R u71 Z740 71),(R (R (R (R Z5055 u56 56) u78 78) u120 120) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6857 u68 68),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2438,Z3729⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4246,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1009 84),(R Z5502 u127 127),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R (R (R Z1866 u68 68) u99 99) u108 108),(R Z7145 u99 99),(R (R (R Z1866 u68 68) u99 99) u108 108),(R (R (R Z1866 u68 68) u99 99) u108 108)⟩,Z2764⟩,⟨⟨(R u71 Z364 71),(R (R Z4640 u56 56) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1203 u20 20),(R (R Z5771 u56 56) u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2057,(R Z7491 u28 28),Z2057,Z2057⟩,Z3231⟩,⟨⟨(R u44 Z550 44),Z4857,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1427,(R (R Z6757 u68 68) u99 99),Z1427,Z1427⟩,⟨(R u44 Z2257 44),(R Z7780 u99 99),(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3517⟩,⟨⟨Z782,(R (R Z5265 u56 56) u120 120),Z782,Z782⟩,⟨Z1655,Z6885,Z1655,Z1655⟩,Z2488,Z3805⟩⟩,⟨⟨⟨Z268,Z4334,Z268,Z268⟩,⟨Z1056,(R (R Z5647 u56 56) u120 120),Z1056,Z1056⟩,⟨Z1920,(R Z7241 u99 99),Z1920,Z1920⟩,Z2851⟩,⟨⟨(R u65 Z430 65),(R (R Z4723 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1265 121),(R (R Z5814 u56 56) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2115 121),(R Z7591 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3352⟩,⟨⟨(R (R Z598 u68 68) u108 108),(R Z4897 u127 127),(R (R Z598 u68 68) u108 108),(R (R Z598 u68 68) u108 108)⟩,⟨(R u93 Z1481 93),(R Z6798 u68 68),(R u93 Z1481 93),(R u93 Z1481 93)⟩,Z2325,Z3575⟩,⟨⟨(R u1 Z814 1),(R Z5297 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1733 u50 50),(R Z6910 u99 99),(R Z1733 u50 50),(R Z1733 u50 50)⟩,(R u121 (R u114 Z2542 114) 121),Z3862⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29761 ok29761)
