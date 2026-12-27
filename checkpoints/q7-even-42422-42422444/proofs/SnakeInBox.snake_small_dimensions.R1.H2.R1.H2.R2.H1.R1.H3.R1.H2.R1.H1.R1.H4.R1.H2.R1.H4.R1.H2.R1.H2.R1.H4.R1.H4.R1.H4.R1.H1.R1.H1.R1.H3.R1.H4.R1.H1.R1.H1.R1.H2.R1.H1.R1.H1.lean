import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s29438 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3178821) (lf 155653) (lf 155653)) (node (lf 106113677910169) (lf 1080962874132037660) (lf 106113677910169) (lf 106113677910169)) (node (lf 5570650179) (lf 9150593984532266614870) (lf 5570650179) (lf 5570650179)) (node (lf 141302345441489) (lf 118760544075846) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 106507) (lf 3441023) (lf 106507) (lf 106507)) (node (lf 15503581351) (lf 7084369473998944649260) (lf 15503581351) (lf 15503581351)) (node (lf 119311039013061) (lf 118756651761676) (lf 119311039013061) (lf 119311039013061)) (lf 130857656139978)) (node (node (lf 10403111059) (lf 109955995090955) (lf 10403111059) (lf 10403111059)) (node (lf 11879702699) (lf 136351522422836) (lf 11879702699) (lf 11879702699)) (node (lf 16174948553) (lf 7969786155846221561878) (lf 16174948553) (lf 16174948553)) (lf 7986798679)) (node (node (lf 119307817394325) (lf 94568200896536) (lf 119307817394325) (lf 119307817394325)) (node (lf 11437512780695877238806) (lf 8043681241621995257920) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123709622509721) (lf 7969903257133114802212) (lf 123709622509721) (lf 123709622509721)) (lf 3178773))) (node (node (node (lf 1335443) (lf 3277139) (lf 1335443) (lf 1335443)) (node (lf 11208532131) (lf 123151745237020) (lf 11208532131) (lf 11208532131)) (node (lf 125907571876035) (lf 82472499068936) (lf 125907571876035) (lf 125907571876035)) (node (lf 15772459235) (lf 7969903271426765963326) (lf 15772459235) (lf 15772459235))) (node (node (lf 1187979) (lf 1026904286984699928) (lf 1187979) (lf 1187979)) (node (lf 58827026571307) (lf 8486367059599694495788) (lf 58827026571307) (lf 58827026571307)) (node (lf 14698504387) (lf 7969669061156398088212) (lf 14698504387) (lf 14698504387)) (lf 7449960495)) (node (node (lf 810731505810817156) (lf 13422878792) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 62126769446929) (lf 1080963973643714614) (lf 62126769446929) (lf 62126769446929)) (node (lf 14430134467) (lf 6493974574551758274586) (lf 14430134467) (lf 14430134467)) (lf 140754200477912)) (node (node (lf 85232590957989897410068490) (lf 1053925882802421784) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414164371814629418) (lf 9150639008433912496192) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6107586635) (lf 96768432144426) (lf 6107586635) (lf 6107586635)) (lf 3178785))) (node (node (node (lf 10000343173) (lf 3359079) (lf 10000343173) (lf 10000343173)) (node (lf 55528357404677) (lf 14630469660) (lf 55528357404677) (lf 55528357404677)) (node (lf 127007486189767) (lf 7969849198544423469064) (lf 127007486189767) (lf 127007486189767)) (node (lf 15369781444) (lf 118760544075846) (lf 15369781444) (lf 15369781444))) (node (node (lf 1140957193) (lf 229387) (lf 1140957193) (lf 1140957193)) (node (lf 26941055131661) (lf 8855473077860397006892) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 7969759133148945661972) (lf 5436465227) (lf 5436465227)) (lf 202317723713616)) (node (node (lf 100615985504407) (lf 15033524320) (lf 100615985504407) (lf 100615985504407)) (node (lf 132504104607889) (lf 131953610063926) (lf 132504104607889) (lf 132504104607889)) (node (lf 119311441748167) (lf 7969885237237047148570) (lf 119311441748167) (lf 119311441748167)) (lf 17248952513)) (node (node (lf 1302559) (lf 8043744270026546003992) (lf 1302559) (lf 1302559)) (node (lf 4228341807) (lf 8855473093253559795784) (lf 4228341807) (lf 4228341807)) (node (lf 53332690034775) (lf 130853293113386) (lf 53332690034775) (lf 53332690034775)) (lf 3260715))) (node (node (node (lf 1368199) (lf 3391859) (lf 1368199) (lf 1368199)) (node (lf 15369281669) (lf 1053965465221333020) (lf 15369281669) (lf 15369281669)) (node (lf 44535120453641) (lf 81373255860236) (lf 44535120453641) (lf 44535120453641)) (lf 135805189808295)) (node (node (lf 14026940553) (lf 900818886352863239) (lf 14026940553) (lf 14026940553)) (node (lf 846773498580123812) (lf 1080962874132086836) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 16040714443) (lf 7969903248337021779988) (lf 16040714443) (lf 16040714443)) (lf 1666396739890462770)) (node (node (lf 48930482233367) (lf 16643981323) (lf 48930482233367) (lf 48930482233367)) (node (lf 169328347856932) (lf 13422362682) (lf 169328347856932) (lf 169328347856932)) (node (lf 9076770979996205891734) (lf 130852622024736) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3547567)) (node (node (lf 14966579355) (lf 963864884028997660) (lf 14966579355) (lf 14966579355)) (node (lf 175926222913568) (lf 125359358771296) (lf 175926222913568) (lf 175926222913568)) (node (lf 1008928926708973726) (lf 130853695766576) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3424567)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123705863905425) (lf 900819985864507420) (lf 123705863905425) (lf 123705863905425)) (node (lf 15235326147) (lf 8634103167064992415834) (lf 15235326147) (lf 15235326147)) (node (lf 1153045214564909216) (lf 118760812511306) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 1155211) (lf 1105931) (lf 1155211) (lf 1155211)) (node (lf 8486322024707295297670) (lf 8264961094718503436332) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 972891882211819716) (lf 7969849200743446724620) (lf 972891882211819716) (lf 972891882211819716)) (lf 1071985919098699946)) (node (node (lf 14161240211) (lf 1138746) (lf 14161240211) (lf 14161240211)) (node (lf 11745452199) (lf 8412697181293080428596) (lf 11745452199) (lf 11745452199)) (node (lf 16174948497) (lf 118757322850326) (lf 16174948497) (lf 16174948497)) (lf 16712130775)) (node (node (lf 972865490711134356) (lf 98966247473176) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 105015642742935) (lf 123158187999296) (lf 105015642742935) (lf 105015642742935)) (node (lf 136904298930377) (lf 130852890460196) (lf 136904298930377) (lf 136904298930377)) (lf 3227927))) (node (node (node (lf 1089541) (lf 3178845) (lf 1089541) (lf 1089541)) (node (lf 11476983971) (lf 12885426204) (lf 11476983971) (lf 11476983971)) (node (lf 125907571875973) (lf 7969714090555602108424) (lf 125907571875973) (lf 125907571875973)) (node (lf 15504007363) (lf 7674737355146901635140) (lf 15504007363) (lf 15504007363))) (node (node (lf 1695889) (lf 1080947482513244184) (lf 1695889) (lf 1695889)) (node (lf 90068884478223274941366282) (lf 117659287601196) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314768067) (lf 6493974571253223391252) (lf 129207314768067) (lf 129207314768067)) (lf 132507192058063)) (node (node (lf 98966046916740) (lf 1026930675532202056) (lf 98966046916740) (lf 98966046916740)) (node (lf 132503030849709) (lf 7896071254737473241142) (lf 132503030849709) (lf 132503030849709)) (node (lf 981902380672499858) (lf 7969741122048971030554) (lf 981902380672499858) (lf 981902380672499858)) (lf 2097340)) (node (node (lf 119857371897994) (lf 8633941001194523066392) (lf 119857371897994) (lf 119857371897994)) (node (lf 12953559213) (lf 125357748158536) (lf 12953559213) (lf 12953559213)) (node (lf 122610245066955) (lf 1392682) (lf 122610245066955) (lf 122610245066955)) (lf 3227941))) (node (node (node (lf 11074117765) (lf 3359083) (lf 11074117765) (lf 11074117765)) (node (lf 10773348923200854310916) (lf 15704342556) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 127008023044291) (lf 107761266884616) (lf 127008023044291) (lf 127008023044291)) (node (lf 15369535652) (lf 8191327257303536304202) (lf 15369535652) (lf 15369535652))) (node (node (lf 2214731785) (lf 123151744991239) (lf 2214731785) (lf 2214731785)) (node (lf 1351104630041640972) (lf 7084369478396991160372) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5302214727) (lf 107762072190996) (lf 5302214727) (lf 5302214727)) (lf 141303419363505)) (node (node (lf 118209782145171) (lf 15435874311) (lf 118209782145171) (lf 118209782145171)) (node (lf 3959857203) (lf 8855419040162426601526) (lf 3959857203) (lf 3959857203)) (node (lf 122610110881943) (lf 118757591285786) (lf 122610110881943) (lf 122610110881943)) (lf 3187075)) (node (node (lf 2080595991) (lf 8855401009271242670104) (lf 2080595991) (lf 2080595991)) (node (lf 96111964126363120197550110) (lf 119861129461846) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6376087631) (lf 1441840) (lf 6376087631) (lf 6376087631)) (lf 3457325))) (node (node (node (lf 9739988966106397196292) (lf 3408249) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8412526040113556504708) (lf 1080989262411497500) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166948361) (lf 87970325725196) (lf 48933166948361) (lf 48933166948361)) (lf 1108012517094375590)) (node (node (lf 7674638256168252833928) (lf 12080734260) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 846773498580074636) (lf 8486367063997741006900) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8781650092566125297862) (lf 8781623037976501747732) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1859795)) (node (node (lf 48929945329673) (lf 1117010364392734806) (lf 48929945329673) (lf 48929945329673)) (node (lf 99517816152213) (lf 14630469690) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348809) (lf 118757993938976) (lf 53332287348809) (lf 53332287348809)) (lf 3227913)) (node (node (lf 8191210140627843104918) (lf 1053936877918584860) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557105825) (lf 136354475212896) (lf 106115557105825) (lf 106115557105825)) (node (lf 1843297) (lf 118760007204926) (lf 1843297) (lf 1843297)) (lf 3440955)))) (node (node (node (node (lf 1335429) (lf 3457353) (lf 1335429) (lf 1335429)) (node (lf 1008894837821472912) (lf 1026920777309929500) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14161633475) (lf 9150666050922397696102) (lf 14161633475) (lf 14161633475)) (node (lf 6913040483) (lf 122060286967896) (lf 6913040483) (lf 6913040483))) (node (node (lf 80999653353768227677749252) (lf 819738704125280280) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879620745) (lf 900814488306401324) (lf 11879620745) (lf 11879620745)) (node (lf 972891882211819656) (lf 7969930265536739541004) (lf 972891882211819656) (lf 972891882211819656)) (lf 62129856929871)) (node (node (lf 29138736029715) (lf 900825487650652224) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040452263) (lf 8855473082258443518004) (lf 16040452263) (lf 16040452263)) (node (lf 132506252353681) (lf 7969849206241004863510) (lf 132506252353681) (lf 132506252353681)) (lf 16577650871)) (node (node (lf 1269787) (lf 100065759117336) (lf 1269787) (lf 1269787)) (node (lf 855784546461073558) (lf 131954281152576) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1117015867454570696) (lf 130853024677926) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3408153))) (node (node (node (lf 4630585349) (lf 3318163) (lf 4630585349) (lf 4630585349)) (node (lf 15235113123) (lf 1053947873035026460) (lf 15235113123) (lf 15235113123)) (node (lf 56630151028807) (lf 104462731952136) (lf 56630151028807) (lf 56630151028807)) (node (lf 8634112179769926238370) (lf 7969930296323065118788) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1302663) (lf 98959536390151) (lf 1302663) (lf 1302663)) (node (lf 129204361715875) (lf 126455380754476) (lf 129204361715875) (lf 129204361715875)) (node (lf 13624713357) (lf 6272631656766815633428) (lf 13624713357) (lf 13624713357)) (lf 1080995317913796814)) (node (node (lf 47832447000599) (lf 14362402902) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953460909) (lf 9150449851752004452406) (lf 12953460909) (lf 12953460909)) (node (lf 52232775721031) (lf 108861986488346) (lf 52232775721031) (lf 52232775721031)) (lf 210014640652350)) (node (node (lf 18143888236557) (lf 117657945423896) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356244535) (lf 136352864600136) (lf 35738356244535) (lf 35738356244535)) (node (lf 122060489179290) (lf 8781505956480817807402) (lf 122060489179290) (lf 122060489179290)) (lf 3211559))) (node (node (node (lf 13221798021) (lf 3539307) (lf 13221798021) (lf 13221798021)) (node (lf 15369281699) (lf 1008923970718318620) (lf 15369281699) (lf 15369281699)) (node (lf 8486466154191170060422) (lf 7969930263337716285448) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13208400242012121219142) (lf 122059750096976) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 5436088337) (lf 94567328596012) (lf 5436088337) (lf 5436088337)) (node (lf 97318390292621) (lf 8412535051706494795828) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 118757188632596) (lf 7449731143) (lf 7449731143)) (lf 132507124760752)) (node (node (lf 7896026202252887867526) (lf 15704342535) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3691405347) (lf 8855473083357955145782) (lf 3691405347) (lf 3691405347)) (node (lf 122609976631447) (lf 7969741125347505913888) (lf 122609976631447) (lf 122609976631447)) (lf 3252619)) (node (node (lf 6375596055) (lf 8855464059666025971736) (lf 6375596055) (lf 6375596055)) (node (lf 105565935550622) (lf 128657222615126) (lf 105565935550622) (lf 105565935550622)) (node (lf 123710025195735) (lf 7969885249331675054128) (lf 123710025195735) (lf 123710025195735)) (lf 3260721))) (node (node (node (lf 9731907717) (lf 3506553) (lf 9731907717) (lf 9731907717)) (node (lf 10846928735012479320070) (lf 1117021358502264860) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12101460469257547055112) (lf 91268860657676) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 61030076604459)) (node (node (lf 5570207763) (lf 12214255627) (lf 5570207763) (lf 5570207763)) (node (lf 4228259887) (lf 8486403092794760036404) (lf 4228259887) (lf 4228259887)) (node (lf 12396644407632502259728) (lf 7969687076654419230742) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 2023543)) (node (node (lf 10330573015638421454856) (lf 1117024658312331376) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 99517749035156) (lf 15704342586) (lf 99517749035156) (lf 99517749035156)) (node (lf 48934106505241) (lf 7969786163542802956324) (lf 48934106505241) (lf 48934106505241)) (lf 3195149)) (node (node (lf 35736342749209) (lf 864790088797028380) (lf 35736342749209) (lf 35736342749209)) (node (lf 1153027620231151776) (lf 136354743648356) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 53332689952801) (lf 108864805060676) (lf 53332689952801) (lf 53332689952801)) (lf 3309887)))) (node (node (node (node (lf 1597575) (lf 3178833) (lf 1597575) (lf 1597575)) (node (lf 1008911880453030032) (lf 105557411708956) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 55530236715075) (lf 5903624711100845686792) (lf 55530236715075) (lf 55530236715075)) (node (lf 7181492323) (lf 130856782774366) (lf 7181492323) (lf 7181492323))) (node (node (lf 11611021453) (lf 10200743947) (lf 11611021453) (lf 11611021453)) (node (lf 11141415048) (lf 1008900880973905964) (lf 11141415048) (lf 11141415048)) (node (lf 12175328513094792527882) (lf 8781623033578455236620) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 7449960551)) (node (node (lf 10182728842672787832836) (lf 12886040640) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 62126769446959) (lf 1008906378532044854) (lf 62126769446959) (lf 62126769446959)) (node (lf 5839151171) (lf 7969903249436533407766) (lf 5839151171) (lf 5839151171)) (lf 206716307161176)) (node (node (lf 50031738740763) (lf 864774695634288664) (lf 50031738740763) (lf 50031738740763)) (node (lf 1107989974220062870) (lf 8634085138372831739968) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1117015867454455960) (lf 118758396592166) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3195163))) (node (node (node (lf 2483200005) (lf 3391845) (lf 2483200005) (lf 2483200005)) (node (lf 55528357404707) (lf 963880277192015900) (lf 55528357404707) (lf 55528357404707)) (node (lf 98531217821735768159698950) (lf 118756383326216) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 195719848542244) (lf 130855037943876) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 1695903) (lf 3892543499) (lf 1695903) (lf 1695903)) (node (lf 1053936882281627786) (lf 8486466138791496826924) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13960298636) (lf 91269397528596) (lf 13960298636) (lf 13960298636)) (lf 1080995317645164718)) (node (node (lf 84023517546404981246148614) (lf 14630871130) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 132503030833297) (lf 123157516910646) (lf 132503030833297) (lf 132503030833297)) (node (lf 103367511432038939215151174) (lf 130852219371546) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17249018097)) (node (node (lf 18143888187405) (lf 126454038577176) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362592311) (lf 8265123239698251857992) (lf 4362592311) (lf 4362592311)) (node (lf 745501) (lf 114360618450986) (lf 745501) (lf 745501)) (lf 3326247))) (node (node (node (lf 319495) (lf 3441009) (lf 319495) (lf 319495)) (node (lf 11611185285) (lf 1080983764853276700) (lf 11611185285) (lf 11611185285)) (node (lf 44535120453701) (lf 8781623031379431981064) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407143526567) (lf 130856380121176) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 11879456909) (lf 981879282806915079) (lf 11879456909) (lf 11879456909)) (node (lf 103915728511141) (lf 12080070708) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966989007) (lf 7969849205141493235732) (lf 14966989007) (lf 14966989007)) (lf 974899)) (node (node (lf 18143619768341) (lf 16107044875) (lf 18143619768341) (lf 18143619768341)) (node (lf 12282388643) (lf 1026926274868150330) (lf 12282388643) (lf 12282388643)) (node (lf 135804116066455) (lf 114359947362336) (lf 135804116066455) (lf 135804116066455)) (lf 3326211)) (node (node (lf 12819112095) (lf 819749693805658140) (lf 12819112095) (lf 12819112095)) (node (lf 1581121) (lf 125358956118106) (lf 1581121) (lf 1581121)) (node (lf 123710025162911) (lf 7969930285327948841008) (lf 123710025162911) (lf 123710025162911)) (lf 3424565))) (node (node (node (lf 10268844169) (lf 3416479) (lf 10268844169) (lf 10268844169)) (node (lf 88859811120685952352403462) (lf 98967589650476) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 110514274869385) (lf 7969786150348663422988) (lf 110514274869385) (lf 110514274869385)) (lf 1630361895557480490)) (node (node (lf 10134659219) (lf 1026920779659116598) (lf 10134659219) (lf 10134659219)) (node (lf 7449468971) (lf 125356405981236) (lf 7449468971) (lf 7449468971)) (node (lf 16174948559) (lf 8191075027137100775446) (lf 16174948559) (lf 16174948559)) (lf 8121147447)) (node (node (lf 88520954929289) (lf 864774695634042904) (lf 88520954929289) (lf 88520954929289)) (node (lf 34638307581975) (lf 1053967664244621370) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769369) (lf 130852890460196) (lf 66526963769369) (lf 66526963769369)) (lf 3211535)) (node (node (lf 35736342700049) (lf 981883680853491740) (lf 35736342700049) (lf 35736342700049)) (node (lf 4765294659) (lf 131957099724906) (lf 4765294659) (lf 4765294659)) (node (lf 141302345490649) (lf 1605700) (lf 141302345490649) (lf 141302345490649)) (lf 3440961))))) (node (node (node (node (node (lf 286725) (lf 3227973) (lf 286725) (lf 286725)) (node (lf 123705863954585) (lf 1116991671687872540) (lf 123705863954585) (lf 123705863954585)) (node (lf 13356277955) (lf 8634103164865969160278) (lf 13356277955) (lf 13356277955)) (node (lf 123709622460577) (lf 122059079008326) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 221195) (lf 3473791) (lf 221195) (lf 221195)) (node (lf 15503646887) (lf 7379517379178834346028) (lf 15503646887) (lf 15503646887)) (node (lf 114912455598217) (lf 122055186694156) (lf 114912455598217) (lf 114912455598217)) (lf 130857656139946)) (node (node (lf 12013723795) (lf 475143) (lf 12013723795) (lf 12013723795)) (node (lf 11879702695) (lf 8043744285419708792884) (lf 11879702695) (lf 11879702695)) (node (lf 14027399313) (lf 104463671476246) (lf 14027399313) (lf 14027399313)) (lf 7986798647)) (node (node (lf 119307280490633) (lf 7895981166252251250712) (lf 119307280490633) (lf 119307280490633)) (node (lf 11437512784544503480342) (lf 8486403099391829803072) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 136903762043081) (lf 7969930278730879074340) (lf 136903762043081) (lf 136903762043081)) (lf 3277077))) (node (node (node (lf 1597587) (lf 3359063) (lf 1597587) (lf 1597587)) (node (lf 11476967587) (lf 128649974464540) (lf 11476967587) (lf 11476967587)) (node (lf 15369543875) (lf 7969669054559328321544) (lf 15369543875) (lf 15369543875)) (node (lf 15369789635) (lf 114361960628286) (lf 15369789635) (lf 15369789635))) (node (node (lf 1187975) (lf 1026904287253135384) (lf 1187975) (lf 1187975)) (node (lf 58827831877675) (lf 8855301941074556616748) (lf 58827831877675) (lf 58827831877675)) (node (lf 15772246211) (lf 82473304375316) (lf 15772246211) (lf 15772246211)) (lf 132507192090855)) (node (node (lf 83572884127876) (lf 13422911560) (lf 83572884127876) (lf 83572884127876)) (node (lf 11215908654132681342992) (lf 1116992771199549494) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14430134419) (lf 7969714100451206758426) (lf 14430134419) (lf 14430134419)) (lf 16712122584)) (node (node (lf 120407194820755) (lf 7379562404179991855128) (lf 120407194820755) (lf 120407194820755)) (node (lf 1414164371814629402) (lf 117661166649416) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6107586587) (lf 104465013653546) (lf 6107586587) (lf 6107586587)) (lf 3211553))) (node (node (node (lf 11074084997) (lf 3408231) (lf 11074084997) (lf 11074084997)) (node (lf 55528894275589) (lf 15033171996) (lf 55528894275589) (lf 55528894275589)) (node (lf 127008023060679) (lf 7305793433487435923464) (lf 127008023060679) (lf 127008023060679)) (node (lf 15369781412) (lf 122059079008326) (lf 15369781412) (lf 15369781412))) (node (node (lf 2214731789) (lf 1138716) (lf 2214731789) (lf 2214731789)) (node (lf 24741897609229) (lf 8855491092258906521644) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465223) (lf 96766955749396) (lf 5436465223) (lf 5436465223)) (lf 202317723713584)) (node (node (lf 118208171548823) (lf 15301640199) (lf 118208171548823) (lf 118208171548823)) (node (lf 8855301943827497320592) (lf 136351656640566) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 119311441748119) (lf 7969903251635556663322) (lf 119311441748119) (lf 119311441748119)) (lf 17248821441)) (node (node (lf 2214846491) (lf 8265105198911463276568) (lf 2214846491) (lf 2214846491)) (node (lf 4228341791) (lf 9150620998433449492552) (lf 4228341791) (lf 4228341791)) (node (lf 6510338139) (lf 108863462883376) (lf 6510338139) (lf 6510338139)) (lf 3309867))) (node (node (node (lf 1630343) (lf 3424627) (lf 1630343) (lf 1630343)) (node (lf 125906229502117) (lf 1080987063388209180) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166964745) (lf 84671790792716) (lf 48933166964745) (lf 48933166964745)) (lf 1108016365720846534)) (node (node (lf 11879587985) (lf 12080021511) (lf 11879587985) (lf 11879587985)) (node (lf 792728653582860428) (lf 7379562419573154644020) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972615) (lf 7969930269934786052116) (lf 14966972615) (lf 14966972615)) (lf 2023651)) (node (node (lf 48929945346057) (lf 16644137080) (lf 48929945346057) (lf 48929945346057)) (node (lf 169328347856916) (lf 1008916274136809530) (lf 169328347856916) (lf 169328347856916)) (node (lf 9076798002144061472918) (lf 7969849211738563002400) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3383707)) (node (node (lf 12819095703) (lf 981879282806915100) (lf 12819095703) (lf 12819095703)) (node (lf 106115691421873) (lf 126458870415456) (lf 106115691421873) (lf 106115691421873)) (node (lf 1008928926708908190) (lf 107764890763326) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3522871)))) (node (node (node (node (lf 1106053) (lf 3227975) (lf 1106053) (lf 1106053)) (node (lf 123708011454617) (lf 12214255644) (lf 123708011454617) (lf 123708011454617)) (node (lf 13624729795) (lf 9150666044325327929434) (lf 13624729795) (lf 13624729795)) (node (lf 1153045214564843680) (lf 1654858) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 1269899) (lf 83571943637016) (lf 1269899) (lf 1269899)) (node (lf 11879637157) (lf 8486322023603420708908) (lf 11879637157) (lf 11879637157)) (node (lf 7969930299079227113608) (lf 104463000387596) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1957999)) (node (node (lf 7748434236364146507923) (lf 119852807700487) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819226795) (lf 8486484157588052852788) (lf 12819226795) (lf 12819226795)) (node (lf 132506252353737) (lf 122055857782806) (lf 132506252353737) (lf 132506252353737)) (lf 16712130743)) (node (node (lf 972861642219094152) (lf 8633886957998994522136) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 135802505322663) (lf 125357211287616) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709622395033) (lf 118758396592166) (lf 123709622395033) (lf 123709622395033)) (lf 3277079))) (node (node (node (lf 872488965) (lf 3342685) (lf 872488965) (lf 872488965)) (node (lf 12013854883) (lf 981890277923356700) (lf 12013854883) (lf 12013854883)) (node (lf 15369543813) (lf 7969732104954111623176) (lf 15369543813) (lf 15369543813)) (node (lf 15504007331) (lf 7969885260326791331908) (lf 15504007331) (lf 15504007331))) (node (node (lf 1302667) (lf 1116976279532273688) (lf 1302667) (lf 1302667)) (node (lf 90068884532267569981440010) (lf 119858310889516) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634058124478159274122) (lf 87970862596116) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 132507192058031)) (node (node (lf 98966248267908) (lf 1053952273296474184) (lf 98966248267908) (lf 98966248267908)) (node (lf 12953460911) (lf 8412580088802280210486) (lf 12953460911) (lf 12953460911)) (node (lf 1761367) (lf 7969759136447480545306) (lf 1761367) (lf 1761367)) (lf 7986733119)) (node (node (lf 119857170497674) (lf 109961363914776) (lf 119857170497674) (lf 119857170497674)) (node (lf 12685058221) (lf 126457259802696) (lf 12685058221) (lf 12685058221)) (node (lf 122610245001371) (lf 130853293113386) (lf 122610245001371) (lf 122610245001371)) (lf 3260709))) (node (node (node (lf 13221601413) (lf 3391851) (lf 13221601413) (lf 13221601413)) (node (lf 10773348927599370608644) (lf 16107044892) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 127008023109831) (lf 7674737322161552801800) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892455) (lf 118760812511306) (lf 1892455) (lf 1892455))) (node (node (lf 3288473609) (lf 123151744991243) (lf 3288473609) (lf 3288473609)) (node (lf 1351106279510409228) (lf 7379517383576880857140) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6375989323) (lf 108861583835156) (lf 6375989323) (lf 6375989323)) (lf 132507191877809)) (node (node (lf 118209782210711) (lf 15436144742) (lf 118209782210711) (lf 118209782210711)) (node (lf 3557187619) (lf 9150566945342316298294) (lf 3557187619) (lf 3557187619)) (node (lf 135804250415303) (lf 8781623041275036631066) (lf 135804250415303) (lf 135804250415303)) (lf 3195139)) (node (node (lf 4228112411) (lf 8265123213309972791320) (lf 4228112411) (lf 4228112411)) (node (lf 106115691372719) (lf 123159664394326) (lf 106115691372719) (lf 106115691372719)) (node (lf 6376054863) (lf 130853695766576) (lf 6376054863) (lf 6376054863)) (lf 3522861))) (node (node (node (lf 79791760533807327459983364) (lf 3424633) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1368103) (lf 1053968763756265500) (lf 1368103) (lf 1368103)) (node (lf 48933703852041) (lf 7969714092754625363980) (lf 48933703852041) (lf 48933703852041)) (lf 1108016365720617126)) (node (node (lf 1204243) (lf 1116991672695062580) (lf 1204243) (lf 1204243)) (node (lf 1433647) (lf 109963242962996) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 122055723565076) (lf 1712209) (lf 1712209)) (lf 1859763)) (node (node (lf 48930482233353) (lf 1008926172627337306) (lf 48930482233353) (lf 48930482233353)) (node (lf 103915996881045) (lf 15033172026) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526963769431) (lf 8781623044573571514400) (lf 66526963769431) (lf 66526963769431)) (lf 3260681)) (node (node (lf 1318945) (lf 1080958476085461020) (lf 1318945) (lf 1318945)) (node (lf 141300197630113) (lf 126459138850916) (lf 141300197630113) (lf 141300197630113)) (node (lf 6510338137) (lf 122058542137406) (lf 6510338137) (lf 6510338137)) (lf 3473723)))) (node (node (node (node (lf 1597573) (lf 3162443) (lf 1597573) (lf 1597573)) (node (lf 1008911880453079192) (lf 1035927976698888220) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 15235375299) (lf 9150666053121420951658) (lf 15235375299) (lf 15235375299)) (node (lf 7181475939) (lf 1769560) (lf 7181475939) (lf 7181475939))) (node (node (lf 9887580933094851559428) (lf 864774700399067160) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 96768164659336) (lf 11543199788) (lf 96768164659336) (lf 96768164659336)) (node (lf 972891882211803272) (lf 114358605185036) (lf 972891882211803272) (lf 972891882211803272)) (lf 7584211047)) (node (node (lf 29139004465171) (lf 12885426183) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040583343) (lf 900819985864540214) (lf 16040583343) (lf 16040583343)) (node (lf 8855446076609906933904) (lf 8191210135125922136086) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 2039929)) (node (node (lf 32437673631771) (lf 7896026202248525037592) (lf 32437673631771) (lf 32437673631771)) (node (lf 1107989974220161190) (lf 136352327729216) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1008925627905540248) (lf 107763280150566) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3424537))) (node (node (node (lf 1409392645) (lf 3342687) (lf 1409392645) (lf 1409392645)) (node (lf 8338730055520019054755) (lf 1080969471201902620) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687899719) (lf 108860778528776) (lf 56630687899719) (lf 56630687899719)) (node (lf 1876069) (lf 114362363281476) (lf 1876069) (lf 1876069))) (node (node (lf 1433735) (lf 98959536390155) (lf 1433735) (lf 1433735)) (node (lf 783720904639398026) (lf 128654404042796) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14027366541) (lf 6493992585651732906004) (lf 14027366541) (lf 14027366541)) (lf 1080995317913796782)) (node (node (lf 47832447049751) (lf 14362001419) (lf 47832447049751) (lf 47832447049751)) (node (lf 11879686289) (lf 109963377180726) (lf 11879686289) (lf 11879686289)) (node (lf 52232641470487) (lf 118757591285786) (lf 52232641470487) (lf 52232641470487)) (lf 210014640521278)) (node (node (lf 2214830107) (lf 119856968712216) (lf 2214830107) (lf 2214830107)) (node (lf 4362592315) (lf 8043744296414825070664) (lf 4362592315) (lf 4362592315)) (node (lf 120410617757850) (lf 107763548586026) (lf 120410617757850) (lf 120410617757850)) (lf 3227943))) (node (node (node (lf 1105927) (lf 3285391) (lf 1105927) (lf 1105927)) (node (lf 125905692565667) (lf 1035945568885194780) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486466157489772093574) (lf 114358336749576) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 13208400242012121219110) (lf 130855843250256) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 5436219409) (lf 11543085063) (lf 5436219409) (lf 5436219409)) (node (lf 103915460059301) (lf 8855256909476329340980) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449862223) (lf 122055723565076) (lf 7449862223) (lf 7449862223)) (lf 1153054011731607728)) (node (node (lf 7896026205551489900678) (lf 15704342539) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12282405043) (lf 900825483422728250) (lf 12282405043) (lf 12282405043)) (node (lf 118211661586583) (lf 7969759139746015428640) (lf 118211661586583) (lf 118211661586583)) (lf 3260675)) (node (node (lf 6375858207) (lf 8855491081263790243864) (lf 6375858207) (lf 6375858207)) (node (lf 105565935485086) (lf 131955757547606) (lf 105565935485086) (lf 105565935485086)) (node (lf 123710025195727) (lf 8191246178216592326704) (lf 123710025195727) (lf 123710025195727)) (lf 3309873))) (node (node (node (lf 10268778629) (lf 3539321) (lf 10268778629) (lf 10268778629)) (node (lf 10847144907794593103878) (lf 6715425585324827770924) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12101460473106039078920) (lf 93467883945996) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 1630363545429098570)) (node (node (lf 1812127763) (lf 12214951990) (lf 1812127763) (lf 1812127763)) (node (lf 7449485359) (lf 117659824472116) (lf 7449485359) (lf 7449485359)) (node (lf 101553901350691461298454544) (lf 8191048005539336503318) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 991351)) (node (node (lf 88520954929301) (lf 774702701744455704) (lf 88520954929301) (lf 88520954929301)) (node (lf 846776247694688404) (lf 16107044922) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 66526426882073) (lf 96768029491236) (lf 66526426882073) (lf 66526426882073)) (lf 3244301)) (node (node (lf 35736342732825) (lf 900818886352863260) (lf 35736342732825) (lf 35736342732825)) (node (lf 9445602264933595480224) (lf 128658296356966) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 6510288929) (lf 111063828348996) (lf 6510288929) (lf 6510288929)) (lf 3350935)))) (node (node (node (node (lf 1204363) (lf 3244369) (lf 1204363) (lf 1204363)) (node (lf 2617548835) (lf 109955995090972) (lf 2617548835) (lf 2617548835)) (node (lf 55530236715013) (lf 81372987424776) (lf 55530236715013) (lf 55530236715013)) (node (lf 6913024067) (lf 1949806) (lf 6913024067) (lf 6913024067))) (node (node (lf 11610988677) (lf 10201686040) (lf 11610988677) (lf 11610988677)) (node (lf 11812520072) (lf 1053936877918699564) (lf 11812520072) (lf 11812520072)) (node (lf 13893198019) (lf 130851279847436) (lf 13893198019) (lf 13893198019)) (lf 61030076833871)) (node (node (lf 10182836931262867980292) (lf 1035933476472012864) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35737416605713) (lf 1026920777309962294) (lf 35737416605713) (lf 35737416605713)) (node (lf 5839151123) (lf 8191327228716233981974) (lf 5839151123) (lf 5839151123)) (lf 25233924184)) (node (node (lf 50031738707987) (lf 900803493190123544) (lf 50031738707987) (lf 50031738707987)) (node (lf 9076653868811560468630) (lf 8634103152771341254720) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 122056931524646) (lf 1794139) (lf 1794139)) (lf 3244315))) (node (node (node (lf 4630683653) (lf 3424613) (lf 4630683653) (lf 4630683653)) (node (lf 55528894275619) (lf 1008916274136809500) (lf 55528894275619) (lf 55528894275619)) (node (lf 118210990497987) (lf 122054918258696) (lf 118210990497987) (lf 118210990497987)) (node (lf 1603336999258325028) (lf 111063962566726) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1695919) (lf 109955994845191) (lf 1695919) (lf 1695919)) (node (lf 1053937981793255562) (lf 8634040091381441675308) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 13557596300) (lf 7969741118750436147220) (lf 13557596300) (lf 13557596300)) (lf 1076488969238724782)) (node (node (lf 84023517546408279781031942) (lf 15033171975) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953460881) (lf 125356540198966) (lf 12953460881) (lf 12953460881)) (node (lf 103367511432038939215151126) (lf 7969849208440028119066) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17249018081)) (node (node (lf 2214830101) (lf 128653061865496) (lf 2214830101) (lf 2214830101)) (node (lf 4362592303) (lf 8634103157169387765832) (lf 4362592303) (lf 4362592303)) (node (lf 794653) (lf 8191327239711350259754) (lf 794653) (lf 794653)) (lf 3162411))) (node (node (node (lf 581639) (lf 3457393) (lf 581639) (lf 581639)) (node (lf 15369347237) (lf 1117012562409111580) (lf 15369347237) (lf 15369347237)) (node (lf 48933166964805) (lf 122054918258696) (lf 48933166964805) (lf 48933166964805)) (node (lf 127008828350631) (lf 130856782774366) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 14026940557) (lf 1116987274916986924) (lf 14026940557) (lf 14026940557)) (node (lf 97318390243469) (lf 963869282075623476) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040730831) (lf 7969876226739257507860) (lf 16040730831) (lf 16040730831)) (lf 811091)) (node (node (lf 13745439023113) (lf 16107266160) (lf 13745439023113) (lf 13745439023113)) (node (lf 12282388627) (lf 1035933474257109050) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061571270) (lf 118757993938976) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3449251)) (node (node (lf 14966595743) (lf 94561892663324) (lf 14966595743) (lf 14966595743)) (node (lf 35738356162593) (lf 128657491050586) (lf 35738356162593) (lf 35738356162593)) (node (lf 122610245099727) (lf 114361021104176) (lf 122610245099727) (lf 122610245099727)) (lf 3473717))) (node (node (node (lf 13490069641) (lf 3359103) (lf 13490069641) (lf 13490069641)) (node (lf 12282290339) (lf 8486313016404165951532) (lf 12282290339) (lf 12282290339)) (node (lf 119311039013063) (lf 96766418878476) (lf 119311039013063) (lf 119311039013063)) (lf 131407411962059)) (node (node (lf 10403094675) (lf 1035927978913873974) (lf 10403094675) (lf 10403094675)) (node (lf 4228243495) (lf 126455917625396) (lf 4228243495) (lf 4228243495)) (node (lf 123709085573321) (lf 7969732112650693017622) (lf 123709085573321) (lf 123709085573321)) (lf 974951)) (node (node (lf 119307817394327) (lf 900803493189877784) (lf 119307817394327) (lf 119307817394327)) (node (lf 11437260579116744491030) (lf 1053968763756265530) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 66526426767385) (lf 7969849213937586257956) (lf 66526426767385) (lf 66526426767385)) (lf 3244303)) (node (node (lf 53330676293657) (lf 1008905279020367900) (lf 53330676293657) (lf 53330676293657)) (node (lf 5033730115) (lf 136355146301546) (lf 5033730115) (lf 5033730115)) (node (lf 123710025179297) (lf 130855037943876) (lf 123710025179297) (lf 123710025179297)) (lf 3473729))))) (node (node (node (node (node (lf 155659) (lf 3342661) (lf 155659) (lf 155659)) (node (lf 123708011454623) (lf 100059450884124) (lf 123708011454623) (lf 123708011454623)) (node (lf 13624713411) (lf 8486511200076538052698) (lf 13624713411) (lf 13624713411)) (node (lf 1153045214564909264) (lf 1622086) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 352267) (lf 3506559) (lf 352267) (lf 352267)) (node (lf 127005875298467) (lf 100067101294636) (lf 127005875298467) (lf 127005875298467)) (node (lf 119310502109321) (lf 1146892) (lf 119310502109321) (lf 119310502109321)) (lf 130857655943338)) (node (node (lf 14161207443) (lf 1105978) (lf 14161207443) (lf 14161207443)) (node (lf 12819243183) (lf 8265105214304626065460) (lf 12819243183) (lf 12819243183)) (node (lf 16175079633) (lf 108861718052886) (lf 16175079633) (lf 16175079633)) (lf 7986667575)) (node (node (lf 119307817394313) (lf 8633850929201975492632) (lf 119307817394313) (lf 119307817394313)) (node (lf 105015642841255) (lf 117660629778496) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311441666201) (lf 8191327236412815376420) (lf 119311441666201) (lf 119311441666201)) (lf 3162391))) (node (node (node (lf 1597603) (lf 3424599) (lf 1597603) (lf 1597603)) (node (lf 12013838499) (lf 131948912001052) (lf 12013838499) (lf 12013838499)) (node (lf 15369576645) (lf 84671522357256) (lf 15369576645) (lf 15369576645)) (node (lf 15369789603) (lf 8191327250706466537534) (lf 15369789603) (lf 15369789603))) (node (node (lf 1302673) (lf 1035911486239457304) (lf 1302673) (lf 1302673)) (node (lf 58827831894059) (lf 109962706092076) (lf 58827831894059) (lf 58827831894059)) (node (lf 15772377291) (lf 84672327663636) (lf 15772377291) (lf 15772377291)) (lf 132507192090831)) (node (node (lf 98966248267922) (lf 963880280480464968) (lf 98966248267922) (lf 98966248267922)) (node (lf 11216124826914795126800) (lf 7379562420672666271798) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14698569923) (lf 87971265249306) (lf 14698569923) (lf 14698569923)) (lf 17181909208)) (node (node (lf 86871821664394) (lf 105563317338136) (lf 86871821664394) (lf 86871821664394)) (node (lf 1414162721943142426) (lf 119860189937736) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 52232909905947) (lf 108863060230186) (lf 52232909905947) (lf 52232909905947)) (lf 3244321))) (node (node (node (lf 13221568645) (lf 3424615) (lf 13221568645) (lf 13221568645)) (node (lf 10773132750418740527108) (lf 15301640220) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 118211393151171) (lf 7674728314962298044424) (lf 118211393151171) (lf 118211393151171)) (node (lf 125909249589412) (lf 130855172161606) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 3288473613) (lf 117657073008668) (lf 3288473613) (lf 3288473613)) (node (lf 26941055082509) (lf 9150638997438796218412) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005711) (lf 7969786154746709934100) (lf 6376005711) (lf 6376005711)) (lf 202317723467824)) (node (node (lf 118209782161559) (lf 15301927012) (lf 118209782161559) (lf 118209782161559)) (node (lf 1466419) (lf 8486466144289054965814) (lf 1466419) (lf 1466419)) (node (lf 122610110881991) (lf 114359544709146) (lf 122610110881991) (lf 122610110881991)) (lf 1157561459784024256)) (node (node (lf 2214846487) (lf 8412679151501408124952) (lf 2214846487) (lf 2214846487)) (node (lf 4228309039) (lf 8855491107652069310536) (lf 4228309039) (lf 4228309039)) (node (lf 6510338135) (lf 114361021104176) (lf 6510338135) (lf 6510338135)) (lf 3391789))) (node (node (node (lf 1122313) (lf 3252619) (lf 1122313) (lf 1122313)) (node (lf 125905692565637) (lf 1117015860944044060) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933703852101) (lf 7969687071156861091852) (lf 48933703852101) (lf 48933703852101)) (lf 1108016365720846502)) (node (node (lf 14027071633) (lf 12080701492) (lf 14027071633) (lf 14027071633)) (node (lf 846773498580123788) (lf 105565196386356) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 16040714439) (lf 8191327227616722354196) (lf 16040714439) (lf 16040714439)) (lf 2023635)) (node (node (lf 18143619751945) (lf 981902375571374166) (lf 18143619751945) (lf 18143619751945)) (node (lf 1387137825643986964) (lf 1035937872303685690) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9076798001593970114710) (lf 7969876233336327274528) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3178761)) (node (node (lf 14966579351) (lf 1008900880973791260) (lf 14966579351) (lf 14966579351)) (node (lf 106115691421857) (lf 128657893703776) (lf 106115691421857) (lf 106115691421857)) (node (lf 1008928926440472734) (lf 108864402407486) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3359035)))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 1138821) (lf 1138821)) (node (lf 123708011454609) (lf 981884780365135900) (lf 123708011454609) (lf 123708011454609)) (node (lf 14161600707) (lf 8855473106447699329120) (lf 14161600707) (lf 14161600707)) (node (lf 1153045214162190496) (lf 1704016) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 1400971) (lf 774702707851493400) (lf 1400971) (lf 1400971)) (node (lf 11208532105) (lf 8633895976193365557292) (lf 11208532105) (lf 11208532105)) (node (lf 936859236700815496) (lf 7969885229540465754124) (lf 936859236700815496) (lf 936859236700815496)) (lf 62129856929895)) (node (node (lf 1220629) (lf 136348770959418) (lf 1220629) (lf 1220629)) (node (lf 16040452267) (lf 8855419039062914973748) (lf 16040452267) (lf 16040452267)) (node (lf 123709085524113) (lf 1228822) (lf 123709085524113) (lf 123709085524113)) (lf 16577781975)) (node (node (lf 972865490711134344) (lf 819738698957897752) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 135802505322647) (lf 126456722931776) (lf 135802505322647) (lf 135802505322647)) (node (lf 136904298930329) (lf 122056931524646) (lf 136904298930329) (lf 136904298930329)) (lf 3293463))) (node (node (node (lf 1409359877) (lf 3244383) (lf 1409359877) (lf 1409359877)) (node (lf 15235080355) (lf 1008911876090232860) (lf 15235080355) (lf 15235080355)) (node (lf 1026930679425286276) (lf 91268592222216) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15772442819) (lf 108864805060676) (lf 15772442819) (lf 15772442819))) (node (node (lf 1433739) (lf 94560953008139) (lf 1433739) (lf 1433739)) (node (lf 129204361732267) (lf 123156845821996) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027415749) (lf 7969714097152671875092) (lf 14027415749) (lf 14027415749)) (lf 131407411994831)) (node (node (lf 1237015) (lf 1080973871060746312) (lf 1237015) (lf 1237015)) (node (lf 16174686383) (lf 8486367065097252634678) (lf 16174686383) (lf 16174686383)) (node (lf 52232775721043) (lf 93468823470106) (lf 52232775721043) (lf 52232775721043)) (lf 7449862207)) (node (node (lf 981871590588432522) (lf 7896107267041817853976) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 105565801316524) (lf 128656283091016) (lf 105565801316524) (lf 105565801316524)) (node (lf 122060489244874) (lf 7969849217236121141290) (lf 122060489244874) (lf 122060489244874)) (lf 3309861))) (node (node (node (lf 11074183301) (lf 3441003) (lf 11074183301) (lf 11074183301)) (node (lf 11611185315) (lf 16643981340) (lf 11611185315) (lf 11611185315)) (node (lf 7896134315035445444742) (lf 7969885227341442498568) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 56631493189671) (lf 8781623067663315697738) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 5435957257) (lf 123154631229468) (lf 5435957257) (lf 5435957257)) (node (lf 97318390292645) (lf 100067638165556) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 111060607123476) (lf 7449731147) (lf 7449731147)) (lf 140753663541456)) (node (node (lf 6715326495144419672198) (lf 15435874315) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3557187603) (lf 8634085132875273601078) (lf 3557187603) (lf 3557187603)) (node (lf 119311441649815) (lf 7969732118148251156512) (lf 119311441649815) (lf 119311441649815)) (lf 3219847)) (node (node (lf 6375596059) (lf 8634058094784834912280) (lf 6375596059) (lf 6375596059)) (node (lf 106115691372703) (lf 125358687682646) (lf 106115691372703) (lf 106115691372703)) (node (lf 6376054815) (lf 7969849220534656024624) (lf 6376054815) (lf 6376054815)) (lf 3178801))) (node (node (node (lf 9740205138888510980100) (lf 3449251) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 56628540137507) (lf 1080990361923141660) (lf 56628540137507) (lf 56628540137507)) (node (lf 12101460473106039095364) (lf 7969732107153134878732) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 9076870067985174806694)) (node (node (lf 1543675923) (lf 900819990092513334) (lf 1543675923) (lf 1543675923)) (node (lf 3288719403) (lf 8043681235024925491252) (lf 3288719403) (lf 3288719403)) (node (lf 62127843434569) (lf 130851816718356) (lf 62127843434569) (lf 62127843434569)) (lf 1728691)) (node (node (lf 10330573015638421454868) (lf 1053962168901124186) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 103366241173668) (lf 15301640250) (lf 103366241173668) (lf 103366241173668)) (node (lf 53332287348761) (lf 7969759141945038684196) (lf 53332287348761) (lf 53332287348761)) (lf 3293449)) (node (node (lf 18144022470681) (lf 819754091852234780) (lf 18144022470681) (lf 18144022470681)) (node (lf 869299194305052832) (lf 128658162139236) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 6510338129) (lf 1556542) (lf 6510338129) (lf 6510338129)) (lf 3522875)))) (node (node (node (node (lf 1204359) (lf 3244363) (lf 1204359) (lf 1204359)) (node (lf 1008911880453079184) (lf 1080963973643681820) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8338874188302428700867) (lf 7969624018563054534664) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6778806339) (lf 130856380121176) (lf 6778806339) (lf 6778806339))) (node (node (lf 9887652990688889487364) (lf 900803497418096664) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11812520100) (lf 963864884029112364) (lf 11812520100) (lf 11812520100)) (node (lf 1663051) (lf 8191327223218675843084) (lf 1663051) (lf 1663051)) (lf 7584211023)) (node (node (lf 29139004497941) (lf 12886007872) (lf 29139004497941) (lf 29139004497941)) (node (lf 1450033) (lf 12214288438) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 104463671476246) (lf 1728595) (lf 1728595)) (lf 206716307161176)) (node (node (lf 32437539397651) (lf 8412535036313332006936) (lf 32437539397651) (lf 32437539397651)) (node (lf 1107989974220161174) (lf 8486466149786613104704) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1117015867454570648) (lf 108862791794726) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3490073))) (node (node (node (lf 2483134469) (lf 3514795) (lf 2483134469) (lf 2483134469)) (node (lf 1351717) (lf 1116998268757737500) (lf 1351717) (lf 1351717)) (node (lf 56630687948871) (lf 111059801817096) (lf 56630687948871) (lf 56630687948871)) (node (lf 55531981545509) (lf 118760409858116) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1695879) (lf 98965375057948) (lf 1695879) (lf 1695879)) (node (lf 8633859947400709554314) (lf 131952938975276) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13960298692) (lf 90169885884436) (lf 13960298692) (lf 13960298692)) (lf 8855513644349823500462)) (node (node (lf 84022336846697872777953286) (lf 14362435670) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16174686381) (lf 117659958689846) (lf 16174686381) (lf 16174686381)) (node (lf 47834326425623) (lf 122056126218266) (lf 47834326425623) (lf 47834326425623)) (lf 210014103650366)) (node (node (lf 15944730714125) (lf 123155503644696) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356211759) (lf 8265105225299742343240) (lf 35738356211759) (lf 35738356211759)) (node (lf 999919527894007962) (lf 108863060230186) (lf 999919527894007962) (lf 999919527894007962)) (lf 3260711))) (node (node (node (lf 73735) (lf 3375473) (lf 73735) (lf 73735)) (node (lf 125906229436579) (lf 1053959967663112220) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466157489704943750) (lf 8191327221019652587528) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13208400238163494748198) (lf 122060286967896) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 9731940489) (lf 11543863340) (lf 9731940489) (lf 9731940489)) (node (lf 95119232770189) (lf 864790088797077556) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448523) (lf 1212436) (lf 14027448523) (lf 14027448523)) (lf 140753663295664)) (node (node (lf 7896026205551422750854) (lf 15704612970) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12148170915) (lf 12885426234) (lf 12148170915) (lf 12148170915)) (node (lf 135804653068487) (lf 104464342564896) (lf 135804653068487) (lf 135804653068487)) (lf 3293443)) (node (node (lf 10805829787) (lf 9150638986443679940632) (lf 10805829787) (lf 10805829787)) (node (lf 864796144030826654) (lf 136353804124246) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025195679) (lf 108863462883376) (lf 123710025195679) (lf 123710025195679)) (lf 3375413))) (node (node (node (lf 110511187370117) (lf 3187075) (lf 110511187370117) (lf 110511187370117)) (node (lf 10847144912192639614982) (lf 810742494819418156) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114912455614661) (lf 7969759128750899150860) (lf 114912455614661) (lf 114912455614661)) (lf 1630363545429098538)) (node (node (lf 5570224147) (lf 963870384875814966) (lf 5570224147) (lf 5570224147)) (node (lf 3154468903) (lf 119858847760436) (lf 3154468903) (lf 3154468903)) (node (lf 14027448521) (lf 87970996813846) (lf 14027448521) (lf 14027448521)) (lf 8121147495)) (node (node (lf 84122774184073) (lf 810731499300290584) (lf 84122774184073) (lf 84122774184073)) (node (lf 103366241058964) (lf 16643981370) (lf 103366241058964) (lf 103366241058964)) (node (lf 66526963769417) (lf 118758262374436) (lf 66526963769417) (lf 66526963769417)) (lf 3293453)) (node (node (lf 53328528777241) (lf 12080021532) (lf 53328528777241) (lf 53328528777241)) (node (lf 1153027620231053472) (lf 131956831289446) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 6510223393) (lf 114362363281476) (lf 6510223393) (lf 6510223393)) (lf 3375425)))) (node (node (node (node (lf 1335435) (lf 3293521) (lf 1335435) (lf 1335435)) (node (lf 2885984291) (lf 475164) (lf 2885984291) (lf 2885984291)) (node (lf 1459205866317692932) (lf 7969660047360073564168) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 7181459523) (lf 7969876249829001691198) (lf 7181459523) (lf 7181459523))) (node (node (lf 774698310208405636) (lf 963853892201398296) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11812503688) (lf 1080958476085575724) (lf 11812503688) (lf 11812503688)) (node (lf 14698537163) (lf 5903633724897170210836) (lf 14698537163) (lf 14698537163)) (lf 61030076833839)) (node (node (lf 99516071190675) (lf 1116998270033264704) (lf 99516071190675) (lf 99516071190675)) (node (lf 62126769446957) (lf 1035927976698921014) (lf 62126769446957) (lf 62126769446957)) (node (lf 12470404365078690807826) (lf 118757322850326) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 140754200477912)) (node (node (lf 85231410240267290920763402) (lf 10201022488) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576050203) (lf 8855464081656258527296) (lf 34638576050203) (lf 34638576050203)) (node (lf 6376087627) (lf 130853024677926) (lf 6376087627) (lf 6376087627)) (lf 3277083))) (node (node (node (lf 4630814725) (lf 3457381) (lf 4630814725) (lf 4630814725)) (node (lf 29140078338053) (lf 1035937872303685660) (lf 29140078338053) (lf 29140078338053)) (node (lf 127007083520195) (lf 1114120) (lf 127007083520195) (lf 127007083520195)) (node (lf 195719848296484) (lf 7969930297422576746566) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 7600842271574581133446) (lf 229383) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1417261) (lf 8634103141776224976940) (lf 1417261) (lf 1417261)) (node (lf 13960249484) (lf 6494019607249497178132) (lf 13960249484) (lf 13960249484)) (lf 1974385)) (node (node (lf 100615582834835) (lf 15033491552) (lf 100615582834835) (lf 100615582834835)) (node (lf 16174817457) (lf 126456051843126) (lf 16174817457) (lf 16174817457)) (node (lf 103367511405016791359471638) (lf 8191210137324945391642) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 17249018049)) (node (node (lf 2214830093) (lf 131951596797976) (lf 2214830093) (lf 2214830093)) (node (lf 4362592287) (lf 9150611991234194735176) (lf 4362592287) (lf 4362592287)) (node (lf 191321466421276) (lf 118758665027626) (lf 191321466421276) (lf 191321466421276)) (lf 3195179))) (node (node (node (lf 1122439) (lf 3482023) (lf 1122439) (lf 1122439)) (node (lf 12148056197) (lf 1026943867054456860) (lf 12148056197) (lf 12148056197)) (node (lf 40136939708425) (lf 81373255860236) (lf 40136939708425) (lf 40136939708425)) (lf 135805726941351)) (node (node (lf 10805715081) (lf 98965375107124) (lf 10805715081) (lf 10805715081)) (node (lf 103915728511117) (lf 981883680853540916) (lf 103915728511117) (lf 103915728511117)) (node (lf 13893198023) (lf 7969885233938512265236) (lf 13893198023) (lf 13893198023)) (lf 811059)) (node (node (lf 48929945346069) (lf 16643981319) (lf 48929945346069) (lf 48929945346069)) (node (lf 1482805) (lf 1053947873035026490) (lf 1482805) (lf 1482805)) (node (lf 8191327264458147414166) (lf 122056528871456) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3482023)) (node (node (lf 10671579287) (lf 864785690750451740) (lf 10671579287) (lf 10671579287)) (node (lf 175926223028272) (lf 131956025983066) (lf 175926223028272) (lf 175926223028272)) (node (lf 122610245099679) (lf 8191327243009885143088) (lf 122610245099679) (lf 122610245099679)) (lf 3522869))) (node (node (node (lf 13490135177) (lf 3383707) (lf 13490135177) (lf 13490135177)) (node (lf 15503515811) (lf 8855247897879028072492) (lf 15503515811) (lf 15503515811)) (node (lf 114912455614601) (lf 108861046964236) (lf 114912455614601) (lf 114912455614601)) (lf 131407411962027)) (node (node (lf 12013707411) (lf 1116992772206690358) (lf 12013707411) (lf 12013707411)) (node (lf 7449468967) (lf 128654940913716) (lf 7449468967) (lf 7449468967)) (node (lf 132506252353743) (lf 91269531746326) (lf 132506252353743) (lf 132506252353743)) (lf 974935)) (node (node (lf 119307280507017) (lf 10200776728) (lf 119307280507017) (lf 119307280507017)) (node (lf 11437512784544503578662) (lf 109964048269376) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123709622509769) (lf 104464611000356) (lf 123709622509769) (lf 123709622509769)) (lf 3260687)) (node (node (lf 87046200935750735069642768) (lf 1026919677798285340) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5570601027) (lf 136355548954736) (lf 5570601027) (lf 5570601027)) (node (lf 141302345490641) (lf 111063962566726) (lf 141302345490641) (lf 141302345490641)) (lf 3522881))))) (node (node (node (node (node (lf 286739) (lf 3162439) (lf 286739) (lf 286739)) (node (lf 106113677861009) (lf 864791188308672540) (lf 106113677861009) (lf 106113677861009)) (node (lf 14161584323) (lf 9150593986731289870426) (lf 14161584323) (lf 14161584323)) (node (lf 1013431976446263456) (lf 130855172161606) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 614411) (lf 3539327) (lf 614411) (lf 614411)) (node (lf 127005875364007) (lf 7896026213243641315372) (lf 127005875364007) (lf 127005875364007)) (node (lf 119311039013001) (lf 130851279847436) (lf 119311039013001) (lf 119311039013001)) (lf 129207784521898)) (node (node (lf 12013756563) (lf 475147) (lf 12013756563) (lf 12013756563)) (node (lf 16040468655) (lf 8265123228703135580212) (lf 16040468655) (lf 16040468655)) (node (lf 15101206673) (lf 114359276273686) (lf 15101206673) (lf 15101206673)) (lf 16712130791)) (node (node (lf 720660063086346376) (lf 810731499703140376) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105015642841239) (lf 119859653066816) (lf 105015642841239) (lf 105015642841239)) (node (lf 136903762043033) (lf 118758262374436) (lf 136903762043033) (lf 136903762043033)) (lf 3211543))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15235063971) (lf 900825483422728220) (lf 15235063971) (lf 15235063971)) (node (lf 13490495621) (lf 87970057289736) (lf 13490495621) (lf 13490495621)) (node (lf 15772475619) (lf 130854635290686) (lf 15772475619) (lf 15772475619))) (node (node (lf 1433745) (lf 1053925885017407512) (lf 1433745) (lf 1433745)) (node (lf 90067113590792198824411146) (lf 8486403088396713525292) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129207314800843) (lf 7969687075554907602964) (lf 129207314800843) (lf 129207314800843)) (lf 132507192090799)) (node (node (lf 810731505810817156) (lf 981894678989979720) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11879702701) (lf 105565330604086) (lf 11879702701) (lf 11879702701)) (node (lf 14698569875) (lf 7969732114849716273178) (lf 14698569875) (lf 14698569875)) (lf 2105533)) (node (node (lf 981871590588432522) (lf 8486367048604578218008) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12953559221) (lf 123158724870216) (lf 12953559221) (lf 12953559221)) (node (lf 52232909840411) (lf 118758665027626) (lf 52232909840411) (lf 52232909840411)) (lf 3277089))) (node (node (node (lf 10000375941) (lf 3457383) (lf 10000375941) (lf 10000375941)) (node (lf 10773348927599370608674) (lf 15435874332) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 127007486173379) (lf 7969876220142187741192) (lf 127007486173379) (lf 127007486173379)) (node (lf 125909249589412) (lf 114362765934666) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 5435957261) (lf 119855827861532) (lf 5435957261) (lf 5435957261)) (node (lf 1351106279510458404) (lf 819754092120686644) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449747535) (lf 104463537258516) (lf 7449747535) (lf 7449747535)) (lf 141303419363537)) (node (node (lf 100615985488019) (lf 15301640203) (lf 100615985488019) (lf 100615985488019)) (node (lf 3691421747) (lf 9150548930943806783542) (lf 3691421747) (lf 3691421747)) (node (lf 135804653084887) (lf 8191327230915257237530) (lf 135804653084887) (lf 135804653084887)) (lf 3162371)) (node (node (lf 6375612447) (lf 8634040080386325397528) (lf 6375612447) (lf 6375612447)) (node (lf 4228309023) (lf 9150666034429723279432) (lf 4228309023) (lf 4228309023)) (node (lf 6376087639) (lf 118759067680816) (lf 6376087639) (lf 6376087639)) (lf 3440941))) (node (node (node (lf 40133852274697) (lf 3375481) (lf 40133852274697) (lf 40133852274697)) (node (lf 125906229436549) (lf 1035953265466703900) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120437257) (lf 6493974566855176880140) (lf 44535120437257) (lf 44535120437257)) (lf 1071983720075411622)) (node (node (lf 14027202705) (lf 12080021515) (lf 14027202705) (lf 14027202705)) (node (lf 846771849111306380) (lf 8043645206227906461748) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040845519) (lf 118757188632596) (lf 16040845519) (lf 16040845519)) (lf 2023603)) (node (node (lf 48930482233365) (lf 1035945571099918422) (lf 48930482233365) (lf 48930482233365)) (node (lf 169328347742228) (lf 14362001466) (lf 169328347742228) (lf 169328347742228)) (node (lf 1777753) (lf 7969903254934091546656) (lf 1777753) (lf 1777753)) (lf 3211529)) (node (node (lf 14966841503) (lf 1035922479140667420) (lf 14966841503) (lf 14966841503)) (node (lf 106115691323553) (lf 131956428636256) (lf 106115691323553) (lf 106115691323553)) (node (lf 1004422578034032798) (lf 114361960628286) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3391803)))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 1204357) (lf 1204357)) (node (lf 864779649745617040) (lf 1008906378532012060) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 15235342531) (lf 9150639029324633423974) (lf 15235342531) (lf 15235342531)) (node (lf 1859683) (lf 130855843250256) (lf 1859683) (lf 1859683))) (node (node (lf 1663115) (lf 810731504870522904) (lf 1663115) (lf 1663115)) (node (lf 11879637129) (lf 864785690750566444) (lf 11879637129) (lf 11879637129)) (node (lf 972888033719779464) (lf 108861046964236) (lf 972888033719779464) (lf 972888033719779464)) (lf 7584211051)) (node (node (lf 15944596496403) (lf 900825483422728199) (lf 15944596496403) (lf 15944596496403)) (node (lf 12819226791) (lf 9150566944242804670516) (lf 12819226791) (lf 12819226791)) (node (lf 132505178546321) (lf 130851950936086) (lf 132505178546321) (lf 132505178546321)) (lf 16577781943)) (node (node (lf 972865490711117960) (lf 7084369463003828371480) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 135801968320663) (lf 128655746220096) (lf 135801968320663) (lf 135801968320663)) (node (lf 136903761928345) (lf 1359910) (lf 136903761928345) (lf 136903761928345)) (lf 3326231))) (node (node (node (lf 2483101701) (lf 3277151) (lf 2483101701) (lf 2483101701)) (node (lf 12013887651) (lf 1035933474257109020) (lf 12013887651) (lf 12013887651)) (node (lf 1630279) (lf 7969786148149640167432) (lf 1630279) (lf 1630279)) (node (lf 15772442787) (lf 111063828348996) (lf 15772442787) (lf 15772442787))) (node (node (lf 1695883) (lf 94567328481308) (lf 1695883) (lf 1695883)) (node (lf 129204227498147) (lf 125355869110316) (lf 129204227498147) (lf 129204227498147)) (node (lf 14027415693) (lf 87970862596116) (lf 14027415693) (lf 14027415693)) (lf 131407411994799)) (node (node (lf 30238650343447) (lf 14362001415) (lf 30238650343447) (lf 30238650343447)) (node (lf 132504104607919) (lf 8633941017687197483062) (lf 132504104607919) (lf 132504104607919)) (node (lf 48934106587207) (lf 7969786158045244817434) (lf 48934106587207) (lf 48934106587207)) (lf 210014640652382)) (node (node (lf 18143888236565) (lf 8265042148516679974936) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564735) (lf 131954818023496) (lf 1564735) (lf 1564735)) (node (lf 122060489244826) (lf 104465013653546) (lf 122060489244826) (lf 122060489244826)) (lf 3162407))) (node (node (node (lf 13221666949) (lf 3457387) (lf 13221666949) (lf 13221666949)) (node (lf 12148056227) (lf 981902372551442460) (lf 12148056227) (lf 12148056227)) (node (lf 8486430125394151096454) (lf 108860778528776) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61029808136231) (lf 118761215164496) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 3288604689) (lf 136348502523932) (lf 3288604689) (lf 3288604689)) (node (lf 103915728511147) (lf 8043600170231632674868) (lf 103915728511147) (lf 103915728511147)) (node (lf 6375989319) (lf 114359142055956) (lf 6375989319) (lf 6375989319)) (lf 140753663541424)) (node (node (lf 7895918115861830975622) (lf 15436177510) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3959873587) (lf 8855446061760190873654) (lf 3959873587) (lf 3959873587)) (node (lf 122609976631495) (lf 91270202834976) (lf 122609976631495) (lf 122609976631495)) (lf 3227907)) (node (node (lf 4228112407) (lf 8634085116382599184408) (lf 4228112407) (lf 4228112407)) (node (lf 105565935550638) (lf 126458199326806) (lf 105565935550638) (lf 105565935550638)) (node (lf 105784551419033653416149022) (lf 7969876242132420296752) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3211569))) (node (node (node (lf 9740205143287027277830) (lf 3473785) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 56628540203047) (lf 1080992560946429980) (lf 56628540203047) (lf 56628540203047)) (node (lf 99135164195684672269221896) (lf 90169349013516) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1925227)) (node (node (lf 1812111379) (lf 12214919222) (lf 1812111379) (lf 1812111379)) (node (lf 3288719399) (lf 8265042163909842763828) (lf 3288719399) (lf 3288719399)) (node (lf 62128917192777) (lf 7010456384819777716246) (lf 62128917192777) (lf 62128917192777)) (lf 135255098540210)) (node (node (lf 10330573011789929414664) (lf 1117021359777448042) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 103366241173652) (lf 15435874362) (lf 103366241173652) (lf 103366241173652)) (node (lf 66526426882121) (lf 93469494558756) (lf 66526426882121) (lf 66526426882121)) (lf 3178765)) (node (node (lf 35736342749213) (lf 98959939239964) (lf 35736342749213) (lf 35736342749213)) (node (lf 1153027620231151792) (lf 131956697071716) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 6510338081) (lf 130854635290686) (lf 6510338081) (lf 6510338081)) (lf 3244351)))) (node (node (node (node (lf 1335431) (lf 3342667) (lf 1335431) (lf 1335431)) (node (lf 8265006124671624741008) (lf 1116992771199516700) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1613893) (lf 5534689829625983565832) (lf 1613893) (lf 1613893)) (node (lf 6778806307) (lf 1818718) (lf 6778806307) (lf 6778806307))) (node (node (lf 9731940485) (lf 10201653272) (lf 9731940485) (lf 9731940485)) (node (lf 96768164659336) (lf 981879282807029804) (lf 96768164659336) (lf 96768164659336)) (node (lf 12175256455500754599946) (lf 118756651761676) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 7584210991)) (node (node (lf 29138736029701) (lf 12885426187) (lf 29138736029701) (lf 29138736029701)) (node (lf 62125695688749) (lf 981884780365168694) (lf 62125695688749) (lf 62125695688749)) (node (lf 6107619411) (lf 108861718052886) (lf 6107619411) (lf 6107619411)) (lf 25233924214)) (node (node (lf 50031738724379) (lf 8633895965198249279512) (lf 50031738724379) (lf 50031738724379)) (node (lf 1107986125593821334) (lf 8634040102376557953088) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1117012018962432152) (lf 114360350015526) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3162395))) (node (node (node (lf 4630618117) (lf 3375461) (lf 4630618117) (lf 4630618117)) (node (lf 29140078338083) (lf 13422362652) (lf 29140078338083) (lf 29140078338083)) (node (lf 98530627489893313900199942) (lf 114358336749576) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 195719848542276) (lf 122058944790596) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 1433759) (lf 100059182235655) (lf 1433759) (lf 1433759)) (node (lf 1053937981860438154) (lf 136350985551916) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 114362766885004) (lf 7969732111551181389844) (lf 114362766885004) (lf 114362766885004)) (lf 1080995317913600174)) (node (node (lf 84023517438318590189256710) (lf 14630838362) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132504104607917) (lf 119858981978166) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232641372183) (lf 1261594) (lf 52232641372183) (lf 52232641372183)) (lf 1720439936224313406)) (node (node (lf 1946378261) (lf 125354526933016) (lf 1946378261) (lf 1946378261)) (node (lf 35738356211743) (lf 8486466154184659615816) (lf 35738356211743) (lf 35738356211743)) (node (lf 794715) (lf 7969903260431649685546) (lf 794715) (lf 794715)) (lf 3309863))) (node (node (node (lf 188423) (lf 3408241) (lf 188423) (lf 188423)) (node (lf 12148121765) (lf 1035947767908483100) (lf 12148121765) (lf 12148121765)) (node (lf 1646665) (lf 118756383326216) (lf 1646665) (lf 1646665)) (node (lf 108203214782563297027211302) (lf 8781650096957661364312) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10805715085) (lf 963864884028997639) (lf 10805715085) (lf 10805715085)) (node (lf 103915460059277) (lf 900818886352912436) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027448519) (lf 130851816718356) (lf 14027448519) (lf 14027448519)) (lf 974947)) (node (node (lf 1253401) (lf 16107233392) (lf 1253401) (lf 1253401)) (node (lf 12148170899) (lf 981890277923356730) (lf 12148170899) (lf 12148170899)) (node (lf 122609976533143) (lf 108862389141536) (lf 122609976533143) (lf 122609976533143)) (lf 3318163)) (node (node (lf 10805829783) (lf 810742494416699420) (lf 10805829783) (lf 10805829783)) (node (lf 105015575691422) (lf 123159932829786) (lf 105015575691422) (lf 105015575691422)) (node (lf 123710025162959) (lf 7969903263730184568880) (lf 123710025162959) (lf 123710025162959)) (lf 3391797))) (node (node (node (lf 13490004101) (lf 3219847) (lf 13490004101) (lf 13490004101)) (node (lf 10847144912193109417990) (lf 7379508371979579588652) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 119310502125765) (lf 93467883945996) (lf 119310502125765) (lf 119310502125765)) (lf 1630363545428901930)) (node (node (lf 5570256915) (lf 1008906378532012043) (lf 5570256915) (lf 5570256915)) (node (lf 4228243499) (lf 123157382692916) (lf 4228243499) (lf 4228243499)) (node (lf 15101206735) (lf 7969714098252183502870) (lf 15101206735) (lf 15101206735)) (lf 8121147479)) (node (node (lf 119307280507029) (lf 83566776254488) (lf 119307280507029) (lf 119307280507029)) (node (lf 1499191) (lf 1008926169741606970) (lf 1499191) (lf 1499191)) (node (lf 53332287234073) (lf 1343524) (lf 53332287234073) (lf 53332287234073)) (lf 3162383)) (node (node (lf 53330676293661) (lf 963869282075574300) (lf 53330676293661) (lf 53330676293661)) (node (lf 1153027620096835744) (lf 136354877866086) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 123710025179345) (lf 118760409858116) (lf 123710025179345) (lf 123710025179345)) (lf 3408193)))) (node (node (node (node (lf 1597579) (lf 3342673) (lf 1597579) (lf 1597579)) (node (lf 2886000675) (lf 119852807700508) (lf 2886000675) (lf 2886000675)) (node (lf 13490495683) (lf 5903633718300100444168) (lf 13490495683) (lf 13490495683)) (node (lf 15504023779) (lf 108864402407486) (lf 15504023779) (lf 15504023779))) (node (node (lf 81605370723245044590002182) (lf 1008889888475185176) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1400875) (lf 105564659515436) (lf 1400875) (lf 1400875)) (node (lf 15772278987) (lf 82473304375316) (lf 15772278987) (lf 15772278987)) (lf 7449960527)) (node (node (lf 99516071190661) (lf 13422362631) (lf 99516071190661) (lf 99516071190661)) (node (lf 62125695672337) (lf 1053942375476838454) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698602707) (lf 8781623039076013375510) (lf 14698602707) (lf 14698602707)) (lf 17181909238)) (node (node (lf 85232590831888008332066826) (lf 963853888912834584) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 32439015923739) (lf 8634112159970596012096) (lf 32439015923739) (lf 32439015923739)) (node (lf 6376087579) (lf 7969786166841337839658) (lf 6376087579) (lf 6376087579)) (lf 3293467))) (node (node (node (lf 9463472261) (lf 3539301) (lf 9463472261) (lf 9463472261)) (node (lf 55528894341157) (lf 14362001436) (lf 55528894341157) (lf 55528894341157)) (node (lf 118211393167559) (lf 130851011411976) (lf 118211393167559) (lf 118211393167559)) (node (lf 125909316706469) (lf 114362497499206) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1187857) (lf 1105948) (lf 1187857) (lf 1187857)) (node (lf 26941055131685) (lf 8634112148975479734316) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 93468420816916) (lf 1695823) (lf 1695823)) (lf 62129856716849)) (node (node (lf 118207768879251) (lf 15033171979) (lf 118207768879251) (lf 118207768879251)) (node (lf 16174686353) (lf 128655075131446) (lf 16174686353) (lf 16174686353)) (node (lf 122610110882003) (lf 107762474844186) (lf 122610110882003) (lf 122610110882003)) (lf 17248952545)) (node (node (lf 1946329101) (lf 136349643374616) (lf 1946329101) (lf 1946329101)) (node (lf 4228341815) (lf 8634112164368642523208) (lf 4228341815) (lf 4228341815)) (node (lf 1826911) (lf 8781623050071129653290) (lf 1826911) (lf 1826911)) (lf 3244331))) (node (node (node (lf 1237127) (lf 3359091) (lf 1237127) (lf 1237127)) (node (lf 15369412773) (lf 1035951066443415580) (lf 15369412773) (lf 15369412773)) (node (lf 48933703852103) (lf 7969660049559096819724) (lf 48933703852103) (lf 48933703852103)) (lf 131407143297191)) (node (node (lf 11879456905) (lf 864790093830291508) (lf 11879456905) (lf 11879456905)) (node (lf 103915460010125) (lf 1035926877187293236) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972619) (lf 108861583835156) (lf 14966972619) (lf 14966972619)) (lf 679987)) (node (node (lf 18143619768329) (lf 16644104312) (lf 18143619768329) (lf 18143619768329)) (node (lf 29140480991253) (lf 1116998268757737530) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798002144061571222) (lf 1310752) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3514795)) (node (node (lf 12819095707) (lf 11543085084) (lf 12819095707) (lf 12819095707)) (node (lf 175926223028256) (lf 136354072559706) (lf 175926223028256) (lf 175926223028256)) (node (lf 1008928926708973774) (lf 118759067680816) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3359031))) (node (node (node (lf 7379382255801213173892) (lf 3408255) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12282355879) (lf 819749694074175532) (lf 12282355879) (lf 12282355879)) (node (lf 119310502125705) (lf 111060070252556) (lf 119310502125705) (lf 119310502125705)) (lf 131407411765419)) (node (node (lf 14161191059) (lf 109955995090951) (lf 14161191059) (lf 14161191059)) (node (lf 7449600047) (lf 131953475846196) (lf 7449600047) (lf 7449600047)) (node (lf 15101206729) (lf 7969759134248457289750) (lf 15101206729) (lf 15101206729)) (lf 974903)) (node (node (lf 88520954912905) (lf 1053925882802176024) (lf 88520954912905) (lf 88520954912905)) (node (lf 11437512784544503578646) (lf 7896107289032050409536) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136904298930391) (lf 7969885242734605287460) (lf 136904298930391) (lf 136904298930391)) (lf 3293455)) (node (node (lf 87046201075363972919787536) (lf 1035926877187244060) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5033746499) (lf 9150566962934502342742) (lf 5033746499) (lf 5033746499)) (node (lf 123710025113761) (lf 114362497499206) (lf 123710025113761) (lf 123710025113761)) (lf 3547567))))))
set_option maxRecDepth 524288 in
private def p29438 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbec02c81cb1e0a3c241fac7b310ca1fba1f6c3f50e4e0fb240bc7f3102d1e5e43a8796910b3c241518eaa8f6f002444287b6826b03b40ac81349f33075c05e4f4d827a042a3bec40308590aae7a682aa89070114241427380b209ca04fc77d013d3dce02c8f729f2f162c3064f9581ce135c05e4f9389b202f2740ce8101293e4650283b914313e3e19580bc9f1b0cb405e478390a61e0a7c5c5fb0ac11e863d087649f13194443088429f0f022404784b89f0b0bd47844339867202f23e9c09f0fa604da7c1c38907ad12ae04784aa9f0320642784f7f8a0a1b527bec02b01291dde04f877710ea1d940364f2380aa057c09b44f38be213ca40dc76910353c5e3bb809e9e173c2c139486190f221843704f05873a0f22037c05500dd001e0af80c905de001a3b6c0551e09001e02a876d10621edc138800700063c5a3b6c0550eda1e347914749813e1d240ff4f7381e60724042839d06f206747b98f2d8f121e6a3a8c009013e1d443a547c390621f0a401c1e307251e7e0e580830f3d1fc643288028f3f0f240ce87f110621e7a740cf2d013d1de63bc809e89e7027c2798e810eed3dee18386cc9ef33d9c1f04f7780aa0304048806b1eeb1da43b94f7381e604d2153c39d054d3dc60ef8f6f860a0f4a7b6c085054d3dae1d983dc9e6f21fc3f3c8790fcd1f0642987c085b7022406c82db1e6d3da6105860c9ecf20d43fc4f6595fa3b664dd811514912216418875490d71bcc38b483590da21aa3bfc77f013d209e413883511093aa61a483628f771eec75483228fcb0f7476c87e49ec70a2c1c94f619dca0d827afc5050da53d7637e85c50e653d6e1a483609eb3077c1eb4f578c2239ca7aac34f077e0e8a781c0d71e0521ee43e887b1dd93d4e1a483a30fca21f443387169ea3136c05e4f2b81aa3caa7a7c2a91e9b027c3a887bc9e9721943d94f498f4a1da643287689e8f015c04f87d302753d1643e87e49e87039430182169e83101425e4f3f81020b1404a4f3d81720f5a79dcee50e2d0c963de8f1f06493a8e0208ea29dcf3b9c38b477190ee1dc23e6c7cd06493ce673588369e271b8478988369e6f012404e4f25810a016410f8f2505523cd63d88f3390ee1ef2798c0591e493cbe04f80931e5b1ddc43a876e9e57022401f809c94cf279c4ff823f14cd2b063478ac08ef71dec04f480b90ca202a794c7b71062203a793c4df0bcd3c9610f82729e4701a400081349e43024419187711e3f21dc3e74f1d811e135405e478990ca1e223e9c78910ca1dea3abc7570fa53c0e0448f028f0b21d43c245c180ae1702782c069013e3c143b24f1b90a61e72755ceab06453c660e48134900f0c3c1cb47af90ea1eba3ccc8770f311e8643a88068ea321dc3bc474d83b20c141f383d28e933c143d041a9811606a22e0c0f3013e1ddc3bc877b0e921d343a887a10f321e240fe819f0b8204da3dac0f902991e2e3c588530f693c5e09a80691e2b1e1443a87649e2721f442f4f11836222ba74ec08f1d393c3e3ab87b69e1b21fc425c87910953c2e3db809f0eae1dfa0d6c08b03593c2610f8270835b04040d64f0786461f3604f87cd1e0b21d43bb4f03808e0272780c0a51dff029c1eb485b91061b0c3aec75d10b53bf62df860a9df71bcc3b187309df313ac25a4ef784be3aba736c4e30bcd1f8e3798e6c87a3138c30243cf87a202dc1e747618ec21f8a768ced10fc908ae115822d0ddd3bd676b87638ec621ea779c07903193bc60a283969ddf1bd438a4eed8de61cca764cec90fc93bae1a48ee98e323b9e1b18ee590d21f5e43c87d68eb721ac3ad87f907b91d8e3b188670e313b8e38084330a713b861a9836e9dbf1ce438f4edd8e721c7276dc6f30e313b663b187f49daf1bfc3994ed587be0dfc3fa87df90fa1f7a3ecc7d907be1d6c3fc4ed390f63b4643e87d49d9f0d1c1b14ecd80fa1242765c13106fd218e43186e08f2b1424369475f8ebe1e52764c87d10cd3b1e3ad87e106fd208e43e88229d8b21b43ec432f86820cbc05e4ec38042008c3184ec1826214ea75fc30b05653af619081f907c1200618482b48e8f1074004880110ea1d1a75dc4a509693ae639786c11d6f21ec43e88549d6b1bfc1dc837c9d67088c16982b29d63023c26e840b09553abe1d3836c9d5b1cec3924eab8f5e3aa643a87cc9d4f0ea43944ea5815202e41084ea380ba03740bf807e9d43214c3c54227815e02d40134225844a089c377455d8e1a157403184dd089d3a7e03184dd08993a7626f84aa9d371c242ef4e9981ba075c0bc820e9d2f1b3436a83071d2b139c05e4e9381fe14a2748c6e30dd2157a747c73d0e493a3638387229d1703740eb817904213a2606e805d030a121403f421981f2048a109c219014a084a743c5890e493a1626c85129d0702dc10a4e8190ea206273fc3070d71158e2b186e50ab939f62fe87289cf7097c32445e189ae018c23a8403089d177e2f080b90bbd39de26b8e769cf3076c2ff84d90bc5120e02e80e1090601fa73bc47d0a25099e29085230dda0db41338255004d39d611482b29ce71c5c31c8e7190d220e643c88389cdf1bb43728283072d13ee27d850d017939b638b873110ce39ae43e887a9cd31bdc2b987189ccf2f9c2b58bd29ccb1be438c4e63863a1b12730c34f07620e8272fc22906120a2272ec31d058d) (ReplayFast.packedGroup 6 0x76c05e507f999e119c664507d89ca114a166c301059a41ee11182b2873f0e7c4305079808601fa83bc87b10cd41d672c8d990c9e3902839c68f063a3782838c63d20df39c438b506d8a42155420786eea0d710ec013438380be0e0a31dc6130c7541a63748668a0cf3fa433a50658d86418e3ae886ea0c33fc473250518e12414240bc81700110e0e031856286f70dec36c8382a0bf197c14450518afe4142048cf750121417601d8118a0b7023418580bca0b31d2c3b350578ece1dc442347d380ae1f4a82ac2c1043e3db2829c051004d414639d871c830b03740c2807ea09f18a438786ee8f7b0bb419187bd1ed941360ee810102a915162a2904b89c6114a819c4dd2065412676287f89b630a8c3478db09deb0efc77a5047860a0f5a822c4e71cfd410e42d8730a083184431c503f8ca61fcc41b503d86620fda81dc25706d940e639e8728a06f147c2d7412b81f60692092c12b001e049281ac68f0e6140ce205844ea06318dc41d884ca05f1ce4394502d8dba18ea815c7dd06c140a63758646a04f12947eb502590d221aa80ac6f30c4212942d690150d01408e0a290218e22159280fc711072940763a0833d0d9d406e1d3825f06e940663a18604a02f1cfc39450158d1616fc3975013868e0ee41bf5011874e1ca2807c35306e140361d3836ea01712942d950098fd23b1475450078e2205141ca50058d1e19da801c0990971400631086809fff12942d64ffd8c4a009a7fdc7270d993fe603e84929fef1d0419e83f69feb0c2c1e94ff38e821ca219cc6250c46009a194c32906713fc67b383de9fdf18843214fed86920e927f5c087010a3d027f4c83510993f9e19883ee9eb320d438c4f418c2619e269ec30b1eb1344e04480d7017933ce7a084aa99df33bc0e48d1299df33cc67781d11a7933ce0e781cb03a633ca689c1cd0396344a3d0c7a100d93e4e0ed80e51f253f9631386809fc7040478f45db8bb6147c2d64fe183ba04040d24fdf8c4e1ada7eec58b0c0d1e8e04887a303f93f6e08381a49fb33a3c75682149faf147c2e885ac9fab07540d24109834a06a408485ac9fa7079c2f24fa78d723e9c35b4f9f8c5e3e7a7e8c30506853f3e0ec820e9f9b103c20686ee8557021417b839d05553f2e3d6875487d70fac1f487289f93135c227413586f204d27e3c0f902ea048a7e2c6e30e3d3f0e1a9836c9f8307940a6478d8c42190209ac059026a1e347dfcf0f1f093ef61988f2a9f33017c7cc4875805621d27ddc0c1005601a20cec39d0396067274ac1e71d291ea610e82a90f5209227dcc123025603f41b64fb78d721adc31386869f6b0fe421b4fb38d4a02f27d8c0f902a93e860f1805f1f413ebe0fe80930f471dc43d14fad880e10b27d5c4e71e453a561898e949f5318843434fa78c4e19a240dc81b09e13d267a481fc9f4b138c226487590ea01a27d1c34907413e7626b844c9f2b0d843eb87f707b93df605380a507a53cb609b8f2d033d3dde08c8f538f061d4a792c40308a93c8e18986b89e430ff431b4f1989fe3e7278bc5010da90c96176832505513c5618983d29e170084081836f04d13a063b4806890cb0b04176808510ca000c3dd48858ffa0f7a203c409080e1bba43ec0691e2a3c6243cc7df0fa91ea63d487be87330e640a74877809a049a43ac7670ee2024a1ccc71107250e461c886e7073121b602c88848b8307342e047bb85da1eea432c0811e41218e0408e8090bf0164785485d8df23d4a2aec55d0abd0a9e04282a690a702047bb4135838a04d2427c0631f2921260e28f22800f0714003484781023df2422c2f51e4901b602a806c80d30154034406b80aa01aa0cec083033909c602c8270812b020404a42a9810a0aa20cfc083033d068604181a0812302040484499810e126221bc05b086d10e602d843884eb016413a427980b209e213bc05904ed04ee02b813a826f015c09b413980ae04e224bc087092d024e0408092908321b4431483d90da2112412c86d10491f8643687e08f2721b43c9483b90da20ea3e2c8790f891d3e432874e8f5321943d4481390ea3c5a3ffc87510251ff63ff87fc8fdb1ffc3f647dd8ffe1f723e5c7ff0f9520ce42e884e90632174423481190ba2042417c85d10791b8643e86e0905721f442447f390fa21023acc7f30eb120a63f98832903f1fcc40f48058fe620123d6c8310f591476429851c9043214c41747a790a61e9a3a5c8770e951b8642f86e08b7b20a42de4759905616f228ec8210a3900263ac80088eab1d5400447538ea600223a7c74f00111d2e3a580089f0b01647c24f1981e6015c78c4801811a200275fc08d1d7d3ace0468eb29cef038473b428980c20a2215dc08d05750ace04682b2856b023415a42b7811a0ada73ac08d1ce90ae604682b8889f018c227414d80be05320a9c05f02a5055602f815480ff017403f409d811202720a8c05f02a1053e02f814e834f022c0d341a5811606920d5c08b03551146031845088a7018c229444d80c6113274fc40b1d3d3a260228e889cbf018472f4fa186263d423ddc7bb05511ed60eb805f02e61ed27cfc62d004d1f2642e87c89f3b1cfc36a4f9b8e863a9a78fc05f03ae05e40a64f0987560b82782c7090e391ef678f87bc9d57180c10947ef83b617ec108445580c611523e0c51f0b651e763e0879c8f67)) (q (ReplayFast.packedGroup 6 0x3902406c1b110e9202e38a877b8dc2219a002c80d10163a843bd8005026d1dae2f4876b1a2d44de30f86429bff1ba437185608cd71f5c1b346678cd61b8c333476b99aa1dac89681811bfd44b603191119c26118c7024dff88ae224c2cc476b88ae224c02f876b02ae15dc2cc8d0902be356a3b5c89300be01743b5818d115615d4709476b8ed6115c44985909beb37e422e8e049be337fc22e8df48ed744543b58e0d08ae02d4051851308ba018402e8019001637e4216912d1b1e0a6c36591111c3521262598c848ed714ac031805f1bfe34146ab80c9226234c407988491d421dac034802b006231f42598df0a26302c4095511580c64454702512d8e1a4432892c6f30e5d447e2528680a213086c884511588c2345a888c64f129542d61d98eeca1270ffc24b4e438392424a6f5c7d706c133e63088636923742d438d42178162028c0ab82171fbd227e3ec8ea8912744c4892891b112633e42c189210162028c0ab8217113e345e02e8c3c99f333e44498931026202c489880a302ae085c00a800b1a2e23ba67cc0b12262028c4498157042e445405a80b100be179467c4d17a25a049c7ef489f80c6017c23091111a2d224e48d88931c86449405a80b1223e1ce42f28587113d224e8989125016a02cc058911d07aa224c89b8911112a0ee42c385e51bd5224e058913101660f5489280b50b06163c44985e511220ee46f551379122163c476513587520cdc1fb4fdf80be01747ef513388c2119c6f851318e7a1c7c8948e16a25f1c2c8604e4380c601748978e42a23f246c02e871f2252447c897c46118b5227e44f84ef115144b6385910e9f2b0d1c7ca512ba0564102891c0b50162018c02f85e52246178a894c0b501621c242f2491b923644968928e16a24f1bec75cc6931d71449605a80b100c6017c2f285e30e12448e28f85609cb7396c02f805d224330e40b08c209fbf328c7ef8c1b00be0174861c15918413f7e02f8ca31cb701746134d9b802a002c0914ca3994632ac0ad8cf49ab3056c68349678162028c108491b92ce246c0ab85930e12055c05a80b101461c7c8608739042e144c6ac49679b36246c05880b50b061794890806300c2017488e8fdf12ce394472d86cb0535259e05880b50bca017c4b34d9b923602c405a85830bca017c6cd911d1fbe259e47d90c312cd44860308d8c9b3702d4059806300c2192c35c8d9b1cb7390c3278e5a9237225c88e88ef1fbe447405880b50b0e17942c780b3223e44841ea8deb1236448c2198930a2470ee4488491b8772246a7efc0b50166018c03087070e3e19a433587391fbd448605880b50b0e179488f90c10e0e24c48908433129544862c78920a23f018c701511d816602c4030805f07221c2c86083d2a2370ee476b911987ba445e3fe88869947057c0b28ca2a1d343a444b5115912e24f40fd8914a227018c02f805d1a0a30cc888c15f1aad214e018845d10a540a6131902906d9443e030805f06a60e5a6acc05f00ba341c61b815f1ab1443603180612217187c334510985de217a76ac1c903963b52883c6e90dda08ca882c03f01aa01fa3f8c4c1092e10743f88814a207089c227510189ca113a7c1c30f1f0543fe05480a70d7543f62d381a082770724079813aa1f7035c04e50f98a4243de20986ee82e705cc0a745db893a176a796c1c901e606bc0ac8f2ca1eb3fc438d50f3832212542d8482b90561f52878c20d0a0e182a877c4950ce543b657c8a45022a26da875c73f0a0a1832874c8bf022a2392873c869107218da872c7110ddd438e385872086cb1b741b250e18c2618da86fc51f0b5a40cc2b250dd894a12ea86dc61f0c814366388855aa0631a3c30990310ce510a634686190ce510862108429004d435e03e818aa1ab0ee41ef50d387de434618a86c29bf737ec61f845d1c0d20ee41d8858a19f1c1c86050cd8c2618e4815d02b107d25ae4b588d4a18f0224046826305cd25ae044808d0662095c171495584ae0dd246ac8d5121124e603e829c91e736a464282c11b912356479893911aa0efc4b582a312a9368e047808d0dc61a1a4b5c0ad015602341eb8da2927325044b590570b6e24e24b5c935218e16fc4b590cb811e022c2d850c791e614ac05780ad01560f5c2f290c6a1931c1c38f50c7877e37aa4b5c5c70b8a25aa862c3ff0ea1430e0988d0aa1831cf438f50bf84160fda4aad0b312a942f67358730a167023c0468fa90112007c00690b2a1770cf436a50b98d161cc285bc25f0c8531766558ca50362317285ac8690fae3aa2859c4bb097213fc21650b187520224046833705c942be1a3811506c542b605780ab011e022c82b85e50b6135f61df87e29917322c1618d7ca15721a43eb8f5aa153023c0448505097123a630986389137230c44d811511d1429e3828ecaa14b0eac85247eb90661faa852c25705cd428e37c90a2991333640da8c889d8f3b1c44050a386fe1c643b08872a1430a441fb509f8a2612e282bc08f01161f02035c02b20ae01aa84ecd331b4e0e746f4509b8df20d3c1d88ed4a07b0ea481e4c6b836a31aa84cccd11a6606d46405097845e08c43775095810a0bb43bf4439899a0ffc3278438a12703cc3e95091a06e12aa847c2fb03a61dea846c11f06e9422e2a9840d08a942260ef81a4a10f1bec398508583b202f2841c0e32103) (ReplayFast.packedGroup 6 0x482638881450abd481e19e8800a40b141430552038a0a1812900c5050d993e3619f8f8ca3ff1c34221855aa3fb1c2c38f51fb85060e4a76ec5891db947e637a8716a3ef0c5436851f5841618228f9c23f23e30d1c1b050f7882243da8f7c235226d47b630c86990ce547ae7868672a3d31a2c80e51e78dca16ba8f2c3370da947761a391dca3c7134c3e651e1862a0b828efc2830cd11f661dc87d88827104c31851dd846a0d8226ac4d509c21b4a8edc70d0cc5476634c9086a3af12240228490a3ab138435d4885910a221a8e9c25b05c147461dc8b369ec30d1c7b051cf9d520d8c1a38b1aa39b1c34336517b875245ea8e5c4ab09aa12f24bfc1f712fd47260f991be9eb31fa43798f58a38f0ea481c51c583ee470e1d89060a38307dc8dfc3b920c146f60ef83d28a07140c05e51bb8e761ca28dcc521004d3de67bc8718a36f1cfc30251b5866a0ba28d9c6ff07721cc28d8c743233146be386855a8ef7186437a877aa35b13ac30551ab876621ac7648fa29dcb3aa4772886aa353138418682bb004a12aa8a8c6f522a210a28d3d191234b20d444051a38b02156a8d0ced30e61467e21290daa33b1a4c77d519b81ca144a3ecc7d91d9d466627f8604a32f1bcc8ac884ca32b43e425551939096215c36051918df61a4c397518fa31e2fe266bccd70d7e333a8c7c69317e52f0634786991781463610083f0981b1a3c34c8c0ca3171a3c34c8bf496231a3c58851898ad615d45d151879d261bba8c2c5230ddd460e2918149204146067b38716a2ff1cfc3054fb19f620632768cfed1da23d6a83bd0770e3145f62198650a2f70cc41744d5d9aba2f128bcc68f1df545de802868f22eb20cc441873084cb10ac132864699a7331c66b872d19a520d641a886aa2e7082c2cb51718d26421a8b7c1d5017945b619b88009fd33fa4777516b84b619228b4c6f31ce5459e12d8642a2cb0c34368516380022482114c22906120aea8b0c0fb0251457e2b589b0852f11e414b513d83aa0852199c33305d143f61df8f551e6e1cc2588c6991621423e3498d7c9deb1bfc77a47a381861e8a155c1cb05553c2e07c8f0a8f7702143dd476b8df61daa3f8c3fb0fe13cfe02c908e90cb03144324035806a3cfa798c059227938b67988e2c818f073487e4093818e024a153c2f7054d0b4606c82d0a26b1d0489a417383ae05ca7c1c1e31f05417e188905ea2bb0ee476b48478182211a743c73b1d0d431e1d590c69ceb0c2473a515b810602147f642c9847e0b228acc8350e2d455e1d791558b7e37c28a9c5850ac545467f48718a29f1bac334514d8dda0e5a7d8c1531f62063a8a5c04d025132267058e1b0ce236a2635cc891a75005e00b8c6b1a4545264d985b912f9451e388870f08a13576349868f177d21d643a8d5c80d300ac0344e6d8a9e39b28a2c21b05f609c27e3c0411f8d44ee0f0812a898f031c26388629b8b18ac01347638de61d8a6e1cdc31b8a439e2018f9c90031d04369409184522002034c0c1012201a2814c3ab2051425631684a30d011ace11082888d631ac405d86b2a07f1a4c39888810fc220f41be86dd0ca537d630890410d2640fa168c2d11ab3012c04e4d178ada15cc5f44c6584223e6c107496780261132424c6f50c22439c38b47ff927a15ac498477b8ef61c5a3e9c5af09551d8e3b1872e8ecf1ec413846018f6209ca24cc1c5019e1f4a04ac6010e51014e7b687c32129005e0dc81af18c90006000805d002e014c04a815b02ba30e204ac0532276017c02e8c2108c63422029c001021a005c7ef815700ba44ec02f8053184211846ac860312cd014e00b800102b6345a00bc05d187a44ec0318461002e03046fa88491c19005e000802d00d244ec2308001005a02cc031806100be014c00b87650ece1ffc3b88df51b1e343470680ed095a12cc7058c8509920ffc24c8095227a19bc15e82b51b51450e2cf819ea2830c741f04e5b838a032472d4e819d021e9289ec085043e1d2a898c711073500060008d16a22b11646244f49a0c61b02003c379000d396e0af8f4900d1000600080631be937f62e788290f1d36c610d82709a630ecc6d84937854639823b5c6930ca1001634983b9210d00063b58063222a12b40008ccb2262018c6fe85bf1a6216c42d389368003345c3b584cf222a115c25984ad1cb602d4051806100be014c66a8e0b1a1a363c642808703a214dc06091410a2600146e4913d000100160308d8f00be34342568e0b00a61b2c70d8d9b05fa10e40ab8004a283366c2c08930a27f306c6658461199d445688a8e0ca25b1bb43738564a2231bdc38c400181960bbc40987d30eca00040344e5b80c6444468b48759cb621d2716ce2d08d23902798c45d08c638d272dc46308c2393a406c21f10bd1dae406912d0ed5316e17a8f3090fb00ac43e476b901a018c02e876b189e017462b805d18b537c683b886a9abb30cc61c8c5b88be30da3b5c76b101a316c02f805d0bfe063472d88969a6b313c22d8c4899071be479d8ece98b7017462d480d9a2e1dac406845d08ce105c0318c830bee380a641c0631be120363b58cd5101a17dc706806308c23812406c80d1b3606046ae480d80c6380c89e84611ca238dc06484b3226234d44068c82a27b0054005815702451dae3b5893ca277018c70251398fae3b3a43ace3f08d6))) (q (q (ReplayFast.packedGroup 6 0x4d5e3878f730ddd4d1e9a39356a6cb0ecc58949af88064d624d6c9ad135d4d8e2ba8b60a6c32e4c1d98b74a6bf0e5c6d3c1050ddd35d66e38d75057e369a9aec71123094d6e34386a705654d661aa8357004d3dce1ac8f72a66f018405993369ee70d6c0134d91935615e45d34d399a7236ac6c88def1ee6343a9abcb5f077e2cc29aac39726aa0e4a5ffc5c517fd15de4df857717d14d5618581e307a54cbe9978b92a6a71c44291835b0ddd3b8e28b85c71dc54d463888ef0a69f05141c84069987201a4640534d8dda0e4a811c59920461642945d28b17252c8e8d98b230e61272e6f48dc707b6356a4e1c3b3074127064e089cb0b8e270a9a5c5270b654d265aa83bf164d4d1e1dc8b2387662c8a9a2c14b20414d0e1d983a11e6e1cd29a0c3b316294cfe07e80ff0ddd2d1e3798b46a67b18848b3533ba15621aa99cc3b322e14cde02f80b107a60e4299ad1a522494cce1dc8efaa66315cc4de532f970a15cc4d24cf399e612e2947c3b9251d4cb61dc87e2a65726242bd8aeaa6532a942bd8980a64f2eb42bd89baa64b15ec4d85323955215cc4c0532197a215cc4dd531f955215bc552531d975a15bc5e8531b96fa15bc5c25319979215bc5d253178e1a199298acbd1137615c45d6531397aa26fc2b88bb09f8315847e0855a96ff2dfc59281311345496611f9258a61f0a7c987531186860a4a987c4950cf14c3613d8396a617100c22853098c2619ca983c29b20f20a52760c5c71d814c1628586d0a5a315f49685303a5b60db2980c3b907b9419634790651db53b0628b8ec086371d2c18d8778a2fb1a348be4edd8e163b7297fc4ff25fb01f42c58492a5f71bf4413872e8f971f2c16552f9863a44625a3c6fd0dfe2d1a679c4df19e54bde88b8730a5eb0ee4979c88523654bc638392ef8e76162438e52ed8152179a975c73b0b1a1c827cbc4ff1f2d4ba627f8490a5cf141c27b80bca5cb15ac5e6479f81de1e7a971c70d0dde37163148dc4a54f18ac95352e180fa0a62928d251004d209e413853aa5bf469493c50778de641da96ec2f101a63c1a85dc5012175486e3a0921aa05715ac554463ba05618ea96dc24f04ba009a96cc70f050618a421e8668a5af39cc96ac2351d5d4b4e189830f0ccd21061a386ff10814b462218488a59f112c33652cd8a42413a960d2c11cb94b2e06987bc80a70bb4029480b8df2202a24bc4cd092d42f619f850f0da139c638a8e7111d1215685e8854a593027c41085cea58f1a3c8ba52bf847e4afa962cf3911d13c369618f0d0e69160e2c187229383170c2e289c0a2eb45d4961c6130ce94b0647487cb8f9620fa866c347047e433295dd2bb07b91e4682483628a071f5c3c844f589ea140a95fc347225515b62af856109c6178a2b4c569174615b44d552838dee4a0a95ec0a90bc915de2bb8bb0a5771d743fd4ef9882e3be295cc10502a14ade12f8644a56b1484377526f8d1e49ca8cbd26f232d4ace24a8417096915a62b4857713614ac638f87250e12164a957c68f23652ede37d8bb6a55b0c7436152ab8d1e1bfc39752a98d1e0c7493952a784fa19a2952c21d0e9e1efc7b652a38c3e1912950c70f088619a294fcf1b0ea544c60a29130a53b1a3c360529b84c2192294cc31d0eb54a5e2118646a0cf419c38b5295884a1902949c6ff0e614a462db8ba4a07f1bfc81f528f8d1e1f8a946c3470df20df2945cb890aea2df2943c4df0bc9427e044808f014202bc84f52838c321a349145189a50e462494145f19c9e35a42f88e54a513345c5ea528797962fa42b78ba6a50b1134333528397aa15a45d852818c321a3433a46638cd2198c14086b6960717142e18b02a4ff1a3c3b149ad8af215ac2ba89ac935f26bc2b9857b176926be4d7856f13852ca637c86f71651472e8e584baa4fb0984322527b8de63ba293cc68f22493d267a48eda9d731bcc75c52778e1e0a0c30f8664a3f71c3c8fd5119a2321cc293ac5c7224949ce832886aa4e31a4c360526f90d6219c735859d245949b6334866509ca1132935c28d0ccd49a62c38e8ca4c7498c5f252678d161b0a932cf2b0919498e2dd8a48a4c313ac244525f822a0d9a92ec23f24b71bcc92cc86b1ce621a436e8deaa4af05342b25255951a42bc4c25253822a07cc3ec52518e1e18ac377524f808e036404e4c018b8e170c600524d80fe0a72925d24b13f616e4583524b8b6e16ec4fc5249a48618e2923cf2b09794916426883d0ca1490e7388714a32f465c8f652418c4a0944321523f819e44222f5c3b9247e17cc2f583df222e3b5a91fc3b91cca46fc43385ef1cd63b5a91ec5b9149148ee2dc8af4a4730cf414a52378d3247b47869086a1771d0485d5235966e16dc59c5233955616dc5564bd797ae16dc2dc8a4297af2f5c2dd8a408eb71d6c38b52318d160c543694f9587723e52837d06f21c148be5ef85b717d13fa67f491eca45b1a6437d872e90170d1c40551d59ef64752914c4330ade48a438c522b8fe6219a914c86f244f20c432852258c221bd47395223868e1c0c3705221867e1b5290fc6190d3245f290ec5bb17d13ff6324864308563ff290dc33d07dd48662dd8af69ef73dec36a52178e1e0e5a90ac5871e09484e28f90d8a3bf1c3c8ef5211816e083a34fc6a10d3e483e07684989ec33d84732520d867e02f2905c73923f9) (ReplayFast.packedGroup 6 0x11c1be802704d6102c33653f5919623241df83c10786283c9fa869314be4fde1418294a7eb219c735886f0eba1b0489293d90d854fc63479384a7db08d412b93fc9b87074c1e293d8907f0cf43a08a650de611bc4338e6b0d9e1a2c39883af1b4a279492c883f13f5369619e874107520fba237d3ed13ca11bc9f890c10dce1b8c757864313f6297411f8d7698e7279411f82c5057e27ec1d38eaf06ea0fbc1fb83551e063afc639483f874e0fba39bce8f090e0a72299c33d0e8244dc36a86cf0c86136c31086bb06220a52237d3ed27f220fc53193f1067a1d0452f823513ca482c8608e8f0daa1b3c50786e30e12159c275868b14a214cc52e825f0c8227ec20b8481096617841a38a3b06c210cc3ed8dc318fa2044160846f1b4a019472f829a8a671bec30893f7074e28844fd8349077e3d6c3ea8e6b0fbe1b8439b853306fd20fe9fc8a5f046a1a4c4358a650e7a4fd452e90411e7220fc41c83af0fba215c361831507de0e9c9feca2127f73d6c4fd53f5846a097c4fd912f27ea283c43f9171077e28829fcd0cf27e14fd63eb8f5b14414fb61d4833127ea29749f6823527e24fde466893d219e1cf452f83ef07ee0ebc0ec8f3914c61b543678313278d3ce68b88f3920814fb619883a927d94fd619883a904b64fb617093ed27e321ac53253eda19e44bc9f4ce5f052908f611e8f5aa7b3034c2628f06a70b184c417883327b218e21f9c68f270a0fcc18a9272a327464c339405180a231e243cc6ff10f14bae3278e049d8f1bfc7638ed6a3cf0fac107511183aa069400a8d129dd70fec01e87528eef01543bb4309811a0c2405e443789920ffc21b42b781de070c0cf4231856e0acc11886809c0718843414d8da3ce1fda685c6f71dd502d649893ed25d6159c49e911110ce39ac05a80b10bca342c2b3893d016a02c42f2911110ce39ac031806100be17147ae87631c0636341d7868b27d20e4433388fa9a1701842e28d0b1eb94fb6498893d12be171444952eb816a02c42f2893d1262171444992eb1c2121f6060887c9a17342c6c653e79da63aa2894d15d120b445c9b648c784de194a3ffc7ff127a16ec2db88c68fff44a49f387ff1209479e3f393ee920b479c0c893ed11ca44a437893f527e20ebc399887f0fce4fbc48253f591de41dc9f9c3bf1209479e05a93e7016217948f353f180c2017c1c848bf8b7622fa9f7c34907454fb69f389310b8a24f29f4c64f0ec5342e02f83791a1544a64af93e7112644a44b286e527d216ba4b2c93d0b8a170c4b253eb8b8a24929f4c0b1002a06929f3d3e727d2017c02e80150016225c094818aa7d324f49f493e700be017400a800b02ae15e409393bca7d31c244af53e78e12257c472871111de1bc42b3871910d21f5c0008ecf21d2161449053e5846a41029f1c6c320c7418c38b53e18c424a529efc06100be1bac3718396a7bb0d2437040d1819a03440b85059a0b201b29edc34f07620df29ecd2c3046a0a7c17053d78e820cdc367510f8e1e443a9eac31507dd4bae29587ff12bd46a60f383d6a28b425c15d47b784361edc8a2518d8e7a46326fac6fb1be93ca60ac93d49dab0e9c7fb4eb38cfe46a201ac0c5006905ce07c817290db1c2c97545c183863b52152c2a510d910e604185c084ef193c21c8f2904ed0b4e1698eb3270209a41869000a7ab07149bc4e438106390a9e9c62908994f46020807ea0770eac81d53cf8c82490421053cd8d161b029e5c3ab0e514f260aa835706dd4f1e0728f509fe33fc438b53c586924f0e08a8ee8a7830c1c84147918f224db285bc61f216d49f603e81450b0a062a886c35b06b21c3c886861f25b2108493e8f72a77f2eb42ba8be4a77b334461c815b1a114eee05b80b90d6d4ee6044808f09754ede045808f0b654ed62cc93b3a312384a9d8ce2d18ad4ebe8198fc909694eb60a48dfea5234a445d353ab829215849b7855ea7531c3c14193a782920e5a9d2c13d072d4e8e0a292090dda407a9d0c32d0d561b429cfc6e50dce042a9aecf7326b94e76215929aa7371e6c3c4813aa7331c3c141926ca72f1894128827b06b208ca9cac6eb0dc60e529c9c27b04654e462df8608931b0ecc4c6537383ce0f4a603c70f0cd130069b98b4284a71894129864297ff30045ff8c06a56b1c4495a537f86a6413a8d0c3b323423d6a163c2a3058d46162e89036a18735dc64282c31b51328e6518c272186306a415c82b0ce91b6636c87329adb1c348c24c79811e4dfa63ac7270d9d31b66368d9f18f20b0c6b84c6d98da0afc1628c7498db31b41608d6ca71f0ee41d98a7ea71b0ecc1d1538b89b2179298bc301056d439628f90e4a50b4c5c9425023a04643629c4c301060e1a0a9c3c30105654e161d787e2a70707740a7409380a2190201bc03701254e0611182b8829b0774080814ca6ff10140135363a6c62daa9bed37106263cf29bdc0bb0565308e6118cad183a057c650537981da04da611cc291846059467b4c2982b2056c614537786160aea9bac3970726078c0a75373967215d459952ed814a4bb23cfc2f70f3d4a1e94385b28f3f0e743cf537186261aea9b7c4e3089d404e37f9012a6db0ecc1ef536b8c424004343822326b54da61a990e487330e641c853679f924404368449981e6126243cd1f110f2404a907c087099a483a43dc3b310f5)) (q (ReplayFast.packedGroup 6 0x1c942c688951b36447465188ed07d2446c48849278a0a224a492c7390e3e16fc44990510dca3ffc00089250b8e249a449c965112616fc49e806300be00049f585c30aca147c4934965912616fc37287091ffe2592a4bc33d0539429605680a10532525c14d494185060a6a49ac9350ad62502764ce651d92398262fc089011a429200bc01718bd230e46185bb21522502a4dc00d003a526aa4fc0d327f9445e88b915ca93b022404682e4a9370cd413454998112023439382e6a92f095c1a14cb385860b046595495866a1b3aa49c3a911a952467db8684a91f35540af8d029a43056c6634ca98e4e1c7a3c8c3490f21319e0f98ca918ce06d4690548d812a1b52862c4c9218906560c981950ea1522e84f84252771453e373914ea9131d048085487815a02ac1e954858a0210b2a41d0bb1d455206047808d0d0d51fe0d881fc9fcf0ea47f3547d8bee3a12a3dc08f011213fc25c5479a1523edaa3bc5010e4e109425e864905b63c5aa3ad0331f9212e2a39c283066a0a52a38ca1d0b762daaa00c0230a4a28ce2d994010b5928be5199171145d51be5c485bb1451490e92190e0a8db16ec522546b96d216e450e4b77a8d62ddc2dd8a1ea8d716e42db8a20a8d312742e985aca8cf02340478fa8a8cb0eac12b82e0a5ef0ecc97b936ca8c70d3408983629b1b0ecc6c6936c9eeb3dd44235461892a4c22a2fc0dd20f151761358652a8b742c446a502d83b2407a6f5c839205a37aa09cc0ed0271516637c8f3b23e1515e36e8360a8ab0cd478b54538b7626d2789cf130c6d514626184f0a89f4974556544da4ba277aa25c20b1fed512610185d90c11511e18783d2a88b080c0f38608a8871be47f8544180ee50fe2138492a87b2f8c2bc89b8865b0cb413f829aa7834f04366543b8d564f1aa1cc50d04121832a1bc34905460e92962d2c5206950d63138682a867363c68683791bd9419e30c868d20cd50c61d88e6107ba0a7c8f0542f862a4e12960c2a3258150b699f8026a85716cc89dd13b0b5950a606e8210a6bb4d7401353c189ce4f02551c34b06c52a8655091711545509e02a80cb05da027a413c6fd104e1cca155c39d099a19c41558b5d03f22682a12c3bf069e0e82a11c68f0ce94d369fe92c29a4b139c3e84c63a69a3494631542181f603fc2d7541f8a0a12d29a6c1b918c534b6372934c96b702140418d2c965b2d6c1df8b2ca83b0304036541b861a0aeaa0cc4d708a51f9673083b10fc9445e88b90d4a63f1814072860898d34c7c46d4c5f98be329c0d88cac98c731a40d78c62a82f06e4692c1b51a49418e83186c48eeb1eb43ba47d186261ada3d3c7a70fa14486890816b02be3422a0ac799033d3a060158e80826f03cc09b541381e6067aa08d0970565503e0ef810899d733ac29b8cde834f166c0d3540d85820bb4191540ba12e3afaa04c47521cd501e0828154a80b12542d643a3869e0e8aa01ca7d1d522a72a00c1e103494ffe0f2815291173f7c445438987120fb29fec21d057e1ef2300c2f50c013c1e04282ed057e3c1a9fdc045090601fc242860ca7f31c2c39153838e761832080c10127054fd60a98151014a003c03f53f189ba102c22a4f3180ae01641c046019e6218029f2d10505254f563c4874f0a324de296ec0f902a14b5e0f18152a4b305140c652398a361d2a2c1c7090b053f1612f91dd06da1c9c7e28642a3bb1bac3215143a6b2009c08e836ea1a7199c23e829a9c3f18a42248668991f097c9208e7b0c860dc4204804f023a009a639c6f50d321cba638c6ed0dce157a532c9810af22ab2531d323156d20ee360883b0c6d29763f18a0f24e5294634990411e7220e41d7885721a5283e1d793d4919b1904256935a9197387c6ea8c8f1d7e0b046da48c98c4e19923bcc4c503a64b7239bc3cd07d9195e1d7826b072511be418888287870e9c7e14037945a11bc434886f10ce20e43eb88310eba39ac01b90cf0e7a297c37d83c314ba18443bc865714c61a4c8b890410d860ebc18a83ef075231ca32bd0cf14be1cf419e92390daa1b3c860826b0e6e1a2c3848657147610cc528477988de21a43eb83c314ba433c52f883927c90f0e89790c1141e1b9c3718ef70c8647744fd4037944200dc52e8a2d14ca11bc43487d707861f8c46485330ef2298a464c23504be4fea1e1c03714ba28b423788690fae0efc507883f13f63d6c11a853314c60f0c3bcc68f1fde29821e1ca2d006e297423788690fae0efc507883f13f63d6c11a853314c60d245328ee507820f0c4338e6b10de1d7446588c9224a1de436093d924e51de63f386c124e6131418f82bf0ef20e943cc80ef228520fe1d3861784be3f0a01bca2d14ca1bcc23788671cd621bc3ae88691072232c464883f14c623344f2925913f60e9c96b86c1224a1cc436184c503a60ebc18a8317063e0fb43bc8771144235f45078fc31dc208d47818639208241c430b8a5f10be00dc1418c70a5af2994379883f14c6279492c89fb25ae11bc43487e70d161a3c3498a6114be189c3418a21053e39d41d083af077e283c1a993ed8e1e0e4a96bc6dd068a4b5a466ca2d107e298c53286f308de219c3ef8e6b10de21a43f387d7119a24f415e83a906624fb48bd82e1053e4fc453082af14424fd43f191711f461a2c52f89fb0c4e3f9481d8fc306ea0d143738357141e) (ReplayFast.packedGroup 6 0x10da6e9c087218915366e985570a9a37726e9cdd10a92374aa6ec0a101560852a6dc27b26a153661519280a37303fc8dc478b8f160e42779c2071de5494613f83cb269d1fae2eb860709ae158a1d0c6750fd60e8289dc35326fe49423e0d13b0f81535e19c82630c8d140e08a816d0a063b3a778c70d05063bc49a781450dda1bac2af85611efa138c0f38449017a4d5c182807329760a4aa6ac68709620b9aa69c02505660ae41869094a9a318bca5154cf83061b323e5c7cb0c710d9641c87d706ca18e29e7c3b103e6510a94dd3cf24820ce4210929a9da747c476991b2a3cb1d048f24fb38d4e3ecaa66c3ab26b20dcaa65c3a706e953261d383c3009a3b82a63c353023e0dc2a62c353200d530e0f990f4a983110ca5fc2830ccd52f638d816d0ebe21c2a24c727289152ee0268043031552e61a99350a96f37b46d4839d1a6d52d619a8f7ea5774aec36153bd8756095c7e14f63874e0d4c1e18f6307dd4a2620284aa9fbb08247ee508189d6181a6b7ca4b022a2bfa68bca41022a2bd263dcd17251215e45e5498b9db2262a63bc08f09be4202637cd6f18f631bc15f8c769a0f13fc25e4c379a0e333c0ad8c36a2bf11ec25e4169a2be26fa0b1d3bd02c6327c0b48c2082c7058c0ae8c1aa2bf457c4da45e59d4a1792a59c6e50dda0e52626c57708ce3132890c08105da0b043e6483b8c2220ea3b7c76f108d203617a880c984f448461354b183220e742d98495246d4f0e1a393c2a95f1a3436054ad8d16380aa55c0cf0f9952a6a128f5505521e763ce819ea94f0efc1a781310ae6428aa52c2a3284947de76d83b910e63bec3fe868b23ee0f72868d43505c21a2c86854a3894a1a1aa50c09d014e036c75d82b4a43b4874526549b896a50fe25d938f81b602729b2c6eb0dc60e4a842c25b226d204e26281d31025368618990849333055c0928ca2904b20941dc83bf133135ce1bc87b69adf35bc6d082c31ae535be16282c11add1b2e18386cb0685491e1d38ee0a41b1ac435c84e10d0d47e6201844ca37705ec0a7508b80c602f400f844ea0a718843234f5181ce3d42330c3110cbe0a2422a83770a5604ea2d5c65b0cc21bba2d4c5e70b5216ac80544f3838e13ca7a8c3071ea13ed6009807e9f1711647da4e318d96144a6d3c0cd0eed05560f181548f170a3c1f64279843e0de413c878b027536460818da689e713142794c9d80ba037c05e4c63880e414a628c00f030901b6066806c901b02144064c4786260f5a192c6bf0649263e7c585648d8f0cfc36a80e1053915de2bb8c4708c238c22bbc45908ba31422a0c5771b2215ec2ba89b4845b197c18884e5045a11549f8898e845b08b432f831109ca40cc4c7844e845b02ac030843b0d8e08b42a0852318c609ec0134c638a02510262ec36d1dc20e160268122845b197c11681e70d8e139418886bb070a3a6c23b847b0a9619ec25a4b598af22f82596c33528c926368fc922b19391b1e280822d0d8e1b5419e83ce8d93318c62e46c78e820f3a116c65f09ca08b49f8898d0e4e1b2436391bb0296422c2ac920c963b2e2c1d98b6c96372c6c59583bf16b12c6e1dc83b31635155659683b91639152e2a585410ddd153e9c78a81077e2a3a115c54f0aaa08aa192c0d3064946ee32f93f12066102c0558311237611e49b286b305c2491a9b2c06100ee3b028ddc65f27e240cc20580ab0622018467a8ec1287e0a7423b8049097933d6359829c984f356c613816319e92636188865f045a4fc48dd898d00220a240a58353203d2636188865f045a102c81993f1237602ac0309359131a417c359802106e2048c2c2814300fa06340ed81d5040640dc5eb52fba6920ecc1dc8b14993b184432a416b82c605a40b58c9c931b102c0559359131929965328ab6a52331c480f51bb845a197c81990bb28aa46ea906c22b20bd46ee1d687289d833dcc80f4e9b82962ede388855e963326044ef811514f108b632f831109ca08b422a898f881e1a1c35d422d8cbe0c4427286bb0d0e1bac1168289131b052c80f49279d423baa3d5c7871e660a9a060c7830f5501ae060806a924b011c0944923a9360b9a488c1df02152326202842c912b1a8c464489384061822412c98d131d078639c81e10e3d1cbe1d994708e4b0ecc1dc8b188d9b03849e8454587724d920f0c5450a0a1c2437284d903c1151644987390d9a1a947bd86d50a8a1c746d190830e121b949c181e19d3617940f0900a8a8b151439c86cd0d461a9434586d51ef6224c2b3872520a2163444a8ba323fa26ac2df872f110220944918b331d822e942ea920c912b1bf45db47258a8a4a4475d87390d9a1a947bd86d51126249c39281e124191c9639c86cd0daa249c2a286a30d1616fc392889520a2244449289aa9d2f404409249258ace0c545d58ba3174a1c0428b872f25f6221c09887fd166644bc5be8f6b16c122562a292910e722252392c7391249151639c86d511261c948dd89270a8a037c0228e9700fe0784492c89512492c761d98b1c8a8b1ce436686a30a8a4fae7028e0d08c230f288ac461222946ee39c86cd0d4615144b2ce051c1a11646fc45458a8a412c2aa871c924f003400f9467085924962c685870bbd244639c86d51126175419f8e96912b12942d986e50e3d224e000889323761ce449386d5062a2494449805f00ba)))) (q (q (q (ReplayFast.packedGroup 6 0x2f7a2f7c57f07520eac2d5c8b11451056e1d583a9243217bc8c285d102b616ac2f98567116628d450c89f112f20d24a4a927a9167159c458c9a515ca2d544e78b928be71c9c98f860903aa31922d5c5ef0e4e1604a00415b8bde17cc2c08567230a06442f4859b0a560eac0ad85ab116225d4459898892eb04544fd48b192ea22c4459cf59281916ae0ad85ef0be616042be8567075646147f081910bd2166c29585ab12ea25dc458c9ef116622c476d83b32626506c4398efb09a607c40fc87fd25920bcc7b54977875617bc8c281910be6159c2c0815b1fc215f42d58f59143925d64ba8f5912ed16ae8c281910b5626247ac899c8b5716ac4fdc1f30fb3506c56c45ab83e6174428f8edb28361f6493d8873162a0d143fe871120420f7c86f83af0b55056e90c85ef0be616041d5857d230a3f842e883a90a3e056c388902113f6437a516c1bd195d28864df8a4d022a2c024fdcfe114c23f6c0ef951882b704941e79347137e331c7f08d031476056c7ea8c51186117ce39394010bdf48641d483ab0be617ba392cad51eaa2b222f9c9fb0b76487450e85f3145117be1d58af716d617bc38883a92432166c2958b8917d22ce43928f2d0b7e40dc0c8885c8bdf54241d4946f075617bc57b85ef075627ee2dd89f48bdf17bc2dd85f3143917be28f85ef0b5e16fca3890b507660d24a93887f110e1f5c3fe836307be06bc52145ef832217bc2df950907520eac4fd85bb145a28845c44a2d87562bda510d52728e127eea8989fb144228b4a93d0b51e6e4512a89d46f13ea17cca3846d997260ecc36c938c8bdf486490e851f1fc2157c1d583a90ace06442f7550f8dea26322f7d47128de17bc7ac8af6aa13486490e54f19fea0b8aa67c3b1074548663848ca8a3d748644fa472f8e5e51ba39ad1eb0e694f9e28f93e6a8ff129425c5427971a1a645c74f599eb245122d5c5ab073550762698c4a9e5b3cb459c541baa1e3b6aa06ca1d022a26729f3d3e70b593cb61d8834f1e5a4572a00c4a11fae174430284ff27cd4fbe2e8897e94c316ac1cb4a3b998e35540ac8d02939f1bcc9e241f583ea2e6453081f3139d07ee4bd8a2703f628ea9f3c51f206e3f842ae5379a7ce42d29afc1af26d94c4e1d99076a40746142e88fd50c1515262a48fe1206d45161d993ee82ab1b9c37691448207040c0aa51bb8dd61b9c37690970452506c33241ab820e06aa29cc5170b8e14e27aec3bf1eb928c60e18a30a29b0394a8950f18df65422873c1fb29e14156177905489431284a005093818a5032841c085284d3f7626490929ee30f8c7b84e3181ce38c2286c50d1fb93e2e2618f8a8d97039c3654f0b83ae46ea715c02b2839387e3868e1e856f06bc15b430980c20c220eec487299d06b60ee81ac9c530d6c9af42d38dee48a213bc2fd04ed088e11182d299eb003c7854c2982ba30a2626d32526252ee63a190f097672ecc2e28bb8989737f49bc4c459d3e439c25c4c4399ea0a6a518c0c328fd0c0e1819082826f072409b457784020fb20e7c057039e1dfa231c6e52299116e518857708c6117c22d8c44946328c4621846908ca312a621ce2908d6310a518cc4d1c5526a627f8425096925fe39f920283eb25fc0fa81fb146125fe4bf89a8a9e34db47b394f0aa4b0ec4a8f54bd826252f2a91c50f0927124c79284908bcb076c2f25521850a08caa8fc34f214d547627386b6aa371a4c3f14e3d88b238f28b5c42522d554661418390a5eb1a4c97a55178d261bec42a51998b164662a8ac58d1d5941861d883a3035e4182a89c4db1b4154462c08562aa1f3d9c9b652058e7e481271ec6110ca131366268e3ca3a70ea419891d2aa1b10b402584b8982308fc8954c0f981e304434c8c12981f1a3c3498c0ea91f523c6184e3189b638c2a85d143023e3b82a84c6190d32194a084c1090b61541e313862b05755416a0d82e2aa0716542858596aa031294a1585270246013c02390dc88df18448c8846f0ed553fe343868127830c3435c50118e86404242ac8550d8120ee349883aa64b4f042b79324a78326ac2b98ba2936b4f0436a45698ad22e9c4da857117953d3e0428f4e9a9f013c2164c2d8ac203e47e045038262140a0afcd4f19fa057c61654fd861e0a22a7dc3a706da1b9c8604601843e1802390c36d0dce1c8242dc69310b553e63499272a9ef16ec4ef4207840e53b2a2bc34f10c10d9611f8364a17308fc41c87d728ae18e236bc60f0dae42e434154f5a94653ce374900a8bdf0ecc76d907710e617bca7954f18af23b6a2f9c3b30de653c43999077110e17cca79c7fd26d93cb6763887f110e1f5c3f387fd1e5a3aa2a78c5bf0bde40dc0c88d8c9e5b4db4796938ca15742ac76d54ef9f3e1a1aa76c33b07ed216e42d8734a94315249ff5495822a28a239cc7392929479e252942a85ab038c8f340498c42528c82990dd0446012416a94a0a9d71cf41d383f0a9d31094324506b976e43640a4906aa513137c94449af80c626ba003ccd9198a328460e8cad000e32eaa73cfcd089953960088021024548460539210a9c700840128ffd085953860278faca9bf291c4dc811515f543160258fac92171a3c96143db819e0f6c1ce93fc833b020c10e929f0339236646c82a31215117617d8da6886f117421b47a189ba40cc2a985570dde189c3e944378f42) (ReplayFast.packedGroup 6 0x3e42014c15b000e00ac0d48581005234ca015c581289100a6003858101c6371c39380070b0200a4304802b02f205143da819102ae0b7415e909900d100ae08780e3000e1c9c2c0802911260e0c98f819102ae17a40ad852b0756158c7488cef005603b419385810ac6135c1c181570bd214ac05e800d003604a472a8ce71a3a392c2d384cb1895043e07180070e4e160401488930706182498f81570bd2056c29583a90226158c748802b0e9a03b66ee8dd7021e3402071c0070e4e1604014889307064c7c2f4815b0752038c08985631d2203b40158e0a822705141e740ed9a1214ac0ab81c9026e1e3c41480ed1c21043e0e6813e81c7001c2c08727005218240ab85e90a560ea415e80e3095e0b5c16f810f0396044c09a819d027636ec09f8cfe833b361467d813f8b4e132c6fe81368277055c295821d054e1efc3c481371a1104d66db8d811a3208743d58136822714ac0bc8e0905e2072c61c80550196384404185a709964b22087ce251c4236b40e685a70996173c41688210f12420c09b8c411d323442071c0070b02038c6f440ed8b4e132c2e740e3800e1c9c2c080290c1206440ab815b0a560ea464080c52746038c0768d090f6a384484c85a7002e287a076c2f11c86132c70840e38e4e001c2c080290c1206440ab82bd01da1ed40bc8e09095a038c61c8df72132214c70040fd849a096401340e3800e16043938029070606440ad855901c61bac20791990f41038e3938893263e038a076c727000e1604014889307064c7c0ad85631d22038e704802b8e4e3c742058eb123320ab434186af1f9100a600385810052320400385810bfe356c0e185d70bb216fc0ab85e907560ea415e8089095e0b5c16f82dd0966036c071805d007e02f4175802b124a06240a283cf139603b4662854d1b9a367c6b88dcf01de00e40d7805b07f20672015c2eb0386055c295802301d604fc0c480fd01ae0f3c4e580ed1a02015c01540ed819e0c8c3d381fe81c706340c7813f124900ae0418d9f1ae2375c6e78d01043a249c09b40178766005a014c5ff000e16042f481570a5600a401540d78e22201c76040298756055c15e813f1ab606c40e187a3005200cc0948cd0818f02b41e9402b9a1204dc3c487a51462356a00bc3bf140d001e45985ef02b60eac39382bd024a031c2ec85d70352001c02f855701ae329c66e808300b600ac3068017195a12bc16b82df05ba12cc0e18ce1198232dc6628cdb09920ffc176821d007a033c0ca80528057016c0d48ca700be0ea415e92110bfe319474c8d1307a6338c05f80e3183a31ac63084c3198a00ac0e582f110c5035e0d483ab024a0ea409c80d7032e350407692111a2606841e98c6a81db016c1d5813901ae065c44d81a9024a0ea4393860d002e12bc16b82df05ba036c05e82eb1a46350c6978d2b1a4e033c01c821d01da07b40878dd281db262402d8113134a07bc6e940d79a2e26ca003c15b018e17640d483ab024a22cc2f7852b07521c9c00383cf1efa0f4c7fa830506ee083c17583130c1a005c257868501ae04e409a8197035e345c4e68d531ad619c46b340d7995a329c6508cc519d2338404181c301e6033c2668f46800f056c06385d90352175c1d58125116617bc29583a90e4e0af4003860d18ca02fc06e80d701c631ac0d08ca71942307463080ed19760de409d87850edd068609c83b3034204544d241a18b722b9a09cc2f7281a261a076cca7194233146718c1d18c2072c02b82f1005625dc67084c710c6211c67484c30ee633743c4822b08161982003c15b03520eac092852b075239e400b8089095e0b5c16f82dd0966036c00380bd05d603b41888685027232b46538cd9194233a465b8ce11982015c10e82aa827304d40d78d631ace354c6b5839d0ce20bdc4d041359a4633c46a18d2f1a96056490740ed81da04e46918cf11a7634ac09a8d288273020c0d780ef19ee358c6b38d4d1aca354402b83fb007235ca076ccad194e336465b8cc107b63312003c12500ba01848748006818f0eac09288b30bde056c29583a90e4e17cc302860912ea484405c81d703b206842d58083018e3444635805701e604dc25782d705be12cc7508e211b5a35ec70e821d1dd5031e1d485ef0be61c9c3028609242225d405c81d703b20eac0ad88b3034216ac7488c710ac6049441283770e220e6c95a8279018e395c67281b5192a12bc16b8e490d0236ec338898a818f14ac3968ce91a3e06d4076813919321e1c25782d70f3239346df839d018d16ae7488c710ac6351c69d872d104a352c388839b256a09e632f844f0a161ae20d0c7270c1225d40ec81eb024a06846a38d3b194e1cac396811505ee4bdc57241a18e4e18244ba81d70ac607640e08605024a14ac0d081971a2e33641d98f050b55068617b8cd9194209e40798b5703420ee49cd42f7822a2b6213ccce519421cb42d38ce919c23acc75884a3095e330427f947505ee192c32f8279197525de260886291670eac45989f492eb4c7c10786089167056c1d483ab12fa28a4459905114991f660f593908bdf056c1d5857f0bde1f644fa8a4d12fa22cea3586f30e3221a43eb8ea91eb24c4c2cf8d168fb317bc2bf83ab02b622cc4c481f30fb22c02459c8b303e604543c8946a916722cc510940d1eb2065c4d948b3937e246c4ce48b18b72)) (q (ReplayFast.packedGroup 6 0x1f66000805f00ba082c0c647a58f4a225a3dac68d25591eae18c82168f47174486f47a184be3fba10bc6f5042d117639f8f7e842f1a349f140b58ffe018c02f80b50b0a448c8a940018002225c10b83d5917e24f210bd16302bf162c8b1806300ba4ba2093c3b107bd045e06480cb1ef102ce6758c9e800302cc0ab916308ae2454058806300c2017c02e80150016000447281271112058c651821703d63d0c2be8c37126239a443488730fae1ff41ef83af072223bc7678131076e045c6828c2119fa130c22e40b3922a02cc058806100be01743d18c2702be444c2b380010f420f5447747a180c2017c1c8910f075e1e844a540018002257a3d3c73f27951e962b989308f4702c40518157041d1e863278efa87ab0f541dc948e8f1f252c7778869107208d412f90411289000688e8799016602c41ea80010f1e23b23ccce870b0602d23c7c06100be50ca3c4d11f0dd23ffa3c3c29f16591e1637b86f911e91e063408687061a50423b9c30b02a91a468999115189d13b634884ed0d81088631282210c851dbe8158aac8b0f022c8b744999606126458344798b224eca238c479008a100c146805d08e2161c22780af0176538c144458788f20114201828d226e10b2238c479008a1dbc03f805d008a11e413d84030506440c1ad801b261619843078523089e4dbc20b842f04d6019490485670b0e16042ed87810ee611c4408886f0e362fda3b9c773245d1e065d58bb10ee71bd4777922b0ca91dbe2018479008a017405080a91ee6113c22682850cb61982395ce351c82116472746d98e2215846ff86ed0cc34ad49ae416998f605a22f9c517170d104604784112a15149e37785258a4e149401345ef8b722f72208c41126fd173e30681db0c0916ae310806929fd157e38b886910964f8c15f86748ab31bd483342ab8c420aaa2a6c5110da50aa610f82f505510c9610f83248997348461844c987562552263c0a50172144a24cc5c716090fee71c8db30ce238ba1fcc05d008250b21edc1a30bba40da1d1c51f0abd0e7670d92eb1b1d0e6e5318cd08707264459a857316850c266598c60858336e464982c11bb506ae7ed81ab016212849ac430581ce144a181c73f0a0a1b5425c80d905bd0bde442917085d71b9c375866485bf12e46ac84b485b31c9c89b82d90da90aae12d8646854f08d47ad41fd855e18bc9c941ed894a3f920d7d4e70cd906861ad8f4c82b718bc11940ed95ce27c40cb8ad481c701f42c29258807f297c2dc8c0480570ecc0894007800e056c5eb400782b614ac1d585e9000e159c01f905101da038c1d8802b034207b415587e7074606bc52083b10ace0aac3f383a301de1f5c8f88039069e07f42cf911683fb159c39381eb02ce182408c85bf0f023b1c3c28f2883db0ec42b385e905561f9c1d189f5035f0d3c37c85c1032e06bc68b92f7222e507484d41a18e4e159c29581ed1442055c0fe8d8d222e06842cf8a5a83fb0ec41a785e903d618242df915d22363b1c43f80cf038a3ca43f3878907461e940d081fc805703b401f80e307620d3c003802b20a2056c29583ab054e07b41b187d50fae39ac3ef8f450fee39841d1915b0dfe1e44591915d20263dac26982f902c21262153c0ed007e038c39380070ace0a9a155c7270fee21fc1ef87d921690a9e37c83b128861c5c0f588670c1239ac2df90b4850f27cc2dc8aec84f3096c19a86490d9e094c7f786d5045712cca8240ed807e0eac015815b000e414407682790b7e07bc1159379142e16e45a5422b83de282c1158b43035e549a13cc7270ace18240f581ef141608ae59b81971b1907be56785b913d906762ec8e9a827f058460b410f8e4e1b52015c13f0e4e485401580e3007e001c0ad83ab075206742df856703de4db40f5810e83df1fdc3fa87e71cd642d436c8a4d0343065c5ef411387be3d9c435410f82260d6c087419d827e00ac0a280070ace0ea4638810e827f0eac003803f01c604fc0ce8a210de606842df83b31dda221c3fe936d02ce06ec4be41a18756288438880070ace0ea4393860912ea052c0ec856318e23a441cd842f04d60a0c8b394df131a43b20cec0e3007e0eac1d4815b000e04fc2b38727033a16fc304897502960764948419d834226240ce89f483db2c3c2dc8a0283434de44df93790f2207cc526419d876607cc2dc8b0f120a3bb209fc727000e159c782413b8dd61ba409bc149021504d63888134822705140c49259008204a2087d007288e4d42034c6af1fc900fe1d4815b170e0ea42dc8a28805316e45c340078752001c2c0802b00d200a40a2871100c2018c059856107a61bb4898402981c6001c01587270b0200a4302860d0bae082403483a902b606a408781450e22062c089803f026b158403ad4b3061e118a01fc03f0816100c25a403f828a0ea406b94bb00ea00fc9b7828707221d34a784113841216041e980bd011a427206bc0ad1ee6035a087c3a9266e0eac087874d07a63fd4187935106b624948a582e2821f05141d59395269e4d4c1848129124a452c006830305c5038e0ad946a80d3001c014815b07524144393802b079e160430681eb0c0a16fc0d48069021e038c5af410fa22e03b658b85b9140901a60f58069225201a42c093130766285c5a581971a7501a60348b3101c74d2483b40698b020efc6f44017802e) (ReplayFast.packedGroup 6 0x2f2628c73f2401313e27e896922fd312e4c4857315e5310619a8f18986f079c05e4c2197ce16ec5254c1d8412233a60bcc5d29ca052436c4c058ba2484a5f4cfcd091d2ed620f84b49767083419d83ec974f15cc4db48f58e1e0a0c5d28b2311e91436976850c974b0d6c9d24b9b9eb641247b54b8187663bea5bfd03517352d8e09e818a96bf0d4c9238b0f01f20e5a5abce2926e92d2e14192a0966309ec127829896470974a634b1791221982587c88f07852c1ea368be0960b46cc918930087e71d0c10583f29607148447e4aef841a53b2576c0fb024528d6a4f86c0906b07ec5d846a38d464072416c1d91dfe08423d2c33d1efd07ee41a81fb146a28dc41685670f324fbc3d290ea946b2ccc5b08edb10d21f9ca12829f1eaa06441a788670fbe1be41df837d04d63bd42df8e6b17521e6481b85b10b5e3a7c28a86e50dd2515c33486110c261b5c5df499b874e486a4bdc20b07d90e8e2e883a283f7151441a81fb12f64a2c0898a3703ee2e9a4bdc54516fa159c08981eb21d507ee2a28b330df225ec38c88690fce07ec0ab899b1eaa28d4a37499b96a6286c8e08b6283f72ccc37c897b0e3221a43f38545079e1664109899b1ac607ec7aa497b966615144bd81571db621a43f38b611eaa2df451ad1bf036628d24bdc6f90a8a3b6c43488670fce1f7c4cd834f1eaa0dfc57791bf15da06cc4bd4aef8322289c5bf8197230a2e02576d1bf03e628da4cdcb53143647244cd45c39766170c2e38bb4946b0d3c7328ef52666506c851886910e6134c3f387fd284a4e347b582ed146929860f592048abb158c2ae84492065297e2df920494b71a3c51dc2a322e928d6067843894630a8c4854a2da0ca0afc4854a1786624f948bd4835906a2ec242ec29f0dad20d641a8b61166628dc57583bf10ba06dc7724a078e8642fa501c68f261120d65d887990de62d845998baf146e0efc41a8a030fda221c3989171206a1a2c5d581ed1759280e51b8f55284a064414f85bb174e53d43a18bad27960a8c552483596660efc5be9443036620d47aa49fba30a17447eb93e71fc2102c2b149cf8c4e528a406c3bf069e1bcc9998e65238621a443388731dea071c3f387df0ffa134ca12837d1ed6033c4064835906a1fa24e6d30127b60c7442249b58d1e1a424d0c3cf1bd9263618e93008f2b1ab435780bc8a8b15145928545077e2d4a1a0c3410f29262e2dd8aee930f0a8c96141fb836607ea4bcc0a71d0525de0eb815292d302a405c820e92bf22441cb495785320a5406f807e928b0a5464e8298835f1ba437681ae91670cec459458792fe251430640018002161a36cc0010db1149e00085268a4b0004292466180021982208c001082103f600080fc81af000406b4955800245324a5c0012a15251600089b4927b00047c64931800253ba493c0012999249600094d69243000463b4915800246e2482c0011b8923f600092e291f7000483548f980023bc247ac001227523be0008fb291db000478e48eb8002318a028c00100a123960008f50919f00046d048bf80024d5a19cc001067122ce0008f8e91570004a1d48a980024f1a452c001191d22860009142913f000494d489d800231e244bc00126b1224e00092e6912300047b944f5800213d2447c00125b522360008ffc88430004210488b8002416a194c001065122260008d12910b00047c9486380023a52197c001065d099e0008266817b000405e44fb800213ea013c001004d214e04d82e6905b16ec5d348298fe21b023cbc797174d20860f98115113d201e1a7861305460e823cbc5bb146d16f61a794cf0762428c2e083df01e606cc0cf87970b791ffe34594608fdf0d4ca7347d9a4162a0a3e5d20b16251e961058c4c8f3328dc2dc8ba48f1f0b7c04e80131d391e1624a941e8ea30a7c34146918eba50bc361419baa1a12d20ccc19903361d42281ce371c5e169c69f43d5aa1a3aea0afc4a529461a143138faa81631294a0785b0814700047cf406380024c0a030c001049e4b6c316852680bf0a7ca56405d81f2053a00ccd91029d0056373871e8003458c3cc8000801718648be40018032225c0308019002a002c03181230002028c02f805d201a058c7ef87ef0ffd018e0318019112d018e005801500320484030805f00ba058c45f893d0afa458a030c00b002a0064058812102be0f5400c80b10a064f7c3d2800100c2017c1c883af105a0cf400c8063180e2082281c89d0dee22443d2888f068e43a477443d58016005400c80b10242233c4b488eb003222ac416800100c2017c02e81631fbe159c0f583e70722140c47e415f905a00041f58fde816320b4000801900be057c92380b1115625a447e8fdf02620f9c9f98d14816320b400083a702be0dd40308063201a453c0588fdb046a406c923878507aa0f9c6f693f311f23d5c47d43d5905a00041988019062a3f7c445888d1142229430887cb282e28b20afc0191b3502d62b994bc8033257c00c87d907a9006600c815f07a9006600c858107a900662b380b50f1e0004416831500c6018402e80190b2220a419e829904be353c403886f0eba24844ab86910d89211e1d3874304160fc23c7c0010786443c3c740b5a2c6162c05a482d80c2017414d48298002017c02e820b030d208645588a9233a2292403c7850e291ffe031805f2259))) (q (q (ReplayFast.packedGroup 6 0x2ab2726c06f0e2615046a686f90e2a219c7358bd70b3251c425093e70b7e0efc7764e379d624a242b24e21947e16e45e44dfd8a2612da6b2c25d009e0dd254bcb370b72282a544c9db0b722a5a23ec9d90b762a22037c71300de1c3c1a9828325b20e5c3e8847d00fa2c8c5d28b31004e429492381771b7624d4709447d86a61c3c1418393072e078c63c8727074e3df41e98f6f041e0c4c4a094bf08fa11fc6b28e128fa30d4c387828307260e5c0f192d929821f4418980af16be0f4a6b2c5670c1a05a2616cb2f18070c747b54b7f96e220345c74b799c4a35924e6c9cd150928d61d99178939b4aa459344c1877237b2037c06f12d60e9c2608dcd1c3a10f41d3896b1b9a38744e6858b140712845eb49cd874e25ac6e68e1d00fa1afe20f848e898301bc1d387130d7e353426086f307062cec59f8e71046a0dd47dc8077053a0c5483247e58df21c54437875d10d2212c738861322f21a3c8329423077e28d235fc06f074e1afc3a184c10fca297434789ba8fcb1be41d387430fca1c5443387df139a280c40dcb7110362f42501c6f9074e39c411a8eaf06ea46ec7dc92dd008e343486181311551273637c871510ce1f7c7108b791806206e1df951e8fcb4c843478a5c898315f426046bf8df21c4c35f8b0717ae1c5443488390fca206c4b9c5951c25206e221870d1bf91f9630786eb25aa18e2260c96b09811afe4b5856702d21306221870d254e30b2066d3010d7e4cca037c45718b617a44b9815700fa13fc97e86f3082e0f3c0378ded092a12c458d854f190a40c483882c505862e3c59f87e516e101be61e8e0d1c16033403784c1103525ce32584ff139a1bcc38b886910e61f9c3fe8d8d12e626445938a8522820c740f983dd076628124b9c6f30e2e21cc3fe88671cd60f3c4b98b7f171e105c38b88691096280c711c49509692dfe1dc91b326021afc71149738e2e21cc3fe88670fbe21a43f3906f171e2dfc4b98b7096ff263499149cd89fe110c9688417139a2cec59f86f320dd273637c871710ce39ac4e68b7f20de2e3a4e6c6f90e2e21cc3fe88670fbe21bc3ae886910721c344e6906f0c6e183c8ed86690d1609ac72649cd963638dc1ee45f38be62e124b9c6f912e627347644e4da7b64ab454d4b7f96362dfa70ec8971c39316e32589e19a9a2f5ca3794710df2166c1d8834f0e2e510c43488670fce1f7c73094cf18b64f6a4b9cd41299e0ec48e181b313c2547c4b94e4b84b60cc414e4e49a776547492b4e43853e441a30ec11104e71f7c09890a70702086c17d82730f621d2c30e85190dc138de18e8aae985b35ec757900d04ba30b2712c68f266538863478efb077e2db270ec8a10042018a704c5bf23fd376e39382e0913f376c5fc442184be10841b8811d113d37f62ed86629bef54945b94de98d324cca210c6eb06aa0d5c21092b69bbb097ca744ddb956a52945b94dd78416211c6e7cfb103c606326e6c25d023e532a6e3c33104ae24e26e2c7431ed136fe5a093c3137936ee3a1820b1f2d36e69988bd29b6f2ce42bc89909b67082c0c74dad87520cc45034da1831e03e40c64c5b98b60dfc0e481b301e650543d84d9f89b61ada6cdc2951cbe0b826c8c47d24d536365b68b3b17da2abc49b8b8a968b1bd45a24cff9ff201f42c28cfe81db03b43924d85a1fe42f264ec4bd27e249925accb59136d1ace19e829d05361acc1888c9c825704ac1b74d8183ce1592616c915185935ee37683571f8135ce0f381e30ac535c619e874124360fdc0ec83d70d560a0486993a09ad71c646b3c8690fce359262ac20518a9359654f8b55294a2e3a650c5bf222d2cb65968257066a4fa25a2c6f70df22d125f1cca117c5358e11a8532832f065c1d24a7d95fa29f4a528ae09ab7441414e47a58e821e926a9c3b9206935462e893e69a9b2ce42dd8a0a9a972f5c6a3c525034616ca350c3b926661a8483b4d438ade2f3269dc3ab1a7534a6694899a9a830a8c7644d3f936e2f34a538b6c8d431a8473288730ffa4ccc26991bf2602071ca554d3b84ae2cb48dd836c9a5f0f5c695c0a705024c1a694c3cf1daa08041eb86ab2039349e2bd89b69a471c4c0fd4d21920a199268fc18107e134663118d189a3725a43034d198846190268bd33f0245345630f910b080649b2689c1452a2134462918ce48cef0a8ca1b90f30ced340621292fe99ff12349f884b497cf2f9c2bc89bc99fb44dc67dd24104c2009a67bd1ed0b7e5012678c3cb07212c5e2118b16992b0fac3054c558baa182a115c2530c923fbc11549c18c424d4a43ecc271382325462a8d1b10fa351a180c2b506024592677c3cd02820e42675cb670ad62daa674d3f1096d339638893aa99c746f40854ce181ae4dca66ed42117ad336e9eb91e512aa36922f0d0330bc24d9c19f833505bd336628484f90179085605480b90429331686d861f08464e62660cec3267d32b66288cad060532ee39f94b4974f2e9c5e64cb7979e15cc4dc43d18a161cfc2c58ecd1ff20f447924cb38e7e314428291d5060532b634590ee994f3b0c9a94c8f991e0b7a650c5bb148d327e5ec85b9148932763a086ce846308c43424c9998f20e5a649d0ed047e2c62647c0a5257931ee9728be098f30d4c0a780f906dd31de25c85ad012e1492635c6670cca138c9e94c65896a431425c4c6389fa) (ReplayFast.packedGroup 6 0x32dc5fb44e989d22ada3b9d0c71249002e380800a8c3b00e43ef83471e6218723b1c4190c2a18da139c12519aa09cc8cf90ec84e749743b94111803204943b18cd51eca467c38d8869109620e4433812519aa192c87688e91fd608d43b98c93114604440dd81bf036e357c64282731a6d1dce0928cd513ea06ec0df81b71abe321435f8d368ec71c4c29046bfa42209ce4b4911082230d7c01c897d147e282c45e81110dee09ca2f7d25513d115d602391ca89d32a942ba8aac89371c4c4b94447809e3ee221ed2dd02a20d5c80641fb934a15ec5be41e9933a15cc5b341af9b724c843898383251e4cba0aac6e5035d006600c876302aa40ec264825706623c241148773052605fc1f641558ec60064264811f0756317c70e8257066640ec37386ed277a192c0aa844913c216048d185610bb2175c7e3896d0179055600c93bd0c96278400c87630992047c1d58c5f1c3a055403e858b087a1afa0aac0190ec6132408f83ab18be3874250946b277a2a5c69d90850e2607ec0aa931d0ade35f43478bd282ab00649de87630992047c1d58c5f1c3a1284a358a970de634ec1e7871510de1d740f4829f02aa06ae2f78a4a82ab132408f83ab18be3874250946b207606ac0aa909c83d31c5443487e72849055681d93cb0992047c62f81ab0756387412b833302ee060c0c080950bf207a44b68155017a3c2424d8447062a499c274496d85020c9c149492b883e341a199c099066524a60f990d491eb05a470948a385020c9c14a47638032095c1d58c5f099240ec3b180131f71214e43589b510dd1d8e1d591bb10a6225a00cd0b700311aae62685218b2e384a00cc0190a421aac923833d1daa520c4a046ab8a42006445183530e1e0a0c1c9839703c60a0c1e98f6f0d564e841968d2b1b220a52290c0190a4234a4290801918b61cfc47a8567118631447bf868b0d5224f43b1820314bd23d639f85052152161a290c0190a420e9c76a921b03b2486c19e8d711a5d148600c8c5b0e7e1484379850518a23dfc3e8868b062a1d8c2df920503d63de46b58b268fa31c4c2b3932f070618141dc91548a431cfc3868c5121523dfc354893d0bb248140eb81d5060646148488eb10a4215920b9d3170529006600c87d111ea1c3c1a9828326a20e4c1cb8929248e0f2c0bb817318421d0c6e286091b76367c635492991ea228c3e8480d9cce10423e8c8f50e1e0d4c14183970fa20e9c1e18cf518b91f4647a83530e1e0a0c1c9839703c60ebc00c87d1029e2d5c07c860f201e08d46dc86f324922e744e894c314d11f463e8880c91fb2d044038a4a91eb006447a48078772201a47ac6f30e2e21a43f3889f913e2d02453c03d04e5201ea6189bc88232e445a08bf9156a35045b9406f969216dc5a7401980de201c387835300322c8c45183a70786093c7d6841129350fce38983f32311228e1a9870f05060e4c1cb81e31146403c7b781750525228e387828306a60e4ca4383530e1e0a0c1c9839703c62e9459188f5111e24142068f150cd9006640383530e1e0a0c1c9839703c60ebc0378019074e0f0ca648c7919ea228c77d917920ee1a2c47e88a7011e25b42ce8e0a914f5324141870f16be2414224866c91470f0c11a83530e1e0a0c1c9839703c60e9c63c86f3075e159c49589290af6229c96288a292570f0c12794c9248e24544c2492992564b144944985a9920d4c387828307262d7c482844921b234948e6401986a61c3c1418393072e078c1d7880d003204040a786e90c1e18a407c83d3201e4c9405d82351db645e483b88690b7e20e42d787d30c72382c2ce8c08901b0d4c387828307260e5c0f18f6f1efa0f4c40680ad103523f682b851f11f9206e1a9870f05060e5c0a492cd111d203680793d10525201e037864b0e2620d4516880d130a0e9c37988070e2a21bc3ae881b1cad201e40383f387e64c724c2ce790ade39a459a481b8e86281c1058847062a411c36281e723592036516806f0c96206c40640cd8772033473189e92986261240dc6f30e2620d44c9871510ce1f7c4d683a70e86265c40d8b3e935b1bcc4c9871510e61ff46168a8d132630b45bf4997a2f2283c83249938ade15ec4cf8993130627144e3834f077e0a8c347861307412036516806f0c9626b4379871510ce1f7c434884b101a0f644cb8b3f167641944858e71057e2a124cbc9971037206c4dd49978fca34fa406c6f30e2a21cc3fe88671cd630b44068b4d132e2cbc8738b1e901b20345cc8b971eba2d72406c80d0bd6263454c4a2d9c9a296c5164e799cf22cfc616cedb10d2212c37991790d1e419458d854f25860c7c738831d05464ff252dcc2d0de639a459d8b15150a2cfc59383b314b530b62c083a712d630b2734c6f31cd22e3c5599181131939a6379868f1cd24cb45aa8a9f269228ea734cb1b0fc530b66e68a07108e387482384491ae528b6726806f0e2620d43258e69185a0e9c76d88691072212c7418b3f150a2cec51688e89d073b6c43487e70e860f6474187e516e229247aa85b9032246145ed4e8394ba1a3c5f64c2d9db621cc3fe8e79139a2a3658f8c2d151939e676d886916fe1f9c5bc4e698af64ca469393271322267415186f9077e4b1a726c64b1c9a395e4f08c0197ae0e9c4b58dcd17c3128470e48078e2615d49b18c01277e1a3c1df8be1100e)) (q (ReplayFast.packedGroup 6 0x2fe4a18838082df07c40b74381800a2dea0fac24503ea1be438a837990e61ff44338e6b099d07d60f881f5048909ce660812283eb07d48df4245971e07c60f88019098209cc12286f909821c54434884b03e2006429e4245898207c400c824504e738944038378848b0af437c84c10e2a219c735886f0eba20c40f880190a7507c612286f900a61c54437875d03e20e04139861d0c3e1c340928cd50d362c64956831d0d163724332828b226d09ce1c087131c261a840928cd5163209cc2cc83ad202d1a860f8812519aa37a4a6f438183e21be438a88690fae0914029825b210a001c1c08e250d363b3c57f469b9ade26f2348c23523e22b9230ece251bd22fd229eca9f17222e34a6c8b548a771be45c88913122e2e34832917924f20f1c34e93d9295d14d63588e14898314d41e784c08a6b014c122853524820ae46d48b5505462a7a29ac25b210a001c1c044cf8e7e141458240d1807a1a342ac94af0ca208740688f8a87030cd46cd4245848a00641c084cf1cca21a43f38de909e72ac449b8b6e899f1be46b54381848a00641c084f3099e3994434884b1fd621bc1d582bd0d7a0cd49c2869912921a82279c9b7148a4f3c5b644cf9c4a23f21c0c24500321be45c58b8d14521c54434886f107220c43ae90e107022df4596899717210e06434883911d2438401e886f0eba2e3422b8b2d17224544a5785b90fe10de66f48a6c86431b9c6bd843b112d091637c80530e2a21a43eb87e7048a0ad46c686f90e2a219c3ef886910961f9c3eb88390a564384474830114f224dc56c4301a3e609b215acb8b153e47cc57242458df21c5443487d700a607c412282bd0df21c5443987fd10ce1f7c434884b0fce1f5c41c852b21c223a41368989125227d2136c03d1fd6184c37c83471d9e08ec4058f3107fa03c43aa87530f8614742d085a326123d04a6782f91ed9091657c90ed1d9d07c637c871510d21f5c57289a5215e28a20e7c3351ab60ba2029c053167e014c0e7801903e22e3a0fcc4ff0c0d07c65a2871510ce1f7c4dd8bd12a4a2dc20e7c053167e014c0b7c71b10d21f5c57e8ed91d9d01b630c806c82372ccc59a8b3d25062d02088cacd167602d692e8a8480db1a6416940558c321ed43468aa524522aa2029c7130a421a6c02a8019168a1c5443987fd10de1d740298991167a282c0f983e1062a01b45a087b50ab22a1414f946480db11742dd8b3880ab014c59a86f700aa1a6c38d88730ffa21c43af886f0eba20c443487d700a62d044c88acd11e23af40888a0b167a04549e281f3298610d43d587b50ab22a8c7b6816d0f86073a02ac0530e26384c2ca950318822b34542925d167649041808da905462c52029c05300aa1a6c0368e25139101b673288690fce1c4c70985951882260c49b899e80ab014c34d8e6510de1d7402a801900da02d208bc68d0d21034612287ad101d02d65e98bcf0f6a156410b80b5155101b602a869b00a62d9c6a08ec90f0e2aa202ac0531cca21a43eb8af3215e28fa029c69b1cca21bc3ae806d0032014c02a89b9137a1ed42ac8217130202d614f831528c9015628091f680a71a6c036801908ae02d46ee8e6510de1d7443387df2a4a034402a805281a30eac5498b730f6a2dba029ce6510ce1f7ca928b6f0df204c47328867104614ec29e84cf10e21d7c43788310d3a014c3bd895917de0d147389243046a00f41b9810d02dd01561ae8e6510ce1f7c37c86df0a363cc402a894d17d639c4453924280ab1be40988e6510ce1f7c36f83810a32146c438875f00a609b4068895917de0de4738802f022e0152068c05301a22fba05ac1310e2602d2068c6f90262399443387df0dbe0e04136886f106210d485383b51e62146428d88710ebe21a44258e7124863fac01e816f0ea61e0c08d40b59c2634342ca950303f101b6088869b1cca21bc418886910961f5c37c845701a201b44dc89bd1312186434e868d0852085c1a391f11d9e202c32986510642086c01c851b0a6a264c1db90a280db399443387df0df237dc029894d0c3a2bea029c1311cca219c3ef952510e21d7c437875d10621be430c869d086a1ed42ac868d042e52bc329832100b209b40298f6d03e21efc05a81710ed200b403640d18e261a6c73288710ebe219c3ef88690fae115c35e8e130b2a540c6208e0d01a226044c491f124ba08d4a7489b681a354940988d0d01a2054c82692d727fe0ad40eb8b5b1bda385c6af83b5120613ca34dc7130d36148235acb8d1722002c5be469b964e044434d86b51a1a2e1409889a48d6b05440a9904d27fe00840118105016e02e415d87d30d6a322234dc49b1882142c594871510d2212c0fc8d0d0eee04c434d8b948eef212c4d3869b8c3232b20fcc15327fe075c8bf416f826202d40b781f103f21dda21ac6190d3610d4328469d8c321a7446349c78d264ab230ec8690fae219c8f8861d1d9d27160dd9140856b05440a98021016e0ad23ffc7ff0da50de60f994c306f205c24d6c6190ab21a3410b829f0ca60c54171826b27c9265e3468e3d295d153639f854c8a731bf429c488d9a3222321c3c5050979040e1c38102832b020c0ca40f581ea4f52465c2bd11951ede02c87b680ab015482c499380b6374a4c2c0c5224110de1a98c5c806300c421b49738df24f0a3e0c51f0f8125b63938e96924b) (ReplayFast.packedGroup 6 0x291c4e28ab086371be438b88690fae3b3ca2c803910ce1f7c1a38f3110de20c45258bd312b22fd455a9463037604cc21a869d0ef608dc7bc85190635122e2c5919f084a26a427f8d0727e23cac24540c182ae340484286330df21c5c43487d71d9e21bc41887e7018241845b98b6f16c2002c5b343fd84da15e40fd43b59c4a2bfa060c0c1143907ee8f581fb04da1be4078871710de516411a83b5101a1d74a74913700aa2f8a1dac6f90e2e21bc3ae8831184242148b58be30f2e52bc00584ef179507ee136800103f647ac68c87130b22516411a913708a239043cb8be3086603cc08cc5bb179503ce51f8a47086628da060d4590df21c5c43487d71d9e00e41a388670fbe1f9c6a083b1299e3b241bf80f3043a0924060811884db03c4000826d07fa1be438b849710e61ff44338e6b15e615bc57584ff0ad60ed424b456ba55e2bfa24bcaf30ad62bda1fec15707fa1be438b88690fae3b3c3f38a45036e533c5b643b789fe0ed639f8b048603350c5d4426d81e200041db826d0bd21be438b88730ffa21a43f389f50b7216f456c426d82ae17a4136830106f338945f743018df20de2136c6f90e2e21a43eb8ecf28b200e443387df068e3cc443987fd10961f9c30992431fd60c04866823b1016518c2dc81bb04da14642de90f50e9e0ed43df88151eda4b0c24b8f4086f30de438b43b7a3d603c40008157160e1be438b886910e61ff43f383010b7616e42de947086031be47389243007a1c5c434884b1fd6184c43387df0fce1f5c1a38ecf0476202c79883010a32146c7bb4133876e04cc1bf469193de16e456e45db931627ca078c0f10bb61a4400086f90e2e21a442580190a7a07e686384c9207640a408f81f88d23176c078946f00021be438b88690fae34043508691226d1a8637c871710de20c435a8b848c3b42a41c145db81e251bc2bcc00109e706bc270c8c31a320c0c628845d09c224f425582030baa48120d7c73f04f103c65c580f128de1be427985790df2184c7398b91153e157c34681ae8af31c5c434884b0a77184c656451d882e1072279c6f928de03c43d383ab0e2e21bc260c9b5172103c6a378b8b02ba03c498d86f920de1c5c4348417109610743f28b90883b1cfc19a941f0a0a1ffa0aec6f902ba1c5a078c4570df21c5c434841d15ca1be4837871710d220e4474803d10963fac30988670fbe0d1c11d8f3110c22e1407885190e8d107689c8ae48707229412f91dc856b02a4a9141fb8a02467c2128cfe83f3108c44b415d90d21f5c15a40d1877e45e2000c0d1167e03444dd80010af215ec0688567171e2eb45f283b91be216fca2181eb03f103460ae80d11321057606880010ace1c4c2bd8383164e36dc5998a970ba2147c8ff8b3d10d6219c735886910961a648f6922d0fc612542ce8fd723a10346068815d03f61be438b88690fce260449b899c82bb1be406881fb0e2e219c73588690fce05748d9869902c30064279415d8002058437c871710ce1f7c43487d702b907ee06881f18df2359c38b41af80322e32068c0d10002159c0fd81f1035e1be438b88671cd645249f786a0835f00043898c4d0c3a06ba0fdd45312f9034620e80d1000215ec37c871710ce39ac0fd8019165a45ac5d58005175d07ee131800129d207ea068c0010af61be438b88730ffa14740688929146d0346000851d0df21c5c43987fd098215cc20e89290e2e21bc3ae883106ba0af4522861320de39cc00c8c41148e0344525451d8002159c38981fb265e176c5c544c1800215e45c4857914864f3c5b5441d800213044d289890df21c5c43987fd10d21f9c3eb871328b23b3c11a83fd21da53a46268007286226721fec6f90e2e21a43eb8ecf28b200e443387df068e3cc442586131fd641bc11d853b10c2518c2dc83fd0ea6002428e88050ade1072350cd531379187639f850b0fa1176e37c871710d2184c5aa934928ae35f46f885151c12509a29dc0390e2e21a442586131fd641bc11d886101e20ff47a9905c89831be40f8871710ce1f7c43487d7000205840aec15d15b1058637c871710ce1f7c1a783b106fe0584a21415d9d9e057480941f183e20f3c4128dec83e300042bc82bd0df207ec48b8913171231045c887170d1e21bc93993350fc61d740f84245853e50920e7c7a71a9903362cc8fc080a752544d24001819a2cfc0668001048a014c29d8001039e0f6e920873f0a0a42a49ce830308ba314468c8f7b067e138401380bd07b612aa0e7c0cd000214ec39f80530e3621a441c8b3b152e141487085d12406105c902800f21f60e1a000c0cd0002006429d8053167a2a5c7eb84951fd1000638d886f1062033402980010a76001c12d81cf210a1bcc59e916b135a1872000c053000e14ec066871b10d220e43eb884b0982073c350870d16762a5c4c883331fae46142ed8495029a3d041d1829f0afa0b841738327220a00044cc46a18e3621a4066884b0a76014c59e8a970dea3f5c24a84290c3b2b4c6df8a14839f31040e7453b819a3532260c23504b623a45088ad124be26521c0cb2116a20ecc8ec4245939a2d020fac68f20ca45e493c81f18ef21b020b7c2f127b103360f881f5048a05bc37c871510e61ff4437875d019a274c8e48a6e82df09140f881f500a605bc00c8257000e1be438a88730ffa219c73588690fce))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe9c50383af062a2f5434786fd2085122e3588e1a888f0a8c55b41ff916229320bdcbfd02570e9c503874310da163439082911bad005690e8e8f0e7a47f486786b103fe1ac4223873d02ae0e9c00a918d1a3e53ac1f7837502f60b34145812b14961a3c69c40158d62111c39e83a7002a10e4525848b0d1e386470784ef0b8a28e2245c30523360fda223d0cf0d6216ec0ffcc0d0e7a055c1d390c10dce3abc1b78181030605dc1fb8d61187e343c16d80c9038a321c74081fe887302ec79e40158e7a0e9c21a8d1f002a0dba21ac1e71fa602ec1eb44218b6a2f5a10cc36d06de013410c438588861c346bd856106da0dbc2918384883b2fcc5288bec8823303c29a43c787860a4492c43c582fe42821dbc04f1a9e0e8e01181228703111c1ba43798e2216040a283a2863748ac38b42eda83e12ac74e8c4e85b31cfc4bf8505283e173c793426d89fe1cfc2c341f98c321a6491685310ca1073e91d89f4805300a451441af9072212c87092b32611046e379868f0abd0446250889080db413c48288be80ab45149af8ea88003015459f8055000206bc0368581022227ec54b4111822206bc680800080db015403681cf000204440d784e100db015408881af000201b46809085023501b602a8111035e141480b947705b201b20e7cb27166a2d0454286f7063a1a3c9f1406d966a2cf40368b328223015459d861300aa06bc0888b270de61c5c434886f10ce212c3ae8e6b039e2a1400c8b3d0f6a32b41c041cf8e2e21bc1d581cf136a2d02088c11100aa2cea088c00100aa06bc0fc8581152e4fbc136811085cb27b492e89d884db001c4298b4083f301540fc811084c73c0c04e85070c1907e602a81f90dee2cd20fcc055035e2c9c38b906f10d2219c20b884b1cd610745a09341206907de7ad8b14835f01546a6415d846a496a078c3bf22e1015602a86f901e21c5c43488730fce1ff40ae812716e1057637c80550e2e21cc3fe88670fbe39ac43487e70002055c5118017069e533c730936d1afa45747b5837f05da033c269843881e32e3c02ac05501e21be438b88730ffa219c73588690fce0c6c2108127a99e06cc86a40558df203c438b88730ffa0154000815d02c206bc4ef8aad152607dc09341af8df21c5c43487e7126e51c20aec00101e2057402a81f9000e1be438b88730ffa14ac0ab81af21aa07ac0fb82630b0243aa131c6f90e2e21cc3fe88690fce2bdc5b5826d28b107c60dd90d4835f1be438b88730ffa219c3ef8e6b10d21f5c46089f51d9e0ee4980811323661a7c809415d81e20154000815d02c21be438b88690fce51c41d894cf126e10d4a21415d8df203c438b88730ffa219c73584cf00aa03c400386f90e2e21cc3fe88690fce20e4583947104da23a2078c1f100020154078800702ba431c0d7811f023a1dcc2118e1c835f098c1b981af0dd64a5a0d7c263218e0dcc49386eb04c904ae7ed812a82bb0154a3780f10f4e001c37c8b91035e220c9a4903481e3015400080f105ca51bc1bc815c85cb0154078800105ca51bc1bcc5e90a56340437c871710ce39ac437875d1452245c4898b9116fa1a3c955903509da4f8c36083c7078a16e406992c8865342145c642e580aa03c400386f90e2e21bc0d7c4c1171505862c090eb0a0a4fbc4bf82090f1e33ca078c1f101e206bca3740f180aa001c00080f128de1604875873f0a0a25fc10185bf0bae0ca4369868b266903c6046808912460b9202ac6f9000203c438b886910ce21cc3f38e6b0ffa01540b08379076e104424586f90e2e21cc3fe88671cd64a3c26781fa88230eac1319431099e0c6a1dbc0f102c2000402a83790df21c5c43987fd10ce39ac1db80010df203c438b88691096058402a83790822184c65688671cd61f9c6a9889e870f43ac781838688434abc52543b786021be41db44118df21c5c43987fd10ce39ac2088301076f0edc1dc903517dd10461d586f90e2e21cc3fe88671cd621a442587e70c2641bc73982352862147418d43798e260de48c4893508410de637c871710d21f9c1bc876f126e33aa1bcc6f918f6184c73982350e2e21cc3fe88690fce0eaca188cea86374abc5b9416186f2058437c871710d21f9c5bc841082c3058418d849700a90586078805506f213cc18d85e90df21c5c43987fd10de1d7443487e7082214ec2dc85bd15261ed40b0453b943a35044ef44f386f20c6c37c871710d2212c3f3853b1b190de602a800103f20de224bc61d00010de602a831b01e21e9c1d586f90e2e21cc3fe88690fce0de47388235286238945b9431b80aa03c418d849728e2350454989df238a2ab224bc6f90e2e21cc3fe88690fce0eac131943128e10c6e37c871710d21f9c18d94711a82533c8e184358366277a18dc3ab0df21c5c43987fd10d21f9c58394711ce209b611a943081833fac9848f4105f24a9202ac00104da015418d849709e603041dacaeb0ade2bca060d19f0182122a18dc05504da1be4078871710d21f9c3eb80011d9e0c6c68083b5036e533c1fecb610ade2d9a1daca3f0ade28da18dd459046a1c4ca74918883f72f4c2b78bae80ab09b4078800103f6015427983b481831be438b886f10622bcc57f8afb001645ac575405584da07ec078800107fa03042459459046a44dc37c871710d21f5c76788730ffa21bc3ae831b00aa) (ReplayFast.packedGroup 6 0x3a8c06fc3ed1e0201fa065c8d51d5e01341d383750082225c1aa86e70dda3a8c00a80cb052a0fb4a7e830f1f060f5c2248d8081972354757804d074e0dd402088970dce1bb4795801501be0a3c03f8e1f030605d463885611d0a11a2018c0cb0061132e5dd8bbf1e722f1225bc4cb1a050136808804c88d340cc33884b6809b005402683058e124302026c04d277a5224182804d002a1c441a994c907860e9c30b824f1f5a11a426b8089011e02840578dfc89af1c447d686610826526a234c0150e220d4c1d3861729923eb4234924688d718b43748e1d014616646724469a936427c819853b0d11102e84f80a2860b01341e18015074e206c141801b297210da026d489009903369df8bfa809b0334182804d20660a7412f825704ba1df4a4d404da13e033400a83a7089201341ba836f06ae223a026c015019a0c1414e804d06d2093c235865b05350c1606683a709ae1874182837506de0b6c1ab8671096e102c4474305819a135c30e830508d118760068089011e235425b90c70ef911a6819832b0662493c390825f04ba1df425b84c7109d0c16066801508960c1406680150e1a0e9c85b88350c3a0db4a70824f04ba1ad4234461d802a42dc41a80cd08920e9c33888971b9a1872066c96b074e03341b6836f009a1d242cc87538a82384a066c01506ae1b9c37680cd1b9a0e9c3a4ca031c391c8614e832b0d411ad62cc854b081e2282350ceaf05320d54144469f9d4a10e41f6469d88723a94a75468986a6166460b46719aca26ba2afc55f192118762cc84688be31b54367850909f20c4c7d089110179138627093b08b6b189c235cd6d1606009a234c5b508d611a42328c5288d731242358e328baf4ca455b43c5a8be0f122e1cc2f1bb211846e845b59c6a393c2338c568ad738d49d8856b18ad161e83d868689df0a6c2778c4329fa1d0c279455f88d6118464644ab9d3e12aa290c5212269144e74f907d200113ce2af83ec82572f046ae401582560e9c27983751d5e1bac00a86e7078625ac1aa83f90946144c2798eaf0dd6005437386ed0f01144e1d384f306ea04ac75786eb008200543738d171d460d5c37683311b5a0fb4844900b17ad13ce09580150086097c12782571e56144c83c84f301c212f2289c12b04ae3cac1488015074e281c28987968a77023c2518e1c8a27080412f8587074e0a4450391890b2201e402185130a7610162168405097114ee7278e35096e116474f8e408a27144c05784db212a387229acebf0d0d0fce2ef83f289e710b4202841da12a18b41088686825704ac355812b0e7a4044958418f989a384a095c12b053a373409583c312d63abc44b835506ae1bac00a833106564e1c279818f053253ec14488350a6a375c20e845b1d3e197c34444f3a0a622747d4418f913a1a1a095c24f074e04ac50384790e7a44bc86784ee825704ac29d818f04164eca0c7c53b0256063c3a193b2831f404429d818f06d2097c0c683a707e2373c1c694e1049e37346d084f3025646249d887968a7704ac29a44aba0fa1a22095c12b0f2e005409583a71b9a44bc4b58e1d083a433c255930b27d510767189094810339542f88c971bbe393c6cc8d69038e131404082ef00b2107227ed20d0d050fce2e18e1084230c3415940e58d061a1404780a2802b0e9c00a80e504223b541e2cea306e908460729497002905fe0278d16820730ac6c184611afd03960818015074e0394a2f8ff681cb05fc1e281031d1e00541d3899b067a097c12e829b061e0394368821110ea20d4923843712820e2c7618d168423197c83e40e583b20e9c072821109fa02f41eb801b086d0f1608180150b2e433c89786b282ff3b5400a4103802a0e9c081817f04031d041d38291078a0fdc1f78ee1040225ac1f98c470da10fce4aa901c820700540818741074e512c76a8207040206047ec93b282071d041d3836f0dce3b7c0818201041616441f94103874e040c1f84521a162336a0bfc37502fe3fda1f9cee107e510760618748802b005420e853b262a14841d3873d21824ac4373849720f20db229dc41d002a0e9c2c385b5140e14ec5fd4587874e3a3c86081830dce0dba20ec015083a4c5429085d70e8600541d390c1219e3f14373836d046a161a2ebc41d002a4c542c98e12883b00542da812b108e10741e18eaf05320d542eb94fc883b16d40958743046a097c00a83a717f210742ebc01917f516f698e8bfa8b6b00549314587883a2fe21f9d3c90315005600a871307e61aaa2bcc0230026048a2b5c4671f3a393a2afc0a7016e084229dc3a70a760dd47e181830e260cac70991890e86211ca2283d68a771c4c1d38291140e11e21f9c015074e14ec70983f303f514ee00a87130a6b40442c8401587b2005226bc4d7060914761a9870f193113ce1a987ef1f9a089a12ac051080a0954216410386de040c0c344ef853653f41f744ed87ee20b41f744e19c5a34d2267ce451c7619c46da44ab9c1a30f42338df8892f1d0c577443d8b76284a00ac015092e10f42b38ead189910f624b84ab0b2e1d0c20883a7087a0d4c3878f63079a0a0c64c443d887a34244df8bd502622d0a255c4ab219e1ac43478e1a895744bc25544c18dfa487a255cbd3137a10f45a08131219e1ac48c58d0e892f48742c98e8e82f734946cf8606802b00540bd812b108e)) (q (ReplayFast.packedGroup 6 0x1114a7f43f9a19614942d7426da15209b21f8c73b2191092e5fd844716e9091e8c5918e8007091c001824a878f097c82943c58c5a0336a6980cc8747029c05486b880c71ac4051867d015a018a1c2c62d03010e062c7872286eb1a3c5fe436f809a4bec02689a086d30da429d90b306663874127841c86db07fc25089631c390da612e908c86670dd41b6811f0dda1b9c375833286af008c00f84a90a4a28ca1aac25d049e14ec108862d213e2282108c68704221a02199c53b0f010c862c985990e123b7a12bc44f220240cc05d823083034d6c34040a5816e02941a140cb88a64dec255404d809a032c6dd80148197060489780cb2439077625090ad004d032e5eb81dd009a0e9c0c08fc3046a032c897883f1b9a1bcc07d82b317c108060bb8e1283bb01340c0883f002a0e9c770811d1f86093c1a980cb00fa1c442c294b90506080400f863121ca2f5a0c0cc010099032e1d38ff3009a0e9c0658ee1023a3f0c127912f1b9a07740c08257004e384c159c93512c5095e1d380cb1f864ef400a804d00fa095c1338e750535099e31680cc84af18b496c8256830301341d380cb1dc204747e1824f06a637340bb8181004e023405682670506018ca4042679b460e5a0c0c04d074e032c77081811f86093c9de801525b218b413383ed1d7e0f2c27e42678c5a005406592d9074e3f0c12bc32b059a13f20eec04d074e032c770811d1f86093c1a993bd1b9a0054a6292511d7e099c15940cb8196095c0268dcd074e25ac70e853b03b9032e00a804d1b8e00541d3804d1b9a25ac70e807d053a18b40129387019902062548a32809b404400a90bb009a02041d3836f0dce430447a804d01020e9c065836e810300541d38081049e095c12f825d009a491c1b788d5112e0d5c19086e72182159c21d86eb0dda08d41998ebf08720da48a78f2301ca0d521b4cf83061e46a42b24333a182159c11a833306ab487437980fa86670d5421d833301bd0d5619584f2866719a473a80cc864b16540bac5df02e90ace0318277a9021982133c44316960a0c33386290c4e089c35b40638c5a039411386b8809b01340318255a25e050a100c24f002a2c3c4758be880c7020412f804d0e220da41d38219072e0a0c1d3843700c6329a026c015217601320eec62d0d021a1c1868586817f4a1c2d7404d8102097409180bf009a2f5c34f94210bca3f4c1f6417597fe384205fc08104ba093c026836904be08d400a83a709da1cf40918219004602fc1c28bd72a0218c499f86f11c2648745ac8f57287903ee5838e7124c502fe1d3804d0102093c12b8015017e03ec27740bf874e0134276873d0102093c4b5825d06d216d405f40fb9e56077424284bc809b03ec02681750402433c34e84548403050c07dc04d12d60cec1958015087e02f412a8266809b02044b58175111e093c12e832b05220054026848f092212b46a584f4809b0e9c10085950e7a01342f2843507e10136040896b02ea08042ca90c10dc6433c44780fb01fe0b3434e8e7f0d060132100c2010a8e099e040896b02ea3374447420181020cac1458257074e097c4b58175111e33d407f820104ba1594822833b06560b341338d170d0a3b0a133c4df017a09562ee8bd684031c34333856509ce3e9a0bac08104ba0e8a0a1c59511e9037e15984fc81030e9c1ba8081002a01dc7dc4081a92e020414e40cd89461a1a065c6e721821652040ceaf0dce430414c83c306561a84757835506620acc00a86eb074e02042ca8381091e197c34180bf80324872040c3c306561a84757801506ae1bac37386ed074e0dd422191db1c92018ea808bd6809b1f4c210401580c6013400a83a7092e0204503858104160a44147832b078e0dd47578fc712d631c43f585d91289020683c807f00820dd2031c04d002a14ac1d383d9019602041bb83c3248e53241a98711046a0a441468ea307da52e41cb83af220a01fc36681490c2e4ef412780a1015202fc03188eb1d7e198440d8f231f9a43e431680cd01be133c6da8d951c8a3754465832481bf037c7c58459101204ac2658f331b8236746f08c9b054a415206fcd931c5e09dc71c40cd9ca6365c72382771c7d020604080cb9daa01341d38ea3078a08041ba40818102013400a83a712d63bdc12f901b04ce1b9c37580cb030605d42b086710c89032e0208d16810302040268015074e25ac12b903b0662132437386eb06aa3a8c1fc83ed052a0ba4a32843929fa0ccc882888b0892060c6b94081809a032c1468291008623547958015074e02041b786ed0dce0d5c44b8e1f019a037c0a18e7708d1050e21c81430aca079c12a42c188b238e20a1c14302fa156c12ac4a10bc5037e1f685771d1606142b0856d206628ca066c04d0522010c1d383c501bd020600a804d01960c14127828d0522010c11a88d51e560e9c1ec8ea306d224541f683af09ae1b8c386861d080a055c03c8183023a22840ba82551cee1114819906d0efa3c8c29a808126ee13a416080cd08ca0fea12ac04d0522010c79580151ae6158c742841504aa0b7a20ac3af0e56105427484df1116232c22f82c0880b1c341d78f2b0d9a01fc05484050746113a202c61d080a259230ecd23178e2f0c79c8bbc89af0134065804311aa0054127891506d20e9c26b8183114205d47e6856089af013406580430522) (ReplayFast.packedGroup 6 0x112410985691e56493c61389cb08b6268a254d5010e26165c78b924f28d600a42c783b309ad04d61a98397100604d2253c27f03351126246828f0da9028e1b78fc3201e0d4c020804d16460474030844501460d0c13d8233089212262828bd688931c9c7fd8eb30d8e0b7a222c01f011e02849dc948505bd0d0e051844886172c8c1a9804d298a52e4a43827b01461982158c6cb0539098e73a8ebf270e157c1c8406180c2028c31486e5285612a4253802704f608cc158819b07223f1c0a0893d0525066e8de93730b5d01862c394808083066c1b78353009a01043878283242e00641c981e30c4e1bbc0308b570aa619b435783d280c3013400c82830e1e189c714835307260ebc90b81e30ace1c4c5919351290e04d4447806125b23f348c481fb0cda1bcc34586ad0f2a4bb460e908110a904d61a98393009a403c7b785e281033ce432b8df480830104026836f033602041858353026a093c29e813b894218c48724135809a0dbc0cd808106161c44020856706a6403c7e194e50af21c9c31886ef21ca2f5c09d85d90aa239b409a9373203d04ee4ba8609029640b2040c36f1646066c2b38353009a04ec38894c529720514040948704f61b647e6802682770104358819b0e26013413180a1015a0d0c09d931b18d24c7483981fa827704ec13180a1011e2f5c27f82de84c701341b7819b008204ec64f8bd70de6159c1318235088a4c6c98e81fb258a0ecca35444596461434222809d09fe107c6748488888b093c5918e1d004e0dac09e90d684c701341b7819b008204ec5eb8b230d62159c1a9900f1f860d5c08e87270572009c222931d04c607ec3478d891b82326c161858e888b143404e892a82770dbc591819b0ace01342e7813b046a111400d801f011e02bca438935129e11545198d2d04d60a342a58301085a37d4270892c8a9713fc7664445808204ec1b785cf0de6066c22284a1111d111611a8567023a04f486b818b06024c741468391075e4b140fd413b86de0104591804d06a6403c08e8357027602840569487276e0d0ca598fc705390d5e13d8295014b029498b8f6f26ca08ca09dc4a1004d02061a9811d0c3a0dc2020c357009a0dbc0cd808106160d4c020824f04ba09dc31686e90ace2f5c0ce81a900c60da409d4041809a0dbc0cd80810616159c1a9900f29ca15e41ab8bd706d2048c0278041091e111413f829886d3006c00780ff0292339447d8ce1203d0d5e1b7808102bd0c2e38981e9265e298c6dc892526721a4c2a5408186160d5c1b5808106d22f5a185c357049e0dbc591819b0ace0c2c0319481019a223a1abc36f16460134807811d00c6039406f827b05320a5403c846881cb09fc9c4829481030dbc591819b0ace1914127808106d604741ab808d011e02b40578fb701c90d5e5918357129502061278b230616018ca40824f0a4a0204447430b827a18740c586e3051a037c1c8831306161a0a322c36f009a2c8c1a9900f023a018ca4086290dca18be2528a32899301f426493108c53149c13d93550465187609e8ba5051a062a2f1c3970abf3f1c14940e781ce51fa222c4210889066e1b78353009a066c3878283242e00641c981e30c4e521c7be8ff50f2a1a0a0afc3532a0212941b8824f04221ba4371900b1ffe3f840af9394833701340cd853da8d600a42c781ab07661bcc94c419b8de6066c026871510d2212c29e87150bc618720cdc04d06de066c38a855f10d220e41a99501094a0dc411a824f0c72183c108455f90ce39ac437875d17de2e2c5b683b3216a157c2ee45e5882e13ac75d455f89fa3bea2a3cc2117c651c499c946e83370dbc5918353009a066c387828327da485c00c8ba503c6521c7be87951a41066e026871b10e61ff40cd84358052163c2af81aa833710d4026871b10ce39ac437875d0a8e2fbc5c585dd09420da425287270335151e02684350e36151c2f28b910c3b091c5c08b728bcb1c6c434884b0bca14f629e8b8e8bcb1c6c2f1c8671cd621bc3ae85dd848e4ab42ee4547894201341b484a50e4e178c5c88b730766151a2f1c86f0eba066c5c692711df221220cdc8671cd6066c2eeca9326722ac20cdc8730ffa21bc3ae91411cc607ac2758f9703350fee29283fa886b10d458345cf809a5314a5c827f26e646f481b443586de1c6c437875d10d22c8c21a8c21048e498c2dac6c109d606ba2c7c9df0b722aaa2c3c6e9276d1616252824f04222c8c1a980610a4a04f49ca8fff02bf502c0af4435960e2f8c4248417086915dea678e610adb0a7c0c894f48a9b43fc2a6455f863a3daca35455b8d62389a2a5ceb72559151e6f885358fc613f62df84f38d161e22247c04f091d13bea8081fe89db157c60a43858a0a12f446482de84af40cc12b8025070913a612f86430dd60dc2267d0790522133a26bcc8b1b5d133e28886d489970114241922100fd13262c58727287112ae03d8485090612462e7820f0c19123e0238d0680c718bc0314469a7120d0a232d0f7004d11260668026888f3a8c39384ad0c1a182c0c18cf30ba2165a222c4150539110e31380690b0d10fe7d6842d0dc6033221ad0dd271e3aea1fdc4a51ffe351c9c58c8e8197095c1fd862d0195108679586cd097910769278292882b493c1a180e709791016318854a80c7028c031808d01c90fee8198257081e))) (q (q (ReplayFast.packedGroup 6 0x1041b740cd800601341b793bd01ca033412e836b03fe0db40738bf6819b039403186b106de0d4c9de8003009a0b5425080cd023a047c1ab80270572521c46d890d123a25c4698896e819b303c35880cd243a2fdc24780e7824650845c98ab717fa4d842df831d10b50396031804d06de4ef4001900f046a097c17640cd989a165c72c40cba9ca15e4388812306d203e41ca8f7d07a6079c04e9345019611dc8af4063809a0dbc9de83530006057c07384ef023a047c03194810032033470e888f01ca0cfc264921c867f10fc20a829481cf057c1b78353277a000c026825f078e1884a33842301ce1b948f381fe82bf0dbc9de900f049e0b540af84a504221ba437193b70b0908062bc94e504010c2e65384450cc2009c1a184130812526a176cb7517262adc5f88bfd25822fea16ac00303fd0b46a4d93b908c90b0e12f83c70c42519c211842b1a2e0dc437588970856191a119c3130335089e050807e84331c2c39d871e81ff0dbc1a9804d0e1647f41c08727043210dc7708397072a03fc25342138b5e079405f41dd8a3e1c9c871819b0a92407a0b0c27b04fe0c2a081c35329ca0aca06ccbd517ee10cc5d840a586de0d4c09a839706d60862020c11d0615006613d827f01bd000e00193bd06dd000e02080030f420062001c0411cf6010412f8ddd02c2036430b872706a6403c026804f0846000c08e80d7014a1b1c1c18cb3013a0234a6e81dc814b108c0278103014a1ba49db833881af04740a294b901ae09ec18540a5809e1c4c0818213231207ec05286e50c52022c0478f87129e16c427585bf1d71084e08186f30e26013c38a886f10ce1d747358547014a1b9431489190bba256a052c04f276e50ac01384b1088e09ec052829282071bcc08193190f3216e42b78a3e82071c5443788670eba39ac0d585dd0051000e020842304be0364807804f1bba058430b872706ee1c4c0268aed024603fc07c80030c861b1c26585e119664e5404e832d0a820c84109819b275a0e2a001c04104be0364807804f024603e46ee804d00064e547be8fd12499000e02687130082097c06c900f009e0d4c09180ff02c2539415c8aed0846377430b87270c660d7437793690de2451c2cb8c4d0e2a219c4398e6b0ffa10d4a1585af0a8e12b425884470baa183416a8c6d154a170c08184ed006a1dd400141dd81161c4c49a85911a92361c6de8c971ad20b0c78841618f420102073c04f0dde345c99f834304f64d442f182330a5211a416880e681b3010412f804d1fde0002023c30919610106020804700320dbc051c70f05062252023c04106de028c06c8047215214141a9804d02c20e141c383b70af2539409d82ec808f036402080a306de07741c28321044e1c441a9804d008e403c19f838704ba43e4203943e808f15e4a7283b702760da48e5804702450e1e3888353067e43e4632438586a614046c28387088a0e121c3c5010022109c03b9441070e12321c2c2df0e220d4c04e84bd083e0cfca728915024604ec07c8e36867f403c653888e844f003422241dd86de0d4c05180d9297209ec09d8bd681b30104051836f0e26013406c856701f61cfc28290eb071e082459183d1013a0e1207dc567009a05a48c48b230a0201f47fc8b310926107c10a8da1044d036602080a31966126c02080a306de2c8c07d83d101b20e1419f854c81b3027406c854c81f70dbc59180a306a61bcc38a80fb10d2498c5eb8b07046a212c309900f023a077413d81350dca1b8ca15930f04650e3e3898567265e298c49281e926422e9c30283b30d320a8c2df8f0c870f10ec202430b8e220d4c0268b23298a0514a4393730cc22454013840f0ac90ace87284130f810806318918681470804051804106de1c4c1c78257870e0a2c73a827f04ba0d4c12782770c5a1ba4026841d06d6048c1598257061510761c3828b08ba09fc12e8353049e09dc3748ee1028e043c12b83212046111466c81e51bfd0e3e10080a306de1c4c020838f0d550b662828ebb05b10e3e0a3836b202e050a0a3c50104ba093c1a98ee1021e3fec222833f05160d0c477814708c60e447b8810a870f09741278353009a1c4413b8397072618b40a49487111d0c2e770835304ee18b4026801b06d2460c23585f929190ace770871106a610dc10c8369203e4dcc1e9856508f608b4368420186de028c020871303030974127804d0402077c1b5811d0a760d0c0c0948726c9077e2228343027a2e949cf83910dc63df40ef8ebf11de1a0a100c26304ba093c026827f05160a3422e82b106d6047429d83430302521c159820127290ac622e8ee10e4e043c78b84450b2233640a0818a84c70d4c02694c529720514185827f023a148c67140a380820dbc051838702ff1c441a98fc3201e0134a72813504c6107415894e50e220e3c047867b0cc205fc02384bc883b09fc34186851ff61424280850511da095c190814b1bfd0e2e2ef887c870f028c1b78fc30e4e0d4c80780410e260134a728263070e04d4371868305620e2c1db8421083a12f21c5cf170532493c25e8485095623d21c3c727070e1b8c1c5867b05620e3e39384b9096a493c0238f171f590e2ea8084891ff50e1e2bc95011d26539413182110d061bbc9f8849f07160e3c1c382b18a021b34158438789520e1c1db8f17051e124a1c3c387097a) (ReplayFast.packedGroup 6 0x21ac43789b510d21f9c3eb818316e62bfc5a08f55036e3aa20c1c86b006e046c1d4818310dd05be435803702360ea443789b5033605bc610419b8752060e19b81df270905be01b811b075221ac43789b510d21f5c0b78dad05a105be1d483370a0a060a01bc003006e498c01b8afd023621ac43487d7167e3b3c6d68ed88237000c1ec816f006e066c43588671cd621a43f387d70de6046c55981af150a0efc7aa9035036e500a0d7c86b10d220e4474861310de1d744258a9d14ea1a3c937942304764b2c360411b90d621a43f3883924ba2bf430988e9023629f4569419b806e05bc001886b10ce39ac37982e505da0efc0cd89e9206a27aa0b7c00302de06bc0eec5bb289e47aa0d7c16f289a47aa0cdc86b10d21f9c92e8afd294a27b20b7c50502de1a2c903416f8a0a00dc43588690fae4cd40d785bf15fa481492e820b0bdd02d628281dd2152066c40082df093a0cba037c09b084e437201fc68b1fc900de00180b510d621a43f3830b006e492c92e9459046a48cc1d4833105c209145bb403786160b5405a886b10de1d7443487e70fae0f6419082bd075201bc925925b046a05bc01f90d1053e2ddc7548fed036e00dc2db8a0c82df21ac4338e6b10de1d74418861124e245c434991910ed617b493981d300b623dc0b7403f887a00fa190c47d24ba492a185c30b075202d443588690fce35348f59459046a0cc4170824528e10c2e05a84a506163f943458d4d1afa51c2185c2d5016a02943748fff0b7e21ac4338e6b184246445f142d580061a8c3a08ea7016a47ac92e82d50b762ab216ac0b510d6219c43487e713ca279c4ec89d70c22488c2db851513c6402c0c88f5513b502d67cd80b485a3280450a869b1d9d02d6168901105aa189c05a82d915b2497454942ed93b649744f742d990d621a43f38d7d284a1a2c3a842d590d621a480887e70fae0b5405a82d91d9e49740db8f5515250b6657f8afb211e2b6205ac0b51599080610081ce85ab4044172863305b2516492e8a6705aa423c4ed42d993fe27bc8478a0085a342a416842d593d622bc168c505240e1a2c07d8a5f266903ee10280fa858742c48b68da5226a1a9410688ce857321a443987d70fce1ff402a428b853e0a2a159c88723650ac600383ac85171a2ca1a42738c4e22fa131d1ab0766217212fc29f1385097614f91aa84af51641a3932d20264c041dc915d1d6a1a540e8923f2885093e14192e083bf1a2c9eb41759fae40cc0ba41358416160409a925903be01cc094420f867a4fda100d25d0b1d079e9918ba724ba312a0f1d1cf15f10626007818883bf008c68841478c56051a0eec74318a9066e3a083408333020c0cc40f58e86325202bc05701e902860508c76831302ac6a340bb817616aa0c1d16d0d164e120c0c829261105fe3a1858123e905de3718ba5067105d638887a30a9230120b0c33d1e31057e305853f0c19051e1ac95208277048c1494135841616040a2818882470fb40bc8390823f0fb41c8820b040a3f548c2814e823b0a7c2ac410380be509207fcadf000a2b5207dc20d11dd03e626d84e72031035e252911f29fe139c05c810881973dd47dd40a5894a447ca7f83a309b60b7a036cbf517a610cc5d7406389d63bf202ecf851e6a0aa2026c3ff102e3f72020ca3f0a2e2902001c04100061c34026836f06a60a0c1c9948700821c34141881b0269000e020800321921c1c746872706de0d4c14192171dc203e40bb937480070104026836f06a61c3c141839305aa000c5918ba5026a521c127852500d9000e16a804d00820dbc387835305060e4c90b81e3075e000c9de8b5726ea1474080805d0dd2183c313801b001e1c9c2d985af1efa3dbc24a85bf013a083c2f880a500c62e82052c3750e69018e5628c1313aa29c418e8c668083018c1b780d7008252e408e8160808303ec1b7835301ae01040318709014a09fc9de8edf1f8a013412e81230a46032c65340fb8082035c1b7835300c61c24052827f009a41447e181dd17ad039e39391fc81cb2f8c3469262819b1ac41238e1a80c701047e2836f277a0d4c38580d700c62c8c1c0811d0e46060ca708b3105a1018e031836f01ae0334020870b06a63f1407380ff0401035e02080d706dd018e02080cd00c603fc5eb4063819a0dbc9de80410e16482c07280e71646018c08e836b0816006409a40e78b264fe2072c04101af1c2c6548ee0819b0dbc10c804080c70d541994061885a4ee2027c893097101061b793bd06a6018c03080cd01ae0104127825d061501061b7871106a6403c09a827b04fe0acc02082730af2013a06bc36f06a64ef4026825f1bba190c9ce83db09d2188c31280d702460c841b440cd86de01843888063277a098c161825702fd0186031836f277a000c0308cb324390186031836f277a000c066806104be0dac80b80fb030254041924061819a018c026836f06a6000c072811d023e01840ff40e5819a000c27740cd80c60dbc1a993bd0006013480784e9049e09740a3843f088a0d0c06681df04fe0a2c14682b0819b165c16c83fb0b2e31340ba406386de0d4c0018063019a0394127825f027607fa072c0e506de03343888063026a09ec13f80410af2039c1398103009f013c2ba40e7819a03941b78711026a09fc0018353009a07fc28f90570336407c07c888c8083)) (q (ReplayFast.packedGroup 6 0xa4c0b782b3007f28848768b1903ce497401f81ce85670ddc65c8cc7194a1ecc65f42938e863f9c1c882b3052503b612a818f024a03b2176ccd103d23b9462540ed81da0a0c897835521760ebc66a811f84ca1f8a076c7431fce047c0768370823f0a0c2b383710de61c54437875d023e0c5419e8cd50d360994361411f976609fc15980bd0e863f9c185811f039e327c176858e86e344bc1aaca2119a90c0e372830286430ddc6f68da919aa1e7c69b418f86e244bc0c742938526053c010800f04d10aee89793b484f7333c66484591995099634d869329bd07c612d94e9066207c450b832105260b441aa41f1a3a609ec13f82bb0c420aac1328b1680eb01d40f843218e220c821c2c0a50c423ffc13285248707137c305413786b604da1aac07306a90e0682593f108a210342d64375a7e2506498584b486df467c1b74371a25e165a1b7c4ff1352109464e4365a4e217b48c842a1a1e24a0415083f51f090d061b2834086db42ec19f42a1a9b24a0415083c886d71c3c88682830c3e2d5a1b4c01919e2037a19fccc5067d0d96130913686af49049ce83559a32009a1a9d2411fde27049b580510f1909861308352867f490419e8741203a1b5426d833f0d7643fc9b8827f065a048c98343538506387c44893a919f50d0619e87410a66407436a84db1a3209843888cfb112227040a4937107290cfe31088cc86730f140138cfb0856414a192c70f0c3e49dc1418c0709ca0ce419588b30d6e0c9468a878c86730a0c30f870f1c52301c9fb8cfb0806190219bc621223d0cce38590db226e187c141910b1c52100c67d4043808605f44af432f884610ac4484309a9ee2ab2162cc6106120b1465e4325879a052c1c84295867a0acc3a18bb311de3d7a116c33d0e821c4436a8521203a143c35388ef079a052c39b94b307220a54a08822c86430d6c9d342958296076ca59902081d302f447784d5046102961ac80a4812f1e54967407180e2025c074411f8e863f9c5d98003021202f4459827f023e00840078269052904262e9849d02110c2e054849f09ee0b7a0adc35904f6089484b815a846713ac7114213850608cc08082130e160c0e37486ed16ad08ce14192170722118c11982ea826b082c00180e30269087e1418cef0e1e05142c09251043d0b5e86e84a51d7602642638e85021109362e2846e83fb3a7c62284ba835f189c16b40a5849a07f201fca791db621a44258ad9007e2bf41518a3125862bfc34580b4807f046c01f84a5035e0ebc05293950dd2040480542ed9db621a4379823f06ca39c476c42e593ee27e42e3853924ea4644217868b297e27fa16ec283242d087e737821e85b3129475d90dd042200449c742d78e1e0a0c3ca8664835f1c3c31381af04210b562cf90b485a30d64a6d41378a4604da0ced5070452301a07ec2831c3e255c448819d01f90ace10287368553026c2138d0684af4ddc1148392833b052490b40c7850616040a2934f1cde067406388f8843f3bcc2b0844b0179018634785b4803f003400f806083e30f4ca5941efa76e51a405e41af80420d6413d93748327128c5da40c381863eba0b7c2cd053104ce25283d4824f128c013406b990201ac61c40ff987a032c64240ed83ce384a02bc4a10ba246c46a8403f9df613f483b40178006005a01bc577223e1fb434582b2802f05bc01b8001024e0af401f80ed0df2320c38b88730ffa005c0f886f90e2e21a443387df1906516411d824316aa1f9c8ad87d7215e0d1c37c866f077e0b64a128f55251a0dfc30782a90326218402b87be802f00dc37c871710e61ff443387df1cd621a43f39459046a320c1a382bd000219bc00b928d01fe06bc2bb8e61299e50c442280070c22488c2d18132835f289445c825681ff1be438b88671cd628641228a2e81db00fc09382bd02de409443580ed10e61ff407f82b9162903fe3f387d701da00dc000866f002e285450288b707be0f746f887e31f463d6c0678319038e1a5411d8f4e81db00dc593403f824e0af401b816f000219bc379871710d2219c43987e71cd61f7c3fe81af01da00fc3488e61299e0ec49ed834f0b820f7c1ee8059043e0bd40678f4f0366280434a91b2807f12942bb8ae1265a00fc07f40ed80022b5439280ed05b20644a7941af806e1bcc38b88671cd600045648ac7076642d43f185bf0d161e240f74127806e05bc00086f30e2e21a443388730fae1f9c73587df0ffa049c92e854f035e320c16883df037622b44f58257800a095a168ca8f1542091631382d8835f2764540805514fd049e0b780370de61c5c43987fd10d21f9c00081af05a203b416a812704890b5601b801714024a644eb42d18fce2b942bb824595c2263453a41af95922b4c5638c0314e504ce50f8a4f1cc2533c9ed8133055203bc3ce416f82de2f5c0b786f30e2e219c73581ae84033aec25c81df813610b20d7c037000206bc6a681dda36613f48ae41af806e51ba0cdc4330ade14e20b7c73f006e14140b783350da61a2c97d87e2809742a4282873f094a1ca475d84b90096026416e82d70da653d449881a311dd05be0b7819b006e51bc6a681dd0bd627920cdd25d23d505be01b816f00010626313806f094a12840348fe529460abc01381890f2a13d48014183a3e229da0b7c201023712941814037800605bc01b811b0752) (ReplayFast.packedGroup 6 0x421413c825b22d63fbc7538729009a01b48fe86b100060f3c092808504ca4bec7134085848e33b2036c1250c92001c9858fef057a18cc2cb8c4d1c82361c673805b01b2226c055869b29be3d9401c888d010a08748a8824901d60ffc7e5404d84b61924842916b0e52001c9858ea70856459c37186eb1fde094c13c80030e3e02fc2b380e90002095c6d48d771c0a021410e806d00021c6c437883110d2219c07a80f3009a2dbc5f98a351719013642587d700b610cc5d68aeb16c210a468594630b72013207ac60f01ea231452a8a5302ee1a3437a945c81eb212c3eb8bcf00b61bd45b38bd115e64f74754842928c61684026c039009903a6003930b17ee2ec45ea80df8866381205fc00704b63fbc8b590850c92384c2de930b000602fc1da81fb07fa0d2470280df17462f3c22f82170d1a383418a822b1c35037e2b7852f0ef62eaa05fc0070b7a2fdc5d88bd508662ff434686b11c8902ee8b58729000e459c371871f08f1021e02d8087009902ae34d8a2129be15647b2409790263e0203cc34106d901c68768017144101460018afc808f136461b403f8dd21bac0854025858a011a00ece450582394a00cd33d27c2519c0018019005e270419c94670006006401789c10e2244bc00d8011004a056c00e85430ea50066920807128ce006c897833f064a144c31083690032037c09e8141079602ec9c4813b1a5a0fb409181a500a202fc01f40718c42519c1a9925105a20c9406f401d804e2244986401b800602ac1d783cd00f2006c0179051003a0cf419d88b3012e03d200ec071000601e400d802f024a414405583cd07960ebc00e83a9092e02f407480978e22025a00ec00300f2006c017871101560f341e5801d017a046c04bc6270506025a08dc0ab075e01e400d8003005e01c482880f5824a03a666a811f144100760018079003600bc092871101560f341e58743041a224c305815f0ba2056c0d48137003901c600d80ab079a0f2c03883a90586125c6314071800601e400d802f024a02ac1e6822d0d4605d40d481370e220f2c3a180e90a2208340af815b003b01c41a1401b80f202ac001800d0036519c090801d023642a407a411b8752527207ac0ab079602bc047808d1f6e08c200ec089001a023400e808b00060cc43a682690d92430c457407981560f2c6d68079015e023c0469479046101e61058dad01560f341e5874301ea0524118814f0c1a182c2c084e70bce218c03c811b1f6e41ec14e414f8462136c05e80790a220e8c221829c829302ac1e688b301ea082c6d683cb0e86052411841358362321207ac0ab079a082c3a183cb11261834305858109be16a2055c74317663f9c07a80ab041625ec19e832b026a06b40a088b3029208c4476838282932394273860a826b000c045801d011a0034044946704d252dc86188d08157000c017801d0036023c055814f272a084207acbb30e2242cc09a80f5040a05241c894b3131e09fc26e80bc829303d41028743216604d40a483ef093e22ca0a4c0f5031a42cc09a8bb307d2087c13f814909fe4c1a0a4c149031a03d4102874317663f9c859813507d2087c13f839906b20954302855704be475c1a1425f84fe06345d9930684ab2ecc0c690b3026a03d41f4821f04fe15f4983421f893e3e6207ac7431fce42cc14a813517660fb419581ad029623b405e84df01e906b61c893952a3200620c6c145041616043c5818c826b06b410f8134835b1c443a18fe7035a1bb43758780835b000c09287431fce3f5c38883d9203e0e4c0d68e7500063354a5b8139064108ce1df83a0844f0a8c4158ea8844b0ecc01591ab24ba1f8c6f8875b019e071c17c869323c5088e29885371a39079e006822680ab1ff43ee87ed00a9041e3778225020e01420e1c2ef1b6106be61a8c3b0b4e309201fcf0b231200fa0cec6dd04be1b5a0c7cfa9017641ea0b9c6c1046619ca0b7d08502d7188406b4161846a516209fcc2302d604fc6148167183d04fe0b5813f1831050e82584532832346a080c1f325e902a6229845101523ed2041c0bd1f320764a59404199ae330a01fd3b107e500be01780830082115c12a874302c20dac8b5803f020201dc03d94e90522049404e8cd50d36099458c8e1b11e62974358867f044504066c7837705360a6461e82cd1b523e143d787651c560b6c642403f86d600fa076d38102e50106041802f060644bc07682bb02860c943798597189a362c38a812510ce0bb4735882329be1a6c132919d234e38541d785bf20fa0e4470081010c9a34cc2d781b700820b949ee946a82871d0c299833d099e0a6a076d12f0b2e31340928a2119a1020e0178083051a53a40c74083805e063c725912f06de050a01fc36f225e05a42ca836d27c21042017c2550e863a5c01f818f04aa00bc1e583cd00f602f40418291067a0cc41d7912f1f7a0d540f38cd51c260c2c58c811f08fe06748614083875e44bc1aa8cd50fc61a2c982811f088252fa01fc2550e8644bc7f3803f19a900be0c7825501da05bc1e6829311660f8c1f3833b067a0cc418a83cb09f60ebc897802f19aa43b434d8b19023e49bc92e81af15f900be25f8457144232e460d8ccf19560c0c0178999137d00be080838d029e33d46529411196a020c0e18cbf005e0bd46d3429381da0a6a0b7c743225e0f641c88fe70202)))) (q (q (q (ReplayFast.packedGroup 6 0x4e340c880428177002c6a691b300b60c2437f8037160e01e493183b922ea0a7c00191eb1da6446411a91e080f3002c5eb8d4d007e51c202dc87f0fae00dc583800b1a9a47cc02d403f8dfe0efc398887f0fce50942b68f54806f002c6a686ff17ae00dc01f921d238e0c24a3883bf00f21cc443f87e7284a3d54a52829f032253d49314079806e2f5c345833724c61a3c80e8c20807f002c6a6803f077e51c201fc03f184201e434587e280f3407401b403f8016353437f8bd7234a3b5c81a87310b7e13cc9314037801635345eb946f007e48740008621006e51c201fd46f007e1c9c00180bb075900fe0058d4d000647ac1dc86ff17ae42b48178c2106ae01e45f180050d2621fc4408ed322321f5c3f08235062a0c7476790131fde190c184810d025a1ac401f82e11a7a389a03cc00b1a9a421489b8309046a0c747ca4043801635343828bd70a2a1b6c28c851b201616cc93184950ce621344288ec50fc21ff43f6800b1a9a0d1c5eb859b075251bca3883b123e2533c767915b1e620f7c121823b253e0ada005c00b008640bc90e886b0de6219c73580790b7e1ccc7f9872e80f3039493180e90d322f8c0058043205e487403c830928e20a8c07a946f2356016a07ac0790086522408591ea81d303949318bd70016010c817921d10d621a442587e700f20c243f194710e5e19dca4491ea81cb2f5c0058043205e48743c4868b1fe603a203ccbd70016010c817921d10d601e443385211cd651c4397946f0a6a42d203cc079160e498c309800b008640bc90e9169046a03d4072809b236903d603c8b0717ae002c021902f243a1bcc837841710d6219c735886f106221a4425861301ea2f8c878869901ce09ac721867481eb00843098285028e0a7c7a08675092a1a2c25a8a330a0213e428f815481cb2f5c02188c30222002c817921d10d6219c735886910961f9c379852501ce2f8c07289050e521d04a3780f50b7e1cbc39940f597ae16bca10819106e651c49c6834923d5039e67b8c7281cb2f5c02188c302221c3c293407997ae002c021902f243a230c43588671cd602ac931807917c6436c30f8d1904a610ac29288be8157012431094a3055e4054215852480f3002c021902f243a1ca43a0869901d1010e0058bd71842010c90e80ab17c61bd438b886f10ce1d7473590ad0d26469c1b292730b7e039418480e7160e1ca403c8745070a45ac0f89263231224fc49d81f481cf039418480ab17c63084021921d0dea1c5c437875d24e213ac0058bd71092045c20b8ebb24c50396021921d01562f8c37a871710ce39ac6109171234e074c349886f0eba20c4434884b06ee4ab4a3782a10006498c8f5801924ba2c1a055c0ab00864874610800b000647ac0728b0724ba0c2407a885324c50396a45919f226e098466240ab8156522c05fd19f064902ae00191eb00864874583925d24b60c2411a833127ed01e6021921d1842002c5eb8315063a0c240b7908504b60b84931811d17c5010e03c8b07184244bc0558bd7215a44bca3793f9000647ac385947109420d2405f823522562e6c5f1831505ba0a0c4a085490086084a05fd12f0e5e51c4a37800323d62f5c07291451f46064414f94f524c61a3c15180bf061103963f687e7110e1fdc99c83dd17c60c549fb40bf97ae42b4897946f00160b9c170809b062a446437d86fd17c604642c1926901f902ae5eb90ad18421bb41a2835b022218bca38872f1466498c24a849d0d1e184c91b83a117c60a8c14182eb06121adc12c88a280f33084a4580790dd60cbc320407980160ccc5f186930df6490400191eb207251bc38594710e5e468488c8235062a0c747f7830904ae0b82005c00b00b7000c8f5400b81560c2405f8be30e4e002c02d804d24162c1c424921c80b702ac184872700b602ec583405b801602fc5f180ab0612001c08c870128e20d2439383770c2251543cb843308361064905921d0e2e4894169950f10d208ec17e805904e21f9c43087b122b648e2005c0bf17c602ac184800702321c04a3883490e4e013458386112256090c11d800b08ae47f490e8717109221a43f3886122b6146428d874700b2016ca87400b81560c2439380e700f230840268b0728e20d2405f8be3225608ec12186110632001c08c837717ae1e5c219811b127e24ec08f841705ae498c072800b108620f4425885902e5047e308870119f23c4c41b85190a361fcc3a587670ca9046e3cb80bf17c602ac1848007023210cc3938c21009a09345834119823228fa073c727017e2f8c0558309009a2c1c08d8c2101ce2f5c37a821720c621242f29262823702ac184872728e20d245eb84a1000e01e405f8be32416515419a921d08a216448c486f51dce37447bc81bb01e5039e8fe921c81570d7403c83d9057a0eb203cc0bf17c62f5ca3783a901560c24a3890ad01ce487492e886b160e21a400c807910963084a6c9262817f02fca3783a90156042ea38810b160e44bc90e91ef2675042e184925d219e487207acbd7094a3f9434580e98e5e1f8a05fc72717ae02fc18491fd0506001c387847901ea03a40c4926281eb4ee49db8f8708ea41a2074c72723fa487443580bf06124214583872728aa3084434886f0eba018205fc3d9057a000c1d640ab874e47aa042c7070e1a165a036c9ab146e0454575404d8006) (ReplayFast.packedGroup 6 0x23cc545408fa20a01dc47980df150501fe867920b0d663a3c19e8741090e1b5203bc09101d9011e046808f015a02bca484045811e049a012c28f0e821b5401280450e820fbc08c80470a16079a023c0dd061e07646318118804b01141468025078631d418884db00ee0374023808280ef011c44288a91d3600ba023c12511363352022c741051a00941ec838907ee043c63a80e10622136c1d4820f0f1639d47958737017a4dc4045866f026a372464288651b51009602280e500060a3474780252546011a012c077051e0114140802500161d0c10283d707dd01de238804505020094072828f00060a3474783ed07ee44dc3a1807107ae35cc09b4045808a03940018e8f008d01169208e5f004a0a3c1468e8f29fa0a241f7921b014e0c443a18ddb008a01fca748e8f00ee005c5ac8e1280ef2fdc55b8d7501d21a4c6bc8dab057e372a022c0770ea500960728003051a3a3c01280c5051203d40228649008d03d6053828d00fe53a402340c581ca000c7478221008f01c466a402581ca0ea473a828f00060a3414080470cbe44dc1d48f2b1d1e0f640388c61004a03d41f68cb5198632fc668821d018a1eec0e58a650cde20d478c817a81eb0ea4a498e8f01ba03d40828563073503d60ed80f4808f0a3489b828101ca000c02383e501ba0ea479594931d1e01c46698921110a12e2023c28f051a44dc14083a91cea3caca49872701ca000c74783ed03e201c401284bd01c2011c304818c83e30a3c1469137075239d4795872701ca000c74784830c1a01c4012818d94ca33420c0c97727fe1822091c9910246282a04ec09d000e0b820a3c699157501460018af2807b002c01e81471c4215cc37b856f22921e64028906f082e4bfa0a3c03d1c4200f400585730ade1e6464f8d012291014691e8bda807b1c4c01e85bd007a002c0a081fb0d1e1c4c62687e324de0ebc18a897b028d00f6116803d00a2115c0058567030206344a38a451286025c1368bee831b115c0a0919f17ea2524523894d012d060634c86190dee21ac99a886f0a62489a028c45700162fb44a88953149205048cf8bf9031a2fca01ec22d08ae002c2b3801710d613fc4338e6b007a25444a99321149237145c7805117e606345fc897f0b7e42d45b84051802e060492d8050830308d4127403d90d6219c735886f0eba20c4434884b1072002c37b84570b36159c83788e903e200f413682310d1e0602118c2351b72093c5fa422d88ae002c2b38bd1045a09b45e9422d947e24cc4978096845723a457e421f837a45c2109c3771341025e435868f24de21bc2dd87e3266a0bc43ae80970d8107e61df929283eb467c66241e58392504a085c1e5021507c637d81f882f70c4c0bd41cb88ae175a03dc07b056906761d9819c82572ccc5d481bf00162ec40e5804d04b65264842815b057a21ac4338e6b10de1d742f48baf0f3202ac0ba812b17461f8c99a92730d82172c06982f109e2207440c875706460ecc48088ff1025072e435886f0eba17a40ad8baf06ba072c00c81f1226e04ac3f192730d820ebc18a84eb12f63e1c01781750f3107c611a933b16c1072e437875d10d21f5c0ad8baf03e2072c153913683e3056c5d7886b10d221bc43387e70eba39ac0e5915b175e07c43f1811b224a0f044878b8329f2025c93841f1975e1a2c349812b1c0609745c141cb96a62a4418e92ad29f21a2c93b8b64831b21ac437875d0d261f8c8d394f924e216ec0c6409781a6131404b41bf8432002a0dec6110d2621fc4408883107220f43ae8cf90ed6116436041b587724be20d8c71710d221bc3e2875d00bf397402f92ac81b73aec06d90dc835b06b411f831d059606c40df836683631f5c3fb81bd228106b611f87c70f923b143fd89c506cd00ee11f861306920a8c7ad8ed10c761f6c3ea803b0f9220cc7a282c9058e19d433c8fa3018a06d417f84cd03963cba0d4c3310752281c00541a599f220e442b88371cd61a4c8b8883b232200146e186c2831f2c44361418d898a0bc406980968313000c4c441798b12002a0bbd051001505ce977800a82d31cec005415f8b123a3a0adc1410015055600b814f8036002a0a6c68f15f9052624190790c9101b603694df086626c2049c0930c8504d669b81351abd051e98d83b307f9050639f872908ba000c19a833d075904ee39f800a826f05a4668412d99be41f46764123822a2b32090c68f1e91047e978800a823b1bd418d8652820b05e478f8977020a46ba08dc3b30fc504660ec942881fb186434c80fc822f0ee488c4111829a4ffc95c85ae82171544a0340fd85460d3c11940f589ce02f2074cbe717f9039600181248177000c57f403f894a0efc01f868b0f121a142df829f1dae3cdca1240799fde016e252818e808747bca2c403786920ecc37d86990c32421c1d0887f0fce21848a285152961002e0058037160e005c90e80430d1601e4610805b0e720c2202dc00b006e2c1c00b921d00f230845eb902f00861a2c6a680bb28de0ee402d81dd24c631d418a83dd0fee1f9ca529470817701e461091e9008501e6021868b17ae1a4c3478be303da498a021c00b006e2c1c00b921d008651bc6a6807924c6471c18494710dfe0efc51d4043806e2c1c03c92630c26002c6a691b310fe220402d87e7061202ec1d5800723d651c408c83471082)) (q (ReplayFast.packedGroup 6 0x6d40ad8baf000605cc3b0888701e22b5c0ad8baf02e61d8444380f102062d4a0b9c00501f2040c0b989ab030205dc5d14181868e0ddc2a290a682e703740024103868e00140ad8baf21821b8c321823506c21f5473580f116c103e6002800315c6025c56b83051746547c2ed9515135502ae99c8055110d01fe8fe800480b70014552800b01562ccc11f905110f204c45d1403581a60a92002cbb1000a002c5d6814110d621bc3ae8baf0bd249bc34787e3266a0bc494e84c501a600d445d81a51f0100d60a08baf123e00d2025cd6328b100160058bb1000a348c00d8bb1000a012c6918003175e2ea402d89f3144e286c08891ab02360a2c51e405b80062bac018886b05722d82025c0051762016c0058aa500961e6202dc86b10d2000c5d490b915d5001600283770c6604ac0ad8baf000a000c02d801915c5016e56b8bb110d6219c735811b26721a2c93b8af0800b056c5d8800300b62ccc37c8baf0e2e21a443388730fce39ac08180050085016e5d8800302e60af403f88671cd6002c59980f90c42016c89b80d70f31016e11a805b1ec20a1a07cc5670c42024c3cc9027223e528c0c0931b01f24f04128913680ff2ec403f8b328303519c292901482e72ec459986f90e2e000c59988690fae05cc11a825b030505ce5d88b33175e44dc0b98aa7211e2a420b9d0530062188443487e70752535414f942516c1040e56b810303f1058e11d8360821f074429b810e828f163c0e7925d193d007ea3d801e825f18148b9860a823f25ec0174091802e327a021d1b322ba134c1dc83470ffa1f743b083dd07be47c475a80cf038e051a018c0030062010c5c580910651010e57280ab1726496c11a824316aa010c0488b8d050602ac5c9886b10d21f5c51494630fce20e47548053036e093c7f68b7d1b1e1d8c3004031808606fc08f8b8b153e2e4c92e8030823f02ac5c9886b10d21f5c0488b8d16aa000c08f91368123056c5c88693012102ae0df80428123010c04881bf1725027e06984c5025d0246021886b10de1d7443487e70fae1f8c0ad8b91234e074c1bb891316aa0f040488a9f29f249c418f84c5000604bc04f8ae51e1e3c6c99d8ee5069208f40e18237057e04741d2861b01de06540cc819e81232d5443588671cd621bc3ae88690fce056c5c891a712260af40488b8f042e058ca57409181222e2c0018ae526763b94514803906920af448c866f01562e1c3d481968123010c0ad8b9102222e4c385809102e62df209bc6fb0d26184441788312082070c32941118d2618441bb886b023a469ca7c92250fc621bc0e188310eba3d2c3b592710986034c09b409182b62e4434986111226000c0de821f15ca46440e9800b01222e4c435811d29f2497443782fb0eba058c938409182b62e440de91910086115c0018ae50c961cec43690e30afe2e1421985c7170e0e0409280531995010e0888b8b00862e340488b7d02b62e4497d821e8223044454f8043171a2c9c0ad8b9116aa03f40788b8f10fe188400187d70c86047e1538ae48223056c5c88043171a1a4c97d83cf267a156a021c0e91726044401880e91726010c59340e987e2002a048c0e91726024400592ef0dc64a52074c0e9012302445c98111802e2e2a048c091023e2e32048c09102ee2e12048cb2700062b941a3815b17221a4c5c586110e0614ac06e89a50262002c39d8589012211bc7c485f30a5a044468e40919226056c5c88b271716000c572800b0a560d1c2178c1103020244111841724c2449a0eccbdb0d1e2f7204bc3bf15ad00d601a809683af00d411241cb806a1d1a0d2c0351025063601a876c82ff00d4964417b806a1eda0b1c03527b1051e01a9108826f00d479f4009806a002209ac0350e95027e01a809e825f00d43bf4127806a1d3a08cc03510bd043e01a8f46820b00d43e640fb9946061c4df40f5949a07cc5c940ed8ba205fa074d3e10001037e0f584eb27050376a8a800a818b1b7c41340af8dfe43f201dc0350075024601a81a480ff1be438b403580fe21a401a407f8fce241c8ad807e811f3e6c005403590d600d203fc00311cd01de025800a80e332ec005403592c2002c01a800311ce5454828873b122e2264499890722b61fa43f0952523fa23c201ac00b12c23a3c2c480150b1a239c44c88c1022a241c804915a8063000c5724025867a0094005801b0a0a516c3a086d301f60fb43058f0110c5009619e80310e82055c36a80e1004a42ec98340258062055c2908077067a0f64012828d090e441401a4031811e01fc19e874102ae0a7414d894104fa0a04a2d901d0daa1aa432e865920be024490d83ed115622140eb803102c64cfc43b403183ae0754102833d02ae16642ca896d090214ac8969037232a436c0388c1b1996330c6648031199902460ab8f8312aa3fdc4b68ca2811f0cf43a086cf011e1acc19e832d0e821aec26d86d4811f42ec19e874102ae023c83c80e10da9023e0ab91050a4201dc19e83d9006b37246428da921261f3c3b880351aed01fe19e81572416433c76f85210e121acc03f93f5011e02440988d0c8123055c8828077012223cc55c40919746055c9fa9105015201dc0488a95028e0efc0578e0726fa3792057c8d70d7a10c46e48c851b523434097898481234414479408fa20a02a403b8091011e23cc5434091a20a) (ReplayFast.packedGroup 6 0xb6475d86e91cfa3ffa06fc00310d6219c73588690fce1f5c41c88e90c7218f430786dd082e0d8457e82d9005216e44f7819d13e1031e345811a817b0bcc082407585a21982021c59f0051003607180430016082c06380030412080c2c0886b10d21f5c0a2871100ea263c5db84e30b7e03dc1ca934f068a09fc84580bd24fa10ec006810d06c6037a07bc581028a082c101807522ae2eda021c00b0416005c02181eb16562c6c08940f59a02002a074c0f5137e262443580e91236219c43d805281eb03dc07a886b10ce39ac85a803081f304e450e40f7806203dc3c8802b160103de0158a20807700ec11340ed8c3221ac437875d06ee156434694af042e087408e80d301d903c655f8ac302222af2076c2a50f7903a643588730ffa21a43eb871303d24cbc754936d00aa059c4be40df90d6219c735889111be42d446e40b5808208d40018005016a15ec9959459132102d60208235016a034638d88690fae3d6c7b08b14816b000c0ad8aff159a1c6c4338e6b15b203440788afd048a2bea02bc25b008300547f78001002a056c89b824710d6219c73580410ace002c01e805701bd0106002800302b6005489b80b500822fcc59f908f16e10106002800302b6005489b80b510d6219c735886f0eba21a442582470de61ac400086c127c613ac18a804101bf2a5c0fc946a816b21ac4378831048e1bcc3588aff17f22fd45258b4112e6186426090f1137a19445e9826b085e01fc83a404180161d0c00a913700061c4c8bc927f075e16fc4bd812f024a147c02080e729bd024657f8a7915b20a8ca114015802e00540218b3a802b001400a8091002e349c76d88690fae43b40f140918122005c05a800b01da0c0205ac0e9016a005c77a8b6c816b037c07486f90122005c04785bf016a3d8438c886f10ce1d743ef8bef00161d0c10580ed0c162f3427585cd0b9649c409090630d820bcc345872d0f124a3455e821b063e046205ac0e90122023c00b8b6d1afa1a2c05a800a81d3005c59d40df802a005c57c40dd8b7200a2032c5d503460fe202dc86b10e61ff44338e6b10d21f9c8a291ab005642d47b5811b039a0be406784d31e9d00e61d980392355012e9f080048053012c0ff800b2a2a00a48a4404b81ba01944358a41057251aa014c003039e2904014886b10e6019402a8b688053012c0188029166e002c10c8bde8053037c01481f300b600140058bdf25e2000c92983b901d1037e01481f317be037c02d8005001616240018b0d1dba142c5678ca1236d037e014800b17be1cec92991fd166d00a60148bdf0016278c06f814114b1037e02d800500164bc452b86fb009628ac349831d022e283438592ee8053016c002800b17be4bc42c4804b188200a452c8a2b14ae1bec3498a1f07664bdc06f95168053000c025800b00b6001462092f10e7600a45738b0b161a07cc17b83b923fa2b3a014c04b00161cec8fe802924a62a5a02dc003039e016c0ff8a410de615ec9e28b6880b7002c828805b01ee293c2b8804b0016115c0ab80f90286295c2198e0081f3016c74640f782ae000c09280f7022a016c0059051179215c4668405b80b601940f98a4080cb012c014405b8096055c001800b0afe049407b805b08ae32ac4b48eab00ca306c744818512ce09ea032c45700ca41fc8fc913e81ef000c57a40e985ee2c2a040c21f0101012e00580f70096037404780e903fe21ac4338e6b10de1d74434884b0fae1bcc1ec927924de1a3c81a929d0b7e034c0e984eb098a2ee416f8495200a19cc46c86dd1e0e0d8207bc1410355012e025801b17b503a6897804a80b70454520404b8096016c0ff404b81d21bcc02586bd152e45643f4888128d650940fc829f0d16380c0ec404b80b607fc02580e9802e2f62025c05b0096302c0a0922e80972f740748141009648d2074c003161a000c0a0924a80b7016c747800b0afe388202dce8f0016163406e8a41166e26cc1a390af0faa1f7c02d8b6881bb000c0e7404386ee005c5c583770002005c37c80dd00061c5c43388731cd6010c4fe85b903ba2c2206ec00b00060ee4a8d86f91be23fc42df81eb240a0ddc00b8a6915fe06ec64140398de61f8c772933b0eb61a5c01c82bf0f510326064818c812f162c005407f8b02002a02dc6fd077e3b2a002c00500b62eaa002c0e9000900be001802e80b701fc02d8003012d01fe03f805b00062b5a03fc05b02b62ebc34980f1015e220444380030fc21ff407c936d036627ca02dc15b00fe2d841df834700b61bec5d7869301e202bc43f88810fae1f9c42587e123e23aa47d18f3106fa0dfc01c81b701de087413781c90f32166c0f294a90f36186421481270802515a03fc00500fe2ebc3e5805b00fe2ebc07b80052416037429089ab164a15144108a0881ef1f64002407f80b62a9407b800b00fe2c4c50480ab1f362c9207bc169000902063088693210e0bdc95d95171102220c06781370bea20f43dc876b103e514202dc0f702b62ebc02d80050256304411f834506922c4c385808081ef000c02d8097959606fc002405b82e6040c5d4861100061bec002805b175e1a4c95f88e115c6025c56b8305210e3ce41a780af174621fc120823910c203dc28c8839039633e202dc00306ee0af400280dd1356009402d8ae282e70ee41ec821282071bec0ad8baf0d26))) (q (q (ReplayFast.packedGroup 6 0x2874481946300c203043c28b72801321ac4348011001e496c41c800d000a08ec1218763004a166c3f387d710e6002c2f48f9b006200f40048ea901de4512004c00905721d62003c00f002e496c11d824310d621a441c800d000a1d8c012800706ba21cc3f387d706ee004415e80271d52002c7b28f9b06f22f4402380450506363c02c827500ba1ec47f680ef0269011e37b8007001e25440eb8030808b29ac02a8b9e804f001c5b84025801e005c43588690fae51ac7ad8235002200a4003886f0eba16e4524919700c2291ca398a4a800f003c0ae800702ae00940aa800f002e21ac43487d7002201140528031004e0d2c0b14027802221ac43488671cd6003c02984a50942011c337800d057a009c20b90dd01b6016c04d85250b5a51f470940538fce00a4a3583490de64e348d590b5033a16941cf402790d6219c73588690fce20e4013946b033a18da013c00f10d621a46f5824309d619bc006800510de204400882bd0b361284252802700b611b423980870196014a02dc0050ace002c2b78d5107fa24bc02d402789420044023800f10d621bc3ae88690fae03aca3180271496026c06940539be612cc63f404582aa0034008863300a600c4a358045018e4252022c017000e055c0088025008e003415e863300d6011425e842d00e603fa022c49f014a001404d84b1008a224409e82dd089e2592035c4b903be12d2029c4a1094a0802003c1550cde0034319800700a612840994053801e21ac43487d710e6004415e803128d63d6c11d805b007b015445e40078022009402381550016141c006800f002e1c4c052803d00a60ab4449806b000e052c2ec82e9012a31c4748809b04ed01ae389800d0d55014e002826705c6026c882809d096631342cb856a807b004427b835d10d621cc3fe8713064e00f439382b1059e165ca4884a500ee18242df80e928d500f6008832709ee00f417384af292100f618a886b10e61ff414f803107c246ac4ce81f3143900364358869001e01c4086866b046a014c00880a301060034023806f094a00ac292942a801b020c00b807100a601f4319800f06ba0044006815708ae0af401e800b0552162c97f812922c201ac258934a810721ac434800f00e204343eb8ea928d501c60298097002e014c045808900220264046809b014a020c01380710015020e03e813d030e062c2c5913d042a25e404181a081470cd449c40979b76002a046c053002e49f401e800b0b16384a045c08b00a6005c319800d00fa014c0ab845700220af401e809700d5022e02980170022029403e800b055213fc2c584b916c6011203bc1eb062a0fac1f0803080a7014c03b800b09fe21ac43487d7001e0d8c36e8ea9107218dc20b84b510d621bc3ae886928d612945b8806116e5014e008863300ee002c00f82a9001e0d7400b886b10ce39ac437875d10d21a6c08880610de6537c7b2807104e63e6c28a805324b60d7c05286e10a4a098ca35407780163104008407189fe064a015c2af29a1003e001886b10d2003c57e886f0eba00940308afe804b01c4008400f8022003c03b800f00220094003901700150096007813b004a000c00b800f014600444358867104639aca2a80050052022c0158adf03362b6a045cae903362e12015d0b5005616fc5308498801f000c007808b011a22d4a7a80dc801f000c57f8025002e0044052886b10ce39ac05d80df001e073c25285250b5a09cc2df8ad9022242d457440df90d602ec437875d004e026c0e780d3894a18bc25c86e909d64f3488f40bb8942073a01ac00f094a1494032804f013207ba012c003002e034c00b8011000621ac437802515fe0ea4429402587520cc4a4e80030e82486c01283cd0796062466c8207240e1a2c477938515f9004600580350f4a004201ac0bb156a02ec07180df006a2a6a06fc0bb002e21ac437875d01c603b406f86c5062a1b04434883911d22b0411a93f681db004405d801710d621a441c83d90c66192c82080ed01e1037e0818035806a005c43588690fae3d6c12180bb1d52038c3f3883910ce0ddc31986f301be044c07b80f082271bcc43588691096219c309868f25be4f7498485bf0b3a145424a81058b5a00a2081c0e3002202ec4358869109620e41ec8a9b11d2242ca4f926e81ef0a0c6c7805d1fda3e8c077817a81c7055400840358022005c00180bb022229ec1418d8f14ea00d4069c14f15f900d600b886b10de1d74434884b06ee0f6494e890b006a49ba05dc011002e21ac434800b2172034c05d80030036053205dc86b10d242e405d40d390d621a485c80bb0022000c00b886b10de1d7436186c101a621a485c800b109620e41ec801b15fa08ac4c3934c81bf185479093dc8023002c00183ad002e21ac4338e6b10d21f5c41c863301be08d407b823f0206405c08284a501c6105c31b860f0dba528c06b821106c61c3c008822f1f5a093c58c410580060eb443580f701be08fc80b810515260ae4018410593ba276c4f489eb0d1e046a081c7e700522a242dc834913ba0b549c640f781be08d400183ad002e21ac437875d10d220e4319810321c218dc57e860f202e03dc57f8147094a447ca5180d704221a2c73a870f002208bc3618fad062a0a5c8ef410381be000c1d6886b10d2212c31984170c6a03dc57e9017012103de1d6814701c7) (ReplayFast.packedGroup 6 0x947cd8031004e0d2401584a503da273c034868b053e00d49a18a330b7e1bb405891fa802b004400a8016802300640078009210a004200ac019001e1a3c005803d00123e6c013800100620ecc00a805510a2221c9848731092a1bf47eb80288033002c65d80098006002c004800f202e1e941d640098012001c00c801d0002009c01e800b002a005c01f8025003606b401840098032007400080270c261a3c004803b002d009e0018026803b002c01e8141001e004489b861f00ae190400e919f1a324e645a38037092a014c003804122ed00de01e800b0282003c00892410c3e024c01b913700ae012433186e5276e0d5c0328641003a467c68c93990006010c2d6942b009a029c14092d305be4a1473e85fd0bfe17dc18383ad12f6012c9fd813e809b07bc027888901aa013202bc14100f1012605c810880873f5c82685b3021616c201bc61f233e421432091371a32490400e8e9f03fa50247d280a11ab100762e880568023002c01e86bd008e004400e803702d6001c358804300920dd472240498c323f5c24a86fb248a10a2021c0470c32001401e800b085e010c8c28fd70ba2147c68985810aba12548c984eb08be11843038fe318b100de3458337006d007607a8011801600f400e842509fe341c00894e904b60dba00ec03d0d7a001468c805900924ebc01b86b11bf60074070814880b3016431f80d7006e122a02ccfef006e1ac40728ced000600e202bc51f206e1c3408385ac80a700941df8016800300045f8404d800203ea025c001137d011e0008bf68087000406c40418002092a01ec00103fd00e60008a20806f0004607402980022f52013c001160100960008b428033000455b401780022dd200ac0011499003e0008bfc801300044ae400797f600060008007001245ac12d8027001e006401e91d2801f0024000916b000a003c2bd886b10e61ff4438875f10de20c443487d7004e0ddc0ad9085002e00c400a8029004a246c1b186dd069a2dcc50e8b6f1d7a07cca6191a70ed605b41dd85c9021d009600780010012056c8428007002e000c1328024802b00c4000800902b6003c842801702de091c00a8025822a046c50e4015800200240ad908502de091c3588003000e0494676400f800200240ad9085000e005c047914902de26e44dd8031006e2672004c0090006003c435400980163e6c00040078002023c0188001000e0134393825b02b6421437980090fc61d6c3458247062a400415584b105d10026000800702b61c4c026874500620ecc0128001000e21ac437883102b6009c842800528d605d45b7816f16ce13045b84007800e250c01c8b8b002a1af458e86f300020af43f18df11fe21d6c26981c7001100e60d48000804b00040d4800122d6002c6208015800e2fbc5c58b1d10d6219c73580070de6005c81a803916d9000600580150de6005c00080310086006c02082351e760092021c001006200540a0801710d621a43eb8043226e08d47ad8047121202fa023c015008644dc11a886b10d21f5c012801680870504066400d8b5e010a000c01502820034435886910de219c425875d1cd60004374861f048e4cd408d804b008e2fd45fc80e7005100061ec8001002a014c0fa92770506301c70f844b26a61adc0568cfc80a7091c08d8b7300971f8c1de83bb266a21ac437875d106221a442583d900020ddc37992ad27c61b044698ab11566027c30c90f11f7e19d2023c84b0b3a2dcc9568ab108522aca006c0150282005c003866f0c42519c049800d1db621bc433875d1046011c0298005009608d489b905300ae0cbc3308211094a00a402c803916de1a4c77192ad155101665fa8ee317a5012e76d886f0eba21a43e2801721562dcc00a805f1525011e00a8017008208d4068400d802a0504023800d0095014e9f08014801b0054310809328ce1bcc2bd856f001a21ac437875d00a608d489b9053065e015c3308aa9179e271c5e94057802a44dc435886f0eba005c9cb829f23562dbc54989c716e5014e43588690fae0054310809328ce005c7ad8361068a014c03a899c80a7005455481b117a5003600a8b41008200345424047802e0ddc0b08041a9d2010200ac86b002a000c0074015800e2abc00b8b6d00160054435801b1dca21a45f687e7286e06dc5224015800e002c5b68015002e001c00190ed1dc900566dd8014808b01f42c58db2802f000c003801715f100f61148a16802f000c00b908502b600f431080d7039d00f6001801702b62bfc12d886b10de1d740268727210a2bf40c7831505c20a7c2ac8afa802f000c01e8afd002e21ac4338e6b10de1d74418886910960ddc37981cf14f2002c2cd85e902822bfc347926f25be40d494e92ad062a0c5c18f85bf03a60ebc26290cb0542011429588e302fd011600181f5023e2ba201ec017000618840e7800b204e0cdca518141061607d49e04017802e188400181cf066e4f84a51830d20f6010200bc00315fa000443588691096002c0ad874315fe005c048820b0c1e4a5405a4027a2d6015a012d1f103ed003e003803115f2003c522401790d6219c735886f0eba49e4031929c802317448c2857d0c0e406435f400f85722db2006c2350361002606780bc800f0024003886b10d2212c008800f24b620e48708417001a0014121876310de1d743eb82bd0016)) (q (ReplayFast.packedGroup 5 0x37940168f01001a355c0028e5a8067000c0008029024a266425b8f01001900560038037006a000400e80290056000c6828d0300da3c040068998800f00040148003006e048c01a801d005600cc6c78015000e343200ac001005200ac2f480151a0900ce88280031cbe0a341478c6f05c62c6200ad1051bca31f47808033001a355c0ac81b9038a030a003d4df00da001c327815925e6005201bc003000200a400c403580060004014812519aa006e00d81228023000400e802900560042018c01d00150006000800a803f007c005400d801a3f3a017c00d0aa9000675680008057162400040298b1a000200fc73b0001005e3838000802b00345c240138e3e0002007c1790001002600683ce800b0004a8a800d0002000c013801f0a5600c400292f1001e00540048acd1312040457d4009800200340138003003e14ac002800f002a4bc40188009002626e2007c001001a1624978873b00f6142c248400582b60012004c1f324a604543c88b14800b0034001801f0dfa00c40138015000a2b344c483b9026207cc004801721aa0bdc2e585cd0ff21fd43c987e11cd605c41bf837b2366003c1a882fd0231001600080270006005439d8005002643244dc4013801a00c4055899c800b00340138003002a007c01881f324a6045400181250a56001459e80070d2604b2002c001001a000c092873b0a561c1c38e8caf12ee25a42fd8603016647e474f844d002610340c28005020900560068031002a2bfa013c1bf0001007e000800b0e7600748fe800d00622cd400f925300a1007e0009515136100768288000802b26f49298b40801b002c00080150019001674f844d000a008c00f4005835e140c002801c804b4c2ca0c8de3000a379a00fc1d5034d00766a28e510b4e391a006c003001a00660928cd4801b1e94001800d041600e400e81230032006e1df80f88033000c006820b0072433ca6f80190d36099437d801d0246083439888830eba1b0c18a903f04d64c1a006c0030002005407c8001002a007400d92050006048c8678265218202bc3728e170322003200ec003002a226c747857f005d006e0018001002a226c3a1903d1d1e15fc8678019003600740178122803b000c58c94df01fa3d940f08265036e02ba00dc0011d1e15fc00c90cf2096000c00a889b12fa03cc6ab802f02b252846824019800604340af80450071005e0628ec6802b163474740118b2e1cec2cb80850e3d00162338004801f019c00240098ae20012003c43300090006005803d00123e6c00c800f002200040188015000e005c01f83b300360204023401b807a005400380090016004400f8017007e) (q (ReplayFast.packedGroup 2 0x1c009801705121ae422a8d8f073a00bc6f78c31198e37946aa84d105fa00b40b280c8800f00c40008005001e05f49fa40038006001c00d8dec800b0014005400780060062002c011006a00740008029005600140548453087200946184005800200a40018037006a007401585e9000e0054019806d1866) (ReplayFast.packedGroup 1 0x4e056c000800500fe0024001400580020014014800a800b007c0028151004600840a981c1017202dc4bb92d725ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29438 : (runProg 6 (evenMask 217) (s29438,get4 s29438 0) p29438).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4217 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h52 h63 h64 h78 h84 h92 h93 h102 h106 h116 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R (R (R (R Z6562 u28 28) u52 52) u92 92) u116 116)
  have u125 := (R (R (R (R Z6564 u28 28) u52 52) u92 92) u116 116)
  have good : Claims4 f s29438 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3632,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z790,(R Z4949 u78 78),Z790,Z790⟩,⟨(R u1 Z1677 1),Z5800,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2497,(R (R Z7750 u28 28) u92 92),Z2497,Z2497⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3883,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z950 84),Z5209,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1855,(R (R Z6997 u28 28) u92 92),Z1855,Z1855⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨(R u65 Z424 65),(R Z4375 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1158 71),(R (R Z5380 u42 42) u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u102 Z2068 102),Z7244,(R u102 Z2068 102),(R u102 Z2068 102)⟩,(R u57 Z3032 57)⟩,⟨⟨Z585,(R (R Z4774 u42 42) u106 106),Z585,Z585⟩,⟨(R Z1365 u28 28),Z5590,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2275,Z7553,Z2275,Z2275⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3703,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z840 65),(R (R Z4972 u78 78) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1741,(R (R Z6754 u28 28) u92 92),Z1741,Z1741⟩,⟨(R u121 Z2538 121),Z7783,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4026,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1027,Z5242,Z1027,Z1027⟩,⟨(R u102 Z1902 102),Z7049,(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R u63 Z2840 63)⟩,⟨⟨(R Z487 u78 78),(R (R Z4474 u42 42) u106 106),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1202,(R Z5428 u93 93),Z1202,Z1202⟩,⟨(R u121 Z2123 121),Z7296,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R Z3120 u92 92) u122 122)⟩,⟨⟨Z625,(R Z4822 u93 93),Z625,Z625⟩,⟨(R (R Z1469 u30 30) u61 61),Z5648,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u46 Z2300 46),(R (R Z7641 u52 52) u116 116),(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3784,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z883,(R (R (R Z5013 u42 42) u78 78) u106 106),Z883,Z883⟩,⟨Z1797,Z6852,Z1797,Z1797⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R Z7828 u52 52) u116 116),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4083 u42 42) u78 78) u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1079,Z5304,Z1079,Z1079⟩,⟨(R u7 Z1981 7),Z7114,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨Z525,(R (R Z4564 u42 42) u106 106),Z525,Z525⟩,⟨Z1228,(R (R Z5470 u42 42) u106 106),Z1228,Z1228⟩,⟨Z2217,Z7379,Z2217,Z2217⟩,(R u126 Z3305 126)⟩,⟨⟨Z705,Z4868,Z705,Z705⟩,⟨(R u63 Z1568 63),Z5699,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2402,(R (R Z7687 u52 52) u116 116),Z2402,Z2402⟩,Z3522⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3835,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z906 84),(R Z5038 u78 78),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1825,(R (R Z6899 u52 52) u116 116),Z1825,Z1825⟩,Z2659⟩,⟨⟨(R u71 Z367 71),Z4265,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1124 u118 118),(R Z5337 u93 93),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2019 71),Z7159,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z553,(R (R Z4583 u42 42) u106 106),Z553,Z553⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z5522 u42 42) u93 93) u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2239,(R (R Z7452 u28 28) u92 92),Z2239,Z2239⟩,Z3339⟩,⟨⟨(R u71 Z746 71),(R Z4928 u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5768 u42 42) u106 106),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2450 u127 127),(R (R Z7732 u52 52) u116 116),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3644,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z802,(R Z4954 u78 78),Z802,Z802⟩,⟨(R u65 Z1695 65),Z5824,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2503 u110 110),(R (R Z7755 u28 28) u92 92),(R Z2503 u110 110),(R Z2503 u110 110)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z3935 u42 42) u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z969,Z5215,Z969,Z969⟩,⟨(R Z1865 u116 116),Z7005,(R Z1865 u116 116),(R Z1865 u116 116)⟩,(R Z2771 u125 125)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4384 u42 42) u93 93) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1167 71),Z5391,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u102 Z2072 102),(R (R Z7253 u28 28) u92 92),(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R u121 Z3047 121)⟩,⟨⟨(R Z595 u92 92),(R (R Z4789 u42 42) u106 106),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1384,(R (R Z5610 u42 42) u106 106),Z1384,Z1384⟩,⟨Z2285,(R (R Z7566 u52 52) u116 116),Z2285,Z2285⟩,Z3425⟩⟩,⟨⟨⟨Z35,Z3742,Z35,Z35⟩,⟨(R u65 Z849 65),(R (R (R Z4981 u42 42) u78 78) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1754,Z6789,Z1754,Z1754⟩,⟨(R u121 Z2547 121),Z7798,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4038,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1046,(R (R Z5268 u42 42) u106 106),Z1046,Z1046⟩,⟨Z1914,Z7071,Z1914,Z1914⟩,Z2857⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4492,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1212,Z5434,Z1212,Z1212⟩,⟨(R Z2131 u106 106),Z7328,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126)⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4834,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u126 Z1541 126),(R (R Z5666 u42 42) u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2332,(R (R (R (R Z7650 u28 28) u52 52) u92 92) u116 116),Z2332,Z2332⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3801,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z887 u20 20),(R (R (R Z5017 u42 42) u78 78) u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1805,(R (R Z6861 u52 52) u116 116),Z1805,Z1805⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7837,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4093 u78 78),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5314,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),(R (R Z7129 u28 28) u92 92),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2913⟩,⟨⟨Z535,(R (R Z4569 u42 42) u106 106),Z535,Z535⟩,⟨(R u57 Z1242 57),Z5485,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2222,(R (R Z7393 u52 52) u116 116),Z2222,Z2222⟩,Z3318⟩,⟨⟨(R u7 Z716 7),Z4873,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1574,(R (R Z5753 u42 42) u106 106),Z1574,Z1574⟩,⟨(R u63 Z2415 63),(R (R (R (R Z7695 u28 28) u52 52) u92 92) u116 116),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3531⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3859,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z915,(R Z5044 u78 78),Z915,Z915⟩,⟨Z1833,(R (R Z6936 u28 28) u92 92),Z1833,Z1833⟩,(R Z2663 u116 116)⟩,⟨⟨Z386,(R (R Z4276 u42 42) u106 106),Z386,Z386⟩,⟨(R Z1128 u118 118),Z5347,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2024,Z7169,Z2024,Z2024⟩,(R u121 Z2961 121)⟩,⟨⟨Z561,Z4614,Z561,Z561⟩,⟨Z1322,(R (R (R Z5543 u42 42) u93 93) u106 106),Z1322,Z1322⟩,⟨Z2247,(R (R Z7484 u52 52) u116 116),Z2247,Z2247⟩,Z3353⟩,⟨⟨Z754,(R Z4933 u78 78),Z754,Z754⟩,⟨Z1646,(R (R Z5772 u42 42) u106 106),Z1646,Z1646⟩,⟨Z2454,(R (R Z7737 u28 28) u92 92),Z2454,Z2454⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3656,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z806 u78 78),(R Z4960 u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u65 Z1703 65),Z5866,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2509 57),(R (R Z7763 u28 28) u92 92),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z268,Z3990,Z268,Z268⟩,⟨(R u84 Z1008 84),(R Z5223 u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1869 u116 116),Z7027,(R Z1869 u116 116),(R Z1869 u116 116)⟩,Z2828⟩,⟨⟨Z443,Z4422,Z443,Z443⟩,⟨(R u71 Z1174 71),Z5409,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2076,Z7261,Z2076,Z2076⟩,(R u121 Z3060 121)⟩,⟨⟨Z599,(R (R Z4803 u42 42) u106 106),Z599,Z599⟩,⟨(R Z1388 u92 92),(R (R Z5614 u42 42) u106 106),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2289 u106 106),(R (R Z7596 u28 28) u92 92),(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z856 65),(R Z4987 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1771,(R (R Z6839 u28 28) u92 92),Z1771,Z1771⟩,⟨Z2556,Z7808,Z2556,Z2556⟩⟩,⟨⟨(R u71 Z327 71),(R Z4057 u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1062,(R (R Z5272 u42 42) u106 106),Z1062,Z1062⟩,⟨(R u102 Z1957 102),Z7083,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R Z2872 u127 127)⟩,⟨⟨Z503,(R (R Z4554 u42 42) u106 106),Z503,Z503⟩,⟨(R u84 Z1219 84),Z5441,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2194,(R (R Z7355 u28 28) u92 92),Z2194,Z2194⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z654,(R (R Z4859 u42 42) u106 106),Z654,Z654⟩,⟨Z1554,(R (R Z5670 u42 42) u106 106),Z1554,Z1554⟩,⟨(R (R Z2345 u110 110) u125 125),Z7659,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3809,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z894 84),(R Z5022 u78 78),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1815,Z6874,Z1815,Z1815⟩,⟨(R Z2634 u52 52),(R (R Z7846 u52 52) u116 116),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4200 u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1105,Z5321,Z1105,Z1105⟩,⟨(R u7 Z1996 7),(R (R Z7133 u28 28) u92 92),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z2927 u116 116) u118 118)⟩,⟨⟨Z543,(R (R Z4573 u42 42) u106 106),Z543,Z543⟩,⟨(R u57 Z1250 57),Z5500,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2228,Z7419,Z2228,Z2228⟩,Z3322⟩,⟨⟨(R u7 Z723 7),Z4891,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5757 u42 42) u106 106),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2428,Z7714,Z2428,Z2428⟩,Z3548⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3863,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z938 u20 20),(R Z5052 u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1842 u52 52),(R (R Z6961 u28 28) u92 92),(R Z1842 u52 52),(R Z1842 u52 52)⟩,Z2735⟩,⟨⟨(R u1 Z396 1),(R (R Z4331 u42 42) u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1137 7),Z5358,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2052 u38 38),Z7184,(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3018⟩,⟨⟨(R Z571 u28 28),Z4724,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R (R Z1338 u92 92) u122 122),(R (R (R Z5547 u42 42) u93 93) u106 106),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2251,Z7518,Z2251,Z2251⟩,Z3373⟩,⟨⟨Z764,(R Z4939 u78 78),Z764,Z764⟩,⟨(R Z1655 u92 92),(R (R Z5777 u42 42) u106 106),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2463,(R (R Z7741 u28 28) u92 92),Z2463,Z2463⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3689,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z810 u78 78),(R (R Z4966 u78 78) u93 93),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1715,Z6733,Z1715,Z1715⟩,⟨(R u57 Z2518 57),(R (R Z7767 u28 28) u92 92),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u102 Z289 102),(R (R Z4011 u42 42) u106 106),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),(R Z5228 u93 93),(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R Z1894 u38 38),Z7033,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u63 Z2836 63)⟩,⟨⟨(R Z462 u42 42),(R (R Z4432 u42 42) u106 106),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1191,(R Z5424 u93 93),Z1191,Z1191⟩,⟨(R u57 Z2097 57),Z7279,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z615,(R Z4813 u93 93),Z615,Z615⟩,⟨(R Z1392 u92 92),Z5634,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2294 u106 106),(R (R Z7628 u52 52) u116 116),(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3776,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z871,(R Z4993 u78 78),Z871,Z871⟩,⟨Z1791,(R (R Z6844 u28 28) u92 92),Z1791,Z1791⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z7817 u52 52) u116 116),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4067 u78 78) u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1074 u93 93),Z5280,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R Z7097 u28 28) u92 92),(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,(R Z2876 u127 127)⟩,⟨⟨Z517,(R (R Z4560 u42 42) u106 106),Z517,Z517⟩,⟨Z1224,(R (R Z5466 u42 42) u106 106),Z1224,Z1224⟩,⟨Z2210,(R (R Z7361 u28 28) u92 92),Z2210,Z2210⟩,(R u126 Z3301 126)⟩,⟨⟨Z663,(R (R Z4863 u42 42) u106 106),Z663,Z663⟩,⟨(R u63 Z1560 63),Z5680,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R Z7680 u52 52) u116 116),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3506⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3828,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z902 84),(R Z5033 u78 78),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1819,Z6880,Z1819,Z1819⟩,⟨Z2652,(R (R Z7851 u52 52) u116 116),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z363 71),Z4221,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1113,(R (R (R Z5330 u42 42) u93 93) u106 106),Z1113,Z1113⟩,⟨(R u71 Z2012 71),Z7141,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z2941 57)⟩,⟨⟨Z547,(R (R Z4579 u42 42) u106 106),Z547,Z547⟩,⟨(R u121 Z1276 121),(R Z5515 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2235,(R (R Z7448 u28 28) u92 92),Z2235,Z2235⟩,Z3327⟩,⟨⟨(R u71 Z739 71),(R Z4922 u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1606,(R (R Z5762 u42 42) u106 106),Z1606,Z1606⟩,⟨Z2434,Z7723,Z2434,Z2434⟩,Z3566⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3875,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z943,(R (R Z5198 u42 42) u106 106),Z943,Z943⟩,⟨Z1848,Z6988,Z1848,Z1848⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨(R u65 Z415 65),Z4346,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1145 7),(R (R Z5376 u42 42) u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u102 Z2059 102),Z7199,(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u57 Z3022 57)⟩,⟨⟨Z577,(R Z4738 u78 78),Z577,Z577⟩,⟨Z1358,(R Z5573 u93 93),Z1358,Z1358⟩,⟨Z2261,(R (R Z7530 u28 28) u92 92),Z2261,Z2261⟩,Z3384⟩,⟨⟨Z775,(R Z4944 u78 78),Z775,Z775⟩,⟨(R u1 Z1663 1),(R (R Z5783 u42 42) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2486,(R (R (R (R Z7746 u28 28) u52 52) u92 92) u116 116),Z2486,Z2486⟩,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3635,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z791,(R Z4950 u78 78),Z791,Z791⟩,⟨(R u65 Z1689 65),Z5803,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2498,(R (R Z7751 u28 28) u92 92),Z2498,Z2498⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3884,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z952 84),Z5210,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1857,(R (R Z6998 u28 28) u92 92),Z1857,Z1857⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4381 u42 42) u93 93) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1161 71),Z5382,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u102 Z2069 102),(R (R Z7248 u28 28) u92 92),(R u102 Z2069 102),(R u102 Z2069 102)⟩,(R u57 Z3033 57)⟩,⟨⟨Z587,Z4775,Z587,Z587⟩,⟨(R Z1366 u28 28),Z5593,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2276,Z7557,Z2276,Z2276⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3716,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z843 65),(R (R Z4975 u78 78) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1744 102),Z6760,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u121 Z2541 121),(R (R Z7789 u52 52) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4028,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1032,Z5244,Z1032,Z1032⟩,⟨(R u102 Z1903 102),(R (R Z7051 u52 52) u116 116),(R u102 Z1903 102),(R u102 Z1903 102)⟩,Z2852⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4476 u42 42) u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1203 u20 20),(R Z5429 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2125 121),Z7303,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R (R Z3121 u92 92) u116 116) u122 122)⟩,⟨⟨Z638,Z4826,Z638,Z638⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5663 u42 42) u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u46 Z2302 46),(R (R Z7643 u28 28) u92 92),(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3786,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z884,(R (R (R Z5014 u42 42) u78 78) u106 106),Z884,Z884⟩,⟨Z1799,Z6856,Z1799,Z1799⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R Z7830 u52 52) u116 116),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4084 u42 42) u78 78) u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1082,Z5307,Z1082,Z1082⟩,⟨(R u7 Z1984 7),(R (R Z7118 u28 28) u92 92),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨Z526,(R (R Z4565 u42 42) u106 106),Z526,Z526⟩,⟨Z1232,(R (R Z5471 u42 42) u106 106),Z1232,Z1232⟩,⟨Z2219,Z7384,Z2219,Z2219⟩,(R u126 Z3306 126)⟩,⟨⟨(R u7 Z707 7),Z4869,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u63 Z1569 63),Z5700,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u63 Z2404 63),(R (R Z7690 u28 28) u92 92),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3837,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z908,(R Z5039 u78 78),Z908,Z908⟩,⟨Z1827,(R (R Z6922 u28 28) u92 92),Z1827,Z1827⟩,(R Z2660 u116 116)⟩,⟨⟨(R u71 Z368 71),(R (R Z4273 u42 42) u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1125 u118 118),Z5340,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2021 71),Z7163,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2955 121)⟩,⟨⟨Z555,(R (R Z4584 u42 42) u106 106),Z555,Z555⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5525 u93 93),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2240,Z7457,Z2240,Z2240⟩,Z3341⟩,⟨⟨(R u71 Z748 71),(R Z4929 u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1634,(R (R Z5769 u42 42) u106 106),Z1634,Z1634⟩,⟨(R Z2451 u127 127),(R (R Z7733 u28 28) u92 92),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3645,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z803,(R (R (R Z4956 u42 42) u78 78) u106 106),Z803,Z803⟩,⟨(R u65 Z1698 65),Z5835,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2504 u110 110),(R (R (R (R Z7757 u28 28) u52 52) u92 92) u116 116),(R Z2504 u110 110),(R Z2504 u110 110)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3974 u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z997 84),Z5217,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1866,(R (R Z7007 u52 52) u116 116),Z1866,Z1866⟩,Z2825⟩,⟨⟨Z436,(R Z4389 u93 93),Z436,Z436⟩,⟨(R u71 Z1169 71),Z5392,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2073,(R (R Z7254 u28 28) u92 92),Z2073,Z2073⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z596 u92 92),Z4795,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1385,(R (R Z5611 u42 42) u106 106),Z1385,Z1385⟩,⟨Z2286,(R (R Z7593 u28 28) u92 92),Z2286,Z2286⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3749,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z851 65),(R Z4983 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1757 102),Z6802,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u121 Z2548 121),Z7799,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4042,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1049,(R (R Z5269 u42 42) u106 106),Z1049,Z1049⟩,⟨Z1923,(R (R Z7072 u28 28) u92 92),Z1923,Z1923⟩,Z2858⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4500,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u84 Z1213 84),Z5437,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2189,Z7339,Z2189,Z2189⟩,(R u63 Z3230 63)⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z4839 u42 42) u106 106),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u126 Z1544 126),(R (R Z5667 u42 42) u106 106),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2336,(R (R Z7651 u28 28) u92 92),Z2336,Z2336⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3803,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z890 u20 20),(R (R (R Z5018 u42 42) u78 78) u106 106),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1808,Z6864,Z1808,Z1808⟩,⟨Z2613,(R (R Z7838 u52 52) u116 116),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z340 7),(R Z4095 u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5315,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),(R (R Z7130 u28 28) u92 92),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2914⟩,⟨⟨Z538,(R (R Z4570 u42 42) u106 106),Z538,Z538⟩,⟨(R u57 Z1244 57),Z5486,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2223,Z7394,Z2223,Z2223⟩,Z3319⟩,⟨⟨(R u7 Z719 7),Z4876,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1584,(R (R Z5754 u42 42) u106 106),Z1584,Z1584⟩,⟨(R u63 Z2418 63),(R (R Z7696 u28 28) u92 92),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3534⟩⟩,⟨⟨⟨Z163,Z3860,Z163,Z163⟩,⟨Z917,(R Z5047 u78 78),Z917,Z917⟩,⟨Z1836,Z6942,Z1836,Z1836⟩,(R Z2664 u116 116)⟩,⟨⟨Z387,Z4306,Z387,Z387⟩,⟨Z1129,(R (R Z5353 u42 42) u106 106),Z1129,Z1129⟩,⟨Z2030,(R (R Z7170 u52 52) u116 116),Z2030,Z2030⟩,(R u121 Z2962 121)⟩,⟨⟨Z564,Z4624,Z564,Z564⟩,⟨Z1331,(R (R (R Z5544 u42 42) u93 93) u106 106),Z1331,Z1331⟩,⟨Z2248,Z7485,Z2248,Z2248⟩,Z3355⟩,⟨⟨Z758,(R Z4934 u78 78),Z758,Z758⟩,⟨Z1652,(R (R Z5774 u42 42) u106 106),Z1652,Z1652⟩,⟨(R u46 Z2455 46),(R (R Z7738 u28 28) u92 92),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3661,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z807 u78 78),(R Z4961 u78 78),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R u65 Z1704 65),Z5869,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2512 57),(R (R (R (R Z7764 u28 28) u52 52) u92 92) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R Z269 u38 38),Z3998,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R (R Z5225 u42 42) u93 93) u106 106),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R Z1870 u116 116),(R (R Z7029 u52 52) u116 116),(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R u63 Z2830 63)⟩,⟨⟨Z446,(R (R Z4429 u42 42) u106 106),Z446,Z446⟩,⟨(R u71 Z1175 71),(R Z5419 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2081,Z7262,Z2081,Z2081⟩,Z3071⟩,⟨⟨Z602,Z4804,Z602,Z602⟩,⟨(R Z1389 u92 92),(R (R Z5615 u42 42) u106 106),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2290 u106 106),(R (R Z7610 u52 52) u116 116),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3757,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z859,(R Z4988 u78 78),Z859,Z859⟩,⟨Z1773,(R (R Z6841 u28 28) u92 92),Z1773,Z1773⟩,⟨Z2560,(R (R Z7810 u52 52) u116 116),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z328 71),(R Z4059 u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1070 u93 93),(R (R Z5273 u42 42) u106 106),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u102 Z1963 102),Z7084,(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R Z2873 u127 127)⟩,⟨⟨Z512,(R (R Z4555 u42 42) u106 106),Z512,Z512⟩,⟨(R u84 Z1220 84),(R (R Z5444 u42 42) u106 106),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2202,(R (R Z7358 u28 28) u92 92),Z2202,Z2202⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u46 Z656 46),(R (R Z4860 u42 42) u106 106),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u63 Z1557 63),Z5672,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z7665 u52 52) u116 116),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3501⟩⟩,⟨⟨⟨Z88,Z3823,Z88,Z88⟩,⟨Z897,(R Z5024 u78 78),Z897,Z897⟩,⟨Z1816,(R (R Z6876 u52 52) u116 116),Z1816,Z1816⟩,⟨(R Z2635 u52 52),(R (R Z7848 u52 52) u116 116),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4213 u42 42) u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1107,Z5324,Z1107,Z1107⟩,⟨(R u7 Z1997 7),(R (R Z7134 u28 28) u92 92),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z2928 u118 118)⟩,⟨⟨Z544,(R (R Z4575 u42 42) u106 106),Z544,Z544⟩,⟨(R u121 Z1265 121),(R Z5509 u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2230,Z7430,Z2230,Z2230⟩,Z3323⟩,⟨⟨(R u7 Z725 7),Z4898,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5758 u42 42) u106 106),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2429,Z7715,Z2429,Z2429⟩,Z3550⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3864,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z940 u20 20),Z5193,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1844 u52 52),(R (R Z6972 u28 28) u92 92),(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨(R u1 Z398 1),(R (R Z4332 u42 42) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1139 7),(R (R Z5373 u42 42) u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2055,Z7185,Z2055,Z2055⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z573,(R Z4734 u78 78),Z573,Z573⟩,⟨(R Z1339 u122 122),(R (R (R Z5548 u42 42) u93 93) u106 106),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2252,(R (R Z7520 u52 52) u116 116),Z2252,Z2252⟩,Z3375⟩,⟨⟨Z770,(R Z4940 u78 78),Z770,Z770⟩,⟨Z1656,(R (R Z5779 u42 42) u106 106),Z1656,Z1656⟩,⟨(R u46 Z2467 46),(R (R Z7742 u28 28) u92 92),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3691,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z814 1),(R (R Z4967 u78 78) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1728,(R (R Z6738 u28 28) u92 92),Z1728,Z1728⟩,⟨(R u57 Z2521 57),(R (R (R (R Z7768 u28 28) u52 52) u92 92) u116 116),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4012 u42 42) u106 106),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),(R Z5231 u93 93),(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨(R u102 Z1898 102),(R (R Z7036 u52 52) u116 116),(R u102 Z1898 102),(R u102 Z1898 102)⟩,Z2837⟩,⟨⟨(R Z465 u42 42),Z4450,(R Z465 u42 42),(R Z465 u42 42)⟩,⟨Z1196,(R Z5425 u93 93),Z1196,Z1196⟩,⟨(R u57 Z2099 57),Z7287,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z618,(R Z4814 u93 93),Z618,Z618⟩,⟨Z1393,Z5639,Z1393,Z1393⟩,⟨Z2295,(R (R Z7630 u52 52) u116 116),Z2295,Z2295⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3778,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z873,(R Z4995 u78 78),Z873,Z873⟩,⟨Z1793,(R (R Z6845 u28 28) u92 92),Z1793,Z1793⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z7821 u52 52) u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4073 u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1075 u93 93),Z5281,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z7103,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,(R Z2877 u127 127)⟩,⟨⟨Z519,(R (R Z4561 u42 42) u106 106),Z519,Z519⟩,⟨(R u84 Z1225 84),(R (R Z5467 u42 42) u106 106),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2212,Z7366,Z2212,Z2212⟩,(R u126 Z3302 126)⟩,⟨⟨(R u46 Z665 46),(R (R Z4864 u42 42) u106 106),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u63 Z1562 63),Z5694,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z7682,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3517⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3829,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z903 84),(R Z5034 u78 78),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1820,(R (R Z6881 u52 52) u116 116),Z1820,Z1820⟩,⟨Z2655,(R (R Z7852 u52 52) u116 116),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z364 71),Z4248,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1114,(R Z5331 u93 93),Z1114,Z1114⟩,⟨(R u71 Z2013 71),Z7148,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z2945 57)⟩,⟨⟨Z548,(R (R Z4580 u42 42) u106 106),Z548,Z548⟩,⟨(R u121 Z1277 121),(R Z5516 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2236,(R (R Z7449 u28 28) u92 92),Z2236,Z2236⟩,Z3333⟩,⟨⟨(R u71 Z740 71),(R (R Z4923 u78 78) u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1614,(R (R Z5764 u42 42) u106 106),Z1614,Z1614⟩,⟨Z2438,(R (R Z7725 u52 52) u116 116),Z2438,Z2438⟩,Z3568⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3880,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z945 84),Z5203,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1849,(R (R Z6990 u52 52) u116 116),Z1849,Z1849⟩,Z2757⟩,⟨⟨(R u65 Z418 65),Z4350,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1146 7),(R (R Z5377 u42 42) u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2061,Z7211,Z2061,Z2061⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z579,(R Z4739 u78 78),Z579,Z579⟩,⟨(R Z1362 u28 28),(R Z5577 u93 93),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2262,Z7535,Z2262,Z2262⟩,Z3385⟩,⟨⟨Z777,(R Z4945 u78 78),Z777,Z777⟩,⟨(R u1 Z1666 1),(R (R Z5784 u42 42) u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2487,(R (R Z7747 u28 28) u92 92),Z2487,Z2487⟩,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3641,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z794,(R (R Z4952 u78 78) u93 93),Z794,Z794⟩,⟨(R u65 Z1692 65),Z5818,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2501 u110 110),(R (R (R (R Z7752 u28 28) u52 52) u92 92) u116 116),(R Z2501 u110 110),(R Z2501 u110 110)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3885,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z958,(R (R Z5212 u42 42) u106 106),Z958,Z958⟩,⟨Z1859,(R (R (R (R Z6999 u28 28) u52 52) u92 92) u116 116),Z1859,Z1859⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4382 u42 42) u93 93) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1163 71),Z5383,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u102 Z2070 102),(R (R Z7250 u28 28) u92 92),(R u102 Z2070 102),(R u102 Z2070 102)⟩,(R u57 Z3034 57)⟩,⟨⟨Z590,Z4780,Z590,Z590⟩,⟨Z1378,(R (R Z5608 u42 42) u106 106),Z1378,Z1378⟩,⟨Z2277,Z7561,Z2277,Z2277⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3719,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z845 65),(R (R Z4976 u78 78) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1750 102),(R (R Z6769 u28 28) u92 92),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u121 Z2542 121),Z7791,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4030,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1038,(R (R Z5248 u42 42) u106 106),Z1038,Z1038⟩,⟨(R u102 Z1905 102),(R (R Z7058 u28 28) u92 92),(R u102 Z1905 102),(R u102 Z1905 102)⟩,Z2854⟩,⟨⟨(R (R Z489 u78 78) u106 106),Z4478,(R (R Z489 u78 78) u106 106),(R (R Z489 u78 78) u106 106)⟩,⟨(R Z1205 u20 20),Z5431,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2126 121),(R (R Z7305 u52 52) u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R (R Z3123 u92 92) u116 116) u122 122)⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z4828 u42 42) u106 106),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5664 u42 42) u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2308,(R (R Z7645 u28 28) u92 92),Z2308,Z2308⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3787,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z885 u20 20),(R (R (R Z5015 u42 42) u78 78) u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1802,Z6858,Z1802,Z1802⟩,⟨(R (R Z2610 u116 116) u122 122),(R (R Z7832 u52 52) u116 116),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4088 u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1088,Z5308,Z1088,Z1088⟩,⟨(R u7 Z1986 7),Z7124,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨Z529,(R (R Z4566 u42 42) u106 106),Z529,Z529⟩,⟨Z1235,Z5476,Z1235,Z1235⟩,⟨Z2220,(R (R Z7390 u52 52) u116 116),Z2220,Z2220⟩,(R Z3315 u127 127)⟩,⟨⟨(R u7 Z710 7),Z4870,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u63 Z1571 63),Z5702,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u63 Z2407 63),(R (R Z7692 u28 28) u92 92),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3528⟩⟩,⟨⟨⟨Z141,Z3854,Z141,Z141⟩,⟨Z909,(R Z5040 u78 78),Z909,Z909⟩,⟨Z1829,Z6928,Z1829,Z1829⟩,(R Z2661 u116 116)⟩,⟨⟨(R u71 Z369 71),(R (R Z4274 u42 42) u106 106),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1126 u118 118),(R (R Z5342 u42 42) u106 106),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2022 71),Z7167,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2956 121)⟩,⟨⟨Z557,Z4590,Z557,Z557⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5527 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2241,Z7464,Z2241,Z2241⟩,Z3351⟩,⟨⟨(R u71 Z749 71),(R Z4930 u78 78),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1635,(R (R Z5770 u42 42) u106 106),Z1635,Z1635⟩,⟨(R Z2452 u127 127),(R (R Z7734 u28 28) u92 92),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z804,(R Z4958 u78 78),Z804,Z804⟩,⟨(R u65 Z1700 65),Z5844,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2506 u110 110),(R (R (R (R Z7761 u28 28) u52 52) u92 92) u116 116),(R Z2506 u110 110),(R Z2506 u110 110)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3982,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z999 84),Z5218,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1867 u116 116),Z7018,(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z2826⟩,⟨⟨Z440,(R Z4416 u93 93),Z440,Z440⟩,⟨(R u71 Z1171 71),Z5394,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2074,(R (R (R (R Z7255 u28 28) u52 52) u92 92) u116 116),Z2074,Z2074⟩,(R u121 Z3058 121)⟩,⟨⟨(R Z597 u92 92),(R Z4799 u93 93),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1386,(R (R Z5612 u42 42) u106 106),Z1386,Z1386⟩,⟨Z2287,(R (R Z7594 u28 28) u92 92),Z2287,Z2287⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3753,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z853 65),(R Z4984 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1762 u106 106),(R (R Z6808 u28 28) u92 92),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 Z2550 121),(R (R Z7801 u52 52) u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4055 u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1053,(R (R Z5270 u42 42) u106 106),Z1053,Z1053⟩,⟨(R u102 Z1951 102),Z7078,(R u102 Z1951 102),(R u102 Z1951 102)⟩,Z2863⟩,⟨⟨Z493,Z4504,Z493,Z493⟩,⟨(R u84 Z1215 84),Z5438,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2190,(R (R Z7341 u52 52) u116 116),Z2190,Z2190⟩,(R u63 Z3231 63)⟩,⟨⟨(R Z651 u93 93),Z4840,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R Z1547 u78 78) u93 93),(R (R Z5668 u42 42) u106 106),(R (R Z1547 u78 78) u93 93),(R (R Z1547 u78 78) u93 93)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7656,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3805,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z891 84),(R (R (R Z5019 u42 42) u78 78) u106 106),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1813,Z6865,Z1813,Z1813⟩,⟨Z2629,Z7839,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z341 7),(R Z4096 u78 78),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1103,(R (R Z5317 u42 42) u106 106),Z1103,Z1103⟩,⟨(R u7 Z1993 7),(R (R Z7131 u28 28) u92 92),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z2925 u116 116) u118 118)⟩,⟨⟨Z540,(R (R Z4571 u42 42) u106 106),Z540,Z540⟩,⟨(R u57 Z1245 57),Z5490,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2224,Z7407,Z2224,Z2224⟩,Z3320⟩,⟨⟨(R u7 Z720 7),Z4879,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1585,(R (R Z5755 u42 42) u106 106),Z1585,Z1585⟩,⟨(R u63 Z2420 63),Z7701,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3545⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3861,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z932,(R Z5048 u78 78),Z932,Z932⟩,⟨(R Z1839 u52 52),Z6955,(R Z1839 u52 52),(R Z1839 u52 52)⟩,Z2665⟩,⟨⟨(R u1 Z389 1),Z4322,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1132 7),Z5355,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2036,(R (R Z7172 u52 52) u116 116),Z2036,Z2036⟩,(R u121 Z2963 121)⟩,⟨⟨(R Z569 u28 28),Z4636,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R Z1336 u92 92) u122 122),(R (R (R Z5545 u42 42) u93 93) u106 106),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨Z2249,Z7508,Z2249,Z2249⟩,Z3357⟩,⟨⟨Z759,(R Z4937 u78 78),Z759,Z759⟩,⟨(R Z1653 u92 92),(R (R Z5775 u42 42) u106 106),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨(R u46 Z2456 46),(R (R (R (R Z7739 u28 28) u52 52) u92 92) u116 116),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3665,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z808 u78 78),(R Z4963 u78 78),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1706,Z6727,Z1706,Z1706⟩,⟨(R u57 Z2515 57),(R (R Z7765 u28 28) u92 92),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R Z270 u38 38),Z4002,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R Z5226 u93 93),(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨Z1871,Z7031,Z1871,Z1871⟩,(R u63 Z2833 63)⟩,⟨⟨Z452,(R (R Z4430 u42 42) u106 106),Z452,Z452⟩,⟨Z1182,(R (R (R Z5421 u42 42) u93 93) u106 106),Z1182,Z1182⟩,⟨Z2083,(R (R Z7263 u52 52) u116 116),Z2083,Z2083⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨Z605,Z4807,Z605,Z605⟩,⟨(R Z1390 u92 92),Z5620,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2291 u106 106),(R (R Z7616 u52 52) u116 116),(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z864,(R Z4989 u78 78),Z864,Z864⟩,⟨Z1782,(R (R Z6842 u28 28) u92 92),Z1782,Z1782⟩,⟨Z2570,(R (R Z7813 u52 52) u116 116),Z2570,Z2570⟩⟩,⟨⟨(R u71 Z329 71),(R Z4060 u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1072,(R (R Z5274 u42 42) u106 106),Z1072,Z1072⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R Z7085 u28 28) u92 92),(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,Z2874⟩,⟨⟨Z514,(R (R Z4556 u42 42) u106 106),Z514,Z514⟩,⟨(R u84 Z1221 84),(R (R Z5464 u42 42) u106 106),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2204,(R (R Z7359 u28 28) u92 92),Z2204,Z2204⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z657,(R (R Z4861 u42 42) u106 106),Z657,Z657⟩,⟨Z1558,Z5673,Z1558,Z1558⟩,⟨(R Z2347 u125 125),(R (R Z7671 u52 52) u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3503⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3826,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z899,(R Z5025 u78 78),Z899,Z899⟩,⟨Z1817,Z6878,Z1817,Z1817⟩,⟨(R Z2637 u52 52),(R (R Z7849 u52 52) u116 116),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4216 u42 42) u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1108,(R Z5327 u93 93),Z1108,Z1108⟩,⟨(R u71 Z2007 71),(R (R (R (R Z7135 u28 28) u52 52) u92 92) u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R Z2930 u116 116) u118 118)⟩,⟨⟨Z545,(R (R Z4576 u42 42) u106 106),Z545,Z545⟩,⟨(R u121 Z1270 121),(R (R (R Z5511 u42 42) u93 93) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2232,(R (R Z7444 u28 28) u92 92),Z2232,Z2232⟩,Z3325⟩,⟨⟨(R u71 Z733 71),Z4899,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1604 u127 127),(R (R Z5759 u42 42) u106 106),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2431,(R (R Z7716 u52 52) u116 116),Z2431,Z2431⟩,Z3563⟩⟩,⟨⟨⟨Z182,Z3866,Z182,Z182⟩,⟨(R Z941 u20 20),(R Z5194 u93 93),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1845,Z6978,Z1845,Z1845⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨(R u1 Z402 1),Z4334,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1141 7),(R (R Z5374 u42 42) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u102 Z2057 102),(R (R Z7192 u28 28) u92 92),(R u102 Z2057 102),(R u102 Z2057 102)⟩,(R u57 Z3020 57)⟩,⟨⟨Z574,(R Z4735 u78 78),Z574,Z574⟩,⟨(R (R Z1340 u92 92) u122 122),(R (R (R Z5549 u42 42) u93 93) u106 106),(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨Z2259,(R (R Z7527 u28 28) u92 92),Z2259,Z2259⟩,Z3378⟩,⟨⟨Z771,(R (R (R Z4942 u42 42) u78 78) u106 106),Z771,Z771⟩,⟨(R Z1657 u92 92),(R (R Z5780 u42 42) u106 106),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R u46 Z2469 46),(R (R Z7743 u28 28) u92 92),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3694,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z817 1),(R (R (R (R Z4969 u42 42) u78 78) u93 93) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1734 u38 38) u42 42),Z6744,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u57 Z2524 57),Z7772,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R Z294 u78 78),Z4014,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),(R Z5232 u93 93),(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨(R u102 Z1899 102),Z7038,(R u102 Z1899 102),(R u102 Z1899 102)⟩,Z2838⟩,⟨⟨Z469,Z4464,Z469,Z469⟩,⟨Z1197,(R Z5426 u93 93),Z1197,Z1197⟩,⟨(R Z2105 u42 42),(R (R Z7288 u52 52) u116 116),(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R (R Z3118 u116 116) u122 122)⟩,⟨⟨Z620,(R (R (R Z4816 u42 42) u93 93) u106 106),Z620,Z620⟩,⟨Z1461,Z5640,Z1461,Z1461⟩,⟨(R u46 Z2297 46),(R (R Z7632 u52 52) u116 116),(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3780,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z881,(R Z4997 u78 78),Z881,Z881⟩,⟨Z1794,(R (R (R (R Z6846 u28 28) u52 52) u92 92) u116 116),Z1794,Z1794⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7823,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4081 u42 42) u78 78) u106 106),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1076,Z5299,Z1076,Z1076⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),Z7107,(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,Z2878⟩,⟨⟨Z522,(R (R Z4562 u42 42) u106 106),Z522,Z522⟩,⟨(R u84 Z1226 84),(R (R Z5468 u42 42) u106 106),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2213,Z7367,Z2213,Z2213⟩,(R u126 Z3303 126)⟩,⟨⟨(R u46 Z667 46),(R (R Z4865 u42 42) u106 106),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u63 Z1563 63),Z5696,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),(R (R Z7683 u52 52) u116 116),(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,Z3519⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3830,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z904 84),(R Z5036 u78 78),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1822,(R (R Z6891 u28 28) u92 92),Z1822,Z1822⟩,Z2657⟩,⟨⟨(R u71 Z365 71),(R Z4260 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1116,(R Z5332 u93 93),Z1116,Z1116⟩,⟨(R u71 Z2016 71),Z7154,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z2946 57)⟩,⟨⟨Z550,(R (R Z4581 u42 42) u106 106),Z550,Z550⟩,⟨Z1288,(R Z5517 u93 93),Z1288,Z1288⟩,⟨Z2237,(R (R Z7450 u28 28) u92 92),Z2237,Z2237⟩,Z3335⟩,⟨⟨(R u71 Z742 71),(R Z4924 u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5765 u42 42) u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2440,Z7727,Z2440,Z2440⟩,Z3570⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3881,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z947 84),Z5205,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1851,(R (R Z6994 u28 28) u92 92),Z1851,Z1851⟩,Z2758⟩,⟨⟨(R u65 Z421 65),Z4362,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1148 7),(R (R Z5378 u42 42) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2064,(R (R Z7217 u28 28) u92 92),Z2064,Z2064⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z581,(R (R (R Z4741 u42 42) u78 78) u106 106),Z581,Z581⟩,⟨(R Z1363 u28 28),(R (R Z5588 u42 42) u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2273,(R (R Z7537 u52 52) u116 116),Z2273,Z2273⟩,Z3386⟩,⟨⟨Z780,(R Z4946 u78 78),Z780,Z780⟩,⟨(R u1 Z1668 1),(R (R Z5786 u42 42) u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2488,(R (R Z7748 u28 28) u92 92),Z2488,Z2488⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3642,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z801,(R Z4953 u78 78),Z801,Z801⟩,⟨(R u65 Z1694 65),Z5821,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2502 u110 110),(R (R Z7753 u28 28) u92 92),(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3886,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z961,Z5213,Z961,Z961⟩,⟨Z1862,(R (R Z7000 u28 28) u92 92),Z1862,Z1862⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4383 u42 42) u93 93) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1165 71),Z5390,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u102 Z2071 102),(R (R Z7252 u28 28) u92 92),(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z593 u92 92),(R Z4785 u93 93),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1379,(R (R Z5609 u42 42) u106 106),Z1379,Z1379⟩,⟨Z2278,(R (R Z7562 u52 52) u116 116),Z2278,Z2278⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z847 65),(R Z4979 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1751 102),(R (R Z6783 u28 28) u92 92),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u121 Z2544 121),(R (R Z7796 u52 52) u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4036,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1044,Z5253,Z1044,Z1044⟩,⟨Z1911,Z7064,Z1911,Z1911⟩,Z2855⟩,⟨⟨(R Z490 u106 106),Z4482,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u84 Z1209 84),(R (R Z5433 u42 42) u106 106),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2128 121),Z7316,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3203 126)⟩,⟨⟨(R Z647 u78 78),Z4833,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u126 Z1539 126),(R (R Z5665 u42 42) u106 106),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2310,(R (R Z7648 u28 28) u92 92),Z2310,Z2310⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3789,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z886 u20 20),(R (R (R Z5016 u42 42) u78 78) u106 106),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1803,Z6859,Z1803,Z1803⟩,⟨(R (R Z2611 u118 118) u122 122),(R (R Z7835 u52 52) u116 116),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4090 u78 78),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5313 u93 93),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1987 7),(R (R Z7128 u28 28) u92 92),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2912⟩,⟨⟨Z531,(R (R Z4567 u42 42) u106 106),Z531,Z531⟩,⟨(R u57 Z1239 57),Z5479,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2221,Z7392,Z2221,Z2221⟩,Z3317⟩,⟨⟨(R u7 Z714 7),Z4872,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u63 Z1572 63),Z5705,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u63 Z2413 63),(R (R Z7693 u28 28) u92 92),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3530⟩⟩,⟨⟨⟨Z159,Z3858,Z159,Z159⟩,⟨Z910,(R Z5042 u78 78),Z910,Z910⟩,⟨Z1831,Z6935,Z1831,Z1831⟩,(R Z2662 u116 116)⟩,⟨⟨(R u71 Z370 71),(R (R Z4275 u42 42) u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1127 u118 118),Z5344,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2023 71),(R (R Z7168 u52 52) u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2957 121)⟩,⟨⟨Z559,Z4602,Z559,Z559⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z5542 u42 42) u93 93) u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2242,Z7475,Z2242,Z2242⟩,Z3352⟩,⟨⟨(R u71 Z751 71),(R Z4932 u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1640,(R (R Z5771 u42 42) u106 106),Z1640,Z1640⟩,⟨(R Z2453 u127 127),(R (R Z7736 u28 28) u92 92),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z805 u78 78),(R Z4959 u78 78),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R u65 Z1701 65),Z5864,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2507,(R (R Z7762 u28 28) u92 92),Z2507,Z2507⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3986,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1002 84),(R Z5222 u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1868 u116 116),(R (R Z7020 u52 52) u116 116),(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R u63 Z2827 63)⟩,⟨⟨Z441,Z4421,Z441,Z441⟩,⟨(R u71 Z1172 71),Z5395,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2075,(R (R Z7256 u28 28) u92 92),Z2075,Z2075⟩,(R u121 Z3059 121)⟩,⟨⟨(R Z598 u92 92),Z4800,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1387,(R (R Z5613 u42 42) u106 106),Z1387,Z1387⟩,⟨Z2288,(R (R (R (R Z7595 u28 28) u52 52) u92 92) u116 116),Z2288,Z2288⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3754,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z854 65),(R Z4986 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1765,Z6835,Z1765,Z1765⟩,⟨(R u121 Z2551 121),(R (R Z7806 u52 52) u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4056 u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1056,(R (R Z5271 u42 42) u106 106),Z1056,Z1056⟩,⟨(R u102 Z1954 102),(R (R Z7080 u52 52) u116 116),(R u102 Z1954 102),(R u102 Z1954 102)⟩,Z2864⟩,⟨⟨Z499,(R (R Z4553 u42 42) u106 106),Z499,Z499⟩,⟨Z1217,Z5439,Z1217,Z1217⟩,⟨Z2191,Z7349,Z2191,Z2191⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z653,Z4842,Z653,Z653⟩,⟨Z1553,(R (R Z5669 u42 42) u106 106),Z1553,Z1553⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z7658 u52 52) u116 116),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3806,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z892 84),(R Z5021 u78 78),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1814,(R (R Z6867 u52 52) u116 116),Z1814,Z1814⟩,⟨Z2632,(R (R Z7844 u52 52) u116 116),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z342 7),(R Z4114 u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1104,Z5319,Z1104,Z1104⟩,⟨(R u7 Z1995 7),(R (R Z7132 u28 28) u92 92),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R Z2926 u116 116) u118 118)⟩,⟨⟨Z541,(R (R Z4572 u42 42) u106 106),Z541,Z541⟩,⟨(R u57 Z1248 57),Z5491,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2226,(R (R Z7413 u28 28) u92 92),Z2226,Z2226⟩,Z3321⟩,⟨⟨(R u7 Z722 7),Z4885,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5756 u42 42) u106 106),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2423,Z7708,Z2423,Z2423⟩,Z3546⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3862,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z935,(R Z5051 u78 78),Z935,Z935⟩,⟨Z1840,(R (R Z6957 u52 52) u116 116),Z1840,Z1840⟩,Z2719⟩,⟨⟨(R u1 Z392 1),(R (R Z4330 u42 42) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1135 7),Z5356,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2047,Z7179,Z2047,Z2047⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R Z570 u28 28),Z4716,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R (R Z1337 u92 92) u122 122),(R (R (R Z5546 u42 42) u93 93) u106 106),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨Z2250,(R (R Z7510 u52 52) u116 116),Z2250,Z2250⟩,Z3372⟩,⟨⟨Z761,(R (R Z4938 u78 78) u93 93),Z761,Z761⟩,⟨(R Z1654 u92 92),(R (R Z5776 u42 42) u106 106),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u46 Z2458 46),(R (R Z7740 u28 28) u92 92),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3670,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z809,(R Z4964 u78 78),Z809,Z809⟩,⟨Z1712,Z6731,Z1712,Z1712⟩,⟨(R u57 Z2516 57),(R (R (R (R Z7766 u28 28) u52 52) u92 92) u116 116),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z4010 u42 42) u106 106),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5227 u93 93),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z1893 u38 38),(R (R Z7032 u52 52) u116 116),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u63 Z2834 63)⟩,⟨⟨Z454,(R (R Z4431 u42 42) u106 106),Z454,Z454⟩,⟨Z1186,(R Z5423 u93 93),Z1186,Z1186⟩,⟨(R u57 Z2095 57),(R (R Z7276 u52 52) u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z609,Z4809,Z609,Z609⟩,⟨(R Z1391 u92 92),Z5621,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2292 u106 106),(R (R Z7625 u52 52) u116 116),(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3775,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z869,(R (R (R Z4992 u42 42) u78 78) u106 106),Z869,Z869⟩,⟨Z1787,(R (R Z6843 u28 28) u92 92),Z1787,Z1787⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z7815 u52 52) u116 116),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4061 u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1073 u93 93),(R (R Z5275 u42 42) u106 106),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R (R u102 Z1972 102) u110 110),Z7091,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,(R Z2875 u127 127)⟩,⟨⟨Z515,(R (R Z4558 u42 42) u106 106),Z515,Z515⟩,⟨Z1223,(R (R Z5465 u42 42) u106 106),Z1223,Z1223⟩,⟨Z2207,(R (R (R (R Z7360 u28 28) u52 52) u92 92) u116 116),Z2207,Z2207⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R u46 Z659 46),(R (R Z4862 u42 42) u106 106),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1559,Z5675,Z1559,Z1559⟩,⟨(R u62 (R u46 Z2351 46) 62),Z7674,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3827,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z901 84),(R Z5031 u78 78),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1818,(R (R Z6879 u52 52) u116 116),Z1818,Z1818⟩,⟨Z2639,Z7850,Z2639,Z2639⟩⟩,⟨⟨(R u71 Z362 71),Z4217,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1110,(R Z5328 u93 93),Z1110,Z1110⟩,⟨(R u71 Z2010 71),(R (R Z7136 u28 28) u92 92),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z2939 57)⟩,⟨⟨Z546,(R (R Z4578 u42 42) u106 106),Z546,Z546⟩,⟨(R u121 Z1271 121),(R Z5513 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2233,(R (R Z7446 u28 28) u92 92),Z2233,Z2233⟩,Z3326⟩,⟨⟨(R u71 Z736 71),(R Z4921 u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5761 u42 42) u106 106),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2432,Z7719,Z2432,Z2432⟩,Z3564⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3868,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z942 u20 20),Z5196,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1846,(R (R Z6980 u52 52) u116 116),Z1846,Z1846⟩,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨(R u1 Z405 1),Z4343,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u7 Z1143 7),(R (R Z5375 u42 42) u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u102 Z2058 102),Z7198,(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R u57 Z3021 57)⟩,⟨⟨Z576,(R (R Z4737 u78 78) u93 93),Z576,Z576⟩,⟨Z1341,(R Z5559 u93 93),Z1341,Z1341⟩,⟨Z2260,(R (R (R (R Z7529 u28 28) u52 52) u92 92) u116 116),Z2260,Z2260⟩,Z3382⟩,⟨⟨Z774,(R Z4943 u78 78),Z774,Z774⟩,⟨(R Z1658 u92 92),(R (R Z5781 u42 42) u106 106),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨Z2485,(R (R Z7744 u28 28) u92 92),Z2485,Z2485⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3696,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z823 1),(R (R Z4971 u78 78) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1739 102),Z6749,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u121 Z2535 121),(R (R Z7780 u52 52) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4022,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1023,(R (R Z5237 u42 42) u106 106),Z1023,Z1023⟩,⟨(R u102 Z1900 102),(R (R Z7043 u28 28) u92 92),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u63 Z2839 63)⟩,⟨⟨Z480,(R (R Z4473 u42 42) u106 106),Z480,Z480⟩,⟨Z1198,(R Z5427 u93 93),Z1198,Z1198⟩,⟨(R u121 Z2121 121),Z7289,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R (R Z3119 u92 92) u116 116) u122 122)⟩,⟨⟨Z621,(R Z4817 u93 93),Z621,Z621⟩,⟨Z1464,Z5643,Z1464,Z1464⟩,⟨(R u46 Z2299 46),Z7639,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3783,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z882,(R (R (R Z5012 u42 42) u78 78) u106 106),Z882,Z882⟩,⟨Z1796,(R (R Z6847 u28 28) u92 92),Z1796,Z1796⟩,⟨Z2596,(R (R Z7825 u52 52) u116 116),Z2596,Z2596⟩⟩,⟨⟨Z334,(R (R (R Z4082 u42 42) u78 78) u106 106),Z334,Z334⟩,⟨Z1077,Z5303,Z1077,Z1077⟩,⟨Z1977,(R (R Z7108 u28 28) u92 92),Z1977,Z1977⟩,Z2888⟩,⟨⟨Z523,(R (R Z4563 u42 42) u106 106),Z523,Z523⟩,⟨(R u84 Z1227 84),(R (R Z5469 u42 42) u106 106),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2216,(R (R Z7375 u52 52) u116 116),Z2216,Z2216⟩,(R u126 Z3304 126)⟩,⟨⟨(R u46 Z670 46),(R (R Z4866 u42 42) u106 106),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u63 Z1566 63),Z5698,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2401,Z7684,Z2401,Z2401⟩,Z3521⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3833,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z905 84),(R Z5037 u78 78),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1823,Z6897,Z1823,Z1823⟩,Z2658⟩,⟨⟨(R u71 Z366 71),Z4264,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1119,(R Z5335 u93 93),Z1119,Z1119⟩,⟨(R u71 Z2018 71),(R (R Z7156 u52 52) u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z2947 57)⟩,⟨⟨Z551,(R (R Z4582 u42 42) u106 106),Z551,Z551⟩,⟨Z1296,(R Z5519 u93 93),Z1296,Z1296⟩,⟨Z2238,(R (R (R (R Z7451 u28 28) u52 52) u92 92) u116 116),Z2238,Z2238⟩,Z3337⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4927 u42 42) u78 78) u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5766 u42 42) u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2448 u127 127),(R (R Z7728 u52 52) u116 116),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3572⟩⟩,⟨⟨⟨Z189,Z3882,Z189,Z189⟩,⟨(R u84 Z948 84),(R Z5208 u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1853,(R (R Z6995 u28 28) u92 92),Z1853,Z1853⟩,Z2761⟩,⟨⟨(R u65 Z422 65),(R Z4373 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1149 7),(R (R Z5379 u42 42) u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u102 Z2067 102),Z7234,(R u102 Z2067 102),(R u102 Z2067 102)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z583,(R Z4747 u78 78),Z583,Z583⟩,⟨(R Z1364 u28 28),Z5589,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2274,Z7548,Z2274,Z2274⟩,Z3388⟩,⟨⟨Z783,(R Z4947 u78 78),Z783,Z783⟩,⟨(R u1 Z1672 1),Z5794,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2489,(R (R Z7749 u28 28) u92 92),Z2489,Z2489⟩,Z3620⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29438 ok29438)
