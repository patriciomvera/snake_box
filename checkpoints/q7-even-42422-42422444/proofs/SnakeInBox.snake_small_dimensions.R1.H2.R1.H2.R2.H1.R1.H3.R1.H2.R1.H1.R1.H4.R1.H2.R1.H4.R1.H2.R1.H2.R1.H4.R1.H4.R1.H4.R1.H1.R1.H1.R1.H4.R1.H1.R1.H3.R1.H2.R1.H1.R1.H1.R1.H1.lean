import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s39216 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490121) (lf 16443277380) (lf 57349)) (node (lf 12819095703) (lf 1035951068658057312) (lf 7969849215037097885734) (lf 12819095703)) (node (lf 6644359235) (lf 119852807700532) (lf 6644359235) (lf 6644359235)) (node (lf 61029942616103) (lf 8412724216084984234060) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1138699) (lf 3449251) (lf 8191029983444245594120) (lf 1138699)) (node (lf 15369347237) (lf 918817891968155672) (lf 15369347237) (lf 15369347237)) (node (lf 99739700883462732043010058) (lf 1117019159478976564) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856929895) (lf 1103463281693196296) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1204243) (lf 864785695783780396) (lf 8191246156226359771144) (lf 1204243)) (node (lf 1062944631225090188) (lf 864776895194464284) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1098997070630109332) (lf 123151745351738) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8121147495) (lf 1103490770289606676) (lf 8121147495) (lf 8121147495))) (node (node (lf 119307280507029) (lf 119852807700491) (lf 108861583835156) (lf 119307280507029)) (node (lf 100617327796375) (lf 981879282807029804) (lf 100617327796375) (lf 100617327796375)) (node (lf 105785658228184424664121374) (lf 8855392024062220468288) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3162383) (lf 1103489671851704356) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597573) (lf 3391835) (lf 16845979722) (lf 1597573)) (node (lf 88521357631641) (lf 1117019160754192486) (lf 8191264192615101841456) (lf 88521357631641)) (node (lf 42336097181701) (lf 1080969471201902644) (lf 42336097181701) (lf 42336097181701)) (node (lf 135805324288199) (lf 1035944469642133588) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 81000834017446539126980612) (lf 125353386082315) (lf 6125057697579801018376) (lf 81000834017446539126980612)) (node (lf 127005875364007) (lf 9371927857734559154200) (lf 127005875364007) (lf 127005875364007)) (node (lf 182524098150412) (lf 1080963973643714614) (lf 182524098150412) (lf 182524098150412)) (node (lf 140203773452495) (lf 1103489669972656136) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 29139004497941) (lf 105557411659787) (lf 7969660049559096819724) (lf 29139004497941)) (node (lf 62125695672337) (lf 1080949679992668188) (lf 62125695672337) (lf 62125695672337)) (node (lf 1108007568621060294) (lf 1026937269984591930) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 206716307161192) (lf 1103489670912180246) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 50029725442067) (lf 136348770959418) (lf 96767089967126) (lf 50029725442067)) (node (lf 34638576050203) (lf 9371810775139363586092) (lf 34638576050203) (lf 34638576050203)) (node (lf 17114587343) (lf 8855473088855513284672) (lf 17114587343) (lf 17114587343)) (node (lf 3490073) (lf 1130512369261789222) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1409392645) (lf 3539297) (lf 1130531064717836382) (lf 1409392645)) (node (lf 7084274890716363292816) (lf 774702703623634968) (lf 8560262135479863541828) (lf 7084274890716363292816)) (node (lf 8412670172895966150788) (lf 1026932871938015284) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129454243941) (lf 1080983764853407834) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 647179) (lf 918817895927611416) (lf 7969741112153366380552) (lf 647179)) (node (lf 1044931881714614408) (lf 7084324429206577840156) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 7449862223) (lf 981884781439172662) (lf 7449862223) (lf 7449862223)) (node (lf 132507124990184) (lf 1103469879031496716) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 7822122132367603810436) (lf 7113965575) (lf 8560054939110678544396) (lf 7822122132367603810436)) (node (lf 106114751766673) (lf 8855464061865049227292) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426767385) (lf 1144037459110920250) (lf 66526426767385) (lf 66526426767385)) (node (lf 1720444884563509310) (lf 1130500273828397082) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 18143888236557) (lf 112159514787912) (lf 8191210137324945391642) (lf 18143888236557)) (node (lf 69823350956087) (lf 9371900847131911159852) (lf 69823350956087) (lf 69823350956087)) (node (lf 6913040483) (lf 116555346772040) (lf 6913040483) (lf 6913040483)) (node (lf 3211559) (lf 16443064362) (lf 3211559) (lf 3211559)))) (node (node (node (lf 73735) (lf 3285391) (lf 6124985639985762959368) (lf 73735)) (node (lf 11476983971) (lf 1143997876691959832) (lf 130856380121176) (lf 11476983971)) (node (lf 40136939708425) (lf 1080983764853276724) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712016101) (lf 1144039658134257764) (lf 16712016101) (lf 16712016101))) (node (node (lf 1695919) (lf 85765799510027) (lf 96766150443016) (lf 1695919)) (node (lf 26941055131661) (lf 1144000075715215388) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728659) (lf 9150666024534118629430) (lf 1728659) (lf 1728659)) (node (lf 2056439) (lf 1130531059214909452) (lf 2056439) (lf 2056439))) (node (node (lf 6715326495144419672198) (lf 100064886849590) (lf 7969687075554907602964) (lf 6715326495144419672198)) (node (lf 3557072917) (lf 981879282806980652) (lf 3557072917) (lf 3557072917)) (node (lf 1558295504352788506) (lf 954868679756546112) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3318163) (lf 1130507970812559392) (lf 3318163) (lf 3318163))) (node (node (lf 2214846487) (lf 1008918475777507404) (lf 7305676355290286866468) (lf 2214846487)) (node (lf 1581121) (lf 9372026947921477763116) (lf 1581121) (lf 1581121)) (node (lf 1603338648727093284) (lf 125351439925320) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3522871) (lf 1130525564072607792) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 548869) (lf 3293515) (lf 1130525565414785092) (lf 548869)) (node (lf 1318945) (lf 1035953267949748324) (lf 8781559997477323096102) (lf 1318945)) (node (lf 15235326147) (lf 7114014772) (lf 15235326147) (lf 15235326147)) (node (lf 56631493189671) (lf 8855473095452583051340) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 614411) (lf 3187075) (lf 6493947543058389352456) (lf 614411)) (node (lf 1368103) (lf 1026904284635660312) (lf 1368103) (lf 1368103)) (node (lf 120410282221763) (lf 139646433312820) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129856897103) (lf 1130488177992351752) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 3422740499) (lf 1035922481624170540) (lf 8560199052099731406856) (lf 3422740499)) (node (lf 12819243183) (lf 8265006121918684200988) (lf 12819243183) (lf 12819243183)) (node (lf 14564352199) (lf 131948912115770) (lf 14564352199) (lf 14564352199)) (node (lf 7986798647) (lf 16845537300) (lf 7986798647) (lf 7986798647))) (node (node (lf 14563877015) (lf 125351036928011) (lf 127553281785876) (lf 14563877015)) (node (lf 1581239) (lf 94565114003500) (lf 1581239) (lf 1581239)) (node (lf 123710025195727) (lf 8486484164185122619456) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293455) (lf 16443015204) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1204363) (lf 3211615) (lf 1130534361910591562) (lf 1204363)) (node (lf 123705863954585) (lf 1117024658312331376) (lf 108864402407486) (lf 123705863954585)) (node (lf 55530505150469) (lf 116553870278708) (lf 55530505150469) (lf 55530505150469)) (node (lf 127008828350631) (lf 1144030862041235540) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 112710479126669) (lf 136348502523915) (lf 7231862342004387381256) (lf 112710479126669)) (node (lf 1450151) (lf 1026904285038542872) (lf 1450151) (lf 1450151)) (node (lf 130305886822541) (lf 864791191127326774) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080995317645164718) (lf 16442785800) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 46732801187861) (lf 112155286732811) (lf 7305604284502109274124) (lf 46732801187861)) (node (lf 1369155862660481040) (lf 8412634117704157593628) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 1108007568620961942) (lf 1144030862041055290) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 16712130777) (lf 16442900502) (lf 16712130777) (lf 16712130777))) (node (node (lf 85231410240267290920763402) (lf 105562176553024) (lf 8781532967083465801750) (lf 85231410240267290920763402)) (node (lf 483381) (lf 1008900880974020652) (lf 483381) (lf 483381)) (node (lf 53332690018337) (lf 9372026958916594040896) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277083) (lf 1103500667102363686) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630814725) (lf 3457381) (lf 6051162634893771505672) (lf 4630814725)) (node (lf 8265006124671624741008) (lf 8855211858086892765208) (lf 8781560015069509140550) (lf 8265006124671624741008)) (node (lf 56630151028807) (lf 1117004865827602484) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129454243913) (lf 8486529217773582450784) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1187975) (lf 1008889888743620632) (lf 6494019600652427411464) (lf 1187975)) (node (lf 10994520700901422022666) (lf 85765799706652) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 14966972615) (lf 9150593966940080570422) (lf 14966972615) (lf 14966972615)) (node (lf 132506990739632) (lf 1130494775330652172) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 1237015) (lf 131948911951883) (lf 118756651761676) (lf 1237015)) (node (lf 16174817457) (lf 8855473069064303984668) (lf 16174817457) (lf 16174817457)) (node (lf 16711950553) (lf 1144039658134208570) (lf 16711950553) (lf 16711950553)) (node (lf 1148555360443547838) (lf 1130512368456482842) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 2214830101) (lf 116557561364552) (lf 90170691190816) (lf 2214830101)) (node (lf 11732696719620923899934) (lf 9150593961442522431532) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 15504023779) (lf 1008926169741606984) (lf 15504023779) (lf 15504023779)) (node (lf 3326247) (lf 1130525563669954602) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1122439) (lf 3441009) (lf 8191020976244990836744) (lf 1122439)) (node (lf 15235113123) (lf 83567716024344) (lf 15235113123) (lf 15235113123)) (node (lf 57730333745221) (lf 1035951066443415604) (lf 57730333745221) (lf 57730333745221)) (node (lf 1630363545429098570) (lf 1080990361923174502) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 2214731789) (lf 85771235688476) (lf 104462731952136) (lf 2214731789)) (node (lf 3288702989) (lf 9371765730346996776988) (lf 3288702989) (lf 3288702989)) (node (lf 48933972369477) (lf 954868679756480570) (lf 48933972369477) (lf 48933972369477)) (node (lf 2056419) (lf 1103469879568367636) (lf 2056419) (lf 2056419))) (node (node (lf 48929945346069) (lf 1035927979182309430) (lf 7305631310497920057364) (lf 48929945346069)) (node (lf 34638307581975) (lf 94565113954348) (lf 34638307581975) (lf 34638307581975)) (node (lf 1126021967331868874) (lf 1035933474257174592) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3514795) (lf 16442982432) (lf 3514795) (lf 3514795))) (node (node (lf 4228112411) (lf 1008922873824018516) (lf 8560081973902582349860) (lf 4228112411)) (node (lf 4362477601) (lf 918834384642424884) (lf 4362477601) (lf 4362477601)) (node (lf 125909316706469) (lf 1080990361923141704) (lf 125909316706469) (lf 125909316706469)) (node (lf 3350935) (lf 1130511271360757822) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3457357) (lf 16443293766) (lf 286739)) (node (lf 53330676293661) (lf 1117018061242564708) (lf 8560081977201117233194) (lf 53330676293661)) (node (lf 15235375299) (lf 105557948629044) (lf 15235375299) (lf 15235375299)) (node (lf 108203214782563847118798918) (lf 8412724220483030745172) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1663115) (lf 3383707) (lf 7453178234893030866952) (lf 1663115)) (node (lf 1324114369164140550) (lf 1143997876692123672) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 981896882577490058) (lf 864791188308705334) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 69826438324303) (lf 1130493675550572552) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12013707411) (lf 1080958477897957420) (lf 130851011411976) (lf 12013707411)) (node (lf 16040452267) (lf 8855301932278463594524) (lf 16040452267) (lf 16040452267)) (node (lf 14967054487) (lf 981896874993221690) (lf 14967054487) (lf 14967054487)) (node (lf 17114783975) (lf 1130534358286712852) (lf 17114783975) (lf 17114783975))) (node (node (lf 119307280490633) (lf 7114014727) (lf 8191048005539336503318) (lf 119307280490633)) (node (lf 2039991) (lf 864785691287486508) (lf 2039991) (lf 2039991)) (node (lf 17114603743) (lf 8412724209487914467392) (lf 17114603743) (lf 17114603743)) (node (lf 3293461) (lf 1103509463061299236) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597587) (lf 3318163) (lf 16846143582) (lf 1597587)) (node (lf 123705863938201) (lf 7822122132363240767512) (lf 127556100358206) (lf 123705863938201)) (node (lf 125908377247941) (lf 126450682888244) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805189808295) (lf 8412724223781565628506) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 112711552835717) (lf 774702708119928856) (lf 8191093033839028895752) (lf 112711552835717)) (node (lf 1908903) (lf 9150620972045170425880) (lf 1908903) (lf 1908903)) (node (lf 1062962225558880396) (lf 981884780365283382) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1974385) (lf 1130525561388253192) (lf 1974385) (lf 1974385))) (node (node (lf 83418980840616371454885892) (lf 116557561364532) (lf 7305631306099873546252) (lf 83418980840616371454885892)) (node (lf 106114751783085) (lf 8265096193911231774748) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526963769429) (lf 119853881704506) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056411) (lf 1103509462121775126) (lf 2056411) (lf 2056411))) (node (node (lf 120407194837147) (lf 1026926277485690944) (lf 127553416003606) (lf 120407194837147)) (node (lf 532525) (lf 1116987273641525292) (lf 532525) (lf 532525)) (node (lf 193520556769312) (lf 1035940071326974024) (lf 193520556769312) (lf 193520556769312)) (node (lf 3211553) (lf 1130531060959739942) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221568645) (lf 3424615) (lf 7010393326728413020168) (lf 13221568645)) (node (lf 2885984291) (lf 864774695634239512) (lf 130855172161606) (lf 2885984291)) (node (lf 12027736546106405347334) (lf 1035944469373550644) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 66527500738633) (lf 9371972933313251541088) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1302667) (lf 83571944275992) (lf 7453250292487068925960) (lf 1302667)) (node (lf 783720904639398026) (lf 954848888547082268) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6107603027) (lf 8855464076158700388406) (lf 6107603027) (lf 6107603027)) (node (lf 811059) (lf 1130500272888872972) (lf 811059) (lf 811059))) (node (node (lf 10256524826167014998022) (lf 136348770959412) (lf 82473304375316) (lf 10256524826167014998022)) (node (lf 1466419) (lf 9372026939125384740892) (lf 1466419) (lf 1466419)) (node (lf 123709622493337) (lf 1144040757645852730) (lf 123709622493337) (lf 123709622493337)) (node (lf 3187075) (lf 1130525562596212762) (lf 3187075) (lf 3187075))) (node (node (lf 88521223348365) (lf 125353386082376) (lf 8560145022098342395936) (lf 88521223348365)) (node (lf 140200551833775) (lf 9371972904725949218860) (lf 140200551833775) (lf 140200551833775)) (node (lf 15504007331) (lf 1144034160575987784) (lf 15504007331) (lf 15504007331)) (node (lf 3178801) (lf 1130507971886301232) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1122313) (lf 3359091) (lf 6124994647185017716744) (lf 1122313)) (node (lf 10773132750418740527108) (lf 1080947480969297944) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12101532535098123534404) (lf 1144037459110920244) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16175177957) (lf 9372026979807314968678) (lf 16175177957) (lf 16175177957))) (node (node (lf 3288604689) (lf 1080949681804935196) (lf 7305793433487435923464) (lf 3288604689)) (node (lf 130303739125925) (lf 954848888547131420) (lf 130303739125925) (lf 130303739125925)) (node (lf 1531272257522516036) (lf 1035933474257109050) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1859763) (lf 1130494775867523092) (lf 1859763) (lf 1859763))) (node (node (lf 18143619751945) (lf 1116992772475125814) (lf 8191075026037589147668) (lf 18143619751945)) (node (lf 11437512780695877238806) (lf 819749694074175532) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9224371956382669815962) (lf 1144019866924679232) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211529) (lf 1130531060557086752) (lf 3211529) (lf 3211529))) (node (node (lf 6375858207) (lf 1144030862041055239) (lf 107763145932836) (lf 6375858207)) (node (lf 106115691323553) (lf 1035927976698888244) (lf 106115691323553) (lf 106115691323553)) (node (lf 9003074085041039229124) (lf 136347495776328) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211591) (lf 16845881406) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1106053) (lf 3424597) (lf 1130531063107223622) (lf 1106053)) (node (lf 87045020344130017658339344) (lf 126453166194790) (lf 8781541985277836836906) (lf 87045020344130017658339344)) (node (lf 55530505150531) (lf 1008911876090232884) (lf 55530505150531) (lf 55530505150531)) (node (lf 128108608643239) (lf 9371954912317672259668) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 42333143932933) (lf 83571943604235) (lf 87970057289736) (lf 42333143932933)) (node (lf 15503515811) (lf 8265096191712208519192) (lf 15503515811) (lf 15503515811)) (node (lf 182524098199620) (lf 981884780365168694) (lf 182524098199620) (lf 182524098199620)) (node (lf 132507192058063) (lf 1103478674856214536) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12013756563) (lf 100064886702132) (lf 5903624713299868942348) (lf 12013756563)) (node (lf 8781505959783715651750) (lf 954848888547246108) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14967005335) (lf 1080976068271767610) (lf 14967005335) (lf 14967005335)) (node (lf 16577781943) (lf 1130494776001740822) (lf 16577781943) (lf 16577781943))) (node (node (lf 14563942553) (lf 131950455947322) (lf 8560009908611962896406) (lf 14563942553)) (node (lf 2039961) (lf 8412580083304722071596) (lf 2039961) (lf 2039961)) (node (lf 14967070927) (lf 1026926275271098432) (lf 14967070927) (lf 14967070927)) (node (lf 3277079) (lf 1130500274633703462) (lf 3277079) (lf 3277079)))) (node (node (node (lf 872488965) (lf 3440993) (lf 16846274670) (lf 872488965)) (node (lf 106113677861009) (lf 9371648634557661675544) (lf 111063828348996) (lf 106113677861009)) (node (lf 1026937276964839618) (lf 139646433034292) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 9076843046387410583718) (lf 9371972930014716657754) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7527046280383705464964) (lf 83572212318232) (lf 7231871349203642138632) (lf 7527046280383705464964)) (node (lf 15637717129) (lf 9372026936926361485336) (lf 15637717129) (lf 15637717129)) (node (lf 6375989323) (lf 1116992771199664182) (lf 6375989323) (lf 6375989323)) (node (lf 202317723664432) (lf 1130484879725854732) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 117108525703317) (lf 125353654517812) (lf 8560009903114404757516) (lf 117108525703317)) (node (lf 132504104607919) (lf 8412697168098940895260) (lf 132504104607919) (lf 132504104607919)) (node (lf 66526426865689) (lf 1026943867054456890) (lf 66526426865689) (lf 66526426865689)) (node (lf 2089087) (lf 1130491477735243802) (lf 2089087) (lf 2089087))) (node (node (lf 981870491076804746) (lf 1116998269764829248) (lf 7305631313796454940698) (lf 981870491076804746)) (node (lf 368669) (lf 9371864818334892130348) (lf 368669) (lf 368669)) (node (lf 15101313184) (lf 981901273039798344) (lf 15101313184) (lf 15101313184)) (node (lf 3195173) (lf 1130507971483648042) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074183301) (lf 3441003) (lf 8190984947447971807240) (lf 11074183301)) (node (lf 11208532131) (lf 1026904284635496472) (lf 130855440597066) (lf 11208532131)) (node (lf 15503843527) (lf 1144030862041055284) (lf 15503843527) (lf 15503843527)) (node (lf 15638257893) (lf 8855473108646722584676) (lf 15638257893) (lf 15638257893))) (node (node (lf 1433735) (lf 85770967089180) (lf 8781415865796572561416) (lf 1433735)) (node (lf 95668988559498) (lf 1035913683047710748) (lf 95668988559498) (lf 95668988559498)) (node (lf 14295916739) (lf 9371981917422762115126) (lf 14295916739) (lf 14295916739)) (node (lf 2056437) (lf 16442818572) (lf 2056437) (lf 2056437))) (node (node (lf 10671562903) (lf 100059450884107) (lf 5903651739295679725588) (lf 10671562903)) (node (lf 12282388643) (lf 864785690750517292) (lf 12282388643) (lf 12282388643)) (node (lf 50033349713947) (lf 1117024657037197370) (lf 50033349713947) (lf 50033349713947)) (node (lf 3252619) (lf 1130493677161185312) (lf 3252619) (lf 3252619))) (node (node (lf 86321998758028) (lf 9329000520) (lf 111061412429856) (lf 86321998758028)) (node (lf 1144019871287656606) (lf 1080958476085968940) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 57731139018789) (lf 1080987063388209224) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309873) (lf 16443113520) (lf 3309873) (lf 3309873)))) (node (node (node (lf 79791760533807327459983364) (lf 3252619) (lf 7305586267904576503816) (lf 79791760533807327459983364)) (node (lf 11611185315) (lf 7822284261949826400280) (lf 11611185315) (lf 11611185315)) (node (lf 50032947060803) (lf 1117018059967332404) (lf 50032947060803) (lf 50032947060803)) (node (lf 15906676909) (lf 1144050653250650218) (lf 15906676909) (lf 15906676909))) (node (node (lf 10805715081) (lf 94567328546860) (lf 8781532959386884407304) (lf 10805715081)) (node (lf 130303739076749) (lf 85769020981276) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311307530437) (lf 1144019866924613690) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007269) (lf 1130500273425743892) (lf 2007269) (lf 2007269))) (node (node (lf 10330573015638421438472) (lf 9328721978) (lf 93468420816916) (lf 10330573015638421438472)) (node (lf 12819292327) (lf 864785690750566444) (lf 12819292327) (lf 12819292327)) (node (lf 69825498701903) (lf 9371864829330008408128) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195149) (lf 1130496975964553252) (lf 3195149) (lf 3195149))) (node (node (lf 14966595743) (lf 1144034160575987719) (lf 118758262374436) (lf 14966595743)) (node (lf 4765294659) (lf 105557411708980) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041038983332) (lf 1144050653250650184) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3342663) (lf 1103509464806129726) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 90117) (lf 3162443) (lf 16845930564) (lf 90117)) (node (lf 14966579351) (lf 1080987064931844192) (lf 107763280150566) (lf 14966579351)) (node (lf 13356277955) (lf 123151745237044) (lf 13356277955) (lf 13356277955)) (node (lf 57731273252903) (lf 9150593979034708475980) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 106507) (lf 3473785) (lf 8559964864919107715080) (lf 106507)) (node (lf 15369281669) (lf 954846689523990552) (lf 15369281669) (lf 15369281669)) (node (lf 99740291233317385788735498) (lf 1144040757645852724) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826572574827) (lf 1130484879457419272) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1543675923) (lf 94562832187403) (lf 8781541966586139164680) (lf 1543675923)) (node (lf 1062946280693858444) (lf 7527136358968959959068) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1098995421161226388) (lf 125351037042746) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8121147447) (lf 1130512368053829652) (lf 8121147447) (lf 8121147447))) (node (node (lf 88520954929289) (lf 119856096297018) (lf 111060607123476) (lf 88520954929289)) (node (lf 105015642742935) (lf 1008900880973905964) (lf 105015642742935) (lf 105015642742935)) (node (lf 12913288357932668928030) (lf 9150539929242110165056) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3211535) (lf 1130511269615927332) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1204359) (lf 3440987) (lf 1130522267282505802) (lf 1204359)) (node (lf 106113677910173) (lf 1144040758518464614) (lf 118759067680816) (lf 106113677910173)) (node (lf 55531042054213) (lf 1116998268757737524) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608413863) (lf 8855473099850629562452) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 81000834017453136398098442) (lf 126452897726475) (lf 6272631650169745866760) (lf 81000834017453136398098442)) (node (lf 8486322024707295297670) (lf 8412724187497681911832) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130305886871749) (lf 1144014369366425654) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203773452463) (lf 1130511267736879112) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46731190542357) (lf 9060286516) (lf 8559955859918876213260) (lf 46731190542357)) (node (lf 62126769446929) (lf 1116978477548503068) (lf 62126769446929) (lf 62126769446929)) (node (lf 999917878626533526) (lf 116555346772026) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 206716307161176) (lf 1130511268676403222) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 50031738724379) (lf 139646432919559) (lf 104463671476246) (lf 50031738724379)) (node (lf 32439015923739) (lf 918828887084433452) (lf 32439015923739) (lf 32439015923739)) (node (lf 17114587295) (lf 1080969471202246720) (lf 17114587295) (lf 17114587295)) (node (lf 3522841) (lf 1130514568285077542) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2483134469) (lf 3375461) (lf 1130534363252768862) (lf 2483134469)) (node (lf 8264866511433774596240) (lf 7822194189957278826520) (lf 8781623064364780814404) (lf 8264866511433774596240)) (node (lf 1026937276964839556) (lf 1035940071326974004) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 66527500755045) (lf 1117012562409242714) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 647175) (lf 954846692946640920) (lf 8191102041038283653128) (lf 647175)) (node (lf 1400875) (lf 7527046286976412385308) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 9371927874227233570870) (lf 13893198023) (lf 13893198023)) (node (lf 1085498367919587504) (lf 1130491476795719692) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 954848893111279762) (lf 9060565044) (lf 8560081960708442816524) (lf 954848893111279762)) (node (lf 132504104607917) (lf 9150611967044938924060) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101272277) (lf 125351439925306) (lf 15101272277) (lf 15101272277)) (node (lf 140203773386943) (lf 1130507970409906202) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2214830107) (lf 116553870278663) (lf 107762474844186) (lf 2214830107)) (node (lf 69823216705591) (lf 8486484153190006341676) (lf 69823216705591) (lf 69823216705591)) (node (lf 7181475939) (lf 1080980466318344264) (lf 7181475939) (lf 7181475939)) (node (lf 3227943) (lf 16845717546) (lf 3227943) (lf 3227943)))) (node (node (node (lf 188423) (lf 3309935) (lf 7010429355525432049672) (lf 188423)) (node (lf 12013854883) (lf 819738698957897752) (lf 127558247841886) (lf 12013854883)) (node (lf 57730333745223) (lf 1117012562409111604) (lf 57730333745223) (lf 57730333745223)) (node (lf 16712081641) (lf 9150666049822886068324) (lf 16712081641) (lf 16712081641))) (node (node (lf 7600842271574581133446) (lf 85771235573788) (lf 8781442887394336833544) (lf 7600842271574581133446)) (node (lf 24741897609229) (lf 819740897981153308) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569923) (lf 9372026953419035902006) (lf 14698569923) (lf 14698569923)) (node (lf 2023651) (lf 1130534357749841932) (lf 2023651) (lf 2023651))) (node (node (lf 1253401) (lf 1008906381149601846) (lf 8559982885914686996500) (lf 1253401)) (node (lf 1387137825643986964) (lf 1008900880973856812) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12765570287405265141786) (lf 981890277923422272) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326211) (lf 1130511269347491872) (lf 3326211) (lf 3326211))) (node (node (lf 4228128799) (lf 1026932874287022156) (lf 7453250307880231714852) (lf 4228128799)) (node (lf 4362592305) (lf 100059450884148) (lf 4362592305) (lf 4362592305)) (node (lf 128108474425541) (lf 1080989262411497544) (lf 128108474425541) (lf 128108474425541)) (node (lf 3391803) (lf 1103509463866605616) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 286727) (lf 3342667) (lf 1103509465208782916) (lf 286727)) (node (lf 53328528793625) (lf 125351439925259) (lf 118758396592166) (lf 53328528793625)) (node (lf 13624729795) (lf 131948912001076) (lf 13624729795) (lf 13624729795)) (node (lf 65428391780391) (lf 9371981929517390020684) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 1155211) (lf 3219847) (lf 7010456377123196321800) (lf 1155211)) (node (lf 56628540137507) (lf 1035911484024619032) (lf 56628540137507) (lf 56628540137507)) (node (lf 120410416439491) (lf 1117024657037197364) (lf 120410416439491) (lf 120410416439491)) (node (lf 69826572574799) (lf 1103469878763061256) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5570224147) (lf 94565113888779) (lf 118756383326216) (lf 5570224147)) (node (lf 16040468655) (lf 8412580074508629049372) (lf 16040468655) (lf 16040468655)) (node (lf 14564352151) (lf 136347495497786) (lf 14564352151) (lf 14564352151)) (node (lf 17114800375) (lf 1103500665894404116) (lf 17114800375) (lf 17114800375))) (node (node (lf 88520954912905) (lf 125353654517818) (lf 130851816718356) (lf 88520954912905)) (node (lf 12953510041) (lf 1080958476085575724) (lf 12953510041) (lf 12953510041)) (node (lf 140202833862875) (lf 981890278997311552) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326223) (lf 16845668388) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335435) (lf 3244383) (lf 16443441240) (lf 1335435)) (node (lf 123708011454623) (lf 702645108243398680) (lf 111063425695806) (lf 123708011454623)) (node (lf 117111747289283) (lf 119852807815220) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805726941383) (lf 9150666041026793046100) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 112711552868493) (lf 702645113813434392) (lf 7305649318299359805448) (lf 112711552868493)) (node (lf 11879637129) (lf 9150611964845915668504) (lf 11879637129) (lf 11879637129)) (node (lf 129756131049668) (lf 9371810780636921724982) (lf 129756131049668) (lf 129756131049668)) (node (lf 1144046262788145326) (lf 16845438984) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 46732801122309) (lf 116553870114823) (lf 7969687071156861091852) (lf 46732801122309)) (node (lf 11216124835161333661712) (lf 8486421093999130017820) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1108007568218308758) (lf 1008926169741606970) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 16712016089) (lf 16845553686) (lf 16712016089) (lf 16712016089))) (node (node (lf 85232590831888008332066826) (lf 105562444988480) (lf 108861718052886) (lf 85232590831888008332066826)) (node (lf 483373) (lf 1026915279751938092) (lf 483373) (lf 483373)) (node (lf 193520556818520) (lf 954875276826345544) (lf 193520556818520) (lf 193520556818520)) (node (lf 3293467) (lf 1130522264866586662) (lf 3293467) (lf 3293467)))) (node (node (node (lf 9463472261) (lf 3506533) (lf 6124949611188743929864) (lf 9463472261)) (node (lf 8265006124671490523280) (lf 9150359763266782461976) (lf 118760544075846) (lf 8265006124671490523280)) (node (lf 12027628456416746422278) (lf 1144026463994478644) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 66527500755017) (lf 1026943867457142880) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1302673) (lf 1026904284635267079) (lf 7010528434717234380808) (lf 1302673)) (node (lf 10994736873683535806474) (lf 864776894657495068) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 16040714439) (lf 9371954895824997842998) (lf 16040714439) (lf 16040714439)) (node (lf 974947) (lf 1103475376589717516) (lf 974947) (lf 974947))) (node (node (lf 30238247673875) (lf 131950724382772) (lf 8781695091172493295628) (lf 30238247673875)) (node (lf 16174686353) (lf 9371981903129110954012) (lf 16174686353) (lf 16174686353)) (node (lf 15101272217) (lf 126450951569466) (lf 15101272217) (lf 15101272217)) (node (lf 1148555359906676926) (lf 1130514567479771162) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 88521223397525) (lf 119856096297032) (lf 91270202834976) (lf 88521223397525)) (node (lf 140200686117047) (lf 9371954890327439704108) (lf 140200686117047) (lf 140200686117047)) (node (lf 15369789635) (lf 1026940568519524424) (lf 15369789635) (lf 15369789635)) (node (lf 3162411) (lf 1103509463463952426) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1237127) (lf 3457393) (lf 8559955857719852957704) (lf 1237127)) (node (lf 8338730055520019054755) (lf 1008889885857628184) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166948361) (lf 123152416636980) (lf 48933166948361) (lf 48933166948361)) (node (lf 1630363545429098538) (lf 1117019159479009382) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 3288473613) (lf 954848891969896476) (lf 7969849198544423469064) (lf 3288473613)) (node (lf 97318390292645) (lf 864776894657544220) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933972369429) (lf 981890277923356730) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056403) (lf 1130491477332590612) (lf 2056403) (lf 2056403))) (node (node (lf 18143619768329) (lf 1080963975187660854) (lf 7453205263087864905748) (lf 18143619768329)) (node (lf 65424633159703) (lf 1080958476085526572) (lf 65424633159703) (lf 65424633159703)) (node (lf 1126021967331868826) (lf 105560230395968) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3547567) (lf 16845635616) (lf 3547567) (lf 3547567))) (node (node (lf 6375596059) (lf 1026937272333533268) (lf 7305766427282834440228) (lf 6375596059)) (node (lf 1441187619047604256) (lf 954863182198259764) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 130307766132933) (lf 1117019159478976584) (lf 130307766132933) (lf 130307766132933)) (node (lf 3506497) (lf 1130512370872401982) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 548883) (lf 3490125) (lf 16845946950) (lf 548883)) (node (lf 35736342700049) (lf 1144039658134208523) (lf 7453367404769078444074) (lf 35736342700049)) (node (lf 8338874188302428700867) (lf 918839882200645684) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798886) (lf 1008922871877861460) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1155085) (lf 3408255) (lf 84671522357256) (lf 1155085)) (node (lf 10847144912192639614982) (lf 7822338305145354944536) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 981897982089117834) (lf 100060390441014) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13503521126143666995278) (lf 1103473177297993736) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 14161191059) (lf 1116987274648551468) (lf 8560262102494514708488) (lf 14161191059)) (node (lf 12819226791) (lf 9150449837458353291292) (lf 12819226791) (lf 12819226791)) (node (lf 16577667271) (lf 1008918473160097850) (lf 16577667271) (lf 16577667271)) (node (lf 2089207) (lf 1130488178931875862) (lf 2089207) (lf 2089207))) (node (node (lf 14563877013) (lf 9060565050) (lf 87970996813846) (lf 14563877013)) (node (lf 1581209) (lf 7527136367765052981292) (lf 1581209) (lf 1581209)) (node (lf 15101321375) (lf 8486511185782886891584) (lf 15101321375) (lf 15101321375)) (node (lf 3162391) (lf 1130531060825522212) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597603) (lf 3342687) (lf 16443572328) (lf 1597603)) (node (lf 106113677893777) (lf 8264843990133075312664) (lf 130854635290686) (lf 106113677893777)) (node (lf 117111747289221) (lf 7114129460) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076870068535266394310) (lf 8486529214475047567450) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 112711552966797) (lf 83571943833624) (lf 8781388844198808289288) (lf 112711552966797)) (node (lf 1450149) (lf 1080947480969691160) (lf 1450149) (lf 1450149)) (node (lf 129756131000460) (lf 1008906378532159542) (lf 129756131000460) (lf 129756131000460)) (node (lf 62129856913457) (lf 1103509461182251016) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 86321931657363) (lf 119852807651339) (lf 7453205258689818394636) (lf 86321931657363)) (node (lf 132503030849709) (lf 8412670146501176623132) (lf 132503030849709) (lf 132503030849709)) (node (lf 53332287332377) (lf 1080983764853276730) (lf 53332287332377) (lf 53332287332377)) (node (lf 2056429) (lf 1130531059885998102) (lf 2056429) (lf 2056429))) (node (node (lf 120407060603027) (lf 1035933476472012864) (lf 8781623039076013375510) (lf 120407060603027)) (node (lf 532509) (lf 1144008871808401452) (lf 532509) (lf 532509)) (node (lf 123710025179297) (lf 112157300195400) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244321) (lf 1130534359494672422) (lf 3244321) (lf 3244321)))) (node (node (node (lf 10000375941) (lf 3457383) (lf 7305541231908302716936) (lf 10000375941)) (node (lf 2886000675) (lf 83567715975192) (lf 118760812511306) (lf 2886000675)) (node (lf 12027736546106338197510) (lf 116555346772020) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66528037642313) (lf 1117015860944126048) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1433739) (lf 1080947482513244184) (lf 93467615510536) (lf 1433739)) (node (lf 783720904639398026) (lf 981870486713958428) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6107586579) (lf 9371972910223507357750) (lf 6107586579) (lf 6107586579)) (node (lf 679987) (lf 1130507969470382092) (lf 679987) (lf 679987))) (node (node (lf 10256632912558071889926) (lf 139646432870407) (lf 7969669061156398088212) (lf 10256632912558071889926)) (node (lf 3691421747) (lf 9372062967922403770396) (lf 3691421747) (lf 3691421747)) (node (lf 1117015867454554264) (lf 131948912394298) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3195139) (lf 1103509462390210586) (lf 3195139) (lf 3195139))) (node (node (lf 720662262378037388) (lf 125353654517832) (lf 107762877497376) (lf 720662262378037388)) (node (lf 140200551833759) (lf 1035922479409578028) (lf 140200551833759) (lf 140200551833759)) (node (lf 1035953273856082082) (lf 1026943867054456904) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3211569) (lf 1103489672657010736) (lf 3211569) (lf 3211569)))) (node (node (node (lf 40133852209157) (lf 3391859) (lf 6272568599774962565128) (lf 40133852209157)) (node (lf 10773348923200854310916) (lf 1116976278525132824) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12101532535098123534344) (lf 1035953265466703924) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16175177933) (lf 9372063008604333998182) (lf 16175177933) (lf 16175177933))) (node (node (lf 9731940489) (lf 1116978478555529244) (lf 7453367386077380771848) (lf 9731940489)) (node (lf 130303739125901) (lf 981870486714007580) (lf 130303739125901) (lf 130303739125901)) (node (lf 1531272257522515988) (lf 105560230330426) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1728691) (lf 1103475377126588436) (lf 1728691) (lf 1728691))) (node (node (lf 48930482233365) (lf 105557411708939) (lf 8560009907512451268628) (lf 48930482233365)) (node (lf 12819292339) (lf 819749695013699628) (lf 12819292339) (lf 12819292339)) (node (lf 1826911) (lf 7822338327135587500096) (lf 1826911) (lf 1826911)) (node (lf 3227913) (lf 1130534359092019232) (lf 3227913) (lf 3227913))) (node (node (lf 10805829787) (lf 1144030862041055243) (lf 7969876235535350530084) (lf 10805829787)) (node (lf 12953460897) (lf 100062672109620) (lf 12953460897) (lf 12953460897)) (node (lf 9003074085041039229092) (lf 139646433312840) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227975) (lf 1103500668712976446) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138821) (lf 3473749) (lf 1103512763877933126) (lf 1138821)) (node (lf 87046200935750735069642768) (lf 1080990363466727526) (lf 8560262121186212380714) (lf 87046200935750735069642768)) (node (lf 55531042021443) (lf 1026926274868150324) (lf 55531042021443) (lf 55531042021443)) (node (lf 135805726957799) (lf 8855464092651374805076) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 42334217805837) (lf 85770966892555) (lf 7969714090555602108424) (lf 42334217805837)) (node (lf 12282355879) (lf 8412670144302153367576) (lf 12282355879) (lf 12282355879)) (node (lf 1495237412451287052) (lf 1008906378532044854) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507192058031) (lf 1130500272620437512) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161240211) (lf 3892740107) (lf 7305577262904345001996) (lf 14161240211)) (node (lf 1450033) (lf 981870486714122268) (lf 1450033) (lf 1450033)) (node (lf 14966907031) (lf 1117004865827602490) (lf 14966907031) (lf 14966907031)) (node (lf 2023607) (lf 1130496975025029142) (lf 2023607) (lf 2023607))) (node (node (lf 14563877001) (lf 131948912001035) (lf 7305649325995941199894) (lf 14563877001)) (node (lf 136352328237208) (lf 864785693569187884) (lf 136352328237208) (lf 136352328237208)) (node (lf 17114587355) (lf 9150611986836148224064) (lf 17114587355) (lf 17114587355)) (node (lf 3293463) (lf 1130507971215212582) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1409359877) (lf 3473761) (lf 1103509466550960216) (lf 1409359877)) (node (lf 123705863905425) (lf 774702702281457688) (lf 118760409858116) (lf 123705863905425)) (node (lf 954875284410613892) (lf 954875276826345524) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9076870068535266164902) (lf 1035947768177016922) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7527046286980976582794) (lf 864774700399067160) (lf 7305658325498614562824) (lf 7527046286980976582794)) (node (lf 1450121) (lf 9372062965723380514840) (lf 1450121) (lf 1450121)) (node (lf 7449731147) (lf 1144014369366540342) (lf 7449731147) (lf 7449731147)) (node (lf 132507192107241) (lf 1130485979237498892) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 117108257235077) (lf 126452897726516) (lf 7453223273088327909388) (lf 117108257235077)) (node (lf 12953460909) (lf 9150593952646429409308) (lf 12953460909) (lf 12953460909)) (node (lf 66526963769417) (lf 123152416636986) (lf 66526963769417) (lf 66526963769417)) (node (lf 69826438225983) (lf 1130493676758532122) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 981871590588432522) (lf 1116998270033264704) (lf 7969714100451206758426) (lf 981871590588432522)) (node (lf 1564735) (lf 8265096202707324796972) (lf 1564735) (lf 1564735)) (node (lf 123709958062240) (lf 1008922871206674504) (lf 123709958062240) (lf 123709958062240)) (node (lf 3227941) (lf 1130511270018580522) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221666949) (lf 3457387) (lf 8781280757807751200776) (lf 13221666949)) (node (lf 11476967587) (lf 83569997676568) (lf 8781695125257353756746) (lf 11476967587)) (node (lf 1035941177349128326) (lf 1008926169741606964) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175145191) (lf 9150621013826612281444) (lf 16175145191) (lf 16175145191))) (node (node (lf 1695879) (lf 85765396856843) (lf 7010555456314998652936) (lf 1695879)) (node (lf 1417261) (lf 85769020932124) (lf 1417261) (lf 1417261)) (node (lf 14295916691) (lf 1080963973644107830) (lf 14295916691) (lf 14295916691)) (node (lf 2007267) (lf 16845471756) (lf 2007267) (lf 2007267))) (node (node (lf 12282175639) (lf 100064886734902) (lf 7231817312605183361044) (lf 12282175639)) (node (lf 12282388627) (lf 94562832252972) (lf 12282388627) (lf 12282388627)) (node (lf 1558297154224275530) (lf 1144046255204073530) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260675) (lf 1130494776672829472) (lf 3260675) (lf 3260675))) (node (node (lf 87971467526284) (lf 131950724382792) (lf 118757993938976) (lf 87971467526284)) (node (lf 1144019871287591070) (lf 1116987273641803820) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1603338648727339076) (lf 1117015860944044104) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3391797) (lf 16845766704) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9740205138888510980100) (lf 3375481) (lf 7453160220494521352200) (lf 9740205138888510980100)) (node (lf 15369281699) (lf 8412580072309605793816) (lf 15369281699) (lf 15369281699)) (node (lf 58829979623499) (lf 1144039658134208564) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906480301) (lf 9372063014101892137072) (lf 15906480301) (lf 15906480301))) (node (node (lf 11879456905) (lf 819749699509993516) (lf 7453376393276635529224) (lf 11879456905)) (node (lf 792728653582860428) (lf 1080949679992553500) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311307530389) (lf 112155286896698) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007253) (lf 1103486372243030036) (lf 2007253) (lf 2007253))) (node (node (lf 88520954929301) (lf 112155286781963) (lf 96766955749396) (lf 88520954929301)) (node (lf 12819292311) (lf 94562832302124) (lf 12819292311) (lf 12819292311)) (node (lf 69825498701855) (lf 8265096213702441074752) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244301) (lf 1103478676735262756) (lf 3244301) (lf 3244301))) (node (node (lf 10671579287) (lf 1144034161180262490) (lf 127554355527716) (lf 10671579287)) (node (lf 5570601027) (lf 4832313396) (lf 5570601027) (lf 5570601027)) (node (lf 1892455) (lf 954875278302806092) (lf 1892455) (lf 1892455)) (node (lf 3408201) (lf 1130531062570352702) (lf 3408201) (lf 3408201)))))) (node (node (node (node (node (lf 155653) (lf 3195211) (lf 1130522266879852612) (lf 155653)) (node (lf 14966841503) (lf 1117015861950873696) (lf 7453376409769309945894) (lf 14966841503)) (node (lf 13624713411) (lf 125351036928052) (lf 13624713411) (lf 13624713411)) (node (lf 61029808365639) (lf 9150611993433217990732) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 221195) (lf 3506553) (lf 6125012661583527231496) (lf 221195)) (node (lf 125905692565637) (lf 981868287690866712) (lf 125905692565637) (lf 125905692565637)) (node (lf 113813212455107) (lf 131948912394292) (lf 113813212455107) (lf 113813212455107)) (node (lf 62129856929871) (lf 1103464381204840456) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1812111379) (lf 94567328710700) (lf 111059801817096) (lf 1812111379)) (node (lf 11879702699) (lf 7822284264148849655836) (lf 11879702699) (lf 11879702699)) (node (lf 1098997070629994644) (lf 126450682888250) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 8523800679) (lf 1130514567077117972) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805780631) (lf 123154631229498) (lf 118757188632596) (lf 10805780631)) (node (lf 135802505322647) (lf 1026915279751823404) (lf 135802505322647) (lf 135802505322647)) (node (lf 12913288357382577569822) (lf 9371900858127027437632) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3244303) (lf 1130512369127571492) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335431) (lf 3473755) (lf 1130525565817438282) (lf 1335431)) (node (lf 123705863954589) (lf 131948912394247) (lf 127555160834096) (lf 123705863954589)) (node (lf 55530236715013) (lf 1144019866924613684) (lf 55530236715013) (lf 55530236715013)) (node (lf 131407143526599) (lf 9371981933915436531796) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 95117487743109) (lf 9060565003) (lf 6493992579054663139336) (lf 95117487743109)) (node (lf 1368229) (lf 9150593950447406153752) (lf 1368229) (lf 1368229)) (node (lf 112713566560397) (lf 8043645207327418089526) (lf 112713566560397) (lf 112713566560397)) (node (lf 1144046262788341966) (lf 1130512367248523272) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 29138736029701) (lf 4832264203) (lf 82472767504396) (lf 29138736029701)) (node (lf 1369129474381414416) (lf 7822338307344378200092) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1108007568621060246) (lf 1080980466318344250) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 206716307046488) (lf 1130512368188047382) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 50031738740763) (lf 139646432919563) (lf 8191210135125922136086) (lf 50031738740763)) (node (lf 11584834533905444192282) (lf 954857684640268332) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 9371954918371161129118) (lf 1116998268758081600) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3195163) (lf 16443031590) (lf 3195163) (lf 3195163)))) (node (node (node (lf 2483200005) (lf 3391845) (lf 5534653800828964536328) (lf 2483200005)) (node (lf 8265006124671624773784) (lf 8264916047727113371672) (lf 8781695121958818873412) (lf 8265006124671624773784)) (node (lf 1630279) (lf 112157300195380) (lf 1630279) (lf 1630279)) (node (lf 57731273498697) (lf 1144034160576118874) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 9961593097067841011718) (lf 954846693215076376) (lf 8560036922513145774088) (lf 9961593097067841011718)) (node (lf 58827831877675) (lf 9150359765465805717532) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972619) (lf 8412724203990356328502) (lf 14966972619) (lf 14966972619)) (node (lf 132507124990128) (lf 1103472078054785036) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 954846693886673028) (lf 7113965579) (lf 107761535320076) (lf 954846693886673028)) (node (lf 132503030833297) (lf 9371972895929856196636) (lf 132503030833297) (lf 132503030833297)) (node (lf 16711885013) (lf 1080989262411497530) (lf 16711885013) (lf 16711885013)) (node (lf 1148555360443678942) (lf 1103489671180615706) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 15944730714125) (lf 116557292929096) (lf 127553684439066) (lf 15944730714125)) (node (lf 11732417495893935570974) (lf 981879283881033772) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 6778806339) (lf 1117009263874179144) (lf 6778806339) (lf 6778806339)) (node (lf 3260711) (lf 1103500667370799146) (lf 3260711) (lf 3260711)))) (node (node (node (lf 319495) (lf 3375473) (lf 7305577260705321746440) (lf 319495)) (node (lf 15235080355) (lf 9371765728147973521432) (lf 130857453863016) (lf 15235080355)) (node (lf 48933166964745) (lf 1144034160575987764) (lf 48933166964745) (lf 48933166964745)) (node (lf 1117024664621465828) (lf 9372026978707803340900) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1187857) (lf 864776894657298439) (lf 7305766411889671651336) (lf 1187857)) (node (lf 3288703013) (lf 7084369465202851627036) (lf 3288703013) (lf 3288703013)) (node (lf 14698569875) (lf 105557948629050) (lf 14698569875) (lf 14698569875)) (node (lf 2023635) (lf 1130485979774369812) (lf 2023635) (lf 2023635))) (node (node (lf 18143619768341) (lf 1026920777309929483) (lf 6125039689778361270292) (lf 18143619768341)) (node (lf 1499191) (lf 1026915279751774252) (lf 1499191) (lf 1499191)) (node (lf 122610245066907) (lf 1008911876090298432) (lf 122610245066907) (lf 122610245066907)) (node (lf 3350935) (lf 1130512368859136032) (lf 3350935) (lf 3350935))) (node (node (lf 6375612447) (lf 1026932874555457612) (lf 8560054952304818077732) (lf 6375612447)) (node (lf 4362592289) (lf 864791188308672564) (lf 4362592289) (lf 4362592289)) (node (lf 130307497681093) (lf 1117018059967332424) (lf 130307497681093) (lf 130307497681093)) (node (lf 3244351) (lf 1130531061630828592) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 548871) (lf 3375437) (lf 1130534361507938372) (lf 548871)) (node (lf 35736342732825) (lf 1080989264223535204) (lf 127554489745446) (lf 35736342732825)) (node (lf 14161600707) (lf 136347495383092) (lf 14161600707) (lf 14161600707)) (node (lf 61029808136231) (lf 1117004865827848268) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1269899) (lf 3416479) (lf 7231817306008113594376) (lf 1269899)) (node (lf 1324087979878400006) (lf 1080947480969412632) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 927853687049044106) (lf 1144046255204073524) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 69826438324327) (lf 1130491476527284232) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10134659219) (lf 94567328989228) (lf 122054918258696) (lf 10134659219)) (node (lf 11745452199) (lf 8486367050803601473564) (lf 11745452199) (lf 11745452199)) (node (lf 14967054535) (lf 139646433034298) (lf 14967054535) (lf 14967054535)) (node (lf 16712130791) (lf 1103509461987557396) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805780629) (lf 126450682773515) (lf 5903651740395191353366) (lf 10805780629)) (node (lf 16711688375) (lf 1116987273641410604) (lf 16711688375) (lf 16711688375)) (node (lf 123710025195679) (lf 8855419045659984740416) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195157) (lf 1103500666968145956) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597579) (lf 3277151) (lf 16846094424) (lf 1597579)) (node (lf 88521223381137) (lf 702645108646051864) (lf 118760007204926) (lf 88521223381137)) (node (lf 125907840311491) (lf 123151745351732) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805726941351) (lf 9372026969911710318676) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 95118293049477) (lf 702645114081869848) (lf 7453223270889304653832) (lf 95118293049477)) (node (lf 15637815463) (lf 9371972893730832941080) (lf 15637815463) (lf 15637815463)) (node (lf 112713499443340) (lf 918834384642572342) (lf 112713499443340) (lf 112713499443340)) (node (lf 9372026984762097385646) (lf 1103500665089097736) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 83417800140907063963435012) (lf 116557292929076) (lf 8559982881516640485388) (lf 83417800140907063963435012)) (node (lf 1369155863667154960) (lf 8855355975473992138780) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 1777753) (lf 1026940568519524410) (lf 1777753) (lf 1777753)) (node (lf 1121531563521933528) (lf 1103500666028621846) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 85232590957989897477251082) (lf 954868683179196480) (lf 8191246163922941165590) (lf 85232590957989897477251082)) (node (lf 483357) (lf 1035922479140896812) (lf 483357) (lf 483357)) (node (lf 1585320401457315872) (lf 981896874993221704) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3326235) (lf 1130525563401519142) (lf 3326235) (lf 3326235)))) (node (node (node (lf 10000343173) (lf 3359079) (lf 6272523563778688778248) (lf 10000343173)) (node (lf 1335331) (lf 9371720692151699734552) (lf 122059079008326) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 1008922871206674484) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642341) (lf 8855464099248444571744) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1433745) (lf 1026904286984699928) (lf 7231889363602151653384) (lf 1433745)) (node (lf 10994736881380184383498) (lf 85766739230748) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 16040845519) (lf 8486529194683838267446) (lf 16040845519) (lf 16040845519)) (node (lf 974931) (lf 1130496974353940492) (lf 974931) (lf 974931))) (node (node (lf 30238650343447) (lf 136348502523956) (lf 5682272796012252938260) (lf 30238650343447)) (node (lf 132504104607889) (lf 1144000075715657756) (lf 132504104607889) (lf 132504104607889)) (node (lf 16711884953) (lf 1080990361923141690) (lf 16711884953) (lf 16711884953)) (node (lf 9408965512754617893054) (lf 16845586458) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88521223397517) (lf 123154362794056) (lf 96767761055776) (lf 88521223397517)) (node (lf 140200686117039) (lf 1026915280154820652) (lf 140200686117039) (lf 140200686117039)) (node (lf 15369789603) (lf 1035947767908483144) (lf 15369789603) (lf 15369789603)) (node (lf 3195179) (lf 1130531061228175402) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1368199) (lf 3482023) (lf 5682272789415183171592) (lf 1368199)) (node (lf 1351717) (lf 1026904284635545624) (lf 1351717) (lf 1351717)) (node (lf 57729259970569) (lf 1080987063388209204) (lf 57729259970569) (lf 57729259970569)) (node (lf 1630363545428901930) (lf 1144040757645885542) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 2214731785) (lf 954848892238331932) (lf 8191210127429340741640) (lf 2214731785)) (node (lf 97318390292621) (lf 85766739279900) (lf 97318390292621) (lf 97318390292621)) (node (lf 46734814781461) (lf 1008911876090232890) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056371) (lf 1103472078591655956) (lf 2056371) (lf 2056371))) (node (node (lf 48930482233367) (lf 1080963975456096310) (lf 87970862596116) (lf 48930482233367)) (node (lf 11437512784544503578662) (lf 1116987273641361452) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1126021967331803290) (lf 1080969471201968192) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3383707) (lf 1103500666699710496) (lf 3383707) (lf 3383707))) (node (node (lf 4228112407) (lf 1117009264881107028) (lf 104464611000356) (lf 4228112407)) (node (lf 12953575601) (lf 1008906378532012084) (lf 12953575601) (lf 12953575601)) (node (lf 128108474179749) (lf 1144040757645852744) (lf 128108474179749) (lf 128108474179749)) (node (lf 3547567) (lf 1130514569895690302) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548899) (lf 3375445) (lf 1130525565549002822) (lf 548899)) (node (lf 53328528744465) (lf 126450951569415) (lf 108863060230186) (lf 53328528744465)) (node (lf 1613893) (lf 954868679756480564) (lf 1613893) (lf 1613893)) (node (lf 131407277777123) (lf 8855446078252865290324) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 24740957921293) (lf 3441023) (lf 8191047997842755108872) (lf 24740957921293)) (node (lf 11745419427) (lf 8412634115505134338072) (lf 11745419427) (lf 11745419427)) (node (lf 1679437) (lf 918834384642457654) (lf 1679437) (lf 1679437)) (node (lf 13503584177088541540430) (lf 1130494775062216712) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 10403111059) (lf 1116987274916986924) (lf 8781623031379431981064) (lf 10403111059)) (node (lf 16040452263) (lf 9371810766343270563868) (lf 16040452263) (lf 16040452263)) (node (lf 14564253847) (lf 1035940071326974010) (lf 14564253847) (lf 14564253847)) (node (lf 17114783927) (lf 1130491477466808342) (lf 17114783927) (lf 17114783927))) (node (node (lf 10805780617) (lf 7114014731) (lf 7969714098252183502870) (lf 10805780617)) (node (lf 2040001) (lf 7822284272944942678060) (lf 2040001) (lf 2040001)) (node (lf 140202833862863) (lf 8855446067257749012544) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211543) (lf 1130534359360454692) (lf 3211543) (lf 3211543)))) (node (node (node (lf 7158066364012550996100) (lf 3375457) (lf 16846225512) (lf 7158066364012550996100)) (node (lf 123705863938193) (lf 8412417942723020161048) (lf 8781623061066245931070) (lf 123705863938193)) (node (lf 125907840311429) (lf 131948912115764) (lf 125907840311429) (lf 125907840311429)) (node (lf 9076870068535266394278) (lf 1026940568922259546) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 6346382602072256233604) (lf 83572212269080) (lf 6272640657369000624136) (lf 6346382602072256233604)) (node (lf 1351817) (lf 1116976278525526040) (lf 1351817) (lf 1351817)) (node (lf 1695823) (lf 1026920777310076982) (lf 1695823) (lf 1695823)) (node (lf 202317723713640) (lf 1130531058946473992) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 117108257235091) (lf 123154362794036) (lf 87970325725196) (lf 117108257235091)) (node (lf 12953460911) (lf 9150539909450900865052) (lf 12953460911) (lf 12953460911)) (node (lf 66526426865737) (lf 1117012562409111610) (lf 66526426865737) (lf 66526426865737)) (node (lf 2007277) (lf 1130534358420930582) (lf 2007277) (lf 2007277))) (node (node (lf 711654513434574986) (lf 1035933476740448320) (lf 8560289131788860375062) (lf 711654513434574986)) (node (lf 434221) (lf 7822338316140471222316) (lf 434221) (lf 434221)) (node (lf 15101313240) (lf 1117004865827602504) (lf 15101313240) (lf 15101313240)) (node (lf 3277089) (lf 1103478677137915946) (lf 3277089) (lf 3277089)))) (node (node (node (lf 11074117765) (lf 3359083) (lf 7453115184498247565320) (lf 11074117765)) (node (lf 3422871587) (lf 954846689523826712) (lf 122059347443786) (lf 3422871587)) (node (lf 13893165251) (lf 1080980466318344244) (lf 13893165251) (lf 13893165251)) (node (lf 132506789404901) (lf 9150666047623862812768) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1695883) (lf 1116976279532273688) (lf 8191120055436793167880) (lf 1695883)) (node (lf 95669055742090) (lf 1008892084880834588) (lf 95669055742090) (lf 95669055742090)) (node (lf 1745107) (lf 1035927976967716918) (lf 1745107) (lf 1745107)) (node (lf 1666396739890462770) (lf 1130512367516958732) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10256632915856673923078) (lf 139646432870411) (lf 8191029990041315360788) (lf 10256632915856673923078)) (node (lf 3959857203) (lf 819749693805723692) (lf 3959857203) (lf 3959857203)) (node (lf 1794139) (lf 136347495776314) (lf 1794139) (lf 1794139)) (node (lf 3219847) (lf 1130531060154433562) (lf 3219847) (lf 3219847))) (node (node (lf 87971467575444) (lf 126452897726536) (lf 8781532972581023940640) (lf 87971467575444)) (node (lf 864796144030826654) (lf 8855473077860397006892) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1876069) (lf 1035951066443415624) (lf 1876069) (lf 1876069)) (node (lf 3244337) (lf 1130512369932877872) (lf 3244337) (lf 3244337)))) (node (node (node (lf 40133852274697) (lf 3424627) (lf 7010438362724686807048) (lf 40133852274697)) (node (lf 10773348927598900822020) (lf 1143997876692008984) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12101532535098123517960) (lf 125351439925300) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16175177901) (lf 1117024657037197418) (lf 16175177901) (lf 16175177901))) (node (node (lf 10805715085) (lf 1116978478823964700) (lf 107761266884616) (lf 10805715085)) (node (lf 130304007577765) (lf 1008892084880883740) (lf 130304007577765) (lf 130304007577765)) (node (lf 1531270608053633044) (lf 1080969471201902650) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 9224480056518695862450) (lf 1130496974890811412) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 48929945329673) (lf 105562444922938) (lf 90169885884436) (lf 48929945329673)) (node (lf 12282388647) (lf 819749697295401004) (lf 12282388647) (lf 12282388647)) (node (lf 53332690034767) (lf 8412634137495366893632) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293449) (lf 1130494776941264932) (lf 3293449) (lf 3293449))) (node (node (lf 10805829783) (lf 119853881704455) (lf 108862657576996) (lf 10805829783)) (node (lf 106115624206496) (lf 1116992771199516724) (lf 106115624206496) (lf 106115624206496)) (node (lf 9003056068993060733092) (lf 1117024657037197384) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260743) (lf 1130522266477199422) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204357) (lf 3490133) (lf 1130534361642156102) (lf 1204357)) (node (lf 87046201075363972919820304) (lf 1080990363735162982) (lf 107763951239216) (lf 87046201075363972919820304)) (node (lf 46734412161093) (lf 1035933474257109044) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407277777095) (lf 9150611997831264501844) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 80999653353768227677749252) (lf 100064618266635) (lf 8191075019440519381000) (lf 80999653353768227677749252)) (node (lf 15503581351) (lf 9150539907251877609496) (lf 15503581351) (lf 15503581351)) (node (lf 182524098199564) (lf 1026920777309962294) (lf 182524098199564) (lf 182524098199564)) (node (lf 140203907735759) (lf 1103486371437723656) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1220629) (lf 9328607284) (lf 7453151215494289850380) (lf 1220629)) (node (lf 35737416605713) (lf 1026906483658915868) (lf 35737416605713) (lf 35737416605713)) (node (lf 16577716375) (lf 1144026463994478650) (lf 16577716375) (lf 16577716375)) (node (lf 2039929) (lf 1130500273559961622) (lf 2039929) (lf 2039929))) (node (node (lf 7969714099905612644488) (lf 131950724382778) (lf 90170020102166) (lf 7969714099905612644488)) (node (lf 4228341787) (lf 8855301941074556616748) (lf 4228341787) (lf 4228341787)) (node (lf 14967070879) (lf 9371972915721065496640) (lf 14967070879) (lf 14967070879)) (node (lf 3326231) (lf 1103489671985922086) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2483101701) (lf 3490145) (lf 1130531064315183192) (lf 2483101701)) (node (lf 123708011454617) (lf 774702702684110872) (lf 122058944790596) (lf 123708011454617)) (node (lf 1026932878448541828) (lf 981896874993221684) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870067985174806694) (lf 8855473103149164445786) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 253969) (lf 83571943997464) (lf 7453232278088559411208) (lf 253969)) (node (lf 1908913) (lf 774704901304713244) (lf 1908913) (lf 1908913)) (node (lf 6375989319) (lf 9371864823832450269238) (lf 6375989319) (lf 6375989319)) (node (lf 132507192107185) (lf 1103466580496564236) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 117108525670533) (lf 126450682724363) (lf 8560027917512914272268) (lf 117108525670533)) (node (lf 11879686289) (lf 8486529180390187106332) (lf 11879686289) (lf 11879686289)) (node (lf 53332287234073) (lf 1080987063388209210) (lf 53332287234073) (lf 53332287234073)) (node (lf 1720444884563640414) (lf 1130494776270176282) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1286173) (lf 1144019866924613643) (lf 8560009910810986151962) (lf 1286173)) (node (lf 35738356244535) (lf 8855392013067104190508) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101264032) (lf 1026937269984591944) (lf 15101264032) (lf 15101264032)) (node (lf 3309861) (lf 1130512369530224682) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221798021) (lf 3506539) (lf 5534689829625983565832) (lf 13221798021)) (node (lf 12013838499) (lf 1080947480969248792) (lf 122060286967896) (lf 12013838499)) (node (lf 48933166964805) (lf 1026940568519524404) (lf 48933166964805) (lf 48933166964805)) (node (lf 16712016103) (lf 1080989262411546724) (lf 16712016103) (lf 16712016103))) (node (node (lf 1433759) (lf 85771235524636) (lf 7305703361494888349704) (lf 1433759)) (node (lf 26941055131685) (lf 1080949679992504348) (lf 26941055131685) (lf 26941055131685)) (node (lf 1794259) (lf 1116992771199942710) (lf 1794259) (lf 1794259)) (node (lf 2007251) (lf 1130525561656688652) (lf 2007251) (lf 2007251))) (node (node (lf 12282159251) (lf 864791193073483830) (lf 7305604288900155785236) (lf 12282159251)) (node (lf 100067571941522) (lf 918828887084269612) (lf 100067571941522) (lf 100067571941522)) (node (lf 1558297154224275482) (lf 1144050653250650170) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3285391) (lf 1130496975696117792) (lf 3285391) (lf 3285391))) (node (node (lf 1302559) (lf 136348770959432) (lf 127554087092256) (lf 1302559)) (node (lf 9371810785588483047582) (lf 1144008871808679980) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1603338648727339044) (lf 1144037459110920264) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3522869) (lf 1103500667773452336) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9740205143286557491204) (lf 3408249) (lf 82472499068936) (lf 9740205143286557491204)) (node (lf 125905692565667) (lf 9150449835259330035736) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979639883) (lf 126450951569460) (lf 58829979639883) (lf 58829979639883)) (node (lf 1080994217999302828) (lf 1103458883646619656) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 11879587985) (lf 94561892663307) (lf 108860778528776) (lf 11879587985)) (node (lf 1062946280693907620) (lf 1116978477548388380) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119311307415701) (lf 116553870278714) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023543) (lf 1130507970007253012) (lf 2023543) (lf 2023543))) (node (node (lf 84122774184073) (lf 116557561364538) (lf 104463537258516) (lf 84122774184073)) (node (lf 12282290327) (lf 918828887084318764) (lf 12282290327) (lf 12282290327)) (node (lf 69825364451407) (lf 8412670166292385923136) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260685) (lf 1130500274499485732) (lf 3260685) (lf 3260685))) (node (node (lf 12819095707) (lf 1026943869403299936) (lf 8781415882289246978086) (lf 12819095707)) (node (lf 5033746499) (lf 112155286782004) (lf 5033746499) (lf 5033746499)) (node (lf 65428391796839) (lf 9150539935839179931724) (lf 65428391796839) (lf 65428391796839)) (node (lf 3424585) (lf 1130534361105285182) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 286725) (lf 3260747) (lf 1103503967650562116) (lf 286725)) (node (lf 8191210140627843104918) (lf 1144037459715145824) (lf 108862791794726) (lf 8191210140627843104918)) (node (lf 14161584323) (lf 126450682773556) (lf 14161584323) (lf 14161584323)) (node (lf 61029808365607) (lf 9371972922318135263308) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 352267) (lf 3539321) (lf 6272586614173472079880) (lf 352267)) (node (lf 1026915284114751620) (lf 1008889885857742872) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120410416455883) (lf 136347495776308) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826572574823) (lf 1130485978969063432) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1812127763) (lf 1026915282369413164) (lf 8191264170624869285896) (lf 1812127763)) (node (lf 11879702695) (lf 8043645193033766928412) (lf 11879702695) (lf 11879702695)) (node (lf 14967054547) (lf 7114129466) (lf 14967054547) (lf 14967054547)) (node (lf 8523800631) (lf 16442884116) (lf 8523800631) (lf 8523800631))) (node (node (lf 10268893321) (lf 125351036928007) (lf 122055723565076) (lf 10268893321)) (node (lf 9076653868811560468630) (lf 1035922479140782124) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101321435) (lf 8412697187890150195264) (lf 15101321435) (lf 15101321435)) (node (lf 3260687) (lf 1130514568150859812) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597575) (lf 3490139) (lf 1130531063375659082) (lf 1597575)) (node (lf 106113677910169) (lf 136348770959466) (lf 107764890763326) (lf 106113677910169)) (node (lf 55531042086981) (lf 112155286896692) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143526567) (lf 1080980466318524500) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 95118293082253) (lf 136348770959367) (lf 7010501413119470108680) (lf 95118293082253)) (node (lf 15637733541) (lf 9371954879332323426328) (lf 15637733541) (lf 15637733541)) (node (lf 130305886871693) (lf 8265006136212335362102) (lf 130305886871693) (lf 130305886871693)) (node (lf 1144046262788341934) (lf 1130514566271811592) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 46732801155093) (lf 9328721972) (lf 7231817308207136849932) (lf 46732801155093)) (node (lf 1369155863667154988) (lf 8043699236229295472668) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1108004269683425430) (lf 1117009263874179130) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 16712130793) (lf 1130514567211335702) (lf 16712130793) (lf 16712130793))) (node (node (lf 50031738707987) (lf 139647305891898) (lf 107762206408726) (lf 50031738707987)) (node (lf 532539) (lf 981879282807144492) (lf 532539) (lf 532539)) (node (lf 1843297) (lf 1144019866924957760) (lf 1843297) (lf 1843297)) (node (lf 3244315) (lf 16845684774) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4630683653) (lf 3424613) (lf 5682227753418909384712) (lf 4630683653)) (node (lf 8265006124671624773776) (lf 774702705905336344) (lf 111063962566726) (lf 8265006124671624773776)) (node (lf 56629748359235) (lf 1080976068271767604) (lf 56629748359235) (lf 56629748359235)) (node (lf 66528037642343) (lf 9372026973210245202010) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1187979) (lf 1008889888475185176) (lf 8781397851398063046664) (lf 1187979)) (node (lf 58827831861283) (lf 819740897712701468) (lf 58827831861283) (lf 58827831861283)) (node (lf 16040714443) (lf 1008906379203444790) (lf 16040714443) (lf 16040714443)) (node (lf 132507124957360) (lf 1130493675819008012) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 954848893111279748) (lf 9329000500) (lf 108861046964236) (lf 954848893111279748)) (node (lf 12953460881) (lf 1035913683316555804) (lf 12953460881) (lf 12953460881)) (node (lf 14564368537) (lf 1117018059967332410) (lf 14564368537) (lf 14564368537)) (node (lf 1148555360443678910) (lf 1130511268944838682) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 18143888187405) (lf 116553870278667) (lf 8781695098869074690074) (lf 18143888187405)) (node (lf 11732696719620923932702) (lf 9371927868729675431980) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 7181492323) (lf 1144030862041055304) (lf 7181492323) (lf 7181492323)) (node (lf 3309863) (lf 1130522265135022122) (lf 3309863) (lf 3309863)))) (node (node (node (lf 581639) (lf 3408241) (lf 81372987424776) (lf 581639)) (node (lf 12013887651) (lf 864774695634288664) (lf 8781695136252470034526) (lf 12013887651)) (node (lf 57729259986953) (lf 1026943867054456884) (lf 57729259986953) (lf 57729259986953)) (node (lf 61030076604459) (lf 9372063007504822370404) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1140957193) (lf 864776899690758172) (lf 7453340364479616499720) (lf 1140957193)) (node (lf 26941055082509) (lf 9150404801462079504412) (lf 26941055082509) (lf 26941055082509)) (node (lf 1744981) (lf 918839882200645690) (lf 1744981) (lf 1744981)) (node (lf 2023603) (lf 1130488178797658132) (lf 2023603) (lf 2023603))) (node (node (lf 13745439023113) (lf 1026920779927552054) (lf 7231844334202947633172) (lf 13745439023113)) (node (lf 30239992635415) (lf 1035922479140732972) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610245001371) (lf 1026926274868215872) (lf 122610245001371) (lf 122610245001371)) (node (lf 3482023) (lf 1130514567882424352) (lf 3482023) (lf 3482023))) (node (node (lf 2080595991) (lf 1117004867103031372) (lf 7453277329477995986980) (lf 2080595991)) (node (lf 35738356162593) (lf 100060390408244) (lf 35738356162593) (lf 35738356162593)) (node (lf 130307497681061) (lf 126450951569480) (lf 130307497681061) (lf 130307497681061)) (node (lf 3277119) (lf 1130534360165761072) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 286731) (lf 3391821) (lf 1130514570432561222) (lf 286731)) (node (lf 53328528777241) (lf 1117018060974129252) (lf 8781623047872106397734) (lf 53328528777241)) (node (lf 15235342531) (lf 139646432919604) (lf 15235342531) (lf 15235342531)) (node (lf 65427854647335) (lf 9371927890719907987540) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1400971) (lf 3359103) (lf 7305604282303086018568) (lf 1400971)) (node (lf 1324114368157466630) (lf 1116976278525247512) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 981897982156300426) (lf 1144050653250650164) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 61030076833871) (lf 1103472077786349576) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10403094675) (lf 1080958476085461003) (lf 127552476479496) (lf 10403094675)) (node (lf 12819226795) (lf 864776897476165660) (lf 12819226795) (lf 12819226795)) (node (lf 16577716441) (lf 954875276826345530) (lf 16577716441) (lf 16577716441)) (node (lf 2040055) (lf 1130531059751780372) (lf 2040055) (lf 2040055))) (node (node (lf 10268876937) (lf 126453166161978) (lf 7010456384819777716246) (lf 10268876937)) (node (lf 1499289) (lf 1144008871808286764) (lf 1499289) (lf 1499289)) (node (lf 15101321423) (lf 9371927879724791709760) (lf 15101321423) (lf 15101321423)) (node (lf 3227925) (lf 1130525563267301412) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335443) (lf 3293535) (lf 16443490398) (lf 1335443)) (node (lf 106113677893785) (lf 702645109585575960) (lf 122058542137406) (lf 106113677893785)) (node (lf 125908377182403) (lf 125351037042740) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143297191) (lf 9372062998708729348180) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112710479093893) (lf 774702707851493400) (lf 90169080578056) (lf 112710479093893)) (node (lf 1368201) (lf 8855473066865280729112) (lf 1368201) (lf 1368201)) (node (lf 129756131049612) (lf 954863182198407222) (lf 129756131049612) (lf 129756131049612)) (node (lf 1144045712428351662) (lf 1130522262853320712) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 83418980732527781374738436) (lf 116553870114827) (lf 7231844329804901122060) (lf 83418980732527781374738436)) (node (lf 11879702701) (lf 9371864809538799108124) (lf 11879702701) (lf 11879702701)) (node (lf 53332287332425) (lf 1035947767908483130) (lf 53332287332425) (lf 53332287332425)) (node (lf 2089211) (lf 1130525562327777302) (lf 2089211) (lf 2089211))) (node (node (lf 85232590957989897410068490) (lf 981890277923356679) (lf 118757322850326) (lf 85232590957989897410068490)) (node (lf 532533) (lf 94565114118188) (lf 532533) (lf 532533)) (node (lf 1585320401457315872) (lf 1026932871938015304) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3178785) (lf 1103509463195516966) (lf 3178785) (lf 3178785)))) (node (node (node (lf 11074084997) (lf 3408231) (lf 6493884492663606050824) (lf 11074084997)) (node (lf 2617548835) (lf 83566776451096) (lf 127556637229126) (lf 2617548835)) (node (lf 12027736542807803314182) (lf 1026937269984591924) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 62129454227529) (lf 9150612004428334268512) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1695889) (lf 1035911486239457304) (lf 7305676339897124077576) (lf 1695889)) (node (lf 10994736881380117200906) (lf 918820090991247388) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1728595) (lf 1026920777712959542) (lf 1728595) (lf 1728595)) (node (lf 811091) (lf 1103478675124649996) (lf 811091) (lf 811091))) (node (node (lf 84022336846697872777953286) (lf 136347495333899) (lf 7305586274501646270484) (lf 84022336846697872777953286)) (node (lf 8855301943827497320592) (lf 9150666010240467468316) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 136904298930389) (lf 1117019159478976570) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162371) (lf 1130522264061280282) (lf 3162371) (lf 3162371))) (node (node (lf 86322065875085) (lf 123154631229512) (lf 104464342564896) (lf 86322065875085)) (node (lf 140200686117023) (lf 9150611975841031946284) (lf 140200686117023) (lf 140200686117023)) (node (lf 15504007363) (lf 1117012562409111624) (lf 15504007363) (lf 15504007363)) (node (lf 3309867) (lf 1130534359763107882) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1630343) (lf 3506545) (lf 5903633718300100444168) (lf 1630343)) (node (lf 55528894341157) (lf 83569997725720) (lf 55528894341157) (lf 55528894341157)) (node (lf 57730333745161) (lf 1117015860944044084) (lf 57730333745161) (lf 57730333745161)) (node (lf 1630361895557480490) (lf 9150666050922397696102) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 3288473609) (lf 1008892087498440732) (lf 8781505937789120135176) (lf 3288473609)) (node (lf 95119232770189) (lf 918820090991296540) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933972254741) (lf 1026926274868150330) (lf 48933972254741) (lf 48933972254741)) (node (lf 1859795) (lf 1130493676355878932) (lf 1859795) (lf 1859795))) (node (node (lf 48929945346057) (lf 1116992772206690358) (lf 7969714097152671875092) (lf 48929945346057)) (node (lf 11437512784544503578646) (lf 1144008871808237612) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1126020317460381850) (lf 1116998268757803072) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3178761) (lf 1130525562998865952) (lf 3178761) (lf 3178761))) (node (node (lf 6375596055) (lf 1117009265149542484) (lf 7969849213937586257956) (lf 6375596055)) (node (lf 12953575585) (lf 1026920777309929524) (lf 12953575585) (lf 12953575585)) (node (lf 130307497435301) (lf 131948912394312) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162439) (lf 16443228222) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391829) (lf 1103509465343000646) (lf 77978150488493595035746308)) (node (lf 53330676293657) (lf 126450951569419) (lf 8560181056392919564330) (lf 53330676293657)) (node (lf 55530236715075) (lf 981890277923356724) (lf 55530236715075) (lf 55530236715075)) (node (lf 128108608643271) (lf 9150593983432754987092) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 42333143965709) (lf 3506559) (lf 7305631303900850290696) (lf 42333143965709)) (node (lf 12282290339) (lf 918817893981454360) (lf 12282290339) (lf 12282290339)) (node (lf 42336231399437) (lf 954863182198292534) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203907735783) (lf 1130496974085505032) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12013723795) (lf 100059182432267) (lf 8781695088973470040072) (lf 12013723795)) (node (lf 16040583343) (lf 918820090991411228) (lf 16040583343) (lf 16040583343)) (node (lf 16577667223) (lf 112157300195386) (lf 16577667223) (lf 16577667223)) (node (lf 2023655) (lf 1130493676490096662) (lf 2023655) (lf 2023655))) (node (node (lf 119307817394313) (lf 9329000506) (lf 8191075027137100775446) (lf 119307817394313)) (node (lf 16711688345) (lf 8043645201829859950636) (lf 16711688345) (lf 16711688345)) (node (lf 140202833862815) (lf 9150593972437638709312) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227927) (lf 1130496976098770982) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1089541) (lf 3408225) (lf 16443621486) (lf 1089541)) (node (lf 123708011454621) (lf 9150287705672744402968) (lf 108864805060676) (lf 123708011454621)) (node (lf 125908377182341) (lf 136347495497780) (lf 125908377182341) (lf 125908377182341)) (node (lf 8781695141208057757862) (lf 9150612001129799385178) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 7526974222789667537028) (lf 83571943882776) (lf 7010510420318724866056) (lf 7526974222789667537028)) (node (lf 1908901) (lf 9150666008041444212760) (lf 1908901) (lf 1908901)) (node (lf 5302214727) (lf 100062672257078) (lf 5302214727) (lf 5302214727)) (node (lf 1657386792662138928) (lf 1130534357481406472) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 117108525670547) (lf 125351036878859) (lf 7969714092754625363980) (lf 117108525670547)) (node (lf 16174686383) (lf 9371900838335818137628) (lf 16174686383) (lf 16174686383)) (node (lf 48933972287513) (lf 1144034160575987770) (lf 48933972287513) (lf 48933972287513)) (node (lf 16779215084) (lf 1103469879971020826) (lf 16779215084) (lf 16779215084))) (node (node (lf 981871590655615114) (lf 1080969473014235200) (lf 7231844337501482516506) (lf 981871590655615114)) (node (lf 434205) (lf 918828889097732140) (lf 434205) (lf 434205)) (node (lf 123709958062240) (lf 1144026463994478664) (lf 123709958062240) (lf 123709958062240)) (node (lf 3178789) (lf 1130500274902138922) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221601413) (lf 3391851) (lf 76974940848136) (lf 13221601413)) (node (lf 6644097059) (lf 1008889885857579032) (lf 127556905664586) (lf 6644097059)) (node (lf 15503777987) (lf 1117009263874179124) (lf 15503777987) (lf 15503777987)) (node (lf 136904835916005) (lf 9372063005305799114848) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1302663) (lf 1143997877296545816) (lf 8560054936911655288840) (lf 1302663)) (node (lf 94569476931722) (lf 1026906483658752028) (lf 94569476931722) (lf 94569476931722)) (node (lf 14698586323) (lf 8855473083357955145782) (lf 14698586323) (lf 14698586323)) (node (lf 2023669) (lf 1130514566540247052) (lf 2023669) (lf 2023669))) (node (node (lf 10256632915856606773254) (lf 100059450884103) (lf 8559964871516177481748) (lf 10256632915856606773254)) (node (lf 3959873587) (lf 94561892728876) (lf 3959873587) (lf 3959873587)) (node (lf 52232909840411) (lf 139646433312826) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227907) (lf 1130534358689366042) (lf 3227907) (lf 3227907))) (node (node (lf 87971467575436) (lf 126453166161992) (lf 108862389141536) (lf 87971467575436)) (node (lf 1144019871287656622) (lf 9371981911925203976236) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 55531981545509) (lf 123152416637000) (lf 55531981545509) (lf 55531981545509)) (node (lf 3260721) (lf 1130514568956166192) (lf 3260721) (lf 3260721)))) (node (node (node (lf 9739988966106397196292) (lf 3473779) (lf 7231799291609604079624) (lf 9739988966106397196292)) (node (lf 88255274414894044026257412) (lf 864774696171208728) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1663051) (lf 1080989262411497524) (lf 1663051) (lf 1663051)) (node (lf 15906676941) (lf 1144046255204073578) (lf 15906676941) (lf 15906676941))) (node (node (lf 11879456909) (lf 94561490010123) (lf 7969876220142187741192) (lf 11879456909)) (node (lf 130304007577741) (lf 1026906483658801180) (lf 130304007577741) (lf 130304007577741)) (node (lf 1531272257522401300) (lf 1116998268757737530) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2040053) (lf 1103478675661520916) (lf 2040053) (lf 2040053))) (node (node (lf 48930482233353) (lf 9060286522) (lf 91269397528596) (lf 48930482233353)) (node (lf 12282388631) (lf 9371765739143089799212) (lf 12282388631) (lf 12282388631)) (node (lf 69825498701915) (lf 8855355995265201438784) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178765) (lf 1103475378200330276) (lf 3178765) (lf 3178765))) (node (node (lf 12819112095) (lf 1117012563684425818) (lf 8560181053094384680996) (lf 12819112095)) (node (lf 1597507) (lf 1144014369366392884) (lf 1597507) (lf 1597507)) (node (lf 9003074083391570215076) (lf 1144046255204073544) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293511) (lf 1130525565012131902) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 16443326538) (lf 1335429)) (node (lf 87046201075363972919787536) (lf 1117019160485757030) (lf 108863462883376) (lf 87046201075363972919787536)) (node (lf 55530505183301) (lf 105560230330420) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407277777063) (lf 9371972926716181774420) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 81000833945388945089052676) (lf 123154362793995) (lf 8560009900915381501960) (lf 81000833945388945089052676)) (node (lf 15503646887) (lf 9371900836136794882072) (lf 15503646887) (lf 15503646887)) (node (lf 1495237412451287052) (lf 100062672142390) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 140203907735727) (lf 1130507969201946632) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 29138736029715) (lf 105562176487476) (lf 81373255860236) (lf 29138736029715)) (node (lf 62126769446957) (lf 1035913683047874588) (lf 62126769446957) (lf 62126769446957)) (node (lf 16577519767) (lf 1008922871206674490) (lf 16577519767) (lf 16577519767)) (node (lf 1693419988264484952) (lf 1130507970141470742) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1269787) (lf 136347495383051) (lf 91269531746326) (lf 1269787)) (node (lf 3959775259) (lf 9150449846254446313516) (lf 3959775259) (lf 3959775259)) (node (lf 140202699612367) (lf 1035933474525855808) (lf 140202699612367) (lf 140202699612367)) (node (lf 3424537) (lf 1130511269750145062) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 1130534362850115672) (lf 4630585349)) (node (lf 123708011454609) (lf 7084324427007554584600) (lf 127556503011396) (lf 123708011454609)) (node (lf 1026937276495052932) (lf 1008918473160097844) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1908841) (lf 9371981937213971415130) (lf 1908841) (lf 1908841))) (node (node (lf 647185) (lf 83572212432920) (lf 91268592222216) (lf 647185)) (node (lf 1908873) (lf 774704901707366428) (lf 1908873) (lf 1908873)) (node (lf 7449731143) (lf 9371900852629469298742) (lf 7449731143) (lf 7449731143)) (node (lf 132507192074417) (lf 1130488178260787212) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 702645114753925252) (lf 126453166161972) (lf 7453250294686092181516) (lf 702645114753925252)) (node (lf 16174686381) (lf 1026906484061798428) (lf 16174686381) (lf 16174686381)) (node (lf 66526963769369) (lf 1117015860944044090) (lf 66526963769369) (lf 66526963769369)) (node (lf 1720444884563640382) (lf 1130496975293464602) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 18143888236565) (lf 112159246352456) (lf 104463939911706) (lf 18143888236565)) (node (lf 69823350956091) (lf 9150539918246993887276) (lf 69823350956091) (lf 69823350956091)) (node (lf 1859683) (lf 1035944469373550664) (lf 1859683) (lf 1859683)) (node (lf 3162407) (lf 1130514568553513002) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1105927) (lf 3244399) (lf 5682263782215928414216) (lf 1105927)) (node (lf 15235063971) (lf 1116976278525083672) (lf 127557845188696) (lf 15235063971)) (node (lf 57729259987013) (lf 119853881704500) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175145189) (lf 1117018059967381604) (lf 16175145189) (lf 16175145189))) (node (node (lf 1695903) (lf 85765799510023) (lf 7453277314084833198088) (lf 1695903)) (node (lf 3288703019) (lf 1116978477548339228) (lf 3288703019) (lf 3288703019)) (node (lf 1728707) (lf 1144014369366818870) (lf 1728707) (lf 1728707)) (node (lf 2007219) (lf 1103509461450686476) (lf 2007219) (lf 2007219))) (node (node (lf 12282224791) (lf 864791188308672523) (lf 84672327663636) (lf 12282224791)) (node (lf 3557187621) (lf 954857684640104492) (lf 3557187621) (lf 3557187621)) (node (lf 1558297154224209946) (lf 918839882200711232) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293443) (lf 1130500274231050272) (lf 3293443) (lf 3293443))) (node (node (lf 2214846491) (lf 954875280248963148) (lf 8781623044573571514400) (lf 2214846491)) (node (lf 1144019320927797406) (lf 9150666019036560490540) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1603336999258325028) (lf 1035953265466703944) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359031) (lf 1130522265537675312) (lf 3359031) (lf 3359031)))) (node (node (node (lf 684626317392527492) (lf 3424633) (lf 7969669054559328321544) (lf 684626317392527492)) (node (lf 11611185285) (lf 9371810764144247308312) (lf 11611185285) (lf 11611185285)) (node (lf 58829979607107) (lf 1080990361923141684) (lf 58829979607107) (lf 58829979607107)) (node (lf 1957999) (lf 1130480481410842632) (lf 1957999) (lf 1957999))) (node (node (lf 792721505079361672) (lf 94567328596012) (lf 7969885227341442498568) (lf 792721505079361672)) (node (lf 1062946280693907596) (lf 1144000075715264540) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1098997070630109380) (lf 119852807815226) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8523817079) (lf 1103489670777962516) (lf 8523817079) (lf 8523817079))) (node (node (lf 10268893333) (lf 119855827861562) (lf 107762072190996) (lf 10268893333)) (node (lf 105015642841239) (lf 954857684640153644) (lf 105015642841239) (lf 105015642841239)) (node (lf 12913153249393756454942) (lf 8486457142587358347328) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3293453) (lf 1130507971080994852) (lf 3293453) (lf 3293453))) (node (node (lf 14966579355) (lf 1026943869671735392) (lf 104464745218086) (lf 14966579355)) (node (lf 5570617411) (lf 116553870164020) (lf 5570617411) (lf 5570617411)) (node (lf 61029942616135) (lf 981896876067078220) (lf 61029942616135) (lf 61029942616135)) (node (lf 3457353) (lf 1103490773510832196) (lf 3457353) (lf 3457353)))))))
set_option maxRecDepth 524288 in
private def p39216 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30e3978313018607749ac475d8e5e2f545f08bd8818740e49a2875d06264ce40614be18d1a2f82061c08726a24c34189872f054a0de415783d707be0f84102820101864ea49b98ec31d763b1c9ba8e7ea7533d7c7be8e9b26ea3c729b9c08705c203ac9c440c38e62030c25d84c1097e4dcc9d3d2b120294d163ae9351261a0c4c81c872f06f24d141ef53a58f2e053a9d1c101020e4cbc79f53a19e924ac47a5539f80ee00140a7432b865603129cec09d064a4e6e3bc939991161f4a3aec2a50eb94e5e9c880c4a71b4e34062539590f21e5a9c9c72f1b52368c3468da0a7231e5c9c7c8790f094e363c3929d029d0cae3c4832b0fb31d843ec538b801211329c4c731064a4c143e8800b00c6019c3a88f1b1e4a1f2c95882cb0cce3c9a9c3c085010e3cfa9c2c0ef1d551d76189872f0eba4e0e1bc83dea7031a345b3537ba6f64df416e937f9e82079c78e537d9e7e079c78d537b9e2e079c79d53798116074497e533791121e4a3aec31301164dc481c81dd040a08040fe81f7268a021c3ae8f7d1e2e3cec7ac8f8f01e2130499b816b055e3a429bbc08b037a06fc05a80531ddd1d7681c831301164dc49a2808703ee080410281dd0eba3d7c78e8fe109824dd41578e9aa66f018c99b537580c600f4076816b25ff01dc06292ff0edd1d7681c831301164dc43ae934504a2021c0fb8201040a077403687310e5e1ba437082dd26ea0de41eb82a307c20ac419286330fa24ac43a887cb0596199c793806326e54dd60788f6aa68b07dc0fe8201040a07747db8f3f1e363f247ae808500c6130407880c50f021d443e8872f06f20f5c1f082b1065a1acc7e647a990c21ea23aec02f265e00cc00f87330626022c9b882fd20721cc4397829705320f5c97c83df07c202e405a80df03ba081410081f7092a06f424982af05621b0c3ae93451e3a3c5c7898f271e5e0b74333855717894d16397806326e6199c9a28bdd17b21a1c5e953458cce12ec398934505ba3cec7c78f930aae1acc72053459ebe3d0474d816b01da4d123aec75d1e353e0e7c18e9108c23e129b9c0871fae3e1c7b3902505ba03c426093048ebb3d747db8f3f1f923efc0788085020e13042ab875ca6e3098416c536f8bf6114a9b6c72f07da4d8a9b5d2a706494da61f683d6a6cf019439780c5260a1e141f0875907ae1f0c1b2828ca6cb4c241f0836507ad4d8e1bc83d6a6434c843df5361839a4cfa9afc325254e0a329aec8890f7d4d6e397935987be0e241ed535786121cbc9aac3ed07b54d4e44587a4a6a31ccc17f8303011e0c3c9a6534f86064d3612d82d8a69722243f7534991161e0a3aec1ab0f4a1ea43aa875d0f06201c062800d09014d1e0fb872f06120fc41ed534580c6021c99b534381e208649a0c0c525fe1eba99fc731267b02340db533b8ea21dbc03b53398e5e07dc1f783daa66f041c99ac0c50f0a4cce3ac93318f2e0542997c1fd25dd4cb60868160a65701940b5814f26530a34993c79910c21f12992c14f00ee4c8e3c9932191121dba3c6c88b0f194c7e4488870a63b03c4982530d811e4c3298dc37b07bd4c66025818300fd4a5e0489296a62f0e241ef53158f36094c14693138ec21f1a988d2b10a55224e4498857911a215a987c7c7018a1d843c453078e624c1a986c30f05a94c2e0469306a613094c1465307822a06ea982c32526070314980c7d125ff22243c052fd80a602d297dc731097a12e480e92b120514be639792f7819603341ef486b89fa05123b3c76710d54bd6079807ea5e71bfc39f9273a4e61c7a978c6e90dc20a7c31a52ef8e624bb604681baa5d7149429384c9251149de37f927687b31bac370845b099214921ebc3d901ba0f5a974c72f062e1abc06f83daa5cf0d2436452bb8d2e1d1a3f0c53b0ca64aea3b5c76b0fc14b9613182650de94b8e27992e1903a1c8c3b4c76911094b7e968876d8eda223a96ec0a909654b6e380864b0e3d4b6637f87408fb722343ed476d8eda21ec39152d78dfe1c8a96ac25f00694b4e40c84f2a5a31c1c3a047df91221f7a967c5ab102e223441b52cd8df613542a381390a0121d643a86d49033220440c52cb8e5e1c2c3a347a18ed21e82964c815103f224440f52c7846e16f2962c3f506730d3419c80e2a58700bc01885d2a58308cc05481d685a30c3c16852bf861a0b4a95ec73d0d6a223c4488864a5771c7c95cc5ab256f21fc4408838a56b0074018843aa567044409f52b18122130c2058492a55f05ec956c10d027d4aae885910f08c643f2954c329254f1efc44487d0a54b1cbc39b52a3819e037c12152a180de1c5c22d418b80d203e40c5807ea53f1fd494ec8610f31188603784c308b6185e30b86210de94a6e06a80db0069097e12e825f0de9148e38b852300de130c22d529981223ac494bc4c509254a56387872ca5271cac0cc8552a52303e40fa818304814a3e36086c90616092e26680e2832f03e4034819700fd091612580cb04894a363978d568a5314a43728522a5173a9c2ab8eb0a51301bc201845aa50f1c0c29f8722a50b1bac36e8736a5070c4416a52818e42177493fc87d108b2234422527d8dd61b7493dc67b0e6d49e623d8560a4ef1c8493ac73f24e721ec938c891111d49be3818722a4db2c441d383b315f52c4658883ad19e949ae26c84db006949a6130830d0545) (ReplayFast.packedGroup 6 0xe8c12786b31ef20adc7e653eba61a07f4977810f1dea4cfc0de80650e5e0fbc9b083d71d9a0d94020809d0eee1de43a887550f7e1f4c14883290d021a1c5ee4e09a732390c03290390976022405d8fdb0e660b6c9a88e0905fa0adc15a8fcd1d2e1acc07783a303ba07849be93611eb938269a8808b05b64e647219039097602247ed80c30e661cc437486e1061e0b6499c802f049a4cbc9f5936701e203bc79c8e8d057e1b0c31a8f710d66180471e93cf1cd211ec0598e08a7d707840f38f38a733390c81c84bb011202ec7ed80c327323c6c047830f05aa0b6499c82db005e093478a932f01e23c4c0ef9366a7330224399872f0586199c12993e9057e0adc7438f1705fa03bc16e93e705962f7434387cd27320ca29f4c7330dd21b8436186351e664f6e35986011cd14f0616e8ec699b71cbc66f8cdb0d0e335298cc03b00ed390e81c80c31fb602ec7218f970cce1ccc98c8f5b07de4f0415b82fd1eea0b745c483a717354f0639986e90dc21b0c31a8fb10d66354c1d39392a63340e40618fdb0176390c7cb86671e32018c25d80890e661cbc07881e1018a1e043a887d126061b0c7d886b307460cb416e83e11eea0f5c15a838f1d2a05ac559530383c20afc15b8e9526ea3dd2721cf1900c612ec044808f061e0b5416c82db005e09e49978f751e7a079c99c8f5b01e24dd474a83a3057e1acc7d840bba78202ea5e2cfa30c1a403a05dc0bb03491816445877887474c0c19441a581863e9a05dd039018602ec0d293191fb61cc430083a325624f6c81382dd056e3e1a1d1d039064f183480942b98e623cf47a5860d25623d220d2c20117aa3d3481c9319040202ec7ed80c307760e8c5ea93870cce0ae47d6851b1f4218142ff93b91f62199c25d872f178a0b7c1cf81a51aae1d4434387d118120ebc1934bc58e661cc4721826d05ba0bf45e242b98e661cc439785571c8a1a1c3628e40834b1e043e582cb059a09440d28f75018a0ae40778e94874740e498c820117aa4e1c05d8fdb05be0e8a721c7330e621cbc72286871c821b0c331865f1c8638d42ee92d924e2210a305d0130a3640c22acced50a363b721d1c6010c0e182c12980650cce1ccc398872f05961f2c3e687510eaa1f443e0930906ca0f5c1f083270d0e2f74722928d05fa0a042ac83a304da39842ee931f8daa4c7c42153b7873e34c298cc20117aa4e1c05d90391fb6030c398872f1f2e3cfc032860d1f7a4ac428d93191f7e3f2425d81eb0aae03143c087830f0a1d443aa87590fa220143e193b7051a0d941eb83e1065a4f7634386811c894ede398860d1f7a4ac47df84bb0e661cbc00a84830d021a343628e4693eb015405a40bb84022f5481c8fdb01861cc49db92b10a3627d49e08f971f923cfc7df84c101124c64032851b1f921cbc0f580bb018a4c143c283e10eb20f5c3e1836505214c6603580e501e203bc0758f5d1d2e4c6476640bb8402146c7e4855703d602240328bd505b602ec06280e501de03ac74b8ecd279b4f349e940bb85b60224032872f0f061e143aa87590f4a20143e18291051e0d94008801525f20f7c0d5848101a606f424a809b01763b324fac201276e146c5ea90391fb6030c4fa93db0cce4f9c79e93dd1f594f9e043806504a64ec416593e58f824f8644587cca7bb40e40618fdb276e08044fa93db0cce0b0c39987310dd21b842ab8e3b178a18d415b82fca7b7021c100851b0e624ac45ea806b1e963e8c81281eb04a613049b380e501e203bc0758f671d4e4c6476b4a15809601fa4fac0870a361cc49588bd5142a0c844fa8f4b1f4640940f5806527621304987538fa71e1f0a4fac7310cce40c49ed806527ba27d29edc4bb2062021c9ed87590f864ec47d353db8f0a03140f58f4c942b146c5ea93db0976199c349885f0eb21f0c50a8fad144b01949d84a158e661cc451286c30cb628549f08e3a944b1cc45128e4127c34ec49eec5571e794f6e39893c7a56240829dbcfdb278e0b7c9db53ada75a39a29dbc20117aa3d3439993c705864f7417e93db010e030c9dc86e10dd218f481c8fdb0e621cbc36293e120424edc35993d11f4e404c81a8253276212fc15c87c1270a1d549b387cd034a0b2c9f1c6831c7d4ede045820117aa1cc439793cf1cd238f46a68e71014e4f340598691270a123c07093b6a7c3199c1cf8d4aa7bf3e8c75393b101de4aa29eec0c30dc21ba431e90390e661b149ec53dba6a24f1c06186e10dd218f47ed90390e661b149ec82e11db54f663978bd317ae1a0c3ae53d78f0222243bb53d581d60b9c19453d38116012c05a53d18e5e35443418d4aa79f1cc471e8d4d03462d229e6c06b279601fc0c1817d03a94f2e025804d03b14f2625d84bf201d1d963fc80c50eca1e2a3b0c7bf0f8e1d443b0876f0fee4e2a9e3d3c11f854f163ac93c38f0a03129e0c2010e5e0c3c98d53bf818a1e043c287510eb21dbc3f9938ba71601ea9dec8790fe54ede1008bd50e5e0f6c1ef83e106ca0cb43e887510f021efc0628291276d4eee3e388310fed4ee603280671f414ede0d28f3ca76b0a3c9d9c24d05b14ec6129828ea75f18349d553ad858a35329d5c3fd08a54ea601782d8a6ff0c3c16c530781164c1c9bf9345a6c23d7a983c1df03c23d049838f1c97c31cc425d84bf1fae4ac47ea418b809a062a5eac08d260d)) (q (ReplayFast.packedGroup 6 0xb747e853f59c123fb29f9cfed09763ff29f5c08d27d54fbe0fe83dea7d70b5c16a802f01ba4bba9f4c1f326c12f560fd8bd4a7bf023439893dea7cf0234398803900763b4c77e93df821e073c0dc53db862e4f6618480baa6f303d49bc4eb982d6059c77593611d71223e448888f25b14f1679f86671e954a2e9458e88a7831cbc39984cd0d921aaa9d6c6e90dc21cbc35786ab0cb618e29d1c31b0e5e1ccc05d831726b64e6606f937d8d5e1aac9bdc65b0d910c7625e84b906394d9e397820126354d9607993d2a6b3043c99752fd8196034497e4eef9dde059478b501980d6080480c5319863602ea80cc37b02c13ec60ee8f5d03be078479f8bd51e35285e50b93c11d993e4e0b580769dc31cc47df92b11f7939fe129860d052539a643c87c29c873c6c77a8e971573059c0a74aaf81de03ac73f4a1785ce0b847bc4a158f66217e43c87728f97019498c47618cce3e8a3aec16b04310c8e39884bb097e0c767d192b11f41069603193ee81770694032831d017640e47ed80c30e661ba437093ed06460adc15a86c30c6a1d747938ea7204e1acc3008aaf02d63d9c99c830f1f7e4eb49ef475d856e1cc495886070ea235341d48c7e8ea31acc81a46078c02183480c432386460c747ed80c320721ccc37486e10c0e1b0c31a87511f0e3e4c3b086b30c020bf47bc93ad27b11d4637486d90e6617cc16093ed0f961d443b082fd0eba1acc3408fcd05ba4f623aec0910eba0b741738fbd1d9a3f3430680f30096396405c85d9094a3eea3b0c0910e621cbc18782d90066124c06f93588ea3093c0328733178a409c3b0828f27b21acc3df82fd0ea20c3c3e89339065203c47b347cb80d21cc495890270ec21acc3ae935101e62852303c31d0e624f1c303476185b60b749868fbe8c0f0afc7c5831d204240e47ed80bb1e56030c37086e90c7a4fb419187330c0e1834340868d1d4a1b14399872f157205ac7b29339061e0bf47de82dd0eb9181e7ed93850122093c9f680650e661cc414787bf0ea21dbc3038ea5007a01dc0b581671eca3c0c0fb933907de033407082410926123c0e88759880a12ca303d039097e3aac3df87510ede0244398803d0ec201dc230816b1ed6400c99c840501c2124a191c31d017640e47ed80c30e621f2c19186071e323c9c9f492b1056e3c9478b860d0eab0b749f34607834a030c37086e90e6240e47ed831d0e5e1f2c1eb836501760c8c0318759256218f4161808704a64c243e087550f9a0b2c16e82e110be181c15f82b703ee3b1c7c28e9126c212fc077937b2745217e39986c327e24f6c18f90190c1a39a23acc0870e661ba43708fa304a64c243e087550f9a0b2c16e8f87056e1b0c31a93db204d0c8e81c872f1c860c8c7df8fa3011e0c3c16a82d926720f6c16d824d1ece077410281fd01e240947a584c1010a4d9a191c0630e5e0f5c1b290390e621ba43708091256218f477080e1061e124c7cb8fbd006212fc306932f1b3e285c148937d0f861d643c2885f018a0c8c3494ee18e624ac439786eb0dc23b841ed4e438e621cbc7938f1b01220c3c16c83db0066037c24947cb863a02ec398872f0f96390c7938f1b01224d92721c7cb063a02ec7ed80c320721cc43978e4301223ec47cb9365861e0b64019849307124c0e06f83de9f631cc4958809100c60e241f78fb101c20c3c2498fbd1eba00c41fb84bf0c1a03c40f0932f08a61fcc9c393c49f631cc4958872f0dd61b841ef8ee1840a14aa721c72f1f7e3e8c047830f05aa0b6499c82db005e09347b3932f071203c40f08f4b07be02141029367098240923e5c087063a02ec7ed80c320721ccc39886e90dc20fbc30386c30c6a1f2c9f493db27d6078481380f127464ac425f90189c131cc46d2d2b120251f2e3988fa31f624ac43598fa10bfe39a2303c087063a02ec81c80c30e62181c7d18f191eb64ac498184bf1f41181e7ed82bf06420adc043831d017640e406187310f960b7478b8f8726ca4ac40f08f85097e4e8a190c0f101de3a3218ecfdb018640e47218e090cce3b8407880ef063a0fbc9f582bf1d190c767708e431c12094c81c866700ca12ec0448fdb0e661cbc1eb836507224c243e087c30eaa1d643e6885f05960b7418e83211b4a369c6d186930dfe1b0c32f86070c024a046cc4ee1a072382433393991c8612ec0448fdb01864e8c0ee81e103ce1f2c16e82e126ca0fbc77082b71e764d847634ee18e661ba437086c30c6a4fc418f8e690c023b849b08f54a7e31cbc6cf93930d0e369a9b2d3eb056e3d623e5c25300ca1cbc16587cb0f9a1d443aa87d10f824d9419253ed8e5e0e4c1c783d6a7d71ccc37486e10d8618d49ed8f70a747094c16f93669c134e647218065207212ec0448fdb1c124c349f693a31eba078406287850eb21f0c9f58e97057e0ad47e68f790c02093c14753eb80ca078406287850eb21f0c3c087510ede4dd40b58f7900ee0adc0038fcd0c020a3a9d1d0391fb602ec04484bb1c864e6470493ed27d64c349d1806501861ccc39786e90dc207dc99c83ef019a0f5c1b2838f04824fc49b081cb1d9a3bd41738f79056e0ad436186351f9a3a5c359860102ce2aba9f8c08926fa4fbe06287850eb21e5c0ab53eda61a039407880ef01d63d7474b8ecd00d2065450a53eba61a4fb40f0937d27d63d729f6c06526ce) (q (ReplayFast.packedGroup 6 0x39869ba8f728793003c0cf890d03e607fc5ea81dd00c23c6478a8f2f282603b49f38f1b010e03143c08785111221e43b787f307920d947918f270cce398479a4f2381be037406b80d100c21cc495884931e4a00cc1fb840505463c8c2fd8efd88c211321e4cbd503fe3cbc9f381fd1e3e003c78c94131e3607cc78a80ed03ba018404380c50f0e21843f3878510f21fcc3c088890ede398479a873b07920f9c1548f1c9cc3037c06e80610e5e1abc317895f0bf63c9479984672715257e06f80dd0e5e187c357400f83e607fc5ea81dd01ba018477e800f1e2a3cbc07693e712be50d4062878510f21f0c06e80d126120a349d98f1a92bf2f540fe800f1e3e07cc78a80ed1dfa1bb43708289070e067c486806107ea3c741f3895f1cc1003e0f98071001e4df407683211ebd4df677e81f303fe2f540ee8061264a4da40b58eeb1ede4f7c761808328821f1c418937ca88303740689309051a4e7e9d98f5ca64b01849cf88310f8e0a3400880072649003e77e81f303fe077406e80d100c251040078f6f02d64e7c41887c726120a349d98fc8a73f01843ba879b273d510677e81f303ba037403080ed01ce3b0c9ef82ed1dd63d740b3810326124c9c0a7400f9dfa077406f80dd00c21cbca2088610f0e1f141468291001e17ec06286af2887130497d54419dfa50eca20538fa71e0a42a20c1f31ed550fe398872f19860efc64c543d9ece4ac47b2543b8f320774030816b02a950e606283c90f0e21843f34efd9dfa50e2730cbd503e63c540fe8f1f07ce07fc79793e703ba037439780c5260a1e0416d888927d61f4478d832d058a1ac47308cf8a8732f54795533ba6761e02a1ac08701063c6c1768ebaa7cf1cc425c84bd1e4e4ac47924efd83e607f4030836927ce3d84076816b00ee1dbc44487810f2607f40f98f6102d6077403094351dfa040c0a8543789720312a1ac1fd03e63d8407681ff1fee077403093df1da6020c0629433897212f49fa54319fa20da478e468f83c24cfc398808d0376043c10481db01ee04040de8253010e053c3c98799111221843d787870f8a086c06282930b4e1cc404681bb00461cbc25a868f01c6169418592fb208550be5ed8cf2a693005c06293490ea550b641887cea69b3df47db808f269950ae7e385111f9150a618586aea84f509c7ab42eb84b60baaa13c3a11f9d50962498fd6a847096c17f5421821a40623fcc7e90ff10bb604582ed05a9507e39784b506463ecc185941d8d7e1aaa9ebd3d70189506e3c180c4a8330c2c36053e981da039c7ad93e91d91505e08281031e7a2f5478c54159f6e0e847e853638e5e4d8aa09c08f06190bae04782eb05ad4da60b39368942b285410c541199ae0f0c738540f90be1deaa06c107029d502e1d082c8a8131cbc0fe830907b5501e04382c8a80b0e9c604540399be03129fec73306060c049fdc30505b14fe61d493ed875e33ca9bec789018a12e425e8e091ecd1f8e44687e2a6e3018407681e10432053c75cd3950f6506de0468731036e4bbc08781db01262f5475c8ee526d305c478a53678f9e4d06418877ea5c71bfc2bb87e0a51b4d1c7a0430d84c20c3416c4f5590621d7a730cbd50e5e037c0ff86ab1e5e1cec79a4d99a682087266fc8610f0d3376268853925c51da63b4881c99ab4adc2d64ccf8e5e4da2663c6ff0e412086446882090ff220443f4ab38f120312523cf4317aa3c7a40bc88d102d2436a018a47156624347a64ca9899614aa5eec72f17b31ccc9be4ab58d660ac47fd490d921a3fc2554c2d91f7124365ea890d0e621ba4370872f0e662aa45ee8ab516ea0fd41ca81f3037606dc9b0802f046e0bfc18182d9054a0adc14080e1062218d42d286c319522f6465487310786330466e8cc7199e335466d85770c86499a654c731251a34c46aa8d3b1a86352c2bb864320812f7648686ed0dc21ccc1c3829b26e20a941c482fd17992aa648686ed0dc21ccc1f08bcd17b60e1c14d8aa897b70f845ed940525192f661d48c88979b1cbc5c48bdd077e2e6a5bacbdb19e52ad63978ca917112436399808f01160bfc4864ab3948e4fec9d18f4095534dc415282fc948f500c5ba93db27f2500c5ba872f26d2500c5ba83ed28062dd49a38f3927b61b64374872f0e660f6c1008f1327da0acc15d82bd07223a247aa85f302d62aa45238ab5067e19345594b75a6ce1cbc5ec8f4316ea0cfc19d8bdb179a0efc73b86d90dd21cbc39982b3057a0e447aa85f31cf219347304bcd97b20af45e68f5496eb2f647a193670e5e2f741df83c317360e245ba4bd9a6ce1bb4370872f17aa0aa41c38bd917b60cec654cbdd07862dd25edc72f17b60ef41e18da697b71cbc66f83bf19512f6615e93671ff60e9c5e6c6e90db20acc39982bd0be62f3415486e10e5e2e6c6cc833f065e368c32094071b3d2f3619d839506922f645e6864d17b54d9e5c4833f06760cbc6a98cf326ce4ff45ea8d53251a1b6437686e90dc21cbc39982a905660af41c385f3193e350c1e08ffb0c82352ca03c6350c72132c35553fda51a1b6437487331e860f0464f82b3057a0e447aa85f31aaa19346a153678e5e0f6c0fe93471e724f6c9f682bb26ce4ff453754058782327aa01c3ab076a3022a00c23707e94ffe35886a6a7fb3c4c0b58e88a7f74f6c9fcc1fd26b54fde15282a91efe) (ReplayFast.packedGroup 6 0x2749a087c694cb0da40fc8a63820e077403081570f3221843e294408d133d440fc8f388aeb0da42ba857d801e3d322bac3bb0292003c2b98207287e07743978085020e09641df81a315d208841128a65199615d40d2807519750966083808503ba1cbc651857d0aee069464d822914c601d464941c38006052400780dd0e621bb437086eb1e7a3d6c99c81f9070e3e6c7d681c304b20c76398872f287e0ef41e08d368387000c7ad81f91f5a0c7406e814926723e6c37686e1070e003c79e808503ba037c06880610e621cbc0e18fb30d561ac43448f9705b20b5401982db09263e8c2ab885f06863e64077832a90bf1cc43978ca51b1e0f0c675468980063d6c0fc8fad01ba052499c8f9b001e3cf439886e10dd60e84344825919d51a2606e80031eb6037c39781c31f661aac35881f91f5a0c74111868907e63e62344c00f1e7a02140ee80cb01a20184077832b05b60b8416e8ec913ea3dd20e1c0031eb607e47d680dd02924ce47cd86e1001e3cf4398872f0dd61cec0e18f97074234dc12cc55726223e8a0e1c0031eb607e47d680dd26723e6c39d831d001e3cf404281dd01be034403087310e5e0b6416a803305b6124c7d185571b1e0fcc7cc80ef2609000e53a81c31f4e05ac076806100061ecc43c87730f2e01dc0b581dd00c200140a8400384b205ac07681dd00c208640de885f0f261e6444488610ede1f443c387c500ee00dc001800700723f6c0ee80df01960374068872f064a0cb4062828f05b61ac434480b50d563b8a42fc1dd01da05ac10c81bd043e333c102800f00c2217c79d8f510b523d3c0a8810102063b9c02c8193027d333e12c816b01da003c06e80d100c21f943b78773111221e43c987d510be3d0419282db05ba0b5479f485f83ba041c0a8425984b20d9466747e580c24e2a0e1c1dd03861fbc0e1800f14ea05ac07681dd01ba018479e8f9b020e50349b493710f2e3b240de81bf10f23bc43f292fd10be3e5c1e2c3a10789070e007938d1e7a3e6c0e193a490bf0b6c03082ed05de3e647ba803d064a01dc42f87d4a74b4da4764800f1e7a29d40b580ed03ba0374068806104324ccc3da83a110c23e5c3eb82d505da0b6c1928f98a6d3003c79e808514ea05ac07681dd01ba034403081c104324ccc3da83a110c23e5c3be82d505b600e404e5333820e02149994a758e5e0f849b4836507ae4e3453a4aa981ba0344126825315514e361b48ff094eb0f84397936906ca0f5c0b5800f03ba018479e8f9b010a041c1de83c114ea4e340de933383524ccc3d3538d801e3cf4104872f15fe06fc1088ef11a82064c2de536982d603b40a4800f03ba018412c8f3d010a50343cc88610f0e4da4062538b807a01da7c1c0391f054da606f80dd0e621bb437486e10e5e0c8c18e8fb31f5a1abc10283871f3650fc1f38bdb08fa3e647d1941f256218e23f7c16b0fdd4cee2fd86ae9f07070404e47ef81da4c921e4c6af1fcd09660b580ed03ba4c92007c1dd01be0374068873103fa07fc0f9800f079209643f793e91f363eb47ad8f9327663e5c9f582d905b600bc01981b9092606f47d180891f060f9c7cc943b05da2184764877d01393e0e0b58f9327d208649b887b5282e2184778877d27be027476447ef83fe2f5406f80dd0e5e504c3f793691f064cea9b4c7310dc21bac043808926223efa99dd41304b20f240f981dd00c24da47ae80ed02d603143c2933b10f200149d2533b879207cca098f5d02d603b499d5369879207cc5ea81dd01a201843989445271a4da40b594471dd600e408780c503721e040de88890eee0274170938aa71b511412c83c903ba0184a24800527194bfe03092fea8930774030944525fd4cee030933aa88f3b0c9ef8eeaa88b07cca1ac0ed1ed51fbe0ff903084b30f2400781f303fe077406f80dd01ae0344030873106ca09647d68f6f282603b40b58fc9010e0a947c7803d26ea01dc3b788890fde50d481292b10926405401983f7080a0a8c80485fb08c2113aa1ac0df01ba1cbc25b84bb202a410c3bcc62f0d5d096600781f303fa077406f80dd01a20184398825927d23e6c7ad831d1f264ecc7cb93eb05b20b6c01780330372124c0de8fa30112506c4458779013a3b241768f9927cf0f9c98253b3801e3e4c18e83c903e63d6c0b593e903ba018404392fe9f2700e401d8ec927be3bc218ec7310639096606f80dd0e5e09647c1c4c1097a4bec357862f202509667c1803d04b21fbc444876f28260f240f9806127663d740768f92a76709643f988790f0a07cc0ee806100e2021c06280ed06424e2e1548f5e9f0709643f988790f0a07cc0ee8061054a4df47ac808701da0312730c3e70659096612c8e61054a037c068806100e21cc47c392b109263e141fb84051f06112a9bed413054a3de2730c06104b2504c06f80d10e624df47df8ee10562124c7308fcca6df037c06e80d701a21cc47f692b109263fac01983f726de0a8a9bec08704b20f240f981dd01be0344030873126ea3d9c15892b109263dc47b28e6187ee119c2254259a8260f240cf890d03e6077404482590cce3d7415293751ef109661b280611cc209642fd93ab1e4618bc1528f849e470a947ca425981be037406b872f05461abc12c8f949cc302241e481f303ba037c06e872f1cc21abc04480610bf64eac31793751ec9)))) (q (q (ReplayFast.packedGroup 6 0x3c0ee80d100c21cc40018f3901da2aa475f82d900660934249857d01123d2a75fd3871e7e094c2be4aa98e6212e425e93a08007070c0fa80031ed5096606e80d1049a094c9b44003810a000c06f80dd0e5e15d435785fb03ba034403087310dd21b8407682590c7e18e422292b115520934008800704a60b6477084b90aae03143c087830f0a1e1c444888b10f221843b787a50f8620b403b81af03560a441e1820f0b012aa62be89bd8972408212cc0ed010a000c06f872f01ba15d435586b103ba018412c8aa9137a03141f38ca7a6020cb2554c0df01ba1cbc35780d1097212f452383e7271a093412982d91dc1291e7f2861d1fa926f62ba8fdb04b3096481a400381be037439785750d5e17ec0e181f50402081c00181dd00c2291c7b08aa91fee021407694330af915d62ba90388f370d241fa45758f36070c1008207001e1cc42ba8fad1fee3d444de8fc90742329c25d84bf1b174e9c8124ca7937a3f24129800f1ea202140ee80df01a2018439880c50f061e1444588790f9a1fcc1678667204a4ac4249901507ee10143068a659dfa40224dec00f1ea202140ee80df01ba035c06880610e620b64019824d0926409425d857d0bf6183422d90148aeb1e6c0e181f50402077403087310e5e130465383f50aea26f404280c50f0a21e43f98a651b163d6c7cd8fa31f321cec75f4d8b9b1608040fa83f501ba0344398872f049a093c55482d9269a1cec7ae8fbf1d7f0f9c2ab8d8e9b1713040ee8061010a03143c38861105a1e1443c87c30f0222243e8820103ea0fd42be828d06ca3b4c39d8d8b1d7e3d9c2ab831c9da713040ee80dd01a23fb47dc8fd10aae0b5416d83290d0e16126c5c73b1d7e0f9c6c5831c9d7f021426087310e5e363c9b98d8b8aae3f5a4dec1c3040207d41fa84c1001e077406e80d10e5e3cf47a18f391e823cfc39d83e705b226f412693728aeb070c10081f5194e0fd4260800f03ba021c2ba8f3d1e863ce47a0825307ce4dca653c4c10f36003c0ee80df01a201843988ca7121a3cf46c593871e7e4f1406286672562124c3c282b91e920fdc20288791e8e1fcc77e4d8b801e077406f80dd01ae034403082d905da00cc1268ebf010615f42fd860d08b63d22653c4c10f36070c0fa820103ba018404280c50f0a1e1c43c88610fe620b42ba8a65194e3d847b3873b0aae1612653c4c10f3607740308085018a1e1443c87f30aea29943c38861105a1e0444487770386080406e80d11b161cec65385571f7e0b5417682db1f063b5a6c5c08501ba03447dc82d505da0b6c7c18ed2994f07742c24a6581be037406880610e6211dc249803307ee101416c8fbb1f2e29d4770457589821e6c0ee8061010a03143c388610fce070c0fa82010e621ba43708575256218f45324a758c1a3bf2532c1c303ea080426081dd00c20214062878710c21f9c2ba872f1fe21cec1d08d511c121a263068fa68aeb0774398868914ca15d47f64a658e760e841f283c68d131cc43448f6094c7199c698479b838607d4a1a46899ece0e8433385571a6115f6987828e8aeb155c33393b684b3037c06e872f2839081e10181c39e56000e37686e10292000c0e185750d120eec1c38a6306d215f408383bb0292003c0ee806114ca081c53a8259049e1e6a652c731097612fca1e4a758776003c1038fe107e6217c53a8c9094c7000c0e185750d120da40a486ed0dc20eec1c3857d00c203bc5318ca714ca32948214a6594ca15f2652c0850e621cbc6c58fc9074232646518ca5193d362e0ee80df01ba034439882d905aa00cc16d8493260a12ec8124ca780c20da40778a630afa02140ee90390e761304a1c4b9785b60b52531c0df01ba1cbc35786ab0bf61ac44fad38b0521096606e872f04b20e849a683f310be32ac0d1857715ca089465342598e62096464c4689801e298c7a180031ec2070c554814901ba4d04344857500c23b9c4fa92fd1ffa2e5ca1880ef27192e5e06f872f01ba1aac35780d10e621ba437086bf0c724ac47f6855719d6362c19f82d5172e0b147dc52fd801e3d0c0428aa90292077406e80610e6213049b99431273e0a3c3e388310f121fdc06292fd01ce3fb4769855705da362c3338fb8a73f180415e8ffaa6e7018407780c50f021e1444488790fa21f0c196828f0d621a042fd93f093eb003c7a180851552077406580dd01a2018411183f3286203bc9c68ffd09824c1416d82d51f724dcc16e8ed313ea3dfa9c6c0df01ba1cbc35786ab0bf61ac4147938ba54e0cb2531c0dd000615d40e1800f26723ce453180df01ba0344030872f07da3d7c07793111ee61abc35585fb0d620cb43ea88790f860a3c9d8939ea6d30b647ae53118cfe02ea2bac003001e03742ba93111e864ce479c534183f208147b053118aea0f845318ff0a5fb037c06887312562124c7f583f7097a114a7bac3b3035521ce44688730da93b9e554810703ba01843cdc79b0519298e0e1800301ba1cbc99c83d706ca298a3cdc7c710621e6c0ab46899fee4ce47b745758386000c0a4800f0dda1b841dd83870aea1a245329030999f096c1814ca583ba037c06e8731194a0a443e388310f12031423e8691204a410c95893ac994b037c06e872f0bf61a34357904294eb021406e80d100c20e840d18fc905b20b54176824d05b63b7414680e70072) (q (ReplayFast.packedGroup 6 0xb7c1d14f83865a4a9c9844bdd81de039c768439f97ba0c2c07080d30aae07ac04280610e6240849588493080a3f6c809900301de12f41cf41c388c2070a7bfc0030e5e0f7c1b287330d92187c7d1933904a64cac7b34bdd80061cc43998f790122131c2478493004e2f722bac2e10ae92f76071840517ba12ca7bcc55720413c8e358832c97bb03dc5ee4dd1862e3fc2531c08f06220b640198731098e124a4afc6af02ef17ec2be400f86223f0a001c00f1e9a000c06f80dd0e623de40fb81f912be38247bf83c91ba205dc7fb902520860e8453141779ba23dfc4af8e091ef207dc398872f1f0634c469b81770e763c8a0bbcf8303ba003c0019413270e3dfc7bc81f503ee374406e80df02ee257c1e48f750f4e21e43cb8f35020e0184398815100ea33fa7c1cf7903ee37441d08ff09ba3037406f800302ee257c1e494131f9e3de40fb8fb903f23f2439d81f51e36041c7bf80bf03ba0184398872f0b0a20ac6e8887900ea4cc27bfc95f1c1240847bc855703f240c21e4c3c92025257e4af8f79a86a05da7bacf351ffa041c1d081ae8f171e2c0624f639e5e155c7934f479e6a12ec7934f438e623fac7fb92b10aae3fb2770cee10aae3f22791c6671fd93bf639d858492bf07d40fc895e9dcf0ab43604ed3818a1e04444876f00f5362e0b38150956b01840b5815082ef05dc154800294cb24349e28f56873f0e7c062495f888a1de637086eb0a550e7e3c088890ede0184167c03f08c201ea103c4bf207105de001800f03ba037c06e80610e5e05dc7a082071fa207dc100820501863d7c78e8fe10d5e257c1e4816b020e17ec7f28fd508ce12f40a8929f08a1081e001817701be03743978733059e2f841038fe6859f000ca0981771f6e003c7a083a1270e077406f80dd00c21cc4062878311161e943e6839f1faa4ac47eb83c91fce0b3633382cf059a00441dc81a887931cbc3bc43c78742004c00a81af08fe0b3a1cfc00f0006504c9c3817703ba0184062878510f21fcc06f80d10e620e7c7f28467078e11341fb83fd28490f1e06f80dd0e5e17ec2ff83c8873f0ac400141778006037c06e872f0e6605dc103c2070d55070e03093be82ef05dc007800328264e1c0ee806101860f1c9a08f611e863ff47dc8ff703ea362c78f80c5020e1e0c0e1888b0aae1e941cf81ae878f2ad40019413018605dc007938703ba01843978ee71b1603141e387851e723d741fa8879074233e467987f30cce29926c5c4bb1b150f1e0fc81770006504c55a8ee7001e4e1c0ee8061018a1e0444487d1078e1cec7e482a51da63e3a1e3c00f0006504c9c381dd00c203143c388610fce07d455a83c71dfa3c6c1d08f129dfb003c0019413270e077403080c50f0e21843f38ab5078e1e0444487d10ede07d40bb8ee70e663bf49be82a5007a0bf41928077142e059c9bc8ef49dfb003c0019413270e07741d0890d058a4e22773c00f0006504c9c381dd00c23dcc7e781f920864bec062878111121f447918ed385ba0c9255ac061001e000c0bb80c307c62ad2532cd8b01be034403087310e761a3453281f91ece4ac42498f6507ee101422684611ec5299606f80d100c21cc481292b1092640541fb840514c9362e3988ca5098212fc0fc8d8a9b4f4ac48124ab5a8264e1c0ee93411ec23d0c7fb81f528663c7c06281070f06222c3d281c30aae3dd20e1c1dd286603143c288790fe64dbc0d3c365034905de00180df01ba1cbc0bb86ab0186069c0e183e7156a3ff20e1c1770006037c39780dd0d56030c10483f5034e070c81c800f0006504c9c381dd00c24c145e6c72f0d0a1a2c6d341c381be1cbc06e86ab0006504c0e18ffd1f721acc16e8ffb054e3dfa0e1c31f01be1cbc06e86ab0006504c00781c319e62dd4a13829f27e1070e18f80df0e5e037435580032826070c67c86831f9e0b7479141c381be1cbc06e86ab001e000ca099427058a1acc1588fcc834f082400180df0e5e03740bb86ab01860fd4a09800f0e62070c5e68da91b1a33d46d182c51f9e3cfc7dc873b034e068c1e18fc904063c6c653c16b26e12f36a0983e727ee3ee20e1c0032826037c39780dd02ee1aac061820907ea003c0ee806103864e1c397832b1b5233d46d18691284e3ff20e1c3e71ffa070c25d84bf27e9070e007800328264e1c0ee8061074505de104800328261ccc0e18ed301861b0c1fa8177054e0bf23b9d3c9203a12dc81441778d62003c0019413270e0774030877302d605dc7738efd179a0b746534efda8563c6a773cff704063c7a3b9c6b1001e000ca09938703ba01843b98ee71dfa3d1c1708ff1179b1cbc1f38575179a0cac5d086911ead3d1e104800f0126075c101800328260774030872f1e7e3ee478d81c107ce041c999937107862c523b9c061007a01dc3b988790faa0ca473082dd1f713bf60019413001e077406580611dce080c77e8f171efe3cec76393771ef20e849994efd854e000a773c2a71f1d3b4e0018733040d3afe3c080c4994f000c6538203054a3e3a653c16b054a3c5a2bac3e707422de20e1c0030e66070c26092fb040f257c36441c38d62003c0019413270e077403081c3054a03141d1878111121f447308fb905ba3dfa0e1c003001e504c9c381dd00c24d8c1f08ca70189000e7d382072062037c06e872f0aea1abc2fd81c303ea) (ReplayFast.packedGroup 6 0x4084166c3a103d2021416642cf83861cbc39983d9059e0f1c81484cd1f570c547cfc6ab0d5e187c36443c79f3e0c5481c42cf87b2003c04281e900c203143c288790f861e0c44587cd07420b3c7d18fd704a60b249d882dd0c063e1c15b9026859f003c04281e900c203143c288790fe61e0c44587cd0f4a1e0444487d105860eec0e180030e621cbc1e381a1059e169418c844b08a611942fd86a50d623f6c81685b31cc23daa1ecc3d9060e40847cfc00f010a07a403080c50f0a21e43f9878311161f343d281c3078e0b3a1ecc44503861ba4370872f07b240a42668f8586161aac3578bc58d7e18e21ecc00f010a07a403080c50f0a21e43f9878311161f343d281c3078e0b3c1859038859f018439781a108a617ec35790388343133481c400f83d2070c042800f03423f0c53182071c11068639884c50122124c20283f7256201847e1830d14c603143c08785111221e43b787f3059e404c030844b08a611843068f9e801f003c0d084bb20410686804800f03d2070c7f481a1178a070c0f4808500c203143c288790f2e0f647bcc0611f42146c78c81070a1a05440b78faa87b3023c03080c50f0a21e43cb878111121f441dd8f7901b2404c28d850d1f0a0f6416b82db07c60c921ecc78510f21f0c0308033049a0a3c2fd83d89f0b0184a188fdf1e3a05bc0aa4f79811e000c398872f0e660b5416c82db004a093412d83031ef213242d280e30a1a03d42de4f798f0222243e887b71faa3e1401e8ed584e20ebc1924bc5810a07a403080c50f0a21e43e187f3088a3b547d18bc5051e00542294ed5810a3e9c1fe8061018a1e1443c83278fe63f1a0d0c08f010a018406281c300060c1417582ed05aa0b6416d8025049a06847638327201d3b1e398872f09921694071850d01fa16f2193c78311161d4c3c088890eee02140308f851daa00f419341a1810a0184062878311161d4c3c088890eee3b1c01e8f791f463b241fe81a09ef301847bc4ec78f06222c3a9878111121ddc04280611f0e3b1c1fe80390343068404e4fe9810a07a403080c50f0a21e43f98fbf1f2e4bf47de851b1fd14bf603093ae9f8f1834229400f838640e48048003099a07a47cd800f1ffa146c2868fd11f2e3f1c78d92fb82de40361b493249ffb404c7e6c4b72041003e0018f9b099a07a404280610e5e03143c288790fe61f0c0078ffd1f7a3f34188933a9ffb13340f480850a363f447cb8fe99f1e3c6a7e8c72f0e660c4435586af0c3a1b227e6c0611f423ef404783112769003e39784cd00c240841fe84530bf6003c3574f9b8e621cbc26685a50dd21b8418586ab0d5e1afc31c806f0a1a16f407e80e3011e3f0a7c7c10706d206927bcc60d0af93d0e3468d529dc318f434ac60d1a950bb618282ec88f3000c9ab439f86124d520e1c1c320610c9e7fd809d08f206860d080168387070c1cf8f79064e1a547708ee781863fc2770c39f03863de4193869514eb4db47f8469583d602141d0873125621a5407790390e763f6c53a87312562404c0778fdb1da717fc6a8c2ad206929d637486e10e5e354415686328d2b1a5481c873b0e5e1ccc3628fdb1ab60ac43a84695a886018406287891062218c39892b10e5e1ccc81c873b1aae1a543408ee71ab51a5634a86b11f1d0c9e0e18f79073e3b4c1938a7501de3fc41848fda94eb0e7c7bc81c31da60c9c048873101c2124c20283f7288607ac0428061018a1e1443c87f327b20e7c81c80611e863e6c53a8fe89da73b4c7708fbb81da03bc7f88fdb1f734d1c7b54ee1873e510c04281eb03863b4c81c8061018a1e1443c87c30e623de49589013000601843978fa71fe2094c30683df06ca0a4a769c39f1ef2070c193c3a120721cec3978d570dc21cc495886e90c7a35443408d5b0e660c9c3624b51880a2d2e07b84b2864f1cec3978d570dc21cc495886e90c7a35443408d5b0e660af436041c38e623de495880030dc21cbc3758b510386504c7dc831307be0e0c29541c3873e2d4481c8f790122510c0f580850e623f0c19380e1061e0c142498f431f363f44202860d01de070c7f443279f860e7c81c8f791ffa1cc404882d90066124424a82d505b61b8495886e90c7a510c0f5808500c21ccc062878111121ddc7fd8edb094a0bb405986c516963b4c9e783271f4d3b4e341868727a2068c5a34b519ef202441cf944303d60214030873116a2038424984051f9a504c1838ee11f763edc01f846101de3b4a7e6cf7901221cc45a880e1092600cc7e6830505ae40340778fdaa01b0e7c37087311ef24ac4374863d0122124c202848f288607ac0428061018a1e04444876f059e1cec5a5c72f0e6612cc36280b31696068c6ab8d510d02356a5a5c72f16950b3e030901d059e40327e6c39f1f9a3f3a5a8cffd16a24026a098fc29ffb03bc0738fc31fb60bb476d4b51873e1b843988f7925621ba431e8091288607ac04280610e5e1ccc062878111121ddc81c873b1f9a0b5416c82db0066124424a8b510346355c6a886811ab61b141768edb1ff700e40504b51892a0b6c03080c50f0222243bb86e10dd218f4397873301463b6c17680b30d8a2d2e5a88b4d0d022d2a7e6c73b073e1b843988f7925621ba431e872f1dc23e5c306839d1aa13e3e3978d570dd21b846ad82ad0d0218cc6a8439f873e40c216fc6a50d62))) (q (ReplayFast.packedGroup 6 0x34dc001806126124ec403b83651dce058c0b08f749c7b3fc46d38f9b010a018472080c50f0e2184416878510f21e5c0078efd1f663de471e4efd9f3602140308e411e3e081c0078efc9dcf1cc434686871dce34c277ec7310e5e1ccc7e186c520720d142fd93dd13f50d1604780c50f0222243e883450afa0d94126831d05ae0b6c1924da79c82081c0078da69c7b3bf47d64da78dc21ba4222863d0e621cbc3998fa70d8a40e43068da71c7939067cd808500c23d1c062878510f21f0c3c088890fa239041e48f1f001e1cbc7d38ff104a64c240bb83650d4a0c747914f9b83d23fc2720cf471e3e02140308fa71fe2094c0f48e410afa0b743018f8b056e40d27a3cf1f1f4e3f0c7f8808f06220b6416a81e9049a0b6c7204f1f840e3f6a773c3bf065939060428061018a1e1443c87c3001e4c1414683650639369e9f18e3a99831cec3068e3e96971a0c69949fb8e621cbc7238e410d1a38f24dec24d05b64d7a4c9c5fb27fd1a264c9902087b31cc439783a10e7634da1e4c4cb20250f1e2669030873f07a40f58ff6840f0aa4001872f073e081a1a2d38f0189081e7f8800f00061cc437686e10e5e0d1425a83c713f6081c80992b10a360e1c7a3903906460da4661869119810f1e25a87310792510c82184bf0976369c1e343c9896a1cc41e492b1137a40c21a2c1e9001e02140018061068a0f644fd80c50f0a21e43f9879720721a247bc834507b207a404280610006003c4fd80c50f0a21e43f990390d1215cc7ef43d9801e1cc437486e10e5e035407084c9099a13140d08b4b1f4e408431e860d1c7634bc71f8667077e1a0c7f48d891c7a0d0c16a434583d202140308ee7068a03143c38861105a40e481881e9001e3bf21a2c0030e5e0f2418586ab00de0d147d38fc304a60f62773c1e9001e021403087310e5e03540708ee7018a1e0444487770ede1edc81890390e7634dc1d08fc31aa20bac16c82d500723e2c00f802f049a0b6c3f28271013a058c09081bd027e3c22773c0e103d2021403084c7099640847d3901307fa03143c288790fe6114c35fc72f0bf6180c35386bf20693b1e3f888059116201253ac08f060a038a523c091091d27ee39883c9061601bc7638f9b0742260a1e3c7310dd21b843979015203a18f439d8e3f1a6e39144fd86810742391c7de8305068b023c16a81c3868a038a007c00f1f76070c39783c7148e29d478f831301864c3c3574a7594ea1cc40e1872f00060f1c2d2800f1f9a37448094a479dce291c9888479148d3eae0e088ac948f3b9c33f8a75001e1cc47f58a4725624fca773ca750e62070c3978003078e169400790391dce27d478fc00f1fe13b9e1e48fcd1ba314342de4a4794ea070c007808500c23fac28d850d1e3e3fd408381e702de4cd24fac00300c21cbc399831707b60f7c35586af07c20d9435886c90bf618fc30e8a4713ea3e8253ac3c7001e29d46e88ee71ec31cbc3998faa9ba329d40078dd101763fc26e8c445078e003c6e893ac94eb003c53a8445078e003c0428061079240e425f86890fe621e43c280c503be3f347dc8f609f9b4d1c7f846898d120fdc1fe90211f3f1cc47c2c09109251a2625f80610d12114a1e3c00f038613347f880bb00061cbc070800f26aa3fc205fd3d11a99003e0e18003001e039407780e71fb635441d08edb011602fc5a58ee11c120f1a769c667193d0f1e5a583bb0ae61bb437090132042182c7e38fa700de0e1c1b483c7193e199c81c4b4b8992404a05fc1c3001e03b40738edb011603bc7ed8d510742039400187310dd21b843978445017e169477083c91da640e431e848f1ed63e9c25285b30c1a2d2c6824ee180da0c1c07140bf8386131405f4ed3888a0f24167d0212072199c1674d519db60bb47e143c98dd21b843978f84817f003c07380ef017e070c03084cd034240847ed8edb07fa0bb47e183a10cce0b3c166888b0fe20f24769844c879303bc7ed84671aa10b363d287cd05990b3e22286e90dc23b847d3400f859e38241e481c30e5e000c16784c5001e1ccc25f9039132e0c544c98f9e932f024439884c5092610141fb8031004e265a5a5c46508c240124cbc085000601847d3900304a600fc230807b0ede22243a787bf002e4c24082810706ca3c24795817f02c10f2639881c3059e13140488493080a0fdc0f4808500c203143c288790fe60f24704499381221cc42498405004e123c39983071696038a1e4c0610896118480142cfa042070c00782cf1f9a12d41d084bb08fa264c81c83150791264e4cb89930e621cbc00184b50b4a0eec37686e120460f1c3b98f8f1f66146c1b48387193d408e1dd85730dda1b84809851b0a1a0e1c5ed8cf307ea08f45378fc702de40b25e2c3e719e50f1e37486e10e5e0c2c35586af1d8e2f12167c00f03d2070c0428061018a1e0c3c2888b10f21e943e68797059e0f1c166900f0a363c9c083850d02a205bc81143c7859e02140f48061018a1e1443c879703860f1c81f92fd0e5e0c543579301261f187c9e0503f80c240747c7850d020e05440b7903ea6030c1c1e452fd838602140f48061018a1e1443c87970ae63de47efc95f1f8f182c795417780c205da7c7d01d0a363cd24afc1e9010a3e3a1ecc0610e5e257a1e3c4c9099a4072167c00f010a07a403080c50f06222c3d287cd059e) (q (ReplayFast.packedGroup 6 0x2d2c78842df9b4a2f5416f81ed1e550b7e0a98da50e62023400181bb021e0e0c5ea879902ee054c6d28bd50dda1b841c382df05d60c1e25d903885d74fac0448731011a000c0dd810f02020e0c5ea8061018a1e043c2888910f21dbc3cb8e3d05d60c1c7c98f1912fe3bc2183c08900c203143c288790f861e0444487d10eee0b6c007890d06524c14340831d0afa0a4423d8007049e0da40508f1705de3aea175c0611e3a3be455c8f9885bf1cc404680030376043c0808bd50d1e1dca15ccd511e69081e7eb8fb70cce3f9a0bbc1531a6e3d8415c817703da07c47e3417782a634dc15c8177011a2f5400187310376043c0808061040e3c64778816702a21e4c444876f05d5081e69b87310006054c15c8177011a2f541c181bb0046043c018820708b60b7a103cd370e62000c0a982b902ee02345ea83830376043c183831100c217ec10393b10f8e20c43ba82ea891f0da40ab43078e5e1ccc35786ab0d9218747d0848f05bf3c9435f8f02840f3bd435f8f1a82ef003c7a08f4b1e923cf407781770a3614347898f4f03da4bea0bbc00f1e923f4479f825301123d0407780610e5e081c7a88aa902ee0b7a15ccd3702a63d8469b84451b4a2f54247815307061cc404680030376043c183831105721e667d18f271e0a1afe1b481672649123e00780030e621b8439786eb03da078c1038f150b4a16cc2934383800603b4077934517b90ae61fe84b701121cc404680030376043c0808bd500c203143c087830f0a222444588790ede1d4c3cb87c305720e0c78c8d8b1de10e0e398808d000606ec087810117aa0184129801700763b941b4930885731cc404680030376043c5ea8ef51e360ae47cb4307888a4eb2175cbd91f4e3cac78482b982ce1f2a0a9cff117c2000c39887330706054ca0983070d7e2994048848f09262d4477041538706003c00187310572054c04892b109263d2401881ba82a70ae45f08383001e243400180610e620bac0468bd503761afc01180310202043c18287731a5e199c7d1900f1e4e3c14129836902ce054c3cc88610f8a0a4c2fd845a9a5f2f547df8f1b03da1a3a3b9c0611e6a3f3c7d981ed06d24c5471e468f8e62023400181bb021e04045ea800f121a018404484bb0cce3e5c77a8f1b02ce0da40a7879910c21e1c06280ed01ce3d749b08ecc85d7003c0018f4914ca01bc047830505aa0cf407142b997c20e0c007800300c21cc417584770122124c019803107ee4bbc7ab8f3d057212fc22987f710621f1c9fd800f00c24ec479f42eb87061cc439780031a5e16942228be1001e243437086eb05d62f5435f8527060a16cc5ec868f2042199c7e1468f800606dc5ea800f121a018479a8fcf1f663dcc1b4868e85d711143b9800f00c23d5c79e8f4b14ca18341fe82eb08a63cec3fb824f10621f1c14746bf8e621afa532c00f14c90e0e15483829c833c6c6538f5c9b4b003c7a64383801e390410380e101aa2f8400187311a5e3d345ea81bb005e040408782d91b4a2f641c14e4181c20354007890d00061cc40d084c51e9a40840dd8667005e0b647e14d2f8dc2111400786eb1a5d0e0e25a800f121a01841c18087018a1e1443c87971c7a199c7d18f2715723c1271ec0611e6a3c4455c8fb2870712d407080d500c201c41c18f971e3602241b480c52722390a704c1ed1e6a3c9c6a8c6671e352ae61b48ab897c30c2c00780030e622f8469bc00f0dc21bac26684cb1a5f3d345ea852a97c33d3435fc08d267e06ec011810f0d7e038a5ecc00f000603b40738f6b1db64d847a64b4b807625fe0b380768d7f03dc07e81da8d134d2c3b74383801e000c3988f4b1f7e4ea40dd420783da07c47978bd51ea1003e10380ef1fb611e4001800f040e03bc07383830e621ba4370872f1fb63fc481c8d5107420f646988d372062199c34690211a5e4ac426286890c790f269a987f08707081c07380ef01ca003c00187311fb63fc476d8d5106160e84045897f01c60aa426583c906161cc437486e11f4e1afc697830d857a18e2103c20707060c3405d49bd80c23e0a186c207061a0e0c39784b5062e2f623b0c73326f50e0e1c18760932f0f9c675460b837a09021c1c383061a12d4103800f0e621bb43708ff11ec20e847d3899720264ac481084b91f8e182c1b483871931265e103830d096a3d8425b84bd2042265c818485f863a217a1c1c3830ec1260e1f3885e8ec30c343989039097e12ec9e39012878f2f847f34383861a081c7e1832d896a298c7e88ffc861b081c3b080bb0ec2000c397831707be0c341b280851f4e0e0c795810703ce0692186cf1f061a000c3978761062e0f7c1b283db07c2021403093090f8e1efc41888890f121f44062832d03d61ac41e386aa861b1d8418b8f1f00061cbc1ef836507b60f840308fc3011e0c3498682d9137a3e9a3b0cff10ec2260c103800f07421cbc3988d371a621ccc3628b4b2071369e3598e468ec340243b049839f3602140308f1f0ec203143c1888b0f9a1e948048ff1040e003c04287310742260c0d781ad002204140de82c905b60b8416e8f091db63e2c7b08059019e02d23b0cf9b1e3e02140308e41018a1e043c187851112222c43c876f0fa21e943e18da71c7a3fc40078731074234c47048ee70ec23eca773cf9b010a003c1d081af000a0404398897f0e5e) (ReplayFast.packedGroup 6 0x2c3c2d286910b4e366210ec0031d4e01a47b3902903d20214398872f28861cec0628d8f19f21e040d18889162a1ebc9e581d7043203cc16741a19fae3d9c1f3902907ea1cbc3998fbf074233cc67c86830d8a33d205ec2eb07ea026c05e8fdb059a08740d08f6a868b0da4191c39d192106867d380f107ce07a404287310e5e01940d084bb018a1e0444487af06460c9c10f85a4864f019404780e105aa0b6c982432383d202140788065097603143c288790fe6000c4af8e870a364ebc75241a180ca03c41f381e9010a000c398872f1d6e06842d2821f0f661ed443c88610f2e1e1c06284b71f1e041c247421f8b4e03cc0258069043e0b3e0b1807e843b15cc0f480850e621cbc0eb82c901c216942d3821d1eb63dcc6528ec300ca03ac062895f0f0a3c5443c851b0fe64ebc7b2421d83d202141f380f1059e3b240e088e504390b3e0f4808500ca08740e08ee30976257c0628ebb0f0a156443c83fd064d0876398821c859b0bac1fa809b0e620b341a283e7059e3ecc1918fad0aae26bc10943458e621cbc3998f731ede155c39d82bf0d86369c7b842cf87ea0b3c03284bb07ea084c81842cf81e201940f480852086510c2ab80c513061e141b288790f860ad4146824f1f290b3600187310e5e3adc746928b1d620f9c39d8d8e851f019414742c9811e1ccc9a782d4842707a404287310dda1b8439785570e76217c6c78387030e2a8410b82130b02031466f882c817b0bac1fa809b063202f416482cd00d20d1404580f301c613247e183a1059d0d16175809b07ea02f40eb834505921cc437686e10e5e0e0c1d084c9059f0b3c80943458e660bfc7ae8ecd07ce070456083ab15d50b360018eb71d2e3a3433383a117890b26175809b07ea3f0c2ba869505920f647d640bd8dda1b8439782071f323edca0a8fe71322355c679873b07820b345ed8fe111160e1c3e0851b1cfe3f5204dc0bd0e660bac04d83110e5e4e6205ec73305d6026c047831105aa0b6412d83030d1e03d401281e9010a0cb407184cd09964ee405e8761057e0c4404782d505b6000c3978e9525164e141a2899307451d8600182bf1d3502f626586e90dc21cbc39986c901791a3e04d8311011e0b5416d82eb03d202143478fa31fae3d9c03283e701e20cb4982468f85d61ccc04d83110e5e4e64399808f06220b5416c825b0606093401282db03d20214001832d0d1e133407180f30ec23a6a347c1e9010a3f6c3b080f301c6132c9dc8fa7010a07a4347878510f21f0c3978733051e17ec35382bf0d911d860018e951d1a0c8403293e68137026c06f872f01ba1abc35582eb0ec1026e04d90208f0703e43b9c06900fd087610e8b0f160e1ed423e94028d7f1e1c06245758e660bfc0eb86bf07421dcc3c185571ede15d476e47838e6233ac5c083e705c23b0a3b9c7311ebe3b447f081c10aae2bca35fc7311f6e3b347ae8fc903820f9c2ab8b068d2b000c3988e971d363a3494583a1132d026e7d382eb001e1cc4397809b092613342d286950d7e012c07c806927a608c403f46bf8e660ad417e46958e621ccc17f84af1f860e847ed8edb05c22e245c0847b16f9124e249804b01f201a40ca807e89271cc439982ff1f860e842498fdb20620b842ab8b8089271ccc17f87311da23b742ab8b81056a285a04dc2eb001e01a4398872f013603cc02582c9099a16942de854b00fd0b26079806503d202147e183a104a61a3c3c1888b0f4a1f3416482db27a6124c0de81ad0352041c7b1468f9fb63dac81880f1286d124e07993cc81370bac1fa87310dda1b843978733095e075c04d84cd070716942de8511070e0e0a04dc73305fe1cc42dc8fc3074240c42ab8af31a2234ac6758b810136084476141b780061cc43978e951d0e3adc9458eb106d206da1ecc55707b240e21c1c733095e3f0c1d0849307063caa249c731193e326423d8c9488f30e84769438386d23e9a18ec72f15d22b8c1df8ae4860f1b84374863d00061cc43978e951d6e3a949458cc11d610bae15d800e85bf4f5c05041b78e76330a0bbc33701c5054e00187310dd21b8474a8e9f1d4e3adc1d086671a624a2c28d863d0d2a3a9205ec6390d4d003e755800382a606dc0a980030e62369404681bb005e4dfc6d282df02a602ec0a9935900064cfc5ea82df001e02f4397831707b60f7c99c83e106ca3ec40ed930702ee133435586b1137a3e9a0bbc731011a000c0dd8101267e06f45ea800f02ee329c0f78f6e82ef3c540f28f2e801f05dc0a9800f036f000c39783132705003e0a981b7001e0e0c1f69408801f03bc0768153001e4a3479c41b782a6000c3988da5011a06ec017937f05be054c05d81b7096a1cc46d2808d000606ec080933f037a054c5ea82df0e5e0c5c35786ab07b60f7c99c83e106ca39044fa84b71efe3c9a0dbc1531b4a4f6c398808d000606ec080802f267e06f45ea815300c21cbc1ed83df26720b641f08365036e390404380c50f021e1444488790f5e1e5c10c814f1e290b7e23c81539fe2054c0bbc7312562024400186e10dd636945ea81bb0062124c262852a82a7003c486817705be504c5328bd51c1240840bb82df28262994398808d000606ec087815307062f54030808905d60c1c06242eb801e2434a0982b900c21e04444876f05d6199c5a58ef485d71e04444876f00c2))))) (q (q (q (ReplayFast.packedGroup 6 0x1d1a36cc72f0e891a5639787488d231bdc39645018df614022b5c7310ad515b6398856c8adf1cc42b745698e6215a222dc06f08b505860358160816f022c05b40b5811602d22f8c6f90be117e637c85f88beb1be42fa45f78df217da282c6fb0a0913fe37d84fe8a071bec28141b5811a06d20dcc08d037115c639885708d1f05fca10460b80a2065a303c06d24d116060018eb68aeb000c758455980063aba249c0031d4d123e0018ea488ff000c751447d80063a6a23cc0031d2d0f960018e9487b3000c74843c780063a321e2c0031d0d0e760018e828707000c744434580063a7a195c0031d690c9e33b8736863b01ac0fa831c8647285403b431d830a05820bdc1f500d605ec99642d781de1f2a167c0f5011602dc93d80b4859b01ac0fa818302c10ae633d82fc84b309640e081bf2239096689981c522d5087607883e70649081e16587cd0f9e222c41887d30efe0c9404e83e10c1506ee0f4806506d250320a9c04b00d24bd2062c5a509ba15ba04dc7e9101501fe175809b17aa000c03f8ea71fda3f5c79382af056a018c7d18f8706d2093c14687c710621dfc06281f326c24cfc76b81bd0203020c07582e700860272062c09b05d601fc0018ea7055e3e8c15a8f87049e3fb45ea8f2700c60da414687bf11121f4437686e1070e3f5c0cf890d07ea3d9c07883e719220c9416282db27d63efa03fc08d0e62003c03482af056a03140f980f9032a06ec00e807e818b3fc41fa8bd5040e1bb43708387001e02240cf890d10be11f423f847b059a07b408080dd0196054c7af8f5b1eb20da412c94410f8e20c43c4875f018a03aca2381030439054e0f68bd5040e054c9ef82b901e20f9c06293050f020b6c44493eb27a61ebc0de82ce82a7054c16482d707ce285c98242d79da23df47db82e300860b7a080cbd5040e0b3404687310376040408782d71eb63d647758369049e01141468307802e3d543e342d78e6202340dd810f267e06f40f68bd5040e0ae407883e7018a4c143c082db11124fac3d782cf8432059477782dd1de90ae61038f991df23df4a18824f26520ae2166cbd51e2a3c7478b81e301e20f9c98282db05ba4fac78d42b9820605940a7421d808a005a109c031003a10fa103c06300ca3c6204dc09b055e003a0dbc06d03ea0df40b041a183ea038a0a9c0f101d23b4205fc08f2505026e7a6809b1fe102f618886ae81370bac04d80bd02a602fc0fc800f01f201a40ca8241279601fa05fc7330d8a1ba437090390342003c15f86350ea23e9c37486d9056a1ccc15f85f30e5e0e541c480bf1cf639947388ce30c86181c1b4851b1e6502fe0db83c31e8602fa0dbccd70d1a336a0d0c7330d8a000c37486e11d363e6415f86351fca18041ce80be82a7026c175800302a63a9c81490250e760afc8148fd71f461ba4370872f0e66084a0a9c1b7017a026c1758003057206840a982071d620afc7d686e90dc21cbc39986c30c6a41043598601272602fc1df8e70840f12ec0f486ed0dd21b8439985570e76217c1c381f5030a08740428003040e03d41208249037a07442d38e830b02041441981ab0fd21eb2103c7310e5e27e41648aaf019a031412487870b4e218441685808343081c0d042b983d2000c37686e11d6e3ecc82180f900ca510c2ab885f032a0ad41b283871f2a07d41278249051a169c3e38831105e15fa0dbc09b05d6000c37486e10e5e1ccc0db8ea71f463f5c81490250e760afc109c6c30c6a409c35986011ce106de17580bd0136000c37486e10e66054c10981b71d2a3eb410ec2bf0d8618d410e41b78426081c37486e10e5e1ccc0db82bf07121b0c31a821d20821acc3009411017d06de001830725163ac439d8389036e06140fa872f0e622a8403780030db21bac0b0810d0a2a3a0c2808e0f024e319210fc2e701d64c1210ec7310e5e155c39d89fb1c8a1a0471f4213840e0f840f4808500063adc8218195056a510c1098ee30096000c3c18eb684273e5407582e70599081e04780031d3603e40ca82b5040e007c02593fd05ad081e00187731d35054e175809b017a1bb43708153070e124c0db4153817a026c17582070926054a103c00309263a5a0d0c00309263a6a05ec09b05d607a404286ed0dc21cbc1fa80bd01a203740d08fa31fae40a47b3806507ce03c410e902504060e1c7938b7506d2324465583a10d221a0c7df8b970655068605e80dd01a20bac1fa809b00061bb4370872f0e660684101838710be081c16a82c9043e3d6c7468f731e2a0da41918bdb08f6084c15f8ca30d861a0c650421f85b61bb4370838710be07a4042872f043e0f9c0788b7508fa0b3415c8f1900c60cac341839d19f10b367d982b980ca4c1210fc6ed0dc20e1c7cc943107ca0c8a109c85f0e5e068c1df831d016632f2103c6ed0dc20e1c1fa820704263d6c7ae8f731e2a0da423c421390be07a404283e701e22dd423e82b900c603143c388610fce084c33383451f2d084e0f48fb31f9e0da41e24207840e5054a1741a185d60fd404d8003059a3a6c7cc8f5f078e3f9c7f08065042502f617583f5013607a404280030e621cbc05e8ea71f463f5c8148f6700ca0f9c07881a1043a409416783270b4a087c3da88610f0e1f5c0628bcd1cc10c9e25a8326859f3f5c7b380f1010a1cc43978ed703ae0b240e080e1162a) (ReplayFast.packedGroup 6 0x7dc0714f3581fa07e40714f338ca219346f44f2f8c8e192c3218de29e571a1c6fa488f911e21ea78fd27f0e41278e0358f1e8bbf170c2ef49d18e061c7a4dfc9d1137e108c4f149d1884e10744e84f2799b619aa792c6b71e471d9c441407987fa12dc232807908953c7e03785289e3b132c36c440f8a1a103c36c862508b53c6e2ab84809e3314343194f1585c23c5278bc05902893c5604e9367280d3c4e31782a29e23079c08381a88597094c1654f09811e0c3c0714f0582324bb42cd83d69e0704649764efd87de0f5277cc7530ee13bd603193349de3094417194069ddf173c38c86f49dd70d0433d80ab05fd3abe2618eae9dcf454c8aa850d229d3b960f0939702a93b8e0fe830f07a91f1e3e38897104a1ee434186690d961cf276ec3c325bd3b6e05981da9daf0c241ef4ed3a4e21cf2768c3af181d3b3660783b5171d3b2611e85bc9d872bc41d98ce89d7f17042ee4ebb8b5a3ae63e588969d6f13742b54147821e06d20a1c147003a050a75ac6830e7d3ac626b84fe9d5f102c22d449b883e126a755c5db0fce2162221c6710d9110e621c80210885126e24d8e6519853a9e25284429d4b015c252840508753a8e2bb85ac9d3f135c2804e9b902e21142ed86cf09e13a5e37c87369d2b135c2814e91816612ca746c15b1d131c6c2954e8786a60f041b74e8389aa140273fc4310bed39c6341866c9ccb1e5c4064e47906e16aa722c5cd0069390e96988229c8321f43914e3d8df20c9a707c2170b61382609e85029b4f17342e580349b4b14c427884150965366626b85689b170224043866c83870ccc0e14d578d3e1a746a8c2250b7134de34f80e2844b08d411280e29a5f04e42804d2b862e1aa2688c7130d2926362a185b4927b24f41d4898c99e70d0c3624cdf8112020c24e4cc38112021c6614cdb90fe2162661c5c30cdd33061ab83c3074932f6268856099570c3c9f74ca7811603d40714ca5a582038c04581d6870b08641c2809c8eb3291c3ac8f848d1332940f38688994b32948c781ef238132960f681e903e24642344c1eb03d2469203dc3fd08ce1134344807a9947328c83a81f12101328e0f681ef21d932660318811253e055a5f0c46d00f501e634480788097012c05b45998b322f7626e856897b707ec08a81b497b319ec2584bcd823206d25e2c50b0ad12e5e0bf816096eb0f9c0f18322829f07b41b4814e8eaf13742c3856884eb043c0f981cb036904c63c787bb0eae09d40984b5183ee09225a5d255097a491a315c6250c561bd2583c5d30de92ba637d873695cb0c241a74ab983ee090255ac40f081a1bd20ddc36903764c9c1464aaf90a610ea554c38f07a92a862c885b494cb135427f4a178d3a1b6250ac24f0fca4c8414649fb8e26164434a49f9840605824fac7b704e1068603581a0937b039c01c80768f6319cc39b424b840a092a20dc05d0875086e10d809f070b18143d8437f870a0dfc37a424b862e092a13ac41b04e926be446807690c321843b74997806610f24c9c6f70e6d264675c81509307180435992a9051d220644083d492ff0b6c05c420781de021c1708039040d257e17c873691cb097c143489189964a22446c76f266e0542445c6f70735013e027877291131d0c1ed4881862e1b6243cc7130db121de1008875821a0582438c743062e0f72436c5ed087d218e40f855a90c34cdc401485f880610fa42dd39502a12156991807690a7102420386f490a307dc124884d87aa0f5c18b88498e26164436c48478f9616aa41fc0eb00860b9c416483d81d6010c12782e7051a1f049ae86050fa2027419281bd07c24a42419d29d02ad0b3e02981d1059d20c614893bb089920be0838156905b020c9ce421f8106087a16fc08305bd15f6032857c904f01343b9481d83c24dd2291c5230a49188620586209027021ca05481189724eaa407c6f72529202e31f92aa9007078455a47ef83c21fba400c0831ff51ffe001928a8ffb1cc494c407b80c201ea03bc06100ed01f6030807c80f3018403c41a9810a06a2146c0650519028604180a08597021c16541ab810a06aa0d7c085035d113e033844e889b019c226409d81060272225c0670895114e033845288a3019c22841ad810a06b2149c06505250a46032829082af018c0ab415180c605420aac06302a9053e031814e89030224240409f8106027a051c0830145120e0448482836f06140db47f3910221d23f6c88110a11fa644087fc8f3f22043cf47e79102211a3eec88d101d1d5e43c87568f7721e43dd478f90f21e3a3ebc8891d7d1d3e444874e8f9f222440147cd8fda1f723d1c7ed0f451f2e41f883c8f8f20fc41347c3907e20723dfc83f10251ef641f88008f7321b442d47b590da214a3d6c86d10211e9643687fe8f3321b4424476391221d8a3cbc89110a91e4e448884c8f131fa441947879062218a3c2c8310f791e0e430882c8ea7222c3a9478191161ee236ac8770da91d8e43886d4802f1d8c00b475b8eb6005a3abc757002d1d4e3a980168e9f1d3c00b432381da0184191476180ca4c223afc059031a04fa3a8d3db26b51d3639792ba8e97023c95f42d1811e0b423a4c059256502e604580b88be71be42f9448d81221232248c09109210a8e03682a285b3023c16c42d3811e0b4a16ac08f05a91d1e397874c8e8b1cbc3a5472d8e5e)) (q (ReplayFast.packedGroup 6 0x227477249d581b6035c034872f0e6216942ba49cd922625341378a0e938b19cc24649778b82176a491c923075225da0a5c14d02964d224d6c027003217ac21f49a98cf24a924aec12709ed22f6387891e912f0e6444b48b381ae01bc03591af24960da4306922d10e2498244bc70f112e1a441ca80d7019201bc035806904920adc32e88b3221646bc92591f923b605ac7fe8899119e112440e48b3917a247c45948bd918e22f448f852f1185247e037806b09aa149a459c8b30a6e14cc4e648b393d214f44e24897923e225c459895c927741f40b290669167036c06b85a50e62151428786f711661cac1ca89a912761cda4d4c16300de01b40138019087626a44d691dd23ae474c8e590130c0627144ea8ffb137d26b60b1806f00d605ac8048ffc935301bc0349099221e43f487a845f1ff924ee06c8673019219ec1a7806d00d224ec160495d8a8a225c034872b116644341ca8163004600644d4814512b926a6037806b236a46b48cb84671ff925760b3816b22e122ce0b180d701920e5412448978a9a22ca423c741108e225a459c3951165247e2a68395123e22ca49dc019004a19dc33d8286923f403c4d483910e161cac1ca854d00de01b403480230032257448f8217126a40142a28145135a408c80e8127127641a43a1863aa00b01b4035806900460064838816520c226ce2a28144923f1cac1ca900f1352153403680690046006448f9021136615140a289ad200a408e0378069004600640a289ad024e4194301906aa0431c2c3958395123e0e44807895d13521534037806d00d2008c00c863b0a8a05144d6812720d241843a1901d80d601a40118019028a26b4093905d06d2418a4aec963042e2572807c9a901ae1534064839504923b9e034909893530e5477389a9075e248a7fec9cd117a085c4d44ee78046153400c8545028a035c064870b0e560e54124852d00d63ff449d900f1dce22ce45d83af11653b9e0b5817122ae119c773500f80de01b48e591d70c0647727fec06b004e00647fd900f087e3ff4809901582d605c48a85013a3a611b48ee493b93660ebc49d500f80de01b434b863aa01346ac23391b0a00b049c83050039ff62332475c8d911d526b646189e9042e26b27fec8bd11a6231c4668e4711853fee037806d1fef172431c4e479f8e391a7fac1190222075278ac24f051d1eae94d845a8efb132c22d45658e2a1cb20d4c56525d9001e1d082e1000e06a400280111e29001e3d587a9285a1df44098007013906be2ab81ae905f079c4174ff180c607bc5594fed89be104437a4cd780b610f24dbc1cf028d26661b2836907be43a24b5c4870b3123c6380870313f621242c8831711e225ac6a686a1133a26646a8926c92d73f3465048f1875a0e9c47883a90b2221244fd87010e06308418b8fcd079e335c4b586a11fd923c64db8f8b11e13fb61ea80e31fd708fc2dc4fe983ae076c08792ec9fcf16444c64a358f722092496c92d1fce28d40938b329fcf04840948a9a925b296456b8123189d23ae45588c3025222ca46cc92d11b2049c475492d824604844964fe590fa21142ed4fe18d2e3f7e38886d89fb71c0438f4fd789aa1c6c37a4fd58da20d8a7e8c4231f9f170c2ed4fcd8e2a0f2c34a4fb789ba15a4757852a9127107c32885da8f8f15dc3e386cf0d9a19a4449873c8f8f15dc3e38fb69f931bfc38f4fc78a5e193c7e1c4231d353efe43386b89f7b075c0ea805301713eee38d85209f731a0c755c5c31d5619a27dbc5770ab53ece34085c70cd13ec633d80b305fd3eb618d86b690d31f9c434474d8e221d327d3c951025223d27d0c6ef0a553df6048808d0ad93dc6938873e9ea31f0c27849198ce21cda3e6c3951eb63e843e68919075223e24c2c6731f2d246619d88b90116023c17f82fb0cf224641d4894a923309b448c898510fa21141d489471ee224e248cc70312312616390864d0ca6274a471c28105f51f367d088ff072a3d6c4ad87cd1ea2238a45cc08b011e0d0c7bc47cd9f163df44c2826d1f46047448e835306c61f344439287072622e27d1c08b011a07627d0c3ab1f413e2e045808d1f153e861da891c9f37150c7414f99878649da7cbc091011612ba7cac5c30bb93e4e048808d0b1615b27c7c0d301a2024439783df00fd3e2e11b81d69eff11ec2ad493189a213ca476c091011a3dfa462c8ed126222d409488c49263048c090893091db22b446e812711d93d6e7ad89a09f0f170c162847b0cdd3e0e045808d03ad3dfe26b856e9efb022c047808d05f60fcc0eb4f5981a200a40b083931eb10dbe0a4836e8c2b185437a4f798cea0bfa03dc4b700f53dce047808b1ee51dae1b7876b0e413dd6048808d09ba166c2b84f7386760bfa7b8c5c30c9a17727b3c7031ecd3dbe11e8f5c9ed71dac1b74f6786de1c8c3b5c76b110d3d762c885b69eb33d747ac83ad074e239a7b2c091011a3d8e26e856e9ebb00a40688f5d02c124661d489189ebf022c046823103ad3d76045808d030a05fc0e94f5b875225427acc02901a205840bf80291ea2238c045808d063a074a7aac7f311293d461db891c9e9f071489b4f4d82b6135497584fe84d3099c13486f49e8f12dc1fe84531d8e120a3a7c065049e1d3a25dc4bb07fa18342294f439d6e3e127a0c1f1278509c612782709e7707f40da4f3981fa) (q (ReplayFast.packedGroup 6 0x64c4638179084a111c44b80690f3e012488680690c11109644b8a051402192c38087bd0e3d0306307889706d640240aa836b11de183c4ea806921ea183c44b836b032601bc03587170aa613ec2958155118e23bc4f0863f13aa14b4502865b0e4a22143d081790cb218fc5028a030e4a220c3b383f9113e01a44fe8425056e1ae406090ae93c3275444b8a0500d2407488749d5a07e009c00c89d509fa10024eac46100d6469c0c988c702d6451449ac2b723e1183e477815513aa24d4233846513c201b4307920a926b27540aa8897140a01a450390411402192c49a9112940f2754477815500da01a431f89352182183c4f0d0411401183e44b8a050c1e183438f8a0f10f63b4c50349d582aa225c502806913d214d48858155112e28144f4853511de118423389e9200a1c92477c155112e28141b5806f11de27a429a924b112e064c2a948ef86d6453c8a988ef0c7e40fa477d15306d6453c37d815511de27544f089fd1232231c2968897225228124f0c8c70a5a225c50289e12253280c39288830ece035c064806f00d646ac92786b902d60adc8eb9129048609240de81d107c244ca4f0c06f249e225c2968a0513aa196c50087010b821c7c43e884511261ec44f0515380de01a487e501d8c9619443298a0113fa4074501514f80de492c49ac155112e28141b58541118e23be09c88ef076e24d28a4c06f00da481a813d24b08de493a1b5c06f06d64602802c87d102e13da4d6c4d50a050dae12b84672312095c0aa836b230e119406b80c900da01ac8a89177230a26b4463816b22da09241f7838922fa0da44b149ada05a0e4c15e900522f50dae12b846106d523ce01380190803196421f436b9f36409c034839d22fe26b439b425780d2419a12ac25704aa1d8a009d3c3277a114c009840107fe06941b588f2a0c718349e193bd08a6004c20083ff034a0dac1b388f38e3e15f63b1887a82ab01a42d3815520ce169c0aa806f00d243f444b88f302aa15f43cfc89700d21e7c89890092007443c4ccc45f21e91e7e03482b7215d16be46a872325b61c9437e88cf0c7e1944801457d82aa225c034857d11e616bc41c887f0f3e05e48a4863f08be2664831860311aa233c3288723119a1bf47fd514982aa225c2be88f30b5e20e43cf817910fe4524392819311a945260aa889711e644c6034910aa0c7064c0c6909aa06b01a48874ab38b9217ca4ccc06d00d2430480490b892df1bbc37185268afb05542be494d85ce0b7a48fc0230032051244dc7250f7b11d43de88848afb225c06c80d700da01ac03490bf20fa15f4885853b0a5e27b4507891f0e3626644b7457d80d2443444b852d2012064c87a83f90092117c887857d0c13030415e90e0818301ac034907d03c201b485f824f01e20304084457d80d2020c042889920ae424c10781cf1135042602f941b156615f43a993130c1e1824084810b051a1d8c0a5887b0e3e2352060c06d00d242fc035907d01ae017c01180c1089212dc14791050f821d4c08390930ace4bb20aac89700da01ac0aa9035129a40240c99063226211848a280ed2406469c127816b0fca22643b7935d103a11241475145912e40248a251378326035c06491d31226090c1f99136a28b064c06b80c923a60af44898243226f074490e83e1037a20fc8a25131832614b406b80c900de44c48eb82bd1226090c0e8921f07c206f4899c83f228d44c631f889700de01ac8d5816b10da2352831d03520c6118415b912980de47d2831c155129a225c80491f1056e40d24a6d0350c7e2534232886d20c5447615e9222a1db0a3c1b288b2a0c72534232903502aa225c03689e324160adc8fc803d049e0af491180ef20c6235403b8a1507260e3c3b788b326ba0a3a831c06b235e035c064816302d6476c1218249037a07441f0883f22914186306920a929b055444b905d11e714ec297853d13da235409c894d076e23ca82ec06f2495410638b891ea07f410444b9009207e410e230923ea08311bc236846700de410281ac15500de40d481f846f08da4106925889700de402491b503f80de493a81ac46108ce48fc232889702aa4024818c46724bd05560aa863b139b119c8c447bb9d8e114a31dc06f230118de31d86e30c6d05560379181004e00642308465204e45fc0aa87bb087a2734816c2b722e9273631f89d5112e49ec43689cca00b01b48bb80ef049e01ac8a880d7122645b480a81e10fde1f9480683650ede45f49ae8871051e18348c5491381ae032480247bb80da45dc44b80d70192175421885ed22ea00f4127891305b609cc3dd87810faa1dc415e917b01de0c9403b83e1042e058c124916c922718fc06480190172447c48982e720530af48bd4913922621b695c872482ab1194230918522fe01b48bb806b22a2225c0138019004a154c949843f10da058c8b685d522ea03b40f0803d0fca093c3b78771266e1e0415e815504e645ec1b482db05ba45f41689178a04f009c00c86fb0df210fc77f486d804e0064436502589521cda811d023237207148985023838e06fc89450218bd61cda42ac10310072154401501d8caa1c5c7fd50138dfe1cf2748c67b1d211d963b28452a01f009c00c86730ce210f2804c19309fa154a802c19904913ff666a87249d8f3b1c2404ee581b6009c4e24a0f8e26247a44ec05f06d2) (ReplayFast.packedGroup 6 0x2d416d832506520f84358824107321992168c0c9004e006405b843b037a27b2050c06f204e2d2c0b380ef007601bc8a482d70ede1dc499b86050f020adc8fa9147049e009c00c80a105ce125413985d50879028603780250142229416d82e1116e0b448f048d186ca0e6a45dc2e7013922de037806b233647ac081814e915f036406b8efc911b01cc8a988ef123e01bc0368b4b02ce040c45783ef122616cc903921f249a0b5c0f7888c915f2d2c037806d240e487c91480ef13bd22ae8a9806f1e9a23bc8a98073023a01bc65188ab135a4a4a455c06f202201a4247873722a601bc03988ef194606645a58167115e08dc45583ad116d22be477915300de01cc651872b03322d2c0b388d50a5a18fc08e88bb115e3e6c46148af8e4a21f442288d1076222ba468c679119a3f444684b4b80de01ac8d5491f9dca247c15e8b4a9dcb0fcc03782bd1dca3d3691b846d249d3b9606c80c9004e0064807834f0cf619e421e4e8180de409a651d24b08d648da5a5c06f113e405c2368ffe91df23bc03791d690c3040c43049ed89ce04ba4f4c1e1064523be8a9807300d601bc8d5810302e2200e076803b1005218643082d69147503c16b4257838e095a3d0c08704a61d4a31dc04104af03a404f421b93d214ec4f64207838e086a084c6ef0a0503064d6855280e7081c037806921fa01cc103825711a640140c9872b018215cc037806b0c76154c27d852b0e2e1c4c47787a11dce042431f852d097a2284036806900be42fc888860d1402233c50f88a3042a418a477c0db01b21aba469c06f00d2400c87e47a1818215cc035820700d2095c802819301ae18ec064824907de328c12181d1037a0fcc1f082b70f4212f487090570106017c07588ef26091e86037806921ba414c41f90aa8c77081c0399005018201bc034863b11a643f403490f508be0fe43bc84bd0f42169c06d80d900d2017c12b88a12132443c0f78737059e415c15e90e1139a1fe43c484530b0617ec306873922221aec35649cd810603ac3c549358ae616e2469c0c10ae608242dc48a980de01b438b8638914301ac034907c8ef315cc037806b0ef11e86034802300321bec3d08e808fdf3c8c35a463b840e0a2e0368069217d081e037806d0516481c103828b000601bc808873685e30da43f7420791a611b4145806f0c76081c129824f05e20adc8fa42f181b201bc012921723ee0bc4169420791a611b4145806f249e401439581930516030415b82bd040e15cc037806b00be46ac90f91d70b7207bc0b585531132231c27d80050af214ac38988d6840f0a2c03791f5243e234c035828b00de40148d5803f08da14b4060857301b6009c0778207126a17ec32c828f0f824c4c30288a11fe212e45a5848d092a129c8a388a585ce0282450c8a911421c9443e885719862292103c0d901ae03240378019004a19cc33a86bb1dca081a49ac0db01b2035c064806f004e006401286650cee19e424686a9040f0b4c05c924724a24854103914691a70a2c039806f246d21461f78850840f199c103489d8c7e192c3298651119e234c46686710b9217c2307c8830e49109615e921c85171184039900522fe064c06085730516119c23084bd00e64014296806f00da01ac8d392030e5607bc212855309f614ac38d8713089244dc49a444980be03b40b5889911aa22747a688d6884b183c802428b88ce118491f8073a00a009c00c903100e610ec27e828b139a01a40138019087613f4833428b8032009c039843d0bd64014034843b09fa0e748064073a00a1094039410980d601a40f281ef20dd01ce0609031097a4014296806d00d6095c23391890e5645448bb81ef0892447c252918307fa0af48bd808901de119c02f80052786058c03993bd0212114c008828b0349112624a902901ce00e4036917700be11248165041a01e1cda818c06f2062460281fc24f051940c621290048ed31da4392501d80de01ac37786e30a55403644f8736a0131da427850058182278e2b989e2800b03bc3eb8ef50ede001403b4f4da0c64bca48fc06f00d2123c39b48bd81b603640138f9f0f3f4ce403f436b9e46331a0c6c06f00d24aac0b7c4652061030648f80c10f3e119423384610006497c815923b0e6e403c2f588bd0c1103061b580c10f3e247c001806f00d6009c00c902720ba11ac91b91ab20220adc0b785bd23ea063439b82bd0bd6487c21e867b095222bc17391469da7180478a4a078e363d324efc1ed2019247e3cf80c106d601bc03490fd00d2442c03780691016277c22e910f123e43d2501c88f198d247e0348ea90b7a063448f8737201e17ac45e49fd8cea1cda224c24f05ce0b7c05084490ef639a414749eb87aa43924f0c70b0d21277e037806b0dd61b8429349d580d226fe175847c91df0364034802505b60b4c477904905ba4132477c2e105ce428a45ed041117a199244fc02700321bec37c843e8f7b26fc4ef841f13d51e860c981448f3f0dac0c9836b0182183e2a1891e8c13009c00c843f0cee10ea212c4fd0326247a0aac027003210fc71e843a81830dac0aa889711de183c0608a01084a1184502864b00d640240c988c70c120adc8d391f102d644da304d009247d10960aa80c11402225c502864b00d2443c0aa8897140a0304500864b0c1e14b4380871f110a1e84477889f06d6)))) (q (q (ReplayFast.packedGroup 6 0x23ac07580d901ae01a40de823711760adc1ee90a68027028425e81ef00e60554469818d025e13b408e8f9b0b4e01a402f82bd21c21ca482b808301d627343c485830e721aec0508155051607bc0398103097a0634097825502ca13b40d283671dce16cc80e806913321004296806f00da017c888863d0c1a004c50f46bb81b6036435d86aa8e5303240348019017219e43de90f484330474081816509da3b9c2d9901d0516234c7cd84010892036c06c806f00da01ac03480270e6e19cc33b86650bf61c5c31e852b0d5613744fd8f85115e23642568365039a0a443e2929d043118260e680b684ab0554097818d014201cc12a84ed89da10042a944ed823a26b2200c0690e56400a12ac12f031a09542a488d484ab0634296812f02aa227439288830f4a21ec039811d1f36230c44c8103014201b4034805f08ea0fe402384ed0802235c37f90bf24e209543ad929d016a053c3a04401825e01cc08e8f9b118610744608423119a086e33b86f925490556097818d0a5a01cc20a81550c7e1cac10d816511aa100444d45eb820600ec07689ae8803086c07680730076059442a421b82aa009c00c8609080201cc08e8f9b00e6063409781550bd6086c395852d0e5117ae304818d02aa1cac097852d00e617ac0b388f30eda1ca616892b70b5d17ae2248155031a18240978073023a009c00c85eb1f3610022f5c89f056e01a485780d70192009c00c891304861cdc15e83e1037a17ac870883f087a12a482b4609889206340aa872b113e1cdc80785eb0cc9111e26884f085a314b42d888c6843701a40b3909882ab063405080730436111c0b38449206a05542a282d1113e01b403490bf0c06287c329904114350b460b381550206047403485fb0c120b4484c9105096e0ff47cd806d00d242fc48983ef08a643a43fa81ed06d220ca304c449201905560aa844980d222f41e34447831a111c2a2818d088e1ca410d8415025e14b4037806b1186152446388970ae614ac26784f1102e20dc2d84447825e226410d8415031a14b403981030142009c00c88d5089210fc2a988c311661c8c43e888310f6205c3d2885b11ae18247fd88cf088e192c23a803b0f2207bc0f68a028f23017c0a887950ea601bc036806b241a477412a85b3099e14aa304c449113e18243bcc6e10e6d1126097821b031a14b440188c70b5e1e44442421b843601cc0b2818d0a5a04bc3bc85af110a1f2c44187a511aa169c2a984f903c21054050806f00da01ac2d58573097a407429588a90e361c4c467864b08ea112490647798436169c44f818d112e1de42a286090e6d086e0398165025e0634463854900e6059409788c703c210540c6852d02060284013801911aa200c21f88c302a21e743c488b311561c8c25e821b0afd22ce37e87011ff6233a455c12f031a01cc0b288d51006230c44c81e1082a14b408180a100de01b4391887d110621ec40b87a524e2216c46b873d0cfe12fc31b8ef5119e03b42ff847490b701bc03587130b2214ac26784f0900701cc3b6c11d1f3518ee3b6873c840f010410343858f820a3a168c0db004e128c2464219905e055c0f79094825f0284039818d025e08640cc8163020601b40349105217e426425b83fd03c20b4487081510f3a1fe42298603057a443a168c069220a12dc044816302060e1210cc219031a009c00c82d10a8e10ea168c18d025e066403490990432129424a812f00d2415c0f0816300e6040c0e382d10c751ece36e86d70a550e160f0885a843304bc034838521c2063403988030516066477380f103c2058c08180d700d2008c455814f272a1ecc10c81bd037e06d484948ab80d20664773816321d20784081899111560862401c069025e0e14870818d03323b9c1f38069100643a2455c069004606f40df8f3b2125200e1f080d901ae2aa21c2c12f057a234a16bc0e9070904be0508073031a06640b1880308c2119c01d810300da474c8e591dd025e44d415b88ab239104be09782b7239104be03691cb0076017c127812f094a0af48ec91cd01120ff477c82d69157093c04180e70fca1dbc9ae874f088e0a3a446c0731007040c401478d8e4a086e2689008831b1e34050821b08ca063403989e324ba16f488e806d2416059c08180ef05ae1dbc99b935d056e053c8fc922d142a093c1f790ec90db071c0df912a8f1b278c050886d0436119403981670076040c08e80d7019201b40358069112e23540ce818d24160e4c4dc8247037a0af491182d70f1a1dc2436c0730436059c050846708c2119408e806f00d6063491d85290ae6223443688ab118d2236035806f0a52036c06b888c915701b49058027003210fc1c9838f0cb2258c4598a008f231f2c2d8421b80e6047489887910435223674f8a0f0b491e46050913108ba01a487a807300d2003c7548790843701bc03585291d0615cc44b821b0a5e14d4502485b81e23bd23c6c78d075e04b23f5c7cb0fd51e4639b811d0ef73e6c30444e7a04210f2168c85b0ef504be0648027003210f405c82d10baa0b6c3c8878504e502d60f78150814323bc8a9806f123e487c44688ab11de01cc8a9803b00de009c00c80ef1696059c08180a11d02452416b876f0ee21dd49ae878d0f021f6415b91f5049e0a3c2fd80b5087e17541728272816b0b4406b80c90032139c218812f037a) (q (ReplayFast.packedGroup 6 0x1a1c32392f29c4b0f045f94e2398d615dc3f08c328da71b4c2794ded876e0ebc5894de995be0ecc6114d4790fa1c8267bc87d0e492c3e7f68f8492ff2c3c4bf4b9789c2043429548ef8cae17245cb48cf8cc223ba450c8a1119d336e42b886790ce1ad246bc33b11ad328e38286870e792c5658a8e269933108c6194b978e1a18ca5a5cda30d0e367a58ac6871c412c3e1db83af16292c16341868d1bd12be6341868d1c4528e6094812714712bae341868d18fd0a2e27086f482df05bc1454ad18776280a554c4e102ba3a22537ce9b10f9298e02e843e945f131c3624a2da5c213da50fc3af19ed286e29884f6942b501460f4a0f824e29ba505c3410605281e1d78ce8940b2ffc1d38c149403037412449ed8b624adc39249e38d0238924eac88f0e4527361df8d469133229444c49b986760c0a168c2d11bdd26be32c85f293331a0c979499195ba0ecc610497f95c20ecc6124963850a17da494c87f198d247e37f83612501244e3f98858921f07cc071490b886a12ca481c127025228ca479c87d1f9123be14085f891d714bc2988de491b321f438f48d785020c0a446c8a3111923561d68aca91a7306c1d98ad6919f2b6c1d98c1e919b302c1d68adc918f033406582d9005e06d2461c70b0d2923061d48a2c917b09fc18142df89820b7a459c8b311770edc45bc3a915e922ce60183ad15a922be45488ab87520edc57848a995a20eb45ff48a5876e0ea457c48a3875e0edc1d48aea91430ebc1db8b0e913f1bfc3818bf6911b223444ec3b3074e2b2244dc52f0a6230da44ccc09112f0eb456d488d95960eb45fc487198220e9c5fd486d959a0eb45fd440f8a26103a430c7071db920b6075882c80bf190c02f420781d2081a42dc0651e8121562a38a0690670814782481183de3262406c04311491e8603287a08f8f119c4cc41eb8d061f1a0d7c1eb035d202e37d8fd684e300f413848018c863cca184c3091e711ff62a58f6e8f3b03c4730449380ce204205ac1ff0169069e18a8f1281b70f0496840d9840a21c206bc0e71001009e00187fc804b021439880891e964ac47a480871e7e504c79e8a631eae1ba4370879c8047009406c82d90046035c977938700d601a41e28383020e01bc24780270e62036c7c28493096e275439781e700fe4ce419081a707bd06a60ff81a89007196c22d47c5948e123426b84050a051ef6266831101c51e76306863d12791e461d783a912e51e361d483b511f91e2619d83f48edb1db44854771876a240a3b6c67914151d6e11b85b88cdb0ceca00449f8cae3c64348449b876a243a172c75b093e2524492849b11ee19b44948677126e251432782e48cdb0224041849d101a1e5c40f8085010e251433786cf24f219b4499449b924a022404186790cf624dc4a2849b12510b9666185c310b20b943f385dc8cdb127c4a48089010e19b47d98e710cfe24f44aa859b1fbd127e0448083093d1d6e04480830eb6252424fc6730ce225144948937198621743df876d093d1d6e3b8875b125219ec3c447718ee224dc33c878991ee1dee1d5891a8ee3193c492476d883e24923adccdf0d721efc437474b87961592394c7130e591aee086801d00623a0c21f46a799b61c8a352c6f10c7117b635c8f230e4916be26383110d51160e26682050e8616922bfc71309ba166c290457d8b363ada2b3c3a9074e2942276cec3074e0eb458244e78252294c29a8a5e889328c45178535146d10964368f4f2375100632786490ca6396a1b3c2d11bda1a046f942d18d0e1a0c6f3416f82de202a145c16f221d09866178dbd02522c720b7c16f204d095e320864f0c9a37aa12acde51e5e377a0d4c11b0351012e079804a8433135c2b541a583fe051a0c6c5d10069055663c83a91a8d04c637f92730e7904be30e877c819309843a540b5898a159c2d240a1822a4062039c10d06ee2e5a036c6a501c21a9a023c0470261017e38085c11fca1c8200cc57d0e41004e03580a1002600644508465235d006603580690026028405a806d20fa01ac03483c5004e00642308467025e01cc02f84e7236101ce23081a508ce01ac06b80c9232646c48928199056e244c12182bd233a0f840de883f234101b60358013014201cc036818d0076119c0b88155092a08648cf91b1224a0af412b88a3234108660aa8461034b04bc0358069078a409402f415582e203b4233803b00d6032403680270032017c8cf91b1087a17542f682bd233a468412787e50ee218143c0815504e625fc892418d80d2004c035907c82ab071c45d412f80d6227c79040b580260284039811d00be1dec035801300d20f14050900d00bf01ac4508461234d004e050818d02aa004c23080b5025e474c2d9923d03de017a097c0a1002611842338155247e01b4901807302ce218421240b5831a0284009846108ce055491f872b00e6059c097852d0b5e22143e5888d05a1017e2d380730026059c050846708c204bc0c6852d0206047425e80b51f361e742a488c30f1223543c6857e802701cc050818d025e055412a816509da01bc0358ee70b661ecc03480a102aa0634039812f04aa05942768ee70b66443403980a1031a04bc0aa8255043205942768ee70516234c08e81031f361124034805f03de12f439b82bd00264384389871b0e52415c041804101d6506c0d2860506d2) (ReplayFast.packedGroup 6 0xb0c23b866ea72f19941605393819a032c1ee537ba6f6322a9c8c5c30cd14e3e3228e6ea5331c0c78f51d9a53247629c0c42727014e362c88fe0a717006c0a28fa2a713198c3484867908a219a9c3c23110a14e062118db4a4f316543a24d579aae1b6251aca3524f14dfe29f8a528abf19a451a855ea6fb1a0c32792bca6f7193c61b53778e2e1bd40c6c5cf03194c3e2e8930ea42f105490b53758856140a9b9c67f0db1275637f89d48c1f183c2ee53718ce612ca9b7c4df0b9e46e29b6cbcf0762366a4fac6511ac91f3e34b86c08eef1f3c3bb460f8f32183a3a7c74f049e27d29b4c5a10db13ffe7ff9354a6c74d8c3924e418e0639029b3c71f26c749fc7ca4f718d3e0ce492a80e290c7218c42148659ee221929b0c0af03b5391e2978e46a6bf15147414ebb9d761d029adc02f269d4a661d79298a3b347646105357875e31ea9aac5c30cd547661da8b9c90831e8c4205145946a19a289bd14523b1447623d849897332e641d7913697332e6460d4b9b973644728ecd1d9182145161d7914497272e4c1da8c129ea3109c7a8534f83aa075c9a6c053028949d693a8722a68b14f46e2534188ee3eca99fc5371859127e2e4849ea67719fc2b99130a673208c412887f0f721c84365866aa66f0c44394533589be4082999c4c5148d4cc67918fc8a65b137c37a532b8d064852994c477082a12aa992d2cf088d21be3e5886ea647015c0ec53218d063bf298ac47b1f654c4e34187070e794c46262848c9d0347e47918e80a61f0a6431c53098b9217d2820c67120814c1e20e8446a6034ae439152fd83aa076407a80b8a5f71a0c35a52f5803e00cc21d52f380a20b02970d2e12581466e29885350a722a1a793cf270e412e7e5cf919aa5d74ac4290490b8cee02bc48552e38e0e1cfa970c5330a6e376a96fce190a76371a969c68324ed35ee9698d7a9137226c61b8c6f0a5e315a44dd2df113614ec61452df985a14d462652d38a763582960caa5257f2a3c2978a9c99b31bfc381870119b14aee2e6827b0bed4ade29d8a52a567150461652ab8b8e1a0433552a98ca61924640529f8c7218cc14e86aaa5332dac1d88c20a52b0acc1fa529383ee0752618c65318614a46642865318654a3626a9020a517031c06882491f054a1e91785a9239d09ae2e6826aa50707540ec80f504914a06209803492331be448c5273880a1232936c47b03d549a63298724a4bb1fbc7e4525584660fd28d2c1392349491e38c829f0b92196431a5217899e13fa90acf25198d482e26a854509fd47e634386470d6915860cf8560a3ef13446d24edd880a124272ec4d51db937be6f7864d0ca637826f7ce5d0ca237ba8fac1610a5547c691e924d08c24432443c88724dd2e6e1d78b9a9dbb151476e519ba336308a8f5c7190ba21bd2818c85910fe40c28f0c1cf0a0547661da8b90a39b14b453251cb99aa1c8a8e4d27f0e3d47062e6827b0be546ee33885c90caa17c28dcc7170de946d626b91af80ba016428151ad8ce644d28a3c65b0d8d33ce33a8cf29e3f3c7c7e7512b8cfe212288ed14716d13d467e78ac19ea2212a3fbc7f7075e0edc56047f7a23a44aa3c3c7870fed469611781daa3430edc1dc8b6e973f0ebc5cf519f880a298a720c35310e639028cec4271d352e7e1da8b9ea3370ec45b65197a32e2e861d783b51741465e5b783b1184946460918a60a0c7418c42547938f2621ea8c7c3530e121d8a8b8c34b0d912fc63808bf09c8b17e42f984351c8945aea0c86c8a2ab197c3645153a8521b222a6c54d101d453e26e8fbaa227172438c9112a2930ebc56b4b99876a2e628a3c3b1183d45161d88b5aa26f0ec45b2513586921b120bbc34b02ed3f463288fd0a2674e045b751318e161b62560c3b5158144ae55e83b1159540c63809030a25319fc362511d876644725cdc3b517354496372856aa23b0ee45ac405580aa02da889c29f0c7143b61d78ad498330edc60c506f8ca23042831c7c309ed23ce74d88f2a0bb10442e94b0d875e2c32820c5c90caa17ca81acacf0766304a818c6430e4140b619f86c89c4b389464450298816130c246502785020bf246dc8db076e0ea447048db91b60eb448d5025a7f22852810c72f0e261bd280ec7170c79405e19d82c107261dca807c3ad159940363268651186937b662f92e3186537a66f68de8a01340246e985411545402629d853f1511401606f83dca00716b495b871e9ff719343278df090e33fec4384e09886638227ffc8590fce3f3a7fdc3af075233927f8c3a91a0d3f96017803105b203847c24fd7846e3fa27b7c3a91a752b6606e80df15b13d5e0fe83da8b0315d42c0873b0689287e1d48a1e9e9f00c401081449e970e9c6004f4989a202cc6d2c5311b4a1c927a0c3a7180d3cfe6018a07874e3062502ca050752281a79ec3af075233b279dc3af19d538ce3468e3299d70ea46754f39805e4bb2799c3af1b353cbe298871f10fa369442286cf0bba3c8613689b89e33137c01a4f13875e35f266ec12719b93c1619f83029dfb1c1c1e0873e9deb08840714da590fa205c6d24ee7882a3a42569c3ad15a53b9638b85208033171c38080189dbb1c3c2904ad985b200cc7c246a78e021a9c7d9492995b20ecc60e489592522252761c5310a6a375a740c6471fb5398629885351bb1396e329871e9c4f))) (q (ReplayFast.packedGroup 6 0x513aa4fc7130b461a52479c41d0ca223caa4ec4d50e36056c293549b8df64c3e3988736a02715dc80952bda7fe101403f52498dfe3c7a431c4d10b86109c2ed847b10c548267e88535239148167cd8543236f016c27f516f8d0619aa8b4c4cd2931002617380eb002a002476ac7c11cd21e043ea8ed48bf319dc2fc51678c821a1c38292bc9063180c41851638e2e4c3ca398034a2c301b435484cd0d29457618882d8a25f513434a4f37883e176a2a7c54f0d213b0676092050bfe4822760c6030c02492275ecec11e6e071c75e4ec1838a06fc7605127a24e07140df912ea24f449c0e391b6a237457488d5121a24245840e0916ea2b7456c0e09166a2bb45a40e0915ca24745cc89181c122c546f60e381c523793c8e79186b88f0b284448a826f12a11dfe3c2877ea9330c5c3555497805e04faa4ac02d0879524e55e83a9157d524608381aaa20344042ab90faa91f06d4a45c01d291552365b5914d87522e2a82fd14d02d6417aa45c03108795226019803106ba214aa43cb1f0c9e2d22a42c0f903ea0922943d28724594ab602692aca90701340a2531181f209223c3c40526211a4e2ff84530f0e1a4aa40c4c10b5526be2e489ae8f43018c0328370870b1e841c2547f8cea0bf2a3ec58b0ad51cf634585790e7951ee1db8b5ca8f308dc1cd547787522df2a3ac05d050d51ce2e784570c713d56380868d0e791d067aa8740948b51cc522853114852f265df8bc90a66292aa39c53f0a722eeaa38c6870c8e3e62a37c41f10d31ad443485da998b34e41e18cc4a8db0a7c1ef4ad5a4d613fa45bc8b715a951ae2708526a8bf170c3cc87b928be1772a08c68328220fd418d9214a8d30d0c1fa4cdb99b619a2975d29725d5519e2cd8bdca2770b0c171913aa80f0ebc44d44f5908a205c2f0836109e9028e1fe84b700ce02240f3878b2836026c9f086050902501c0d180a2a8cb04140ef81aaa8c707d40c28242a8c30e1c1dd89d499ab14ec66a92daa39714c48e54fad8ece3eb2791cf230e41427e0b38165213d517e9aa826d05860bf2a2ec67506861b0aa1ec0b70605042633c81090bed508613482d8860f093c183903ea7771c3ca2e4e7f8cb650f25ecc0b317b1233e33c88ce913b19dc73f480d875e2272306c0eb1019139e33c94208297018c0a544bb8246139a24fc70d093d0a4630684bb27760a42198c3410662038aa2ec5490d21516e32e8690a8b31c44351872ca8af152c7ae545580b610eaa29c23f289934de34e8d36a8a3121c2b4544f86163cd2a26c3cf079a038aa25c23f07e9454e2c585b89d87454c3604e139d86370429d8e12911f223c7e452d18aee4b42505c0a71415512602b805b03a5511e06680cf0d55511606e80df0d5512c604580910961510e04680910add51060ae852727ee1492a1fc2a5070d4f669db93d8a76b023404580c701a24ed2a1ec3370d361b1a973c65f0ce24b9aa1dc5f90be6172c21d49cf875e26ea464c8c90a7614fc45f48c9919215044e75347a68e01faa1ac65f0ce250d436454398c5a1bd2a1bc23703b550d633886f928670bac39b51558ce24552a18c5690ade16640ff80e2a85f1c6431c542b913650a61d793caa84f135c26d92eca84b3e8c09c928aa843173413e85f2a83f0334500541d83e64bb278bc1db03ae043c78b541980b60512a0bc5131569104e26f8412a65b1c6c996433386020c0c19982d8a7470e9c5ab51e78b0e3ada8f1d3a308f90a2e38b828aa27744ec8f382e123c53ce679c82d2a8170244a05541588fa4e8c03f53af877a2fda7ddc1b3275d3a367468fbaa8230eec93b411583f604540b0540d83fa4bb2011c02303ae076c046932f021e4d6402d807f2817101401a53e3a7c6340429a8d1ea7c714c49f154098922172c20285f697070ed41d48b82a32b0eac1d48b6ea1370d0c181507fa13641fc0b89194a13705940b3909aa8070c3c16c532f806600bc39892ed265e037c9ffcf9f00fd4ff675793110a414fee18b86aea7ef132422d521f8a5a14a290ed0e1243a118490f53f389ca06cc9f993f5a62215ba9f9c5690ad612340d9929aa7e306c42b553ef945e291a9f5ccaf196614c465c4f6b8dfe3dac96b53e98e324edc37a53e38a7633f26c1cd83077e349a9eec0cd01960f6a9ecc71b05154f5e5d4853117494ede1ac93b6a7a72ec45e4852f177d145e28b850b0de94f462c985b8a76f0d6c01a52e98d8636ee974807e950f2a1c541853f1b752a1e29c8531150d49d637f92748c771bfc31d400580ca00129a2c6cd09e14b8626b856f039e3a7a941d3b725054b0697092c1268a385a67cccf9075230929e7c71b09c20d6c37a53c9a4d600d409b8500a5bf4f246eecddd25bd4f3605984ae9d1b3a342a953cb9af635bc6c1852f1b2d35ee6bd85350a6235929e4cdf91c5e14bc72b4ddd8a6a14c46ee53c7846216ea9e2c35d0de93a260af8e888223044408986f4a783033c06f82489deb08b477a53bf83ee0f6a9dbc1f903a94ed612481d2a767029c0eb53b1844a038c0538fe8a75f13942b553ad8b26057c29553ab97ca0f0c5fc53a985020c0244ac89520254e9e34192bc890b12bc3ac8485252d4e9652a93a18a8230a2520d3a10a6a14e452053a1974a1504521538b80524e2a9cfc7170c6927e629389f90a414e762e1889299c71bfc3818ce2a733) (q (ReplayFast.packedGroup 6 0x3dc05b44bb8c9e51ba228c59b10f1113e2138fce81af503c06b444981f2013a183c5a1033b32a436c406f81de3f62035cee10c69005642285e080131be400a806b0012067409383070a6a2a24004801500d6067409383070a6a01bc29686fb150e2a84548406f801201bc00a806b09de13ac0ce8127060e1bfc27a8d46860f1bdc37d92bf0dee14b4552819d0dee16f411b83af14f90676a61811f8a6a14e45294009802a1bdc37d800914aa4e8462b40098012005437b86fb023e2a7429d8a82823f1bdc00486fb0a7a14fc6e2400980121bec00a86f71c2e2a642a08a86801301ac00a852d023a2a8400486fb076a290c08f9437024b0ebc53c411f8df62a0c37c8a9b02a602cc5498439083e08ec750400980d60054037811d0dee1bec0b4817302ea047c09283071c5e00240a98e85033a0e241bd8d831d39002637b943711a20022183c125023e05d40b4806b002a01bc08e86fb0a82371c37f8cc710f61f7c183943700123a1c6b043078df61be46de83b5174a054c0598eb308720adc7508e8f0bae247a004c1db08923acc73e82b1056e0af40418e931d1e3a640328307001240fa224c2bb056a0afc1578f3104c33f8c7c88edf107a3eba0cec6f728f23a2a03ec2370b6d01ae00a86fb0dee01ac03e819d02521122103d31f0bb5067603e86f7097628aa03ec6f70a72049c0918ade80d7005437d8b3500d60edc9d2406b966a1bec5188541163100561c9801500de0afc819401580de1bec75480150476081c0b18ea900d6098400a823b00fa1dbc9ae86f90dee1bec33282b1056e06742fd8f9d1e2a3e0211dc46b2001081e805819d89de0a7200ac16300d609840ce844f0ede01bc808903308ca00520cec6fb0df210e424a852d04c2058c08e873502b2015c02e84af1d5e11440ce851b04763da476c902f03ca081a228c16300de06142fd806120663ca47c48ed90c460af4081808301ce3e947ec8077049e3c540048ef8889f01f419bc465202100569ae934b0df21bdc33285fb08a2113c25f8015051e40dc30f8fa4853b30a41d78d6084c300ec754423b9ed216a481742298df21bdc63c8129168501ae1c9829d00de08ec29686d70dba2d3c0358337100608a407182610a4a06142db42298452164c2db48038b1e16d219bc52d0df21bec046808f003600b4401843f20163d4c7e58ff909de0e844be4261853a15cc5a789fb00de14b437b83370cfe2aac6f486fb1bb213b437c86fb09de14d40948261187249246194dd99bb214d44384dd98df6225459b4337866e1cd43624b4f871e14b414e8dd91c3601ac5a74e1b81a60f526ecc229040a16da5a7c29d04760f5c69b8848951f168450b48038dae1b7401680d51006149c0ad8f58847714b411d829c91d31bdc37d889b0df24f4c1378e1d11d6393a14ec6f70df6226c1c9942880df0a7403786f70df6226c1d493e28e831cd4360916b00d61b5c36e928f01c6132c290429d8e822a3c14e852d0c7e1bec47484ef13922d3a474c06b0c7e1cd42da916b0b7a2d3c2c785930b0e329c118808d005a272c47494bd1e8a068c4bc4a8f80de0a74296863f0df652fc5478a87169f01ac39a85b522d616f4364858f1e692a3e37c86fb151b14d4a63406f853a18fc037874188c611bc23486f90df640047549011063f014442f41598df21bec42f406f80de047437b86fb1b8a30dc094812716462a3c0ac873522e10566296806b0dae1cd436e8159063e148426586c0863f037c39a928e82b314b4035873502b245ac3a041598a5a01ac36b87350dba14940ac916b01c50a76296806b0c7e047437c86d70dee1b745468dd900de386c27784eb169e37d461b8de504ae04a45918aab1bb60c7c14e85730b5214940c28f68863f1be437b86fb019a032c067822d29720e4c0ed93cb014e02a49e98439063e3f4a14ec52d0df21b5c37d86dd053a1484292900708ae10fc02b818503b50a76296806b0db61b5c14e874108b2133431947419dea038c0ff81d4853b1bdc37c8de5186e1b6c36b86df0df60a7431c939f0a360c5c35183871be24b7c65c8d0b0b860d4c38383c30e812d3e6ec8e1b151a14b437c86f70a5e2d3c63c8e4f02522aac5a14b4f9c361bdc3278c8b1caa04a45558b4e9c371be437b86fb1c55376637c86fb1bb2531432886531c353766546852d0df21bec29a85311bb2374c55582609bb34034326812916423764555c2310b792a3637c8aab299214d429c8a8d0c9a2a22a64c6f90df65314a63c5410ca22a6aa62c6f90df636f43268dc295571be437b86fb15565314715ce1d1c56193c6e254c5824e530a555c6f90dee2aac55b864f151d530e37b8a5f0a6e30da0fac6d70dba07e40fa8524966b1bdc37d8c57153a048459a54c1966a049c56f54bf823a1bec7d188c49f4f3314728406f823a1bdc37d8fa31f4e27ba035c6d70dba01ac0378526a97b1be437d8735003602442578440a977513c36054b99dea038c07b81da847708ec2de54b78e320e1a2afc47b0abd52d63be852a9e4f171c34086471e4d52ce34086b4a9630c6ca2f54af822200d20d2c1a50ad152b6395923aa9573a6c46c54a988f6124491c4997803e265aa53c0ef0fc9529652b8a6b875229aaa51c679060544c614086790be5127e24f9130a94310c427f53d9a7b200d232ac6970caa19c4360544f899a) (ReplayFast.packedGroup 6 0x1c06283911a8d03a6047808d216a0e8484240c58722288204bc007018a025c04d86030f9a03a204dc0d300560a8c068808f011a42d484283df216e1f341d0897512b60f044d3409781a600ac1518091011e025c0d690bd0136431c2ff8a18835b18fc3018a2113c2180c5048091005a006c047854513ae10fc22f864f219a43cc87c84b707fa199c3494097812e180c5108603072a03a64da83af127d025e069802b054618fc04b8a2113c200b400d854513ae10fc22f90b8812f034c01582a3012e3d64838409781a600ac1518739012e430c3a1808f216a023484290b7074200b400d89790c8a118c22f8a11218242e42a2843e812f023484281e7012242f41fe84b7005a006c2ab8585105620a49de88050896120422f8495087a42e204acf5901a600ac15180d5011e1abc04a80970136180c4b48a230786263a04dd0b50cce431a04bd0cb0cce43ba04ac0d300560a8c04890e720f642f4760836912d1001e06980d1000e025404b871907bd025e04d80e9012e05247d0863f0c72025400380d301a251b204dc007012a034c0688091011a18fc2b786e50dde51b431c40978bf60314048808b005a006c04b809b208a41ec074855511da06b421f9076835b0ff425b845f092e3b1c22640e98136001c06280d501a200b400d863f0b4a03a438b814b087e1f1c4ee414b89aa150c293409b800e00b400d863f0a321444a2180e91422052c04d843d09fd052e4c2886a813727bc50880c5005a006c22089e7084e277423190f6812f025c003809501a6034498d40978bf60314048808d20da420483d8557097a0ff43dd809120f6022c822802d0036026a04ac007018a019c048808b010200b400d808f011a3d6c1c88f5921d2052c344809720da4114839908120f6155c25e83fd012a120404dc495092e10f483b40958aae0e844048807013650b43d4878b035e06b404a80111025052e31f90e901d223b40e281ed011e0244868808b209a00b400d843f029643320f6c63f01d223b4048808b005a006c04683a1208e424421f908d029712b43e3814a838b18fc07488ed005a006c21f87c712f103a606a80d12776169204bd0e903da17ec033809101160204014808f011a025c8839059212a435425b83a104a61fc49de93e126a64f0c7788f1101d242c40de81c5213a1d7c83442538122441c0a8c3fd096e114a04bc1ed0bf60244016801b011e023425e8097212243441d0815108a60fe48798e5d087d0546048808f21a2022c82a84bd00ce02043f893bd27c24f0c77880eb215a0acc86f40978bf6022c04684930fe24d4c0a88097208e0e8408381ae82a3124c3fa8783253a12f40f6808f011a421c0838557105e0f241e18584812f17ec040808d012e424a0a5c4971381025e0f3810707fa12dc2ab881109263d1c3f887f526a6201494e81af035612040a882c7012e02640a541e9937605b61d78950800f03140b689e5000e273c0e0c3890f99001e667874d0e2203440148391073205842fd800705520acc0e089eb0122022c04681e920a2439c8459075216e429c1fe810704a6010c1c241e9812202341d09085212241b425b83fd06d2259c4b6864f106107064c5899d0c9e25e2003c5fb00ce0244040808d144a001c86d90df211207a425b83fd0ec9001e51289eb000e25e44b089ab077a43a2003c02d003618fc003854f087e1f1a003c0d1018e022c046824921d2415c849909903d2070400349e58e9a24e44a5864f124d05b60b689e5199f0e343e643c9811e023484390d509260f240d74a258116415c07590e093d7023c86949e581a603441c883d482db18fc5088a2702da1a5c435ca290c9e27720b6c08b011e18dc15282a905f624540b6886b0cce22c682690a305ce4322435d05b21c60b9c859416d8122022c047905522764342062c63f10d605b466780c511621d0c4f240c5999e2894a2189f7011a423c04790cf018a26844f58b4f87424392512c0d301a21b9437788b10c7227943a1938293d7034c06889a107b6068c7c588f493cb0234847808f219e43941d089a09163023c867809121f6440c3338a2682db023c867808b072a0e641c889e505520a940b690dd05f642ac16e88b093cb17ec046908f011e433c06980d1003600ac85d8253144a1f049f089eb21560a1c16d89e493d7023c8678253011a423c045905301a6034417189e5902627aa0b6c0d100520e441cc816120f2023c86780c7011618fc15482a521ba0bec85582dd120e176487893bb02da092484b486b805a006c5a789e51b06261421e416d8052006c0b2816d20ca21ac87f4d839b06274c32089da9b0719143248a0c93cb0244045905321f643c424b84ad13ca19144e04d47942219144ee40c5891e03540688091011a0314667c08d211e02442b6910113ed32a6881860121752d3e51080d301a200a40158391054625a485d83950732058483c836913d52d0e33b8e44966b3abc2574a79806600c41ae4a438cee17c24c9c29f067e19d432d82c1071e25f60a9830292c719d44c9491fa3923f3a468c65124111606059867b06863ec439b82c926a2037407083110b4a517415f8580907b12cc257841508ee3ee2401c22f02723b6a311c0b30cf606cc0d880350c46333c7d846238cf60cc424384ae8c3f121c2c4856889df19e474b44eb8cf210dc4b144bf8602)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c6a123c0c701a2091a089c1131e3124462c785ba921319d4a4d41a5834a3d8a483c0f51203014c05b44018c7a18e433f863f0261095612a8401120219443258e58920310044808e62920b16349f849018baa10049c748ff8a8616f42da86c503f2070a2eec8450fb63f542ee48fb9c7238cc71a48f98cea09fc78248f58cea0d0c36448ef884e176a319c4330a05173e2e784570c65239e33d830291c710147c248dd879627ea46bc3a71ac523160188021027d095e12b9143227a0b748a048bf83fe4bb245ad169207121a632085c110d122c663e8647190922b626a94a0914f151c741486b8d02192435a48318e5e4f6c1ed482b8cf217da414c6d70ef1204e1d58c0290230ea46a0480f8cf64f32404c679050226ba400c4a51db9095e12b921105c647a212bc2e705c2479212ac2551002095c6fa47a9898e0c2c3d4461d8c3a1aa2403c403025d0a361b4828c8feb15ac7c246298c5218c437a46278c4e50e23f8cab508b51eee1b4829385264c9c41747a980d203ec071478383c61f5a008c0110519186e301828e86530b7419446158c3618523afc0a703b51d7691d846122151b0e96086bf950e466c2a0853b15311a965188a330a6228da349ccf9074e3b42344c3a919d117fe26a94b48b0b14e429f8e108acf11041d583b117f1153e4e68d9a8a9b144c28486f48a3303b43ae44f9874e2dfa249ca45179112061638a9e889b057c221c71b0a4911061d783b507522de2212c56714ce0ebc52743fda306125c88f43f9824e31021e4cf8d00123bb21dec595142d0e8602b86f90df63a9a1c6c0c506010e1602b8158858f28e48c88ae085571344721855a82831c3c0a0428787660e9c57642599ad20e9c68241ab803e00cc21f40e9a21a119c9264007800e50d4074408189aa46e2003c007035619440408905076a001c12c81aa8103020407441ab927206ac1d789b0835724e407488b9076a241a074c287055603a40d58910855703a4003865305560eac4bc42ab800e194c4824287850e001c328865314190a1e00389db0c9a274a0f4c67703d10966328892683db109489041e9886212c20e2c67911ad06be0d788f9075624720d7c3a9076a23fa062c01b005603120d5c3ab1339001e0038f5a818b0cfc143409b88f645142ad4007800e006c016802b00521eac04d80c7018a006c06883950c7e0e64124808b011a074c01489b3101d03161cc870d0c7e03140a0c5450d2103161c88395013603440148161018e091c00d80290282031c3b9808b011a2314833911f22be45b480a8faa813718fc9dd809a81470cfc361409b83d23e2c47a83ad1341025e06980d107a901ee37386f10c65001e003807b1eb5020619f808b011e3de203dc39500f60e441cc809701a200a40b080c70116006c046813f04820204038809b02ce05c48c6409ba0be456203dc63f0a9a01ec04bcf830c7e0e5406880c72776092204ac63f08ce3d3203dc39501a2031c120801b005204fc068807b118a02541c88160812b1514038809502ea41fa04ac08b011a0206456809908ce22fa03dc01b005204fc048808b011a020404c825900f60edc45a407b872a119c4d580d3011600ac106911901ce00e41c8807b0bf6180c1519164810323741ca83af11cd001e0408391000e026c062863f144e245404a89a1058a110c04b4095800e026c0628915055e0a9404a4097812e288451380d501a6023c3548a290d02028c90c409b812e020406a80d3011e026c1c683490676289c51089a10d5228a448a82c50d02436490c82ab0147180c8fe409b8102001c1c88a2701360cfc48a89a1058a0aec4f5409b81a6031c045808f01460d3a04bc081000e18fc8894081800e18fc04080970f9a172489880d3018e0d3c1599040812f0204069808b011e00ac15182bb03561f340d682b3035e025c0e281ed05c623ec47f809b120107b68558603214107168678603216906be0d6808f131e25a44da8a1912120b141de90ca8357001c074c6790116023c9d440a38cf24ea2040c1ad01010266811911a812f414c301904a812b022c04788b1012a412416e904e812b0b8417190a4810302440458081011e02343e68097012a229c4b88a2713763d644d08385077a422c865905121ce436c83a82c5058e03ac25b83fd03ce041c05186bf269211ec3d480990355026e1c283bd0c0642da04ac007012e1f34069802b0c7e025404d82a3136a25d41c2860301d242da04dc1c503d902560038097005200ac31f809501361c2c4f092cb0742172431c82a506ba06ba1d0d2cb01aa034c35486710116023c1d882ff11fd026e003809701aa034c31f81ed0d5e026c1d086710d85026e06980d50d5e00ac151809b19510e8606980d50d5e2874511896914321a0c1e090ee83db035406983a0812b001c04b80d501a618fc0f68385012a0e8647782530ce21aaa04ac095013628621c2c08f011a433c5a7908e8137180c04d42538b921c3431c82a5156507b631f81c5a596278438580d501a600a4015835d035e0a947fb84430d5106be7c786f901a600b400d802b05820a8c3138ab326121bd433b84f908750316045808f11c5001e0038097812e03120d6c0d301a206ba062c0c5035906be3e683d4835b1f340f4416d8dce1a92062c0c700360e643b940978722025c1c489ba812f0e440b64007812e) (ReplayFast.packedGroup 6 0x4d409d80348e0b1c144e940a38cc6028a040c6fb010114660f085188ebb00bc3ae48b58e5e22d22e7c7170b9d06460c888268f5302443d4456785b6159a0bec17d255927b61a1947e8307060ca4249478a8e52724a2c71728e5250e0df9464928319d484d490783a2241a47fc713151d22f626a920483f707ec98548b18e5e1b84374806d0c72132c39892b1293201fa450c4dd28610cce33a83328aa31544764475d803a4fca11ac235270d188e1e693368c131c6c9d6460586b247aa206c403081a140a07ac0f50c11053e02c92d480234e547348011029d129602b8405094a10f22c0c0cb019a503479c810f0ebd12ae0fe8f0888bb12ac3ae846508ba43d2255d24b246e11ac87e4485827a04dc0c64421884e14c4a55439787d227b21b7ca6f0e49027604e8a148263151403940f78cea2ba204ec09d072e30ca04ec131190a03dc6358395190e4a4404e872f0e6237b4644409d872a321c04e88b115b60dbc38b8421090a317c4fc80f718d619ec0598ae923ee314a242c395190e02740988c851286251c26e896b0b3615ac604912f0d2a3f340cf83bb17e623fc1ab887d0fc60e9445089f8884327e41ca8c87090a22c456d8131190a0274644842118be13749f88bdd091215ac4b58943128e19ec0598331117a188a210c6ff01ee388a1b7c395190e04c46428c7d1fb621ec3ef8701013a22c456d8943128e30241c48bf306ae108464483930b020eec1b784aa8b031c4c098809d11622b6c3949161266e0c2c7d889f889570f341e783ef09561aa4a268ca508a202a42bcd40d021e076a255c7130b4225ac36c84cb0a56138426a92ed269d10861e18e26813b31142c080f718d604c464288b112822514504887d110622143ee87670f9616ac2d8857303ca283464489f90aee15e416d84ab18be1ae45ee80f108ee30cca0d8499093a1814210809c941b04c464287130db227e433f84ab0d69282609889f909561c9247fc70311fd22c60de889891430b0c775489384b64572266c72f15d104c64fc8675068630cc2668c53121204c49f78899259a2ba403f935102a6003a266c4cd0b030e5464344cd872e50d463a86511f8633da098c0f713f21bec48484cd02621604644439781ee31ac29d853d072e321a266c72f13fa27e2242c57319121bfc2668485112623d44fc489397361334242867520591336242865b099a198c64344cd986631f407b8c6b0a764ae496d42a1854213321cbc39714b5121664280f718d630cc3f08c87072a307c07b8c6b19120e441cc8e2514b614f442340f781ee321c1ca88a1112603dc50c8c8681ef121407b8a08912f3c9439040f781ee4a4444b44cd899a1aaa44bc4850ae6250c4a38a03077630241df8c1f112e08dc1fa83ab16d222c42c983309163163c24244ab990a22c432684aa890b16d42a18c53145231d42428c89141a16d42968a23190e3f24512887c945303dc6428485191216d42968a23190e3a0463e880916d2501460f83b90eb62b6a506c0f714462832512cc991d35288e2a485b494431a1c3828864941b4a4464348ff9cb630ca479c535260d04c60988adb07721cdc33d8b68912708dc50a477983fa4cf2242c5b5090a1de45f98fcd14291de62da88490cfe1c0c07b8c850a5a30cc94887ef1cb512ae4048c74890b152464340f7942a226407b875a82632b6c398890d1812068c62f40f7986603dc2968a1d190e14d40988c5281ef23cc24286c10c7e28746438a0d10fa211432f865b18ea30cc63e85c1112631142ed8415084612ac62984c50df61de407b4485943a321c2b9867f090a14b42c8863b1911121633f8a1d190e23cc2b98943128e16f44e0863f0b2222546444131928e250c47985bd138218fc37d8a1d190e16442c784d5191213fc6638c870ae621ec93892d907764af439b40f7943a321c47985731286251c24286c10d92270433f85bd0a5a30cc07b8c891d8604c43288c75086246ea242c8f31286251c2c384d51f36150c902848509fe16f40e8842b26f24abc47f812f0a4d287633193ba81ef162c2cb8d3701ee121250bc5c10c8a1842479ca170b2232243388c750ce631146198a19190e16f4296854311e6314a50cc5490b79285e33a8b9b0cea2da411b83b915b528367e48a098b2232224fccb69075630224f7c6790676409a4f5c12909ed27a621c843f00ae12ba4f2c9e51cde1a3473a49e58d061a1c73549db9ce639ec3408e7893af093c17380eb00863b524e9c5c70d1a184a0f1c1e503c6223a4e7c59d27e1219e34188671f9d219643286b4939b1a1c43449c1a9761b224ddc4fd12a126d626b85430b0e479c3ab840517b6148a4d9c5c92371092607e824893630ea45ad49ab94f22ad24d3c527021a27e24cecb5b07522dea4c7c05b09fa4ad40a2440986260a8a0bfc47b146a19a2039c4d51d0613fc02d843d0062102420284030a42149c101817f20320584039807f1015262e1d48b8c8c5b0d5c4394627853e18b43138985a5ca0d72444c3170e86081498b888892eb322c1d48d5892e30d1c07f496d827a13f49404889862e0814444496982d627a235ec6bd0e6d259ea26949f1a6d2586388859512b71a8436c48e3898a238a0dcc1b5037207fc2b4495180b63d3c21f493f805e00cc97a8b43087d247661384271851114e25e84529103220434a49158972)) (q (ReplayFast.packedGroup 6 0x4d547ca82c3058a09b44f68ba281370e9c67d401782fe10e474387cf0cd2005c34b8fe10e964ccc04d8db91b9e32c438181a30c7e517473741a388424e346e4409b8d2e026c7f085730d2e13440d18df108f61bf42ad863f104a51743dc8e9683471344213874d079a3f842b986970e96068c31f945d05aa0b5c23d85c30ab6484c41182c516e60d5c38187f285af51741d58bae8347004c3a683cf0d2e1d2c38882d713b232dc38184211bae258419c9146802f004c3348017139636e46e78dcd0b82190c38084211b9223fc4b38591047e1d6c2dd8b1b0a9637b454240178cd217f46e28dbf0c861c0400b809b875633cc5d24017802637042e1847b138627244e383e10cfe1a747499391148e1064214885910ba1f9c3f687bf1d7e1844309824f0136134c00b89670ff2032c1a6844b097a12742af81a3163220fc7b888892441026e66d809a8bfb134436a8df11bd6170c37e863f10c619fc2fe874b28ba32e45d8835712263e1a431c5c308f6026c9c8857310b23f3465c83570e121fca37ec5c309a2109c7e782d710861bf438a876306ae32e236ac6d50c7e190c6f388630cfe51745d6486388f6109c9c8885910320e4c223853915151b562688e8f084e379c2e08701040e10841ab8dd711ba32da334cdcb1b7a37942688de108f619a46ef86971fc21d2c4758573196a156c411887f13a218fca2e8ca88cd311ec2688de50b8e1c04334867f0e9623ac65a83570c5a1b5443e87b90cde0b145d5871f0c7e5172334c47b013619a42b988591f9a1fcc1ab8cb48f9f3a1c46b8e8702fe397473184d117b63f842b983a71ad611ec431855b0c7e20943e787b90cea3e1c5c84e979f0e2ec25edc427074e35bc6b58d6917b6190c9e5912b1d2711ec7554e5d9cba3a1a475c8eb1092374a743c17f1a0633f467f8d0b084e1344683847b1d26341434b8fe11d0e15cc22392c90ab53a4e3218e8f8e260b5a66dc7f30ae60d5c7e68cae903f11ec21384d119b618fc4f0852d088e206c40a87b9103e4e4499d855a82ff3a140bf4cdb884e11ec431933b1d5505fe0bf8cfb0752309a00cc357003105fe0bf8cfd1b7237046e18dbd1b8a11ec7478dbf0e220e9c6b0864d0b860eac1d68ba516323a4c33f8cda9d27004c6e18dbd1b8a19346dc8dc108f6272436c87290b4616849998331289a08cc0539257057e03fa66dc47b19b6370a747cdc320623eca16bc47b084e0b5a353c3a9186905fe3538e45087205fc3538e79075228cc2138711013a11ec16bc86305ae3aaa6f1c0130e223f7c4b08695062e3542353cd071a0633fc6848d0b08f6109c268864d1d563d4433f8e8682ff09543328e8f02fe109c91f417f9b9637846f28de31bbe134423d86810d4e171c622817f0a5a23ac29c85730346374c54493c716393a3e6838d0319fe3424682847b084e1a047554e8b874e35b267bd19d19ed3a1e42493e29d0b0e544384e7d8ae61d6a73dcd031a16324c6808703084139e61d48c2e975b0eac5d64e7587560e9c5c84e6b9cd633ea739ce5d1a0539be1d58ba69cd70e9c6af4e63874e358272ec3a71acd39161d48c2a9c87109c4344e399b8a4e046f24e358b1616d2719c58b0db138be2138d609c571c4c75b81151f6d21be43786b49c4f14b45124e25a4f62dea711d41d03b5386e21584fe9c2f00bca0e4e159cb6194c3f7492388c2480a009c013124538462b9807c9beb16ac35a82d78ae64dca020c04105ad37be38383c31d7505360a681f11ecd37b629c81231735376623091d6912f191c44b4d838cf22ba26b1c5871f6d225e3808681112d1fae05988e687d71fac1f54d478b8219042ed4d4184664eca67cc05b2645333e8879043249d32a61d58baa99330c3c5044c898d0a1ad2643c3d3293d259e4b3944d0e513216a0982fc98fb37bc72f8ffb1ce9243e046890e96ff0ea45bf4c759caa398470a40c3818601fa559c43f087619dc5594c63875235324b7c71b0a4e25bc37586f318c5020e0438083011244fa155c47b055531ae935850298c74cb49ec41eb9c9e399c7318e5f03d638da62fc7310dea314e27284e3006922d645a807e988b171c340809a8cd71c8443e8857112e0b743354c338e023c9a511d035075e288a60fc3ad07522b7a604c3b718ed00461b4821d00221f525f9d10f0d6643823dec08f0f792f6e3218701123d2ea629a8531175101a6034804d295d2f2693086b324452796396944f0d29276e4f289da9737109c83188ee971b1b9c378863496f30a044154b698c8a170479b4b4f898e1232581c3d128b12bee5818afb267e3132581ca5314ae14bc52a4afb8a7a14cc61448a7830a0912306c60d27364f5209ac4d5114e151c4a38135080613fa56dc65b0f9d2a760fb949e837f46f489c81bf22592a6600d9494951f0cfc8aa44818b261132163c08b05f504861638481166e048462c4a879ac619446c34a6f84f209fc01a4a67a5ca18a414f835c94b7296ca6081230242315a52dca9d146e04a452f4a3987820efe1df8be2946b4ebc6074a33a01a4dea518d173213e4662514c3770a4d289626e859b0afa1c4c5ed8524855b0ab4a0982fa94470edc5814a19849e275c1464a159f6e28362888bdb1d6d282637386df0dda1bcca1048cd919a0ea41db8afa93f3168478e41b9837215ba4e9c3a918c504ee37d87b0826b) (q (ReplayFast.packedGroup 6 0x8cc111941d1e061bd4961895b01c6272ca2c495b8e2616844ad4b1b8e5e1bec39b8b430dca135c26d8ba309521414060822f163607525d1ce2303b12d0e11b943703aa12a428181a90eb50bde39780170df61cdc17b867c8e8f3a7c280850509b6136421e874700ae388a17bc713002e2e8c09c887105ee135c476859b28ce11447e68b43169d0bde00b84d505ed2c6ea0681a90d290bde00b8ba310e20bdc19d8b1b00e52e96a06949f25d92c6e00b813710e22c6c0eb8b23a81a0fd258dc871071221c411182330a5a005c09b81390df621d418385a110e2088c1198017026e1cbc37d87cd07de038c311945905f60954136814f164629e499a85bf163639e2183c72f0a5627e4207854d142a00ac1ae42f7802e2e8c39788710df61cdc0458907014e0bdc1fa868f060e272a5d1c713002e2e8c00b89ad174a07640ed948b28392e963978871002e1bec056843d071252225d1d46708a2131c3e24b91879a258a105c20b16f708549824b5ba91210f23a3ccf9087902fe05f930d0e8d2d0e09e81370df61cbc53c8ab50a562a1443a80dd01be0804354874685ab0b546854b239a06342c9b18d069637183c20c4b1782a60bdc1604b0181a20b5e06e82d6869b07f494943398b2e0ce4a2589c686730d3419c4ad5a4aa259e47f896686730ce44e392788027004c63547bd80261ef2487c013121d25be009896e9583004c62f4a8b8026314a09ac0130269053e009814e93cb004c4f24a6f802629ba242c013090912ae00984aa9383004c4e04177802605da4b6c01312d924fe009893e8227004c089418d80260632542c01326ed2a0600992c492cf004c4b34a7580264fa2512c0131b4d2856009912e93b3004c56a49d18026458a198c0130661272e009944c9393004ca2949c7802634da450c0131141270e009940a9363004c9e4497980264eda4b1c0132761249e0098b429227004c53a430980260c220e1c013038523be0098ca6844b004c11248eb80263292125c01304950ce6009833881c7004c0714035802600d246bc01324d521fe7738fce90c7109c54047fd850e2c041db8c108d9735bc1d78c368033109c58b4017802e0e5400c80170d961cbc4b18e74802f1b2c2af801700321b5422586ca802f006400b87fd0b363f8443147fd8ffa006400b84dd0e26166ca338fe11f9a3eec9f890291f6e15fc0c481608ffb1b2c3fe83a7075a2c02431c713142a28923fec7fd1cea1b2a3fec01700321ff439786750e6e1b7436b859b28ce4fc48148e8d11011ff600c86cb002e1cbc3fe89fd1ce9217600987151aad1ff60098f930b161b5c6ab40199d0a006216bc01301be354200cc6cb00320b5a2d4c67b2549006636580190d4d10a6161831b1f61006600c885d0d96005c2d488710b3623ac7e683a908521ff43818be68ffb193438f855f089621f47738e9a8b53005c2c58f9310e23fac431858b0ff9006636584290026006421c801710fe235c4ee8e391bb623bc91d86c30e26166c228857f247a132c2d4912f0472474a477c3930aa5235e43f885d0d961a9c46b88eb8752226a46bc3a91086309a43fc6cb0d4e005c2c5801910ba1b2c1d6887f0eb62c8a43fc6110b16210c3ad8b169087193467b40198d96398c42e86cb10860e9c6af8d6f279600642108d6490871b2c745801710ba1b2c7c9858b074e0eb46af80191602109c6b58fcf10861e5c6f18d6926821d5a431c0130e222584897485d9cf21b2a42cc6cf11dd1b2e74286ca8fcf152471a46cb8fce1b2c5fd83b516f61b541db8aec8d97005c68187e710e2342c67e8cfb0d96162c7f087fd9f9a1fce3fe8e2a8d9734049f184210c86341434b84508843109c21086cb0d9a2b042ed47e79a16340c00b82d510e21f9c3f987ed1925207e4418fad07e91fce67e89790e5e1c0c5fd83b516f619ec1db873715da02cc3f98f2f1a011fce00986d70dba162c30f8feb225d1f9e4388d0b05aa33f400b8cfb0fce1fb62cd8fcc8fcf342c6818e7b1926162c38187cf0a5a01f471347cfa33a23623dfc53919ed1ee62ad8aec8e9b0e4c3614017802e1bf622585fd8bfa2dea14ec39314d1096e1d68b22802f005c14e8871002622e447f8967019a3bac05582d904b6250236ac72f24f61b5c19f86b78fd63ec412d866985b24574187872c8ac302cc5ec81d908ee1582308c52d1541112e1d589b0853b0a741ca844a8bfb0ed45fd455f8752403a2adc3b717f5112e14e86f7002e1cbc225927b1ce9112e37b872f08963392269c7a70f1e04b2225c3b11c490a7614e8cfd08530ea4614429d853a0d561aa841985ae342a1aac2d51cf20ea451942d59a061934684429d90e2005c16a829d05af0ea461b429d802e21c416a83a918560eb41d483ab002e1cbc268892716b62b3433d80b324f61b5c14e8da518590a76009829c85ab342c0098cff09a225e43978bfb076a0edc5bd8aed0cf602cc93d8da50dae340414ec2371fd2032c06f8597225d068e73c8d0282ff19ec059830081471d9ca5886b6803335b43268d6e802f005c1ca8e6b00320a7204dc6750145006600b8e730032235c40f83a71ad5006667f881f1a0d005e0bf80171b5a33ec6d5809b1abe006434b83ab19e62e8a00cc2d509a236bc6da8db10b82190c3808db3034619fc3a5801919590b561aa8c2683471fcc3b188591086) (ReplayFast.packedGroup 6 0x141431d8757150e33740be85228c772714360444d875e01a416a838f13a2193496b887b24e21bfc31f829f128a1c64003867f0d321cfc31d83bb0ae64ffc2268a8719ba148c37d84d5117a150c5328979150a1aec29245239ac219446be444d8d361a648f38757091a16e4291834b121d01a632682d50c7e1c6414f89f500d24e7c5c686370dde14142268515070e0eec4ea8577150e39fc5f3444d8e320a7c16a863f00d22e3431b850508b24e7c3778007089a05dc3634a778dfe15dc98049d194f6194453b406993ea0b541c792d710f649c437f863f053e251438e867f0e7e18ec80983bb0ae62a1c26e8cb70aa601a44e84cb789ba1a6431f829f128a4ffc38c80070a4a11340bb8377196d05f62a1817c99b722f42a18cb9887a2992282c5730a3651820bec29f0c7e18dc22c939f0db61bbc97889450e32001c292844d02ba05dc0c686bd0a0a04f40a7817d058132de26e914f0c5632d639a86c89967053c28149d189aa1bec34c863f053e2514003873104323664315848d15523a244e88e0903691af602e92f280d3001c4bc863f053e05b41ac86f10dda1bec38c8d99236a40a431980690d7a0b02658d06f18352fee5fd865118092f9e7ab856a93eb27d46c8464d9ae219446ce42d587122f9c32686510e3a35b41d382d4995f0ebc6b64cad90624ffa649cc9319530ebc653c3a7181532961d48d3c992733d41d48c2098d7161c8a74c5f876e31ea430c86115ae0ea457b4c5387523522616c6ef0c692c2e5768b0a98570ebc4694c279e26313a2c4c5890eb52f9e5f3879b18ed304635186a101c5302614f894497cf194c38e8e7905a92ebe09b8034974f0ebc1d38c04802704dc0094b73980a0eac5b24a6994d233ba58dd14916152bb61d983b7183529a61d48c1a90c30eb41db8c048f370ea46a2474d98122d023a3c7eb101e467c74845fd89be2a122ebc0ad0879157e2138f1e8ab7106403ec55b00fa2c6a291c6730d91096e20a81b18a86299203ec87104b601f4291855f0a5a175c29f85fd036204e469787470dd604ea0d8c53f036117f69668a688baf17f4680455f94664b5c43d92710abe175c1e185fd25a2391448486fc8bfb0ea461645d794664b5c43d92711a02341c2fe890919fe15dc7aa88f50cb634122afcc930abe24241d58b728abf32cc96b887b24e232c480983ab0cfe33cc5b9452380fa21c43a6825b10e201f42af8a330bae0e4c430857325ae21ec938879b0aa60f0c93a867f06ae3dac0a488610ae64b5c43d927110fa148c57683c325a20eac6798ba695db1c0c6eb85c30d1a18b46ea84cf0e2e14923cdc3c31ba64b442918dca8baf096c438807d0abe28cc3818aed0f360eec1c98d0125ae21ec93889d525a2175a576cd0119fa4b5c44287cb041208bc8e58ea30baf15cc2918cfe8abf01f4438825b002e32ec649855f07760eac5b99469041208bc9f592d7110a1f2c37f8cb3195e472c75185731962148e75b84dd0a462f722afc01719764fac65989d50ae615dc658829d9d6e13745ee83930a4501f6438825b046e0a7451985d7175e27542b9854300f90a76438825b0abe28cc14e823715da2ebe29685bc95db39f4430429d8bae33f4576853905392bb673e89d49467005c68683a91871175e1dd83492801148e2a98115089714a429184571d5d0d5605981d684b710643dc855f0896005c43886fd0bae0ea461c8c2f186a0f0c5198aed0a5a096c1aa8c2d02724dfa576c3c315d9175e37e88710abe112c00b8d091a1a0b542eb83bb175e14b41aa813914d214fc3368d0086ab1d1c0598354975f0eec66388850f96220c3b38d090676500468085ab0e761ad22ebccc710f649c43818eb51a0d157e64983a917cd112e20c801710e2112c2af83a9187230bc61a8be714660f0c2eb8aed933202722ebc52d04b6226a225c6fd10e2005c6818cfd1a12324c5fd8d0d05aa1c1c1db8353198e2bb443e887b089633fc2eb852d175e4f8a2ebc8570f9e3a6c67d841517b211dc68386832721112e41084d10ec613d42eb8415084e17742258cfa81471a0c0514baf8b0e01f22ddc2310b0e16ea225c11d0ac1096e7088a02817f096c6854017975e112c05f801717b71cbc07b4baf817e005c39780f70bf91ee62af87b8817f02fc2adc3ad0ab52eb68b0872c817f02fc58dc55f15d9267626a8a8492e30cbc19e80e28f53033418a861d8ee60b0226dc5a101c502fe4388395017d0d5674f850109b62e8a183c3f113c90bde07f89ca83630ea452940bf802e13543898bad002e21c418381d705ee2c6c09c8f83026e04f439786fb0b5223945d2859b28ce11440d8896b1f9a02fc34a8a15022a0f34295861d06aa25c43d4825713390c1e389801710e20bdc58d818b044608cc09b813d0e5e1bec2d488e5060e13fc2158baf0b422ec40d780170df61cbc01a80e313ca4b94a2c939697630f2c0d689ca975f3f340bd8524860f005c43882f7163609d42be872f0df608cc5d68137027213f418385a1095a4a5c587838914f12eb600b887105ee2c6c26a872f0df61cdc25480a90b524de40e7808b026e04e427f8713060e168c2d088eb13961cb418583f4860f1c4c7e68695060e0f3c43a4bab8b2e1a525a1cf8b01521d6c2ca859701c6272c19a940096371cbc37d87371f462c6c28184a909461c4c0ec81db28ce)))) (q (q (ReplayFast.packedGroup 6 0xebc51d4c19836210547e78c2a87670ecc8764b0998322c2252bca550a62295a60ad2b714ad1a263448c149a6f0d4c69b4d6f827a04dc5124d6b9d22270c4074d698b8e18b26b2cc4d0f9e30fa6b0cbe5075232426afd2c32041355e7108dfb16d237026a8cd231a861f3c68b4d3786ae2fe2697d15d0d8934ae3818d069a4b1c0c687c8d100f934363e78d0b91a2357a683c8d1002d341605d807e9a0735cc9ce8d6096af4e7451145a38e2e13542a18b5689b7168c26d4ce78752339a680c71d0735309e00b8dc69753309c1d78ba9185132be9b385c3123e2ebe13684150b89225e33c82811056042495d85cb027a2eba214cc330852225a207c9f9081d24fe7c98cae87031b9c1c044218a621082493c02b127d07b60f6892693f31c4c4fc475d80621d720f6c5cb03d92f6626c937492db1ccc0d244fb89f625b25ddc555295104c638781308caf03bc97f42538cae094a5bac03d16e924fe00f893e8f0703c43c1498d931a4f4a5d4c5c31f9e3e549ce88d1082a09b461d85c582fe4e645ec4417882e17142ed498da7ae2ea429d8bba89f326341d884f899ff19649844cf799121f8435c85b119eb079498e469b8162016c25941a586060c0419782d8828f069424680df028e1a6a549c423083e2a4a4bec97d16e1193606f864c8d2f1a5c3634a9f8a6a150454f4cf18846107c6874af78e3a2bda674c7311eca13745424ce58a761504a524ccd98aa0ea46924cb98e5216844e54cb796fe2d7e5af83ab17fd2dfe1da8b7e8ac310542b04caf8b16378a642c2051dad30c60d991e6961b27ec6958848925324a41db8b0c985b319c2988c4e97e33d0460e4b9587520ebc67847018e061c046664b1b815a23e2576caed16352dc664282c09663007c13c943c96431c0c5f843398e860ce258fc4d11efd190e70f8539155916162c28642950f46547664a8196e20eac1d48b5494871a6426e8fbb23e9274631b902913a114a610282010a5127462b486e5185926764588b7287bf033406580cf04660f7c54044418882159c9d18b588b1b08ac2c6498d972a0eac674464b8a722cc2282c0690e3a18fc282864b0ab6290c89886e91b051a7e2c3898c8a0b2a1c034871d0c7e290c325899d0ab630c414083b7163e141419d869f0c8e32ba34fca8713a1141633c850480ab015417e464b950e194c325899d18fe0ea434f499d933a290a282c7eb0a0a0c0a521ca430df92c7e58f864716412eae5c38b66950f2eac4048a8697572eac37e4cb188f61272543cbab150d328633d8ae891e323c46714c758b9232c25d5cbab1012290e3298a4317cd30be1d48ca09757290c32986511a8a290c32986511755290e521899d8cea18fc81645938b2626323e3c6fb1339025604a87c721f92fee5fb8bcd876a2dda521d4351485167626a85690ade18ec2ce8bcc96af3e6c16a8457134d2b26a2283de957f15cc9e34a2d8286447a1b0c36114592af655f83ab075a0ea455e4abf95922d5c1db8abe95930ee41da8ac896e32f8c1da8b7097570ea463b42ab824e0aaa5c2d41305812b766be85351acd2a365468a86959b1c74328855a950f01a403ec71d00f9290e32888b116ca0eac5fd48b187520ed45c246a3885e26c234fcd4d0c963422282c0ad287507b62168a4280d32a1c03488b10e5e1c540f6869f09aa1be4003863f0b9218149e7850483db2a1c0f6869f8d3e30c232ac38f0aa507b6034869f11621cbc37c871d000e18fc2e48655053e491c40493cf128a1a8c3508bab185e19dc9848ab307121234a2a80570d7a519c1a780fd071e032c4ea81db25da154c36181ed15ba194c566469f91621cbc03484ef18ea0e2434f4cb38b363eda604c5a10d292e362708a688d3f2e1c32591368acb0f4434f85648a0b14149848c09171914162178504996310c45214c7580d22024631c389088127562c885b8916327545438069116230c663a86471861275663186530c8e2a1c03488b113a9318e631864b150e0ea46844c63950e318c54388b100d12ef61da8bbc95172a2c2b44c7598fe192c61a4c078eae40a46354b6796ce0eac6034b87876a0ea45c34be797ce2dae5b583ab18152f9e1da914c91631c6c37c80070c7e172414f92471fee25144588459279e0e3c6178be70d5530be141827b00692f9e18593090d7a1ea25d5c0070c7e26bc8e0828300691b4e391887d102e1f6c3698362971b1be4003863f0be21ccc65945058b9210dc2824af78a7631d22c6c58d0b71120626a854309012a1ea1a806885d70bac03f4a7b840a1692534c71b2881015602a82fe915b151c45643d38e2a0f4c5d549f58c9630ba4eac3a91a0927461d78d68939f2e9c53449c5983a0ea467849c1a5864f3a39fc3b715ed190e5518531153501a60348ba7071229a212cc26905f901a603486510c860e2412c40b9803a02e238cc4d50a551a6e10c84c503491a6626e89ce8c9b3a54a478218834b135c0d2463b8df61cc426b86f485d70bac8f1452382fa00d2282c6fb11ae29d2226c3a717fd0e0637983810a550b5645e8cb882fb46dc2804069871201a465883a717f501a616a838f0c7e0a7c4a2800700d214b41d789d10a7e14e44fa8523117a299421e86730b6a27042de406985aa01a456d8675088101a616a838f0c7e0a7c4a28719075e193437f89d100d211345c6863708b2) (q (ReplayFast.packedGroup 6 0xd9c3b14095812a333a333d0cd21f2199c879486588c246aa42ed10921ae199c88b485997e6445a426c68310c9210612789d7051d1ff65e4925e8ecb395c1078b528ec72c146fb468981c24c0a338c30b0d51171e42081788b77418c6a342d185a237ca2dbc6410b822e6a2c9ce6115ee370a2bec59110b9158651289791015157e21b813d1d2913e638a8e3289eb211442b8fcf26524e42274c4d71b4e10142b744899dde063453a43058fd605fc1829420889b519c2be8489036600d21ffc0171871019e03383ff0ec910a61d4809c872f0c543964041808235841d383af17c50d8664b8c9b193a108464a428797d62fb42108be8838714c42d840418082409206dc85909e9010622080db00820a1c1b0870303861414390887b24e2086c22640db838601042828d01050e22b41b0842901b61c0c1d783a717fe302c6018531072d10a638185050e4221f41d7887b24e2205c214823104363b6c08e84e918b24c8462a44e989d24c8461c855f18c913a6630855f186910a6381872110fa0ebc41088170e3a13a42148c5b09a2226c4988447023a1582214c703075e13e4214853118d113e633d8c6d1e923182274c71d18aa226c6d6444d875e2644990897e86c350d41b043b3811e022c1804361850e1fdc14383611a4a2e621b0cd01259a13e4143c041038614144068703139e1c8443e8857108a13b20e1c441050e34040208361038614141d9854b04361c0c226872087670d846d885051a0201040e18361076622b440484e8876722b46c08429101235fa1b0cd010a0a0ecc3818b0b1e3e10541b084f78a8e2992226cc930ec61a4a1d9cd0100821414381844d076513b62e18f1f175e3e52274c7030e4221ec33d84f7085236247a48d92889b1c0c390887d10ae34dc4e785c31e3e32bc274887287671c8443e8845259a21fc6be41c388822a3c0e142878d12228c5fc41c3850e1414680804103861c0c585836189da23443fe42878a0a340402081c30ce6151c26a84ff082a0ecc1b0828711c616d21b0c70306c10ece26a84ff082a1c0c4da836196122c2c3fe853b123d070e38192cd06c2070c339872110fa0ecc6c88d871e9235f21d9c8570e3a4f2c65743618a962aaa0e1c699071a25ac0e187eb04da1c0c390887d108a3e544e740db8a9616ea020c3610fee3404020836101b608c4a2b854b0e0614148cb91d90ec61c8206dc3610fee01041b08d010a961c0c282823128ae16dc2b983b30e4221ec93880db232d0ecea1a92cd0e062e4c2268b9886c30d842c983b30cf21be495287030a0a1c8443d92710d264c846494593951e0eca2afc53512610ece2828d0100820d84381872110fa164c1d9854b154219c41d787030e4221ec938855f18964c84623455f8e061c8443d927110fa2114227855f264231da2c9c845259a30621d9c3610a0a010468083b30b2613b451187030e4221f4422844f18550e3633a808f01160e322c9c7030e4221ec938887d10ae21142a58231154216dc2b980db1752157c7038fd11b6d157e381872110fa21142279356876719d41b085050082340496681b10b8e3b74143438d871a0bfa1b0c36107660104381850509da288c2af8b0b0ffa14d438f88830ece2a3c58892fb1c2a44ac4bf455f89da1c0c282855e86c301041d987031a0214141b094350e42152c1188f5d10fa205c42b8593109a1d8c6bc8d851b1e23cc6b8484d9b0235b46bb88f31b191d8e43d9271157e4c4a27bc4f71b01164e3ab858709ba164c8148ee489ef30846c684f71b41164e3ab8c93268227121b0c3b30e060d846ba8d0b1ae50d860208d010766152c3818505087211346be8c1b15ba359c20e924106c20adc8f9444d9e3e107c71743b3808206c420a8d01259a141494c8b0b0cf210bc4da8491050f2ba42c9884d00fd010622680410ec60ecc29d82868ec711340208b090a761ff2344c3a911a911360208d01259a113438e94068ce30e9c1d78bfe889b010468092cd1af50106220844d00821c0c3388505075e0ecc1cb8a8f132119c62268b568b8f151c3818eb1082a0ebc78f88d289ef171c268918e889b113402083af0e061414654444d889a34049668670889b01041d78d01259a49bc43e8857108a1c0c28284f7089a1c0c3e78ba6889b113462044f7a59a2ea20e4c2e91e45010622087030a0a1c7c44287cb11061d9c43e88170fba1a2416d8d031a02058c51187fd16120724276841d008213da0e4ca230ffa19e468085470ec620241408a8f12525024435925308f63632020c5ab0b6212840e480408ec719e4a4d457fa8ce40a42bf46898e06141438f887b1a0634043448d371b6233ac26887630b8e20244e24ceb99d6305a6d8c6791b5f1be4987404183ca0102686ca2516f11a2696686889a0711043818d010a0a36bc6818b0b09da1f3c5114d0382c61c0c38f88850f9621f440b87dd108a06f416d8d031a1a36446b38d750b6216ac20e84a103ca010450d4daf9a024b345abc7030a0a2d5a373c6e722ba32643964dad872e3132634c809072e31a2338c2810ce2197c58d943a99530e9c654839718051136381807d11a211321cbc3971e4536ae06380d3069d176e2e185db242e1d8a5abc71f10fa21143fe8b5715d9340e6818d7c93330f0c4cc4da789ae4fd410c4da58b621ad42d586b903ca52049a143b18762) (ReplayFast.packedGroup 6 0x2e1e3778d6f0a052a9e29d8aa696cf13542178a6916752a9e2a08aa6967710dc21785609627007409e8ba292330fcc0eb81db026e4bb23aed40d017302e47eb4623983202722f2c2371f79093654393310499164e5e4809c8abf0fbc03f8d82852f051c74a428b851600d437984570a5509ae14b826a85d31354741817d05d10dae7cd88bd09aa150c174c8c514d204fa126c5e517cd087e1c4800a82034b3460a404b86d64bea005c0410df250d4005804b0cf21cdc952940918b5002e0058db11501012e540800b8096141437c870317da002c33c80410202087ca1a92a50e4221f43ee880913de26e40e082c30126042420a824d05d230cc2508c4307523452174c09d09420ea468b424d8e061c8443d9271049a0ba41d48c8d15d63e62174cd4d1a6634f46ad868d2025093604e83a91aa5087e0808041001619e45f687030a0a20244f792e713720b0c049875d0c461c8443e8857043e093441585bf0abe30cc8b7866f05d211ec71f455f813a384c1d48e411a461344698424d9012141420a887d102e1f742af824c843f141438189ef0cf21d74311872110fa20242c9821f07522f7c04e475d85b24bd495d455f98661284174c8830ece4bec705424d9c26128459d8dfa843f356c6998a771a7904066d8800b97da1c0c02581bd0a0a01041f0824d286a2f9c390887d110622143ee87670f9617942fd8cff082a1bf400583a9076a2e0c5f58b7d178e14ec5e1400b8dfa14142f28cff082a19642ea809d10262f540808c890a761f8435c84a10b6247ec00581e5043d09365f6804b00821f341f08703037a14142ea87310eba2464174855f17ce1c8443e88830fba1d9c2f2865919fe105421786fd006a093408083a9076a2e0c5be853b0bda128441f91fa82032f5425086b9020247ea174c73112321c0c28282e919fe2f9c39088830ece17962f283a9076a2e1ca598b888bcb0274a598b6685d314145f6804b00821cc448c875d07c21be497a835d05d24c3c2f28b1285d31054381872110fa220c3ee87a50ece2a1c5f386fd165e0ea41da93e305d251da351c4eb0d452fb60258bed0a5a4b1c0204beda86a1be45f68679254a30ac02094090e6e316e03f8873067602ea615cdb117db012c020823713aa2fb260cc3b517d5302e1d58c0097f308dc8a94bed8096010411b85050e061c7c4418767286a2f9c5f683a9076a2fce54392fb17112fb604e9411150d04264158d6f02112f0e6fa911d0e222f0a5e3d2fb223a2f1a5c0c3a917012fae1d48b8897bf31546308c0b18fe13446b44bd596ba0eac5fe4bc998aa504462c481390262d8a571c3b707522b8a033c4bd00cd03ee07d8302974f1c4c5d348a38456228a0a3c8c5028d012e4468abd0cf226e4025833b101227bc30382c10cbe0cec40486790df21cdc98792a5281201b468243b987722b3a174c4a10d7211d41748039105a0edc8d08b2fa5f602721dcc3b928f526f61db8b2e81af035c4de4a9f831214aa480c4bf1202033416c4a91953e371c29c8a908c5714d422346158e5e1854315864c960f214c5834bb593f202525d7c4af11de16f23b0c715070e144434a42cb8ec24f9416547b18e5e1ec25d4ce051c6e11ec72f4b0784be2c1a521c71328ce166c5214ba78e5e09a433446a5879a5162325c6a50a7e192a3b5c70306ae1daa5c9c5051aa12d5e1e781b485ef0bdc1fa4b3b888e37fa58ec86f0b612b6e33a8ada962b015c0d24b1389ba40823c3c78705812c467ab93bf03ad193604a801683731934a4581b89483290471c454f8a9e399a0cec4db0339290e8148a4296170e5c1604b0989c2357a582d12722b6447a49dd01512750e5e1518409072d2c064cb88530ba5044e1ea8bac821b00d4089810d0a492be68ef920f222a46cc178923495ef0e9c6a54add906201fa3c9c7930e3d12c6016843f096111367ba844c9593152c5504ac196d201f2541c7030f9d29f6329807c841b083453e8217167529f653e820d162528de84c8dd923a524166f88db508f6373a471c90501c5234608a81d48423084451b486391c6234483540199632006458e47c59506218c544478780a245c43b945df8bbe1782326cedd0f0e19343e24abb88da489a558cab10d0e2aea55fc0e12009278e4f18af916292aae06680cf0d592996185834e8123008401980911582291a4f1ce2d13c638a225fc4bf05f929065208a651c39177e2ef8c7c94cb10742118e049483107c2118dfc841b083c1068d9684232a941088a7c946334fc1d68b3a944703344eb448b8d32122c45049d7a8420bea148d265241a495c148924e8b1f163c3ad487f90fe234a4e2c41f08462ed216ac5430362100c16a49b5979e193c5ef41818a56060429049918e2e063431e497f8e5e500423e8873263124a60ef81e107062f541e2487f90fe10fa491c50d20523662471ca3102e205ac8ab48d391c6234c237846921e9247e91390e908c248a22fec36924190a2e14585fd00690ff61fe917e909b1c1c42648e391a648fc235910e91ab29045df853714951dfea0b809484ef0814580410180860b9c080877f04ed234e91d910b08da497a468d09f2105122e24580e290cb469c432907c86cf241c17d42d186ce0b42456c05b087d228e11f89c68ec71d8c85f487f880605ba121c0cd01ba090a439c31715911d8e491920686cf))) (q (ReplayFast.packedGroup 6 0xee405b88ba877300641dc853b10d90ee605b88b28033141400c88e30032078e57083ad181d006605b83b907520edc45b801915de0edc1da83a91f9222143e5887b24e2220c3b3887d0fba1bfc1f088cd19be1cf42d886b911be078c98e4019816e0ee41db88b7076a3f2443d927100320d242ed8ac30cea24244888b26877319541dc8fc911061d9c464887c87733f2443d9271003202dc1a485db077230fc33a85a28bb73f2444287cb11061e9443e87dd108a02dc0a583891166172e21d807c8b4724244c64019872600622a5cc7118b210846254019871214142a580b7076e22dc38e864b02961c9443e88170b4624b45998b291436107400c45a38e3a02dc1db864b0e4a21f445b85a3137a036c59b45a382960edc39288850f96220c3d2887d0fba21142d18b2508762c622d1c72510fa0dbc7e180188a97141444f80b702961c8444287cb0a96319c6168a5915ae083c2d8411f823e4e922b0ca9515361074544435f95261f120a3c7571d5e283205bc38906be02dc0a581470e7e29f463b435f828e052c566414786be15441af81470296168a1afc39306bd152e2e588a90f9e19521afc14b10c20d7c1d483b715c6176c4558a8315dd0d7e32a875d0f7e22a21a6ca6118b21efc625425b876a0d320a3c54b0726052c2b0874d028e21ac390887d10ae1eac1db825b167e2cf459493151671096e1db886b0e4221f4422887b0a5a096c1af8f9484b72d1c12d805e8f571d3404e8561016e21ac39088830ece3f9c3d5486b9fce33623a6c54b0726172c2edc8ab0a7223022e5c75d0a7222a22b0c0b7029623c4390887d0b961d322a5c0b70296152c380871f11061d9c3a68561076e2cf4a598b3e8ac31c7c441876718e652cc04e454b816e052c2b0872510fa172c7f3872511061d9c43e884511460edc2a5807c86bf0d7c2ed454b8a9621ac9ce8b2a8a972d342a58b4691471c94441876710fa211404e92fb15c91eae3d58bde8b9721142e583b716922b0459645cb98fe2b04623456182962184392887d102e15841db83a91156172c57745619152205c2e5865486730d1c19a87cd01c502de2828349016e196c55e867512820e4c0a98b70816f052c55e88b913da250405b8cf311460ce42dc40b799e6158429685bd062208ac11f87bd11de02dc265801d13911586679867f19b21c7c2b083bb1689158643e884524ee15844718ace968b19d41a49469047e2cc6598915c93930c7490f48138d3a1d0c0d689c90b710bb62ea82ec8dcf2e0c409448b805a122a133c2670dcd2c5e0188b8c96231bec94644d989b2386a57fc73125624d1c03f872f0992374453d44fb826e13ea17cc2f9162d1ea618587a88ef312545dd42ad8e2632ca153c2a7055916062c0877895bb211457283b515b92b966258c8316d20ffa56ecbd717662da45dc4acf9906312c5b48c38955f3f3c4bb8e6c8af315e40eb4a8b8e264da2534d1250db1299635a8e5890571ad46a246859056311a2f6c7250bda220c44287670f96369435a85ab0b621a140f28b7a91c70edc1d48afe8b133e2c2c488e2852f0ea468941b98752347a0a3c4d7028e06e414b40db908a036a460c3b711811cfe1d4873e945732ac0eb49af99e619fca2f444fa73a113c614498d987a244689490129193211404e939d25f630d2415cc6d084231523d5d2fb11991d7651583ad149d195656783ad17f9187697d8d428c130fb417d43db876a0f6a2e5c427268a1f3a21dcb690875158662f8b448a971a1c35a443b8a7616ac20f939d0aee12647a38470880f10843e7870319950f6e5e58bb908422f0206dc42701b50d365268b7717722f0429c8a8285db109c20f8c2684d714ec2d5424d8e3a226c1da898c84631d742f2421f94f23fb20a5c00b10122f22063d0410b921be44d78659053e33fc923838f0e6610dc9e78b3b018e299430e410993862a2a005c1090e5e2f246c18bc3179219e40a5800b0e3a087c41586ef0b960ecc203865514d1087e5e18bc90cf204240a5800b0df21c7497a83b3034a02b432a843b08061cbc38a8aaf25ea0ddc4b741099786087c0059435046201b412686791b0636c41d9834d28121ba4376807f021213f435180bb27b62c44176826a849b0f6c005821f029608c4a1a806d049a14b48e688c909aa1c6c2178b6727fa01fc05d93dd15c90936a1a850504990f6e10f8bc3046204e4220834d8cf2360c6d8940900fe4f6c1a683da8463087c38e814b178650d4005850504621b0c2a9872510fa220c40b8767088219e46d8928b19261a4c2a584150bee101c37785cb14d1152e35a89e30d0e1a0c2238e3a89031c74a154231871e002a0a5c14b0e5e13bc5e4414b80162f0c118821f029619e41d98109085e10dc26a871b0902150c9fe8a690a95052e0058bc3286a08c4966821f0e3606c42408f9b117a150c603842f1dba04dc2a5802b018e034c3d583db0ee60d3c0a5807f06ee202c2f1837d0581152e2178add0ac1101e33c8bea8463002c5e1821f088208c441586e909dd08c633c8db128124bd495a823128322e8c056843b080e100c3048add09dd08c633c86f90462056c2a58f5f12224a240d280ad12dd2fae41585cd144a02b40d24bdfa966320a5e4c21f088124061d38c1290ab014c480436b90aa0daa5e3c3b715dd283638d8d63141a31aa5e1c21f1119) (q (ReplayFast.packedGroup 6 0x2742e18f951f9e0a1c5f48703082a012413684cd05b60b9437d887b0fbe21f45fe83570c5a133c1fd850305da0fd41dd876b06da042c3a742ed920e2e9c17d428780021c9443e8845013a1ce42ea939d07fd096e16280010e4a21ec44287cb001a028c96684cd04b62dac17287df11061d9c1f082870e060bb41ab87a1066a2d8c51d85ab0d721ad42d8814d898205345bd433580020b14392825b11061d9c44287cb16d60eac176cc030e2637d2143cb5507562f8a12dc0011fce003600087390baa028c162872510fa220c3b3800d03520a1c3818d650d0a0f8444287cb05b6096c61d8fc707fd096e3ee919d0b56337c35c86b50b6224ac2608cf4835308dc4ea400d97aa1c9443e919d16bd00060d48001001a377405185d500fa4b34553400d800200341768c4a84171c9444287cb11061d9c67b400d858a06a412d8001001a028c10583350e4a22143e588830ece21f43ee82db07c20d1c2d585b10d72337c35a83a90982079407889a326090d1e16281a904b6000400680a31022082a19ac3a91ab5082e39288850f96220c3b382db07c225544a98c71191a4b342d585b10d721ad453084c10415003616281a90002096c16d83e10a960034176c3a91a39003639288850f96220c3b380a3037a101c71689f113e6386465f85ab0b621ae435a8da506a613040a6931c8003175419a82ed04b6003405181bd07c20b6c663887d0fba220c3b388850f960cd41a3887b24e21bfc39e80010fbe21142ea807d082e192c35a8f23064a0d4c1d487a112f6114a192c3a91929003666388830ece2cbc1a340018b5616c435c8cdf25f615dc2bd80f1064a4c143e98001001a2014416848309390d1e1628347188e0ea468c4347998e21f419a88850f96220c3d287dd108a17542e54335858a06a419a8ca500963dba19ac1a9058a331c4418767165e31b2176c53b00f90b5e44287cb11061d9c43e87dd19be369212dca870352175403e8cc7110a1f2c44187a510fa1f7442286e70876096c1da947684b7331c44287cb11061e9443e87dd108a1a7c1d58b5c835306a405182318a864b1a0d4c0a303520ceca0083930461028634780a103a908c62ea807d0776028c3ad857314062a441a6872510fa3f0c1d48d2883530b142ea867d014606a4574949b0eb64ccc03f820525f208c20d4c0a31f161d6c2b9825b068e0cd42f282d70352162405c425b81460e4ca008ad104b50b5e0ff82d68173179405c92ec84b7096c1a642c58baa0b141ed8bdb002e0ee4176852d0e2601ca176ca810e061c7c43e884505da0ed439f939d28ed0bb604e939d17a90b16162867507b62b6c05184ab0f9a0e4c38e85d5002e1b0c1b087030e3e21f442282ed089e3e541368a0b12cd113e38e86c30e3e21f440b88451aae108c3e7895d152d0d862ea836107520a1a162c5d50e3a028c1ed84ab0f9a0e4c39c80170d86154c3a6930d058a196c54087030e3e21f442282ed076a27147e7873e85db211404e844f1f8630ea162c5d50872490490d89c505da33c421182c51bf51d361a48ad48957028c25583da8e7f2f4c5b48bb689570d24a00881310910f6e1ed83490956242433a80f727de01fc34493db01761eac35744ab950e1754255834900fa1cfc5408f990cfe451c7cc83a9013a0eac899473f998e22143e588830f4a21f43ee88450d3e0ed45c4939d16f91a7e601843b17f912ae051839306920f6ca0084ab01ee2c6c05d92f90d121dcc9fd86518cb60caa255c3db01460d24a008f8b07be17940fe869f04610f6e25580a307261c742a985d508720f6c58d838d0cea0d0c03e83df0d921dcc32d8cf308ba0adc26580bd13d912ae1ed80a3068650041c985d5071a0f7c34484ab0b0f0adc47a44ab8686500411b89ed280612ac9ad43db87260d242c383db0baa01f438e86c3198e2a0443e873f1f3219fc8a386508e7f1bfc2ea8b9319e23c7a328c8451f862eac3468d568b0f028c1c983491f16500439f83df0d1217940fe823101c60c5c18986510cb6161c4e8465199b2194239fc0a3069250041dd8e7d14050f6e1ed854a8ca3175456e8a9111b1168e665853b19751466601853117fd028e44680a3016f19442ea807c8147168c05b86fb01462af433d92a503c7238c0f144738cfe13d205bc0b71132028c2ea8ae3115634ac47140b79132175405b88a90e06341c0f180a391322af466388830b4619ec05188cd0cf60d0c4d744538a76331c43d92710dfe1cf444287cb11061e943f085b10af61cec07887d70f163d9c3d787f90a32114c239466b998e220c3b392fb17151956663887d108a0ed404e85c31f2a2dac37f86830cd502de57180b68b4717542d145e1884618aa2d1c6550bc2168a32ac6550bc3141439f83b70e9a1cfc1d6801904da1f14390887d108a178420f83fe8f8b1c0c5f147ab8cb623d239fc505003209b43d58ae30e061cfa3d5c505158e1c0c00c826d0e7f1cfc390474d803209b4663873f90fa21142f0841f00f91a5e42a81a480330064446464b998e220c3b391f88033052c00c88608bb7339400b40b797c60eb45634019872602dc00c88b30a7e23043ae40198a0a00640a580170e4a226443e85c3108a3cdc32a85a387522f1a1dcc3490cb61a5a00cc0190296218200cc0190b4614ec0a583b9071601f21dcc0190b4614fc46083b88b47) (ReplayFast.packedGroup 6 0x14ac26285a483db139c01a828503d9105e33c85cd04fa17da203c577259e24c21ffc1f304910fee53782fa87db1fac0a5436d86da287c60640e981d2498a1efc5ab1d72328a1edc5e3170d04a65df812915890f362e1868309750ee605580fe86db0e9c1d48c2286c31b0c2a98a41087248ea1a6c8c517b10d1e7f68490866b04f467c8502864b108c61d43078a6e257217bcc8b0c823202176cc1f181a0edc57e42c7858e2db41d58c0c858f0ed44c542c590de16aa14bc269097d0406080853f256509e6575809c849b1bb436f927a846302b4589420b803612c20ced4430c3e038a047c08f058d04ee21f88ad26c104e60008040821702cc76d81d7021e506474840b7972a2fc2009c27904fe004c53740af8a623cf45038518800302dc00040a98e2613540ce400d8b3e5142000c0a30002003437d80a9100602cc33d810b015e08dc39b824d0046082a085c0b30b0e2502057c001001a1bec05485a9058a21f40578415108a3f3c0518001001a1bec054867b0166042c0ec819f121a1cda085c11d0cf602cc04e8f210bb902be05180011d2202a600680a3000204e4054867302764a1405783ef07e601fc51792bc815f140c0e893708153028c09c823701520b1443e8845015e10547e78622815f00344d681390146074400084b3001a028c00080a90272135427f818b02f607440e5813d026e1f3437d873302161c5c2428297150a02bc53c823108b214347a184ac8463175403e901d0e3219fc2b98865123e1d8c44a836917f5042e051813900021c7400685d500fa135433282311d5e042a118c18b012904e600680a3046204e2105c73704160bb415e897e85db1cdc105832a855b0454292420ba5ba1dca09cc0a9001a0004051813904164b341268f8307be04ec3b98650841702a4162820b052f0eec543865524ee188c341948c8273028c0068001259a09347c180a9052e105409c867307be04eca4d877300460cac15e8801282904e609c927f05890a5e05480a3001a0004966824d1f060a5c1ef813b0ee60d248f183f4852f003426a80a3000213fc2ea807d259a093405486fb0e3a1994156868925ee0a5c3b9832b012a153453c845a855b02a466c800d239a082c38f42978dc61bc4374868925ee1dcc3f88094849b04f49b0420b8c462a1c32a948d0d06207a09cc9771f9e2abc32a8bd2815f261437a40a98002028c054823716861d6c8a985971fad02a6051800d0df600043e687b10e5e1c742ea80a9045e08cc057871309aa1ca434a8e0911ca136c35286650f51042e25681d10a0502be05180a9046608bc111800d0df61f342ea83cd13961c4c26d89f905da1c62054c001001a1bec3d880a907ea1c4c394949f0616458435083388153028c0068001099a1c742ea83cd079e02bc14b807d0216256c6728bb111d61c94054887d03b6215c09b8ba528ce114423b867f2722188a085c4d5099a0f3c05783cd0df61ec415686650272042ca06813703b504e60eb88eb0952054c5da410b89524782057c139234a075425494270a0500360518001049a003433d88291ee61adc183810a801b003405180af045e082c104824d05ee1c4c34a8573064a1c0c5404325a0061b9a17bc3ef015d0bb60b0811705ed0a1e2cf86a11fbd02be05783ed050d0a5e43b88d0850f093405783cf014600041c982970e6a0a1c05484a717620bb405185d5064a4d3c7fa82f6864b1754a068f0305ef256c58442ed815206b41e688a0850f0e4c0d683cf03b6075c087948328324bb414382f6852f003438e86c30146000412680af035a20a400680a10e5e1cdc14b80a90e4a21f4176867f09ea188a176ccb90db10a5e1f081bd0e3a076c0eb810f2906051401b85530d7e3ab479689691ed902be126800d014600042ea83f5057a0e4c15d8297015e1c7403e855310fd0a5e1fa839303b6075c0879419293e0ce49768287890e12b2126c0a3000200341268287045e19ec05989b904da0b1414b887c858b331c39287210e06168a14bc8451f2a02742ee83a9141e348a143c0a300020934085c0b30cf6042a12dd41909650936126800d014608bc311820b04b62a1c5f386550cd62664540425b801a028c117820b000219cc0068623050e336438f887d08e646b2126c25b0c462f9c12683bb25a62a1a126c00d049a096c5f386230e4a207c3418a8684b70004006825b050f19cc38e83930cb609342a9903d20761cda12dc0010ce60d241fa868927f644d2105c71d09260ed452b85390a7e31320a6cc0b16c10036000800d01461d6c2c585950b2e0ce4a008bb101523f5a006c0a300020034059867b046e042e1c98f1713710036006810b076a0ea45c4866b171d042e05185d5001a08dc44f809d1a1e164a006c0a3000208dc2dc8673069244d444494008003000400680a3072614b496385d50bb500360068001058a028c08581a907c20c9414b83a906a61c9443d87df0e061e841da85d51a3225ec68b820b002d042e0068001058a028c392887d11061d9c43d87df029a0ed444287cb0fba0f840de825b0e060d4c3d082ed02160ea4143410b8b561ae435a85b119be042a143c87d108a17541438d3a85db21141d485d51aa60a1e9ce801684b70ed405181bd185e0ea44ac8957193617b464f414d8352028a085c14d1b490036000872510fa2114006825b0676))))) (q (q (q (ReplayFast.packedGroup 6 0x31e234fc01704aa0b44036866524c9167e2cf862394e61a7c3118a6c8d4b23fc643856501c51a8e03487208d3f29cc08083b5084a23041f68a3c8d1f0ea4536468582020ea453843c387864b8a18ac731062919f608c835c8ce7079ca4846218bc6322a261c40b09863e7c310428b8e2e0a2a335ca9f0aa5177e2ea85de8c6318c4533465f82661d1a063c809018d04267be81088cab473436142078b82109c103465180d2331a309c65f11e916361d484a28b17163479f8c6f0c2600042c58c668c270e2479f458d872a3cfa2c5c24d0dcd160617d858103ad15be37c89a889cb141459785e28947139469f84a309af300c1db8af509ae33b41f686e689f31cac8c244a39806128c2728d3f1a720e2427c456d824e2e6a27ccc030002128a272c39519da135e1d78c02860309a418044a3875e33b2112c6870c8e48520a3c4d70ade128c274409f828e162c04f82250c260102112c7e7028e027c6f44147927e051a0dac1b5290e2cf20dac6450c922d020a3d1531f2606d438a84e5044a051a272c1b509f2131c3ab44e380d20db2143ca4b16da049c5df41b593f607dc04f8849062e0f5204fc09f22a608dc55e409f8b163f3404f82870fe5027e5fc81b5013e16a20dac58b09c613942b4848d006216340da44e58dca13945ab869489c7162ca3e856d14d2138c93e8b4e893b1274706464b913a052a320c1530316075a316d48919ad165e33081408203167c2cb8a5d14be188c0808a588c3f173404e45978b2e187c52c45978b2e2a3c51d461f8c46187c52f46238c46000421246238712109230fca4f074e0e54528459f872a1092080c75d14a6040444187670b3d04063299269023e04047f38cc714c1167e32986f9013a4bec53089a90b3d184e7e6888c824b049452a45f980b204fa2fbc6f9136517ce2888bc48a47136429144098cf6102211fc23f04561a944b080e28bdb296c51645e982a612ca2f2d2312452119c874437182660dc22f1c5e30bca052c1408b6a8bc723342f2813316d517761c481388a7f23342f191d90a7e31dc2ee83708bc714fc63b83ed17cd14fe2f4800100d2178c63685dd188e4b3452e853f0e4a21f44418885108a1f743d287cb186a09ac21d85731f9a32322f4c5e318da30849668a5d0a7e403439288850f96383a2f1c5e30bcb31dc2f28389192517960008c928bc717740a5894b119a178c8ec827d0362150c2f486a28bc70fb45b545dd919a178c2ee8c8c8bc71bec397927b16d517762828cc710fa215c42286ff013a177463b84ed16d517760998be68bb7058408b8b088b9b1a0c92e45cb80a6043c0e7813e8b4719cc362459f9476165e1d58a4e837306e46264225844a162c71983170d29125e65c8878861749148a5849724b501ae066830b00d5164e1da88d4895f1e743c187d0890f15547c240d785ce035a21ac05303a24aba218c495003110b67878f0d0e6d1026059883c86e30a040a54295852a0e5a1abc7eb11263ec2126c24d09dd0a161268e3c84b704cc446424d8cf21bac39786e10dd21bb43988809151e0a04898806d01ce088403f8801045b0af41814221857a02ea0f6c929078d04ce33c86f9016604cc93d927d049a20a437480230502039a099c67904b608841168133050202cc0ec84af02fe1fac48984871c2e0692099c25b0cf23a442168f9702660a143f582bd03d90c9e14081a484b7096c0198031004235aa12dc28104b600bc05986f912da0c9a12dc0b30cf212bc4858357090e3a44218929b04b6385c0ec43578cf21be49878758862b2b6497742f78e0e15dc9d342b99a9e0ea4640419d91de2502073c6f90bee1ccc37a409f8b1619ec36e86d70ad638cc34a81fd062e067405588c722a603f417f40398072039c48a8777013d099627e941884c7124c1ea400b84c6002c34942638a0a1bfc00582890e42220c3da859317e1002e15482a505620a241c98395071209940008b2104c614140058371086a4b9c04e811f191a31fc3c9870484cb0e5413282c68547007ca4b4265872a32041c48bf50e12181c15482a5051227b44f782b91916098c624809d0b820bdc3408613109e21145b48c3684c70e24303839507260aa415782a505620a246398c7914b22fbc59084090b2e31dc390887b0fbe0d5c0a482a3005e0a5413182650b3e0c545b28c7b05f61c4c588934d175a0fbc431459f85b616222cbc3890c0e0a944f6858980022672204c3890002162218ad47118090a8e0008c7305120a8c20483150e5231ec66388830f6a164e382809c886b181c0a589ef001617e421a811f124e0a8c20487a9157a50042a987fc86e3052c00585f90cee249c2f986e3072d0d5e1b88357180916264fa8c728a971c740348001073514668ee91d708ce426227acce10002334205cc0b9157904a60948b6c89bf04f446b44db8a0a49da080c71d0202226a267c6a71a11094e2868252898b3cac6f543ed86760a041f642c985923ec225fc5052655091ea128246897725841e98b0301c50a16142827d006912ce0ed81d7021e520a258c05d162905de32d829f285e100c0bb8cad0d7a29d2255c5050e41129e06680cb07a9124e0fb81f9118512469e08aab14021ab2241d231157643a21ffc1db07fe0762239d16d2132059c8c9400b8016114e21885f8889f006417641eb975207aa209c4df0826) (q (ReplayFast.packedGroup 6 0x17c01c81b100360d6c1ac86f10e3601647c1813d13b200d432a80c10566031c06680dd05361dcc4a28377071205645ed808b1f6e14342a7408b8cea1c6c976841306aa1114271808a82b3006c02c807b027a0d641ad8f83006a030415980c7019a1dcc02f829b07120dcc4a280dd04da00e40d8865513b204741a882551ad6056497681d705de0c6433f84e106d90566491853e818f006c02c80c10566031c05382b501fd031e00d805900f604f41ac8f83018200e44ec805f03621bb426a86fb12be0d641ad8f83006a122c3b982b31412075c17f8211117e4bb40fd867508aa115c1bf9445071209548d88c93084a031c24140c180f6016409e835906b6006c7c1803500be1c6c26a86fb0212056419d832f067a122c06041598dda05640a98a230ee505661ba82c0821319d419f80fb16e1030602c86fb0dda135403d813d06b20d6c00d8f83006a017c0608ae906ea0be2060c71b0dda0d6c0eb8211174a4bb422b80dd04aa0db44eb831b19261a4c1129215172a09e202cc07b06b60d6409f874900b2113a03dc0391359017e01c835b06b21bb438d84d50df60e3c15b805f00b226b4182813e80bf0af415b808f0712017c1ac807b0cea34bc17e408b86da1c9443e8883110a21143ee87b50f96273c34988710dfe022c5ca93f90d1a285a045c7a50b16027421d945f0d1a310a03dc66508ae25e40cb89230462223202fc03900360d9416d837706ea0dcc1c482bd057e0adc02f8871146e247c90e8763207e4a9c10e405f90e228dc48f8865215e0bc43b14039871200e41ac835b00f6022c01a8403128e10ac3768b3b0e3605b41ad86ed00f6022c59d820d07220cfc060803906b200d4201894702a6270c20a801b0de21c6c26a86fb048e167434c946725c204242cc80a70a5a17cc2b980e302ee0a6c1b98159058218fc1b6872510fa221442287cb0542017c4e742a185423f3c57b8d9e8543068c1358e4882b30e4415b842502b2218a123c03906b20d6c03d808b006a100c00d84d504220754446420d911a030401c835906b601ec04580350806251c26a86fb041a057c34c8e8912de22fc27e9282841b01ec053803906b20d6c04580350dda2cec201894713861054378871b09aa1bec12385cb25da140410694670212122c2b9829b0e6e0be431f86650a5a273c1b6863d0cfe1c94200887d110621143b38fcf0d6a39da123c03906b20d6c03d808b006a10ac20189470dda2cec00d871b03aa05b64dd8072818300e41ac835b00f6022c01a842b0dda2cec38d854300e501ee01c835b06b21c6c26a807b018200d42018a28818305b41ac835b00f6030454c416d86b219e419340c189aa19ec7cb852280f70d6400d84fd03b614b42a2807b04da0a04176806910c24d8c44c407b834a19ec227403980360d6402c805b00ba015c0cb854503b6113a00dc3590e3600e400d88bd032e151c060807b02da017402b8669153a0bec4f283f1049103061ac8039032e15142a388bd0cea12c447c8053018101ee1ac803900b201ec02b824680f70d6401c805900f6065c2a286f109d619942a388bd09aa46bc0b6805105d22c4c34c871f071209220b6c3590072091c02cc4d50cf602c43198059034901ee01c81970a8e22f4378824700ae0ba4589892300f60a9c1c4901d2782507c355407b82da01ec150838086170c2c2d88837107220ec42287dd0fd21d9c0aa89750bbe106432784711f9e1ae47a3883f09390c2e7298e571c0639546ed83cd1c9d0ba601c824700ba065c2a2844e848f00e40cb854509aa0ba4281419789aa05f201cc35b0dda1c6c65082470072150c0d88b3b00e500e61ac835b048e00d41fb86ed19421bc438d84d50df60e243ac86750cf204d412293c1037a04c41bb8073032e1aa454e81f90d3207cca228e890516291c201840d04aa1994483803919261a4c3418b4b075e09e201cd117238e452c92d830b0072499a241c6750cf2199424146a986b2091c1c48759026a091438d86790dda3284a0f8073032e14b4098837306ea0ddc33a8a0927820d6c01a820911de092417d82b7128a09543548bad09063edc2b992650eae276a241c52d04aa21c41ad8ba313760dcc241926513b61a4c39d875686ff0d6c1ac86f10dda1c6c36c86950d520dfc14547598dda2ba22fbc66505f1091e2fb8389048d17de01686ed19423e6c0d884ef19ad153e1c482b70a7f025443844e18e4a21f444187db0ece0d8c35a853e85d3016409e844e84230d6c45f8e8925d9083638d84d50a8a28a207dc15301f61dca0acc0690572153c20c410d806a4a2c09f40c782d62162017c20d042100a61c7802909fa050a014c389018e00a40ae835b0e3650fa014c38f018e057438d946b162e00740ac8143005200c4270802f021a13241ad8205195a17dc4728ca12915031e1c7814309fa0ba41c480c729161d6415d815311ce1fda3acc35b02861bec174815d0e3651ac2708031071200a400e802f021a132414f8387040a32b430b82c112e21fda3abc725110a1f2c2d6858d1e7d1d3e1d48363196e049c311474d80021612183c41d060d1d1e08083a90b3d1cfe51582fa8e7b492c83092608e3f2e1417d4715856e0acc3634705a35243e40b591d48a9f18fc322854f0bc91b9626a89a68927124c98846b78cea198c81646ad813a14147ca46a79e66) (ReplayFast.packedGroup 6 0x2f6c2b7802d0466088c24b8c110bb6199412a91b100b6038c4e58059052a48c42fe84f480b70384054405997b615bc24b8c1104aa199433f8fe70df616a4389801301c6272c50a8073052a48c42b9852d241a0b141b48cc8805b0bb437d802d11da27744fb8a271f4615bc2d48cd71422279c029c41f0ef1009ea118302804b5074591401b80022182009c3890092009c012824d0722006c38d84d50df60adc02982b300262c1c39980290046095425292e8802700941c8824d004e0adc00980590051004e024871b00360e441268025071e0adc0298f83002606c432a82b504da1bec4058ab50b7e02540d1805b0d95014e0138025049a0e4400d871b09aa1bec02f8b070e6600a4159805280bf0124013838f004a09341c8801b0e36135437d81b10a065094a0f93c103a2004c159807b0f3e2ad402f407b9fda1044164809080bf0ad432680950d5e1c5434f405b80d2183a02cc06905721a9c32286ca80930e241c786fb09aa1c6c00d824d004a009c1c88049160e27042fc850280a71b2412a404986d6091415a82b7078e00a4034802e80530ad41954027804a09fc0138ca109aa006c37d80271dde1c6c012838f049a0e4466d843d0a061954014814f027e0e249454029849a006c013880b0b7e00941368391026e0e246f480690c1e2bb2013c025004e1ba438d82a5056e18e2013c731004a4ac415a82ea804b009c27b8024804f009c012824d132e2a6409a4027804a151c0ad84d50cf613dc2808433031e009a012c389009200a41268391003600947cd84d50df6014c399867b1dde140c21e8057053e1af41ff808a80a701244be86fb286501260148025049a135402487330a0608b41b280530e5e129403f88310442264ca2240538e660b6c1f0833b05fa0c0ca098153094a0f941ec847d00fe40fc1f7832126d50126024867b0712009426a8503003600a437d8eef049a10f402b8f9b07221c6c04581db03b2507c0f9824913ad012602482bd05f901362eb850280930ecc014801b1016186426a86fb0c2e181402487c7057a006c0128f9b07221c6c181815300ae02b405880a50032500c1c39463017e0fd402f40498e360574a0183868053006c012824d0722135401486650cea0cfc17e83030092140c1c484a500fe36ec11040498e36135437d880b04d2174c4298502805300a4650802509aa00a4319824d072204240244029804a135428180290cea009412683910036265c026804909620422026c71b0df62c044054029804a09341c882550052012626a87330656140c02880fa80530094126801b0e36135437d880b1602140a012c24d0722006c38d84d50df600943998675101600a402492e5009a19942e988530d3e0abc04a404d853e0126012867b0cea093426a801b0e661bec0248eef19ae014c014804d0c6e511c413809510160b0419786ab01aa12143dc40538092009433d801b0e660e4440582bd011e12141c4808a809b009433d824d09aa006c39986fb1dde336c66b802910160e4438d80171606013432686150e960af404789d7090a0b3c00c805e809b01343b98153067a275a024c0250cf619d4024824d002e006c399871b072200a433286fb09aa0be403989bb0ec202541e882bb13ad0126126801b004a1ccc405871b072219d401482550cca1bec1b284d500da012417c82fb04d241741484049849a009438d83910cf619d40148665057601cc4dd80950d3d00a637d84d50e36006c12680250e66202c01c83910052012430b82f8809319d42fb4039956a4b9431485d28053135438d801b0722093401287330cf619d440582d50df62ad466b84ff0a2a248c029902906ca0b6c1c380490ba209a4151845b0efa199412a82fb0106037c25a82bb1232092401c802923610126024810d026e022a029c6fb156a007c09e80530ba6006431483871bd20126a018608804b03040124039a1ae431442e82ca805347ec40e91dc804b2ba401c80fb004e06c41b284d507b211fc1e284ff0092018c014803307ee06949ef8025070620bc08387950ea6093c12883e5282611e2014c73109aa00a402c929700fe08143a840598e621c6c26a852b0bfe4ac403f9319137d00a61e287310e360d942fd80290a564ac403f837926b20f941c1824f052500a639886e90e36143494b807f06f2160c31e40278766093400d871b09aa13f42938443080615cc26493f7087a00a4397873115fe4ffc01382fd061e29ec1028bae8053135437d880b0912121401440398766093400d871b09aa1bec0ae803909fa016c03d8853087a00d4134817f00b101ee3988177080a4baa01cc24d0722135403d80c7007213fc28a816d003e1a6c34b416d8dd203ec195837d285e042201cc0c702ba1c6c26a86fb00721a6c09f403980721a5a063c15d09aa13fc09e8511018e05b40bb8ae88213042412a4177a03201fa0b6c0fb0362006c38d86fb02da02cc007834682db057c18181fb03ae05661f98248818f04f40af815d049a006c38d84d50df61cc431d8ce90ad2086482e89b7060101ee15e815d00f604f426a84ff0a2a144407d901906fa0b6c18184350b962ba4012848f0aea4ee41a2847d078e07b425e938527cd01ee03d80c1803e014c0d2408b803237a203dc15d027d017e0178a3680b300a409f4039803e0a5a00dc6f100722de41c8838f00f6))) (q (ReplayFast.packedGroup 6 0xb400088210fc6021404480870e223f7c39685730776158c1d289811b622622040c3b711c101ee03d88f7075223f203dc3b50ef5016e4978cbd126501661c4803480a704cc66f897a809b0ea44c4402d805a0132027c429132901363c88921008b0e9c48d403993120ea449b403592e60ea4490402d872a267c1ca83a9129d00ae2ee8566804f16342c540258806335a005c00b0e2e009401381d9014e02cc0ea84d50a060cd496680130df6214440484a500fe2d6a005c025004e076405380b3259a135428083350a06020c20a852d03aa3e6c01581bd0032004c37d84e91dba01641f0822310a2157c03f80f7009a522c574806d0cca095402d840d02c20be48c492650bca01ec5ad80010016143c47d8fa701d20ea42bb8d48804f4b3401580130736011426a803909fe4b340128335009e00b401580130df6009ca44842f08061c5c2ad866502dd009e00980390382009426a84ff005a04dc19a86fb006a009c0a78269060a27bc31640278032011438b806d09aa009419a8137002600e40e0803509fe4b34027802b004e147c28e817b1d6e075c1aa8801132e139c13e814b13b60ae4158925922224944029873c804f0064022871700da13540128335026e00e40e0803509fe4b34027802b004e037c34c82231f0a4a841aa8529132e139c13e814b13b60ac492c911115f24944029c4651209009e26a8025066a04dc01c81c1006a13fc0298da712d6051c0598331004d014e26a8025066a04dc01c81c1006a13fc01680810896014a040c4d5004a0cd409b8039038200d427f802d252e014e4078d83132d011601680f6807313f42a1852d259a009426a8335009e00b409b802b0032004c37d804507760f5c34480f7007219ec33c833b0382022c38b80810f8e257c1ae8a7925ca369c160863f00a6000439288830ece02341d48d450c3a3522046c4e518f5014e2ad81eb12ea014c1d48bf5013a213464740539a3635540298d348117156c33280950a2626ac22d404589fa4b3401284d5066a013c01681370056004c37d805901ee00e433c855b06760fd40e881c10102011404a871f0a2626ac0a740818026135437d87170f8e0d7453c826907f500e6016802509aa0cd409b803901160cec040408b8382063201cc02d01ee13f40128d41259a135419a804f026e00ac00986fb0382011404586f10dc628942ad8095135600e40a790168117004c0e0802d01ee13f4015808b0ab600b407b84fd004a350496684d5066a013c09b802b00261bec02280950a2626ac01a814f25ca405a045c02d026e00ac26a8025066a004c37d84170be200d41ae936f0089020600984d50df61c5c040835d04ba096202cd2cd0056004c1cd404f83161dcc07981d6805b00949668641001d00ae96680190026135437d85450e1e4d7c1ca89a700561bb41eb8141098601fa012c02d039e072c012920b004600aa022c8970cc900969668013073600b40e781c50676009409b808d003201141fd82ff05f600cc39982a5056a0adc4a2867d04aa013c20a84fd080605bc02d404f80da135437d84ff24ca1dfc1684045a59a004c1cd802d0676072c00c8cab07e9009619f802d026e009433a81cf00260bfc7718ae9062a01fa016c02d00b200c4022802592120d0c012404589aa140c02c8403085e2f640108031259a004c08a86fb0116013c02c92cd09aa140428180210106100c217802d082a4d7c0098115037a0064332825500b6011411981cd06760bec3039016808b46241f0851923f6443c8d8804512d1020e305877301e6076a027c4d50a060164201842f080a2f640108031005a1404296935f1f364b34009811500320cec0478083009e11243af408fa59a045437d808b8e2e1c640ff92ef16b5020e1f081bd0cca09548c4807b00020a9492b924f221e48948d8920d011212dc01d80ef02ce195c4ef8aad03de223a03dd10f236200ec0b38969154a2adc5588b1c80b7068c267807d1bf2131443482b880b300b426a850326be4b34009805b0676016421e82810cf20454a5180fb039a017c039c1010752188a02fc93b08e50166009802d00b60cec1f084d50a061054280852d26be3e6c0de8019003e02b48d7843700a208c40ed833305f6155410482d901c21c7c939863f0cca15a42fd8573061604e439288850f96016450185ad1989016e016833b09aa3824059867b011a00640098fb1004e32ac01a81b319423f9403f40598b623942016c01326be4b341cd40198e5e0064015cca109de04c200cc72f005a328401580190502004c016802b02722182015c72f002600b40208ca1259a290c02c823100550166009802d00821cbc6c18bdb19424b3452184cd05ea01647c1805e80b304e47f392cd2012141439288850f9601041048233044601642d889fe80b304e47f390090a0a1c94441876700fa010438986fb092e19fc6088a650bb6016c50a857319aa1ad4726402b80561cbc6c192cd17b61c4c009833b011e017c1198223092e1dcc6088665161500ae3978d8319421c4c26a86fb0056097c13489970a060cec1b3805e805b1c4c397801309aa1bec17692cd005a290c704830504be1132016c2ed259a004c1cd802d05da016419d805fa59a0fd405086fb0b5215bc389872f002613541fa823116b6140c09b80251a82016c4e5405980261c4c17692cd0df6) (q (ReplayFast.packedGroup 6 0x16f42dc809f053e1b6c36b80c4805f027c14f838f0db61b5c37b86fb005e154c2dc80c58a1a0c32017c5bd0116027c37c86f70df61b0c1b082bd05763db44a2802f0276234a04fc6f90dee027c33280c480571be437d858500562912062c09f01831be437b80b984aa40ca04fc2bd20660aa47d2834901721bdc15e80c1013e0ae4445834b0c0603140af90110a2a1d02062c6f701820ae43008603055202e41a4834b057a027c44586d70dbe0e1c062901b04961eca062c2bd0e6a1b041a480b9057a030404f888b06961a9439a84cb1d8503061a480b9111601a415e903281730d241c7833f0dee01045cf409f867e1be437b8007018a1e147c8409588de022a047c735076636aa045c871072a023c04587b8811f02542ea8a328117023c04a8419027202fc43e88450a0a027c7e786ff10ae1bf4276800b0115023e04a8419027202fc43e88450a0a027c37f885707521bf4276800b011d027e7f8809c812b1ee420c86fd06e2068a00bc0b9019e0dc400b8139001a273a00bc01706e2033a00bc0cf002e003404f8094815f14d40604095940a324c0578094813f033c00b800d0daa009c4e78069140a108403e409580d228144e7884306de1054748807d819a0ebc6734017819e025439784ef00fa005a04ac00d0e3a2b241cd407d959202e4067872f09de027c03e8213087250640598ba280fb031c39780b9019e13bc38e80f3013e0f4c03e84bb0cca16445868aa113f20254554815303222e8a079cf5f2715033e0068440818f02e404980c70aca0f4c38983bd286a027c1c68962818f06bc2be80b9801a2232049c041001b024c12680930436031c00680f3019e037c05c40f38126031ca1a8b0d0126172407980c702961c4c32c8abd054a1d6c3a1863481e7024c063943501e61f340a587130e5a042411f9294821319c4a008abc81e72374063cabd07261c4c049814b04f60a0c07983cb035a042413692e7018d042637c872f099a235c2f785e70a0604449e240c78a0a1afc392887d110622143b387cb0212031c2f141098fb61c743a78353150103ce049814b04f61c4c0068695252a15cc1c982092666070407984cd0bde179c4d6810909be13fa084c50d09f503ce28286bf1ffa162c1d484d68127024c1e7949e81270e24000899d02120e2400080f3001a024c2828115041208bc119810d0e521c4c34a85730f7a002c7fe89ff026227947d841318b1638c47008aa31c960aac0dc41178e26302208ac789012703cc1c48109012608bc0868505041200040068725110a1f2c08a8131075216c42c54115801603ca086c00b0e99024e1c4800101e600347c1810d019e045404980b3026a14144ad8a8b0e0219fc390887d11061f743b38117075220aa09ac9c719e504c664e8c051a5a3484536870319b9045e62e809d1962310208ac0f3001a15e2086c0f3001a0cc44e580a701fe0ad42c0410981e600347c58237021204343ad859506622e441fa410d879e19b2084c3890b1103ce1c4801a801b166c389800d021214147e6800101e61a5436c867f10c204547be810c822b131c2cc410d800203cc4e58233014e1d7c08e83a9193a1c0c1a9872110fa220c3ed876706c61ad413689411a8900360848fcd000203cc49c810d0b521b7436b800d0ad61a5436c89cb06823bac1ab88c6821b027c38e810d0e2613745ee857f205219aa086c019021303cc7e6858881e71fb4228946704361c4c37c872f043e2d3a074d3c10341036e2bb84a280ab2cc402a40d584b61102066c90117f9031e6fa858a817f02fc0638fe700d2331c0098a86818f02fc00986e700d21c9429d80bf00261bf205fc0690e4a02fc1c48480817f02fc03486110e49030629d81b8817f01a43928cc7071e2a42016c02d095d019e0168066808f00b40234005805a0012058c02d10b502a601693c2814b00b41d14091805a4c12047ccfb01b633f2046c5b90496168a045c91d083e0c92044c1fd03fe230a043c549154102161cc81008107274c69a405b80b60532040cc5d075234b203ec0cd019e258a03dc1270da5016e1da8b8080b3016417182e71f6901667bb82e11ef500fe01f8be080a706241bd90191116045c28b404f83120452026c7171fed0116059943680730a0455e40358952075c0ed810f04c900b601a8045005900d61d7802d809a00b401a805900022594381803909550136026804f1292093424d404fa5ce00d2026c02d0072013435187210ca601f40168039009a1c843298647127a24944048770809b00b40268035010a022404386cd0e061bfc029891700d224cc4aa874b1f9a19fc2b9804f0139014e0168703075225641d48035005a01a437f86cd009a02140448087134a26044ca874b1f9a19fc2b9804fa672158a026c02d006a013c000804d126e0b946d7404d805a00d40278001009a09343c6404f807200b4328808b0fda00d201cc05300b621f401c88571986013a02dc05b075200b438e94350c41016ea1a899a80a721f441087dd006a00b4042808900b2000403d82db01061db4040803911b6014c2668db10752016a040c87d005a00043f1808112ca284c4c48085010e3302040c07b10fa1f8c0408085010e245c4aa8cc11235020643e87dd0752014c040408390ae02240438e710cde4aac6c586cf0da224f433f8083011725541d489a48107) (ReplayFast.packedGroup 6 0x16439a802f00a20e4c1c782af05fa0b6c0c781870336058c00f802b0dee00247b68fdd1e5a3ea40088ff31dc607546f44059856a0012028c00500ba063c0cd801f011600ac01786f90dee0afc0288059001240ec65a89b480b33bb478585bd018d014600f800500ba063c028936503aa0e4c1c7802b005e01647768ef71dd2031416e83e71de63b8c77d4059803e001402e818f00a24d940ea8393071e066c01583c9018a00240178fdd019e0b747718fc480a3001402e818f030e066c00f802b03b6014402c806b00de00247c6406f800a01740c7801f03b600ac05c819b030e014437b826f071e0e4c56f8c231d7a3b8c00480ce80d700bc7768ef705ce447a028c08b000a1be436b86f70df61b745e78bbf0252108c77f805110be149a02ec01f011600ac002802f0df21bdc37d8735056a054c2f4830314b601bc2f68eed1dee0b9c15f82af00ba10b43c389b4803f00ac002802f0dee1bec39a80f9032a0ad40c5877302a6007c02882bf06060174143805906220b4a02ec735005e0c0c37c86f7085a3bb477b8eff223e17641738bce8057001401786fb0e6a005c02e8209032a0ad4015806b0316054c15f83031dbe3f8c7c8842d05ce035a035c6fb002e001403886f900d2152c0698e1f155a31ec669812702f21e8c443402b8cfe00ac93a83bb000a017415a819501f21dcc0a9801d057e0abc03582cd0a0a00bc76f8fe31f223ebc50c8f3080d7001401786d70dbe0d940348261070d00ae035852d0b6a14b4035800500ba0ad40ca802f0dae1cd436e802b03ea148418182fd09960c4447740d38df21bec546406b8cfe15cc0358505112901ae0178735000a017415a80f903f21ef417e81950df6005c37c806b0c86152c06c82bf01a5036600b8a4d0a722f02035c02f0e6a001402e82b501f207e43de82fd032a1bec00b86f900d63f747c68fc505ba0afc5e8854b207501ae02e85b300d5035e5268bc1024e2dba067c02f1fe63f741f38f6c80bb1414067800900ba15cc37d80170cfe001444a80d703360afc81d40d7800a1bec2f48120819f001439a80cf031e141415f842c819f022c002802f0df61cd40a982b50bd210c40378ef7223e3bb415f842d0ca61832058c1b91206162a037c0050df6063c0a1405d8b72022c02e806b800a1bdc37d819b0aa5017637d80af205500b600286f90df60c7a002c02d000a022c19b8ea8805b00140458ea900ba00bc39a8cb50d8a201c11d40059d520014035850d205500160458005005a1be437d8439200100160458005200200b62309010800b404437c86fb0e6a082c030806b00ba00bc81580050b66168c7b480b113d2407c01984b7005a3e24037816b0a223ca2016c0331ed200bc7ec806b00ba1ac437c9475077200b41258fee80df3da40178fd900de0184035805d0d62529c01687751fde1f64125831706520ee41698fc081633da40178fd900d61be437d8405074222b45318ed901fe3c1c7c4824b02e2071c5ba8fee800b1bec37c902b092a01ac01786f70aa614440b18fd91e52001480f84050742298c76c80d71f110016017805d0e6a1b1465a86f90df6082c03584b7005e3f64037816305623e941c789df000a3fbc0f080d9049608e47b4406b9d52033c035805d1e5203cc0178cb520561454808808b205e12f4017806f0df21bdc37d84610aa640042dc8213036e406418e8fa51fde0d940588e69207e0adc7c440f3819e3ca403581892055033e06780f303de40ba079c735005e017465a865b02921ecc75786c5025e00840188ea90df640bc80f84b905623e94002816302ce0514783406b80ba3aa403580091e0d01ae29685b5005e1cd43628cb50dae1bdc37d86dd01161b0c11d8807030101760458ea9019e017401786f90dee1bec0378fa50212400411d846100d640ac80890330cca17ec15b85151f123ca478a884126ba3b643b787e502c6059c0b580f31e0d0426084901108ce40cc15b86f90dee40cc33285fb0212404402e8fa5019e3e2478a88410f923b643fc83a102a2407a084c6f90df610e402e8fa5019e1cd4201838514c62cd476c8f890bf6210205cc6f90dee1bec1148e1c80bb017437c86f7056202e2079c14303a23da2069c02f1fc63e4416e8fca818b1be437b80c51b35017602e82b12065033e0178fd880bb00bc7ec8ea900ba1acc81b862f011e404202ecea90df21bec045806b08ce4044800885f08720e1402e84951db218347c44059805e01647678ec505ba3b2a066c62f034e00cc22d40c781161bec05788e8818b09bc611409f88da022a04bc461011501ae2368ea8805f00bc1c482a900d5023e233808a80d7027c36d86d7018a00bc19c802f07261bdc37d806b0d86154c815406b805e08ac9e8402f805e0cfc220402f857a00bc819808b23b21be437b864f0ca64db2017c02f0dee0e6c04f806b005e025c047820504021b5c36e852503ee07740b182bb03263aa47b48f070bd63ca2047c32f12e2256c1ee406b813e1b6c36b82bd05520acc9cf8639011e11644b8949f288900be017815f01be034404f86d70dbe1bdc37d86dd053e0e3ca5b8309040a14942dc8552805f027c36d86d7005e034c07082bd00d500be04f86db0dae1bec01780fd053e0e3c120938b01c6031622c830c805f1bdc37d838f011600bc03480c5015e154c15e903a818b)))) (q (q (ReplayFast.packedGroup 6 0x29c1b28091002e0ea42828a8700a2012c02040a78122318c54040918122029c00a8860814f093455e8091802e02440538371150d02460538371196e02fc05380910bc6027407185350115038e96b887b24e21bfc1b884bf1d6a0c6c1dd9401088102fe04880bf0bc5029e00b80910bc600546278c7b014e02fe2c5853125ae220c3b38505165d02be00a89ce814f005c048801518f6178c00a809d0d0612fc26d831b077650041f18c1a81230244051c39300370e2400d4091802a0244a1a8c04812300541d38c1b06e20eac5ac4051813a0ed45c44015802a0244005805080d3011407b4051814600540098090802b04e40348051015e00543df838f0b3d005605780a7002a02fc441876700d2005c68b8d1925f63472057c42900a202fc43e88451fa2022a028c0a7017e220c3b38069002e333402880bf11061d9c03480a7199a005c1d48d2925f6348a053c389017e21f440b808b014e00442f08a04814f02bc04840158116029c09c80bf10fa01a404880f101e60ea400580e31a46108c00a40f381e2229405340f1814e0edc09c80bf10fa215c2e1809100d221147ca826d1f9e10542e2808b1fa203c40098af081e30ea405340e384da1fac19d93ec81a70afc1ce40a78bba04e405f887d108a1ab41368857013a02442e180691f9e10542e2888c814315a400840918bba110202ec6770cf6267202cc41d0115011600087330e5e1cc4008805906761fac17e8045045e0e2c1fa8689195629ec52381d5031e1ffa022c0590e660cec18180ad01f60164399833b05fa504c18180ad0fd60b6c1f0847d07ca019402281ed07ea0c8498c832d0121011639883e107de03d403f8383148e4ccc9c2839f0089016615a800e808b12d40484001849a002c1c98237067650040508395071201147c5808b000210e42f48073148211fc060802900b209dc0d4873f014e02b4179858f2932038c38292c70eb60c4c4ed850d0a1e1d8c2fd901d132248744328a370de205ac618805d01a502be33a80ae81cf063ca4140d988ba022a02cc0591e2d035e0da808a81a7433433387552151033e723808a818f00ac20440c58a66049c2034005800a087a061c0051355030600289fc8173001414540b3800a3fb2057c005261d024e00285a8810700143184081800a189a03dc0050a9901be002948880d7001493d4067800a044202ec005161d016e00292e480b300144af4029800a1cda011c0050de9006e01c802300021c74045801b023e0a042c9401b8072005c011826d0036000438e808b0052194c02c8620805300e4011826d000200a41408cb7002e016c37f87031799016e1d4871d00f6188a02ccce305022ef403d83b5149100a601c80170046006c000871d01161884392887d0fba0a04014805900b62dbc6258bf7083a128438181c880b7006c38e861f0c41016638e801b0c421c9444187670072005c028cb2f18b100a600280010cee1c7400d86210072005c011809d00a21a0c3408c830cb200a439b40518e3a18843f78724807300040288039004501460008371259a022c28280930082014404e81010a8217345434051808214140498a810e060ea439083b511061d9c5f9404180362f9a011c00102960144011864b08a607a41ed4023812600040a580510266141400d808b004602bc39288830ece010420a8cff150e2f9c8fc8baa808302bc049872510fa32dc44287cb11061d9c3d2881709e21b3454386e717ce1f840e186b908e23a042bd80f100cd008e00280410126052c33b85050e6e08dc98786eb0dc21ba4376801101ce1054011805910021d6c963807f116a14344398c8513c6030c31e40598a6a1da431540518002052c1428abc803700049738040800304e4000400d80162e62004c005235e2392000c9cf0002267400d805900ba000419d800907261fac804805b0752128c05992d7110a1f2c2d8820900163c5a004c08b00b2017400680010012334c72887030a761c8c43e88170726381c0458aad060e002c70f4009800a016402e80010dfe002433a8393261e4024008872310f649c40288aa319ba002c0dc40098dfe022c02e80010e3a00243298e4d0a764c0453b857300d5002602e808b00021c7466388850f960024726826b0ae615dc035c00b053a0042004c05900ba331c0de800107c20e4c804806b198e22143e588830ece1bfc16d86b51e461a2c2c680090752261a004c5ab0b6200240f2809080d7232c54a82d71545017600d850500ba08dc19d9401077624d45014045800a08dc33d804524f602cc1aa932f26b24a540d2405d80b2016e006800118a50166000800d01162fbc63d870300b231dc329805b1cb6220c3b38b2e80b7150429d85350202162c2a88c4e80b300045b9808b00020d245f7801b00b2002c32f8c4080b3001433a8393261e0404008854124de21f440b800b11e6313a028c005068619d4488930f002300440288cea80230e540084051875e3d2a017c649011500b629e808a802300b40088f4b182d00b679d8011802202042ee80828023020c00883ed00b500ae327808a803f108c045401180220ea4569401195e60edc6004009842a16c2002c005057e002400286db0dae004415786348023002401787350d8a0302004c0050e6a022c02e819b031e0afc0048f0b085a118c2348f01005a3bfa004c05d000a) (q (ReplayFast.packedGroup 6 0x144491681730202061c874806101da00ec03c91bf03be041407c812d01d21e3c25a80a880f31444916851b016a48a403c922a81f30414269894281eb15cc2bb80c7015e4a1a079c001012a02fc2d388a70732025404b80e3017e03cc08040dd8002025406e40f3901a2b2c107812322d9038e000809501b6037639c839107ad036e05f80db005a00041c880db02c6050c08e80bf01ba031c91680af2346038c13a85cb239e12cc0b590e881c7031c06d8163028602fc08e80dd245a02bc8d181bd237e079c08386730f4e4e540ab8707108e15cc09840dd880e025a06dc085000103462e385b0802b025400a40bd812a03f405e40cb812a2d4205fc0bf0b15031e04a8a39275502fe04a8001072202fc06383bf17c9031e05f80970782000404a870f0a924eec9c4865d0cc2308460e8c1b018b007c4e640bf800202541cc810107221ce42a493bb057e02fc0a1809701ee48b4885918527262ae40b891da817f00049dd86610cba0e442a483990e1e4e2408085bd0b6a08d42b9922d01ee31546289167189d02be0008391009e144409740ad80021cac91880f9011e489c30590e8815702546d4802b1b39029e1cc8000814703dc01681b881330e440004097940a02561ca800081272c1404c80f9037e448a048c01f0b75022e330800080e7022c74d87fa8073027c07c90fc8033493c04b910e802f025400b8019013e04e48494019a472155c8e14017a21a027c91e401583960912002c65d000300240868001000a00e2006c6830786036c989400581260012000c10900020014397806b0219000600c8111021a00041d484a3012202fc051800d026620240e280af022a02b4078813507be03342b980a1002a02aa006c111001a0e4c039400d801a04341d480a3002e02bc2138111000202fc25180c50a66257440d88170f5a20dc24c85ab08ee15cc0904017801a04341d480bf0032031c00b40058032043405383a9002e032c43c867f0012038c07a872f000a04542778e430019001608888790cfe1cbc00280d109de0032068c42701a100167e680cd0009034623d911d1cca4e42065c00901c603d42b9801b09a2005c58f8c45104a04543d68809026e4472053c10d022204a407980af00b6029c25180cb022a0e4c03980d10012028a068c1270a6616dc2b7800c819700241c9880901fd002e08f91d680130024086800b0012042204ad1c524c6155c92b4025a0ce461404a91888027419c8c4808f230100269af85970e1e151400983990dca482c01284d50a8a05f426c84ff00261c3c1cc86e52712165c1ca813b0a4a1aec43b8875027e034406e80cb01be002c4d8834f0ee64a249ff800905321974160413b8a8a1364009870f07321b94a2d93f6827344142ab910c80270e44009810c826f109c00641358aee01649924131819a0042097c50b002104a61ca8001021103ae075917a808301042b04121819a0282002c7110e5e1b6405086a10009022e23a808a823f1194045407580ea022a07dc46b011503e622f808a81ef14dc04540f18a5e022a074c5550b49034e2aa92ec802315ac00840cf8ae20042066c4dd0021030e3988010817b507c07440bb810e124a05cc4cb0199006600c811e811b507c1314051831a02e2020c5d506bd00e601c80190c4100e602880410022042408880010b1600e400b4041808203d4398806a80830104006808d011502ae7528d0c808319e40848041022100e693680f5015604cc01c83ad01e502ae05580e30aee033c00640aba4da03d42bb808b002603c438382f726fa18fc9548c75001902363278051083e219c00b40558e5e015202dc05b088201fe35b801880d3030c22d405b872a006202ac06f087d012e331801880931cbc02d8396808b030c3be401b8b36004200cc111021a0d0c45c801b008a01ac00c935101560fbc04640198036011403588f500020064a34823d01f2050c06940458c26006407d88f500960d0c33a86c50cfe23d431f8613001a0b0c7ff8016803719d400d8041808a00a200dc39300321b0c2a980f90286461200cc069009201a448488b9068619d400c80f70726006c97c80bb07de092c2dc401b80fe4fbc517834d27fd00661c9801b07de01042c3894102a623d431f865b068619d4362867f058601cc309800d002e3ffc20a8055003202f202ac90900360d0c33a86c50b060044034808b0d3a132c51b91f1025e15dc09440418b0e27b200dc06928d2006c1c982430081012e15b89ec808351a41c985872546067200dd469044e01cc0fc80cb041201a4484801101160d0c33a804b0242006c020872f0e8a328402a401b875a006a020c53d02620eb402041318aee37ba025c0f3076e012a097c12100d20442006c00d02a904a6006876482430034518411f801a25d208ac00d05710446006836c821b00341634109801a0bb207fc00d06c103ee0068a4081f3003452d40f5801a3122079c00d181903c60068bf481c7003462b40bf801a3572057c00d1a35029e0068d58814700346934091801a2682028c00d191d012e0068afc808300345a94039801a2b7a00dc00d15cd005e0068016800b0014246401788523552006c00d003500567dd8010801b00341b880a3088100360518015001a005a00dcabd002e00e40098017802e0934057801b002e093404883af075200541c98cee802f) (ReplayFast.packedGroup 6 0x6c07c401981c6005c39780190012022400b92b501a5006601a8028802f038c00b80bb02a6008c00c803903a6041a01cc009016a039c028840f172d0066011801702a602ec0eb801901c6000400d85a10ae6005c0a9852d0e5e02d4029803f007212b40598486807300240a1800702724c9405840238032038c00b8099016a067c02780230dde103c2958039021e0134029c0e501fd013600480e3003615cc0a980bb0a5a00fc268855d1046206427984f1003e076c496403f8012054c05d84b3115d00e609d801a8047022439780b50046031c06980cc8033038c00b82af056a054c15d872f016a1bcc37885f5003218e401f80510072013400d80530e5216bc02f80c70275017e15a8153057602ec04981d301ae095ca49405381c61bcc3788019009a005c02882bb02a60ad404c803f017603740e98abc809b1cbc05a8d1100a614aa01cc6f30072006c02680ce8073005c0a984ad0de2006402882bb056a0abc05a8639007e00e4003405180121cbc05a806701cd00fe13382fa80730ad437885f506a200e40048b7f024e00fa01cc009013232dc5408be717562f544ce84d10e1200bc1034019802e0ad40a982bb00720bec07f401781c600644fc85090a1a013400b840b0fe9005e00b80ce809b026405a808901f100e639780e3081e01ec2868c991a2100ce04c80e101be021408b4031842e0fac707401d803a1a3404e4021801204d200ec3af0d1a1a1c33f805f013603fa007c0050072066400780d500f1003e01c80d5001d005691390e9013e48c2007c009003a005401c84390c16003c09b40158072066400a81f90a1a03bc00c40158072066407580150212008401881f3039a056407780fd003200cc09084ad013202e407c80d3018e18943638027012a040c03e926d01e900ce098848c806300540758f430099008604c8033006200844a285cf063a01441548f60809b048400b815303b1005600480eb002a3d3c7a18121002a062c00b401d813200e40cc801d0e5e000405d80f3011a344408a867700121434283804d00324ad4040401d8072035400e403f82020ec401f401d813200e40cc812501d6046400485c9286a02e494f86ab0a12115c31a93ff054a020c67f801d156500fe1da803e8033036402180188277022406941398082007c02c83f880e7007c039413780d603fa09ac01f012d04ce093809682633a4407f412f90122a1a096ca870266078a08dc11b0b6104a603183a9002501de1d78076823f007c4f5411b81e2007c74d83e91f7d046697b80ca818f046c08c8022811f43a4914811f2459021e0638a3500c100e605c80c880330064043400ba132002c8ed401980720062043d0f5247e023c91b4001810e000204ac095204901f604a807c811302240004053812a014a092c095283d02ee04a80bb000102de04a80b682472874000411d812a049208ac2530001023604a808d0001044e04a84a682230254248410d812a044a084c0952769041e04a888c820b02544e74103812a324a07fc095088103f604a8cac8137026c00040fba95a000207cc095110103d604a869281e7127c00040ef812a4c42076d3bb000103ae04a93c081d302545d040e5919e0002071c9e10001037604a883281ab152400040c98d22000205fc727000102f6387800081731c3400040b58e160002056c0951af102a604a8d76814b02541eb4085812a0f5203cc095048901de04a8a7e80eb025460e4065812a3082031c0951835018604a8c2480bf02546d14057812a3682021c72b000100fe04a8a3e807b02545ce4037812a3652012c0951921004e04a8cee800f00041cc800722f600f48c48013055e0ad48bb9175049e054c88f80eb05ce00fc4c1861b1e2a462c8c085fb005e3abc44883fd0c19004e000800722f6419c0778061007a01e4009918900120e44012809f0a2a14348bf9151230e100c42f8439035607bc531803700ae1af424a81a722ea447c8c582e705bd00f600080950012001c8bd839109f20ac415b865d0cc20afc8bb917520ce019401e80ef023e03ec031918122fe12d44fc84c9157e217c21c918722fa015c24a81f1129a447a01fc04305ce1f0473487810faa09cc01593d4800f000415e93bb00020af48c48007055245dc1599175049e0aec1cc803f0ede4d74769918b0026132c0429151051a45f4184805f0e8d00fe01f809500020af48c48007055245dc1599175049e0aec833839901ca03b48b680bd2782507c065890f22a245f48af8075037500fe0008095055245dc1599175049e0aec833803d057a46241cc803f00ee0094009917f0a2a100c8a8805f01fa4f04a0f80cb121e116c8be915f0bf61eea03cc079010b004c28a802480f30094009800122a20e448bd918920ce03bc030850d230e07bc03c9177054a02e48ba918b0d66130405282db05ba03248bc4079812a4624833809f22fe100c00482890582035420d4063800213e407d811f22fe4a248c0404780020e4401dc0c7000200ec06e80e3017e45f48d18085012a018c08185a702c605a40b38165245a43a48e7860b056a0abc1229311244e47b48ff81bd03f207cc1278047245e46fc3d385770ce500ee04a80dd01c602fc2d3803b030a060c08080c722fa43a40ba922d0a2a02b4914403b81e606f406e80e3017e169c07a80c70e7245f48e7922f0406))) (q (ReplayFast.packedGroup 5 0x7c6a3884b0f86047c3e58015000202442d585b10256004c0f2832300e5005605380768023012c053800b000e03dc078800d002201dc000c0a7000229aa008c00701ee005c05380c50d1d00360538684801700640028011001200340058739003218fc05380990096040404380f714423152006c0ff00161ce404c808700320ac402180a524020adc8f7824f057e43ac2ac8005017e0b6c13887b726ba0a3c00e9235008a023a005c00b0b16000407a400b8012006402580a702020afc0028099017e010c00a85a715f6085c00d8559006601a465385a70086003408980cb0015006e00485a70032012c0538afb002a005c31f8c7b18b2323400f8012803303fc03f8002802b03fc0048097014e040400b8063002a162c299805b0006019431f8005003e01d40398e9b012220dc0b885b0802b005c0318021002a18fc0764017a86a022c0014015802e01d405c80050192000c00a881b013a1e647e74017800201844e6807f00c9005600480970a5a111c06180c080273a6c41b811a801b02fc31f87290d2a19fc2b982c48007029c3a38009001a04cc001400d802e00540768009001a0d940b180170b16028c00c800f0232044400d8009007648cc918801300c100662c5800d06ca005c00c8023042e02948e8402380120d9401140198012162c0068365002e006410b80238076018200cc0190037329c032401980120034051858b002e00ac2d8883524e2006401780751906004c77e4019802e00640978c7a803300241b2803a801b005c04c8bf7001200ea001c0ed002e003400180158132021a003c009012d000e00481630132005c001811901fe00540858143000d0056004800d0b16058c00b80071e9e011ca2a8c5900c2312c10b805923a5000e004800d01fe058c00b80071e9e000c004858b005a034410b80db00c1000e0048071000601aca2a801480271acc01840119e8201d2006c3af001a02641d48024801b0ebc0068163002e03a4004801703c6001c7a78011025a254474840118012025c00b80ad28aa016407280ab247d00360048097001a205441a80f70012025c076816306ca24c44ae80110ae616ac01340118012025c00f80cd018602f40908011015e00a4295805d2051003607680ff075e0ea408180950f2e49c400686832626030c0668573014211dc27793910025004605e82ad0021005e05381070012005c07180990e5e02d400c801b2892015471e8009013202d402a872f09de263c97e401b8012000454e81590176003c00b80e301321cbc05a80f900de141c02482c114c6086c20d40198002006c00c800f024a022404c80b50219006e0448099016a) (q (ReplayFast.packedGroup 3 0x29c0854003800e1ac400180050003000405b40078002001c0918003000a015a003c009087204a404b801f00b6002404b8003006e03c407d40018032000402182bf00221564025800b000e0ebc1da806b0079001e00580010096005c3cd8009000e0004008804b0c7e002c2e08013012e15b405440078002012c00640018022012c02185fb00021ce400e8007002a002400b80a7087201040369242802b006c0008043057e00442ac8017018a005200dc009000e029c08e4007800e005c008800b024e02440824015801601ac4584001802218fc0058001002e0412009c3af001500060048097003e351c42587c312ba) (ReplayFast.packedGroup 0 0x2e002c1d781070002003c00180ff0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39216 : (runProg 6 (evenMask 217) (s39216,get4 s39216 0) p39216).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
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
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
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
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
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
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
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
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h23 h28 h30 h40 h64 h84 h90 h92 h93 h100 h104 h107 h110 h117 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s39216 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3658,(R (R Z6610 u40 40) u104 104),(R u1 Z3 1)⟩,⟨(R u71 Z748 71),Z4654,Z7601,(R u71 Z748 71)⟩,⟨(R u1 Z1675 1),(R (R Z5332 u90 90) u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2620,Z5732,Z2620,Z2620⟩⟩,⟨⟨Z194,Z3861,Z6761,Z194⟩,⟨(R u84 Z903 84),(R Z4838 u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1893,(R Z5410 u90 90),Z1893,Z1893⟩,⟨Z2826,Z5958,Z2826,Z2826⟩⟩,⟨⟨Z387,Z4204,Z6866,Z387⟩,⟨(R Z1127 u94 94),(R Z4979 u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2185 u110 110),(R (R Z5525 u93 93) u100 100),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u57 Z3020 57),Z6142,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z576,(R Z4391 u93 93),(R (R Z7153 u40 40) u104 104),Z576⟩,⟨Z1381,(R Z5227 u93 93),Z1381,Z1381⟩,⟨Z2425,Z5614,Z2425,Z2425⟩,⟨Z3382,Z6370,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3735,(R (R Z6656 u40 40) u104 104),(R u65 Z23 65)⟩,⟨Z785,Z4704,Z7720,Z785⟩,⟨Z1725,(R Z5349 u90 90),Z1725,Z1725⟩,⟨Z2647,(R Z5779 u117 117),Z2647,Z2647⟩⟩,⟨⟨Z270,Z3951,Z6793,Z270⟩,⟨Z961,Z4882,Z961,Z961⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5428 u93 93),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨Z2868,Z5998,Z2868,Z2868⟩⟩,⟨⟨Z452,(R Z4263 u90 90),Z6897,Z452⟩,⟨Z1198,(R Z4999 u100 100),Z1198,Z1198⟩,⟨(R u107 Z2236 107),(R Z5545 u93 93),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6202,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z606,(R Z4416 u93 93),(R (R Z7243 u40 40) u104 104),Z606⟩,⟨Z1461,Z5246,Z1461,Z1461⟩,⟨(R u107 Z2444 107),Z5644,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3437,Z6424,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3764,Z6704,(R u1 Z40 1)⟩,⟨Z805,(R Z4772 u100 100),Z7813,Z805⟩,⟨Z1763,(R Z5367 u90 90),Z1763,Z1763⟩,⟨Z2667,(R Z5832 u117 117),Z2667,Z2667⟩⟩,⟨⟨(R u7 Z310 7),Z4006,Z6814,(R u7 Z310 7)⟩,⟨(R u84 Z1019 84),Z4924,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u7 Z1997 7),(R Z5484 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2925 u104 104) u128 128),Z6042,(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩⟩,⟨⟨Z488,(R (R Z4297 u90 90) u117 117),Z6980,Z488⟩,⟨Z1222,Z5044,Z1222,Z1222⟩,⟨Z2262,(R Z5571 u93 93),Z2262,Z2262⟩,⟨(R (R Z3234 u61 61) u64 64),Z6252,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z654,(R Z4472 u100 100),Z7367,Z654⟩,⟨Z1560,Z5276,Z1560,Z1560⟩,⟨(R u57 Z2509 57),(R (R Z5668 u100 100) u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3500,(R (R Z6474 u40 40) u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3823,Z6735,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z849 65),(R Z4798 u90 90),(R (R Z7845 u40 40) u104 104),(R u65 Z849 65)⟩,⟨Z1822,(R Z5394 u90 90),Z1822,Z1822⟩,⟨(R u84 Z2707 84),(R Z5859 u117 117),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4067 u93 93),(R (R Z6834 u40 40) u104 104),(R u71 Z332 71)⟩,⟨Z1079,(R Z4951 u90 90),Z1079,Z1079⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5506,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z2954 121),Z6096,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z540,(R Z4324 u100 100),Z7064,Z540⟩,⟨(R u30 Z1305 30),(R Z5200 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5588 u100 100),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3326,Z6316,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z710 7),Z4526,Z7505,(R u7 Z710 7)⟩,⟨Z1606,Z5311,Z1606,Z1606⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z5694 u100 100) u117 117),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3579,Z6524,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3668,Z6620,(R u1 Z7 1)⟩,⟨Z758,Z4676,Z7622,Z758⟩,⟨(R u65 Z1695 65),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2629,Z5744,Z2629,Z2629⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3866,Z6768,(R u7 (R u1 Z207 1) 7)⟩,⟨Z917,(R Z4843 u100 100),Z917,Z917⟩,⟨Z1902,(R (R Z5414 u90 90) u117 117),Z1902,Z1902⟩,⟨Z2831,Z5968,Z2831,Z2831⟩⟩,⟨⟨(R u1 Z401 1),Z4236,Z6872,(R u1 Z401 1)⟩,⟨(R u71 Z1163 71),Z4984,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2217 107),(R (R Z5529 u93 93) u100 100),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u57 Z3033 57),(R (R Z6152 u40 40) u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u92 Z582 92),(R Z4399 u93 93),(R (R Z7165 u40 40) u104 104),(R u92 Z582 92)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R (R Z5231 u93 93) u117 117),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2429,Z5627,Z2429,Z2429⟩,⟨Z3388,(R (R Z6382 u40 40) u104 104),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3752,Z6672,(R u65 Z28 65)⟩,⟨Z791,Z4724,(R (R Z7777 u40 40) u104 104),Z791⟩,⟨Z1731,(R (R Z5353 u90 90) u100 100),Z1731,Z1731⟩,⟨Z2655,(R Z5785 u117 117),Z2655,Z2655⟩⟩,⟨⟨Z288,Z3967,Z6798,Z288⟩,⟨(R u92 (R u84 Z1001 84) 92),(R Z4890 u117 117),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z1969,(R Z5439 u117 117),Z1969,Z1969⟩,⟨(R Z2874 u117 117),(R (R Z6010 u40 40) u104 104),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z459,(R Z4271 u90 90),Z6925,Z459⟩,⟨(R (R Z1205 u20 20) u23 23),Z5006,(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨(R u107 Z2240 107),(R Z5550 u93 93),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u92 Z3107 92),(R (R Z6214 u40 40) u104 104),(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨Z620,(R Z4422 u100 100),Z7271,Z620⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5251 u100 100),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2461,Z5651,Z2461,Z2461⟩,⟨Z3446,Z6434,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3780,Z6717,(R u1 Z45 1)⟩,⟨Z809,Z4781,Z7822,Z809⟩,⟨Z1771,(R Z5371 u90 90),Z1771,Z1771⟩,⟨Z2672,Z5838,Z2672,Z2672⟩⟩,⟨⟨(R u71 Z319 71),Z4024,Z6818,(R u71 Z319 71)⟩,⟨(R Z1044 u23 23),(R (R Z4938 u90 90) u93 93),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u71 Z2021 71),Z5492,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2930 u104 104) u128 128),Z6052,(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩⟩,⟨⟨Z493,(R Z4303 u90 90),(R (R Z7027 u40 40) u104 104),Z493⟩,⟨(R u84 Z1226 84),Z5048,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u107 Z2274 107),(R Z5576 u93 93),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z3260 u128 128),Z6268,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u30 Z664 30),(R Z4476 u100 100),(R (R Z7406 u40 40) u104 104),(R u30 Z664 30)⟩,⟨(R Z1578 u23 23),Z5296,(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨(R u121 Z2535 121),(R Z5680 u100 100),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3506,Z6484,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3828,Z6745,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z856 65),(R (R Z4814 u93 93) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1832,(R Z5398 u90 90),Z1832,Z1832⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5863 u117 117),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4076 u100 100),(R (R Z6851 u40 40) u104 104),(R u7 Z336 7)⟩,⟨(R u30 Z1090 30),Z4965,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2138,(R Z5511 u93 93),Z2138,Z2138⟩,⟨(R u121 Z2958 121),Z6110,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z550,Z4352,Z7075,Z550⟩,⟨Z1358,(R (R Z5204 u90 90) u117 117),Z1358,Z1358⟩,⟨(R Z2342 u110 110),(R Z5593 u100 100),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3337,(R (R Z6330 u40 40) u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z719 7),Z4562,Z7520,(R u7 Z719 7)⟩,⟨(R u30 Z1620 30),(R Z5316 u90 90),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2596,(R Z5699 u100 100),Z2596,Z2596⟩,⟨Z3613,Z6572,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3675,(R (R Z6634 u40 40) u104 104),(R u1 Z15 1)⟩,⟨Z774,Z4688,Z7641,Z774⟩,⟨(R u65 Z1704 65),(R (R Z5340 u90 90) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2634,Z5768,Z2634,Z2634⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3881,Z6773,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z942 u20 20) u23 23),(R Z4848 u100 100),(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨(R Z1922 u117 117),(R Z5418 u93 93),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2839,Z5976,Z2839,Z2839⟩⟩,⟨⟨(R u65 Z421 65),Z4244,(R (R Z6877 u40 40) u104 104),(R u65 Z421 65)⟩,⟨(R u71 Z1171 71),Z4988,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2222 107),(R Z5534 u93 93),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u121 Z3055 121),Z6168,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z587,(R (R Z4405 u93 93) u117 117),Z7185,Z587⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5235 u100 100),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u107 Z2433 107),Z5632,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3418,Z6394,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,(R (R Z6680 u40 40) u104 104),(R u65 Z32 65)⟩,⟨Z797,Z4741,(R (R Z7789 u40 40) u104 104),Z797⟩,⟨Z1755,(R (R Z5358 u90 90) u100 100),Z1755,Z1755⟩,⟨Z2659,Z5817,Z2659,Z2659⟩⟩,⟨⟨Z292,Z3984,Z6803,Z292⟩,⟨(R u92 (R u84 Z1005 84) 92),Z4896,(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨(R Z1975 u110 110),(R Z5446 u100 100),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2878,Z6020,Z2878,Z2878⟩⟩,⟨⟨Z465,(R Z4276 u90 90),Z6939,Z465⟩,⟨Z1210,Z5014,Z1210,Z1210⟩,⟨Z2254,(R (R Z5562 u93 93) u117 117),Z2254,Z2254⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6226,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z629,Z4448,(R (R Z7285 u40 40) u104 104),Z629⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5256 u100 100),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z5658 u100 100),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3470,Z6444,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3787,Z6722,(R u65 Z65 65)⟩,⟨(R u1 Z817 1),(R Z4786 u90 90),(R (R Z7826 u40 40) u104 104),(R u1 Z817 1)⟩,⟨(R Z1790 u43 43),(R Z5377 u90 90),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2680,Z5842,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z324 71),(R Z4034 u117 117),Z6823,(R u71 Z324 71)⟩,⟨(R Z1070 u93 93),(R Z4942 u90 90),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u57 Z2089 57),Z5496,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2946 57),Z6060,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4308 u90 90),(R (R Z7048 u40 40) u104 104),(R Z515 u43 43)⟩,⟨Z1235,Z5055,Z1235,Z1235⟩,⟨Z2281,(R Z5580 u93 93),Z2281,Z2281⟩,⟨Z3318,Z6284,Z3318,Z3318⟩⟩,⟨⟨Z689,(R Z4490 u100 100),Z7459,Z689⟩,⟨Z1597,Z5302,Z1597,Z1597⟩,⟨(R u121 Z2548 121),(R Z5686 u100 100),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3545,Z6500,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z141,Z3833,Z6751,Z141⟩,⟨(R Z885 u20 20),(R Z4823 u93 93),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1839 u40 40),(R Z5402 u90 90),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u126 Z2809 126),Z5867,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4112,Z6856,(R u7 Z342 7)⟩,⟨Z1109,(R Z4969 u93 93),Z1109,Z1109⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5516 u93 93),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2962 121),Z6120,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z557,Z4364,Z7079,Z557⟩,⟨(R Z1365 u28 28),(R Z5208 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2347,(R Z5597 u100 100),Z2347,Z2347⟩,⟨Z3352,Z6344,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z725 7),Z4585,(R (R Z7541 u40 40) u104 104),(R u7 Z725 7)⟩,⟨Z1640,(R Z5322 u90 90),Z1640,Z1640⟩,⟨Z2607,(R (R Z5703 u100 100) u117 117),Z2607,Z2607⟩,⟨Z3644,(R (R Z6584 u40 40) u104 104),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3710,Z6648,(R u65 Z19 65)⟩,⟨Z779,(R Z4696 u117 117),Z7672,Z779⟩,⟨Z1718,(R Z5345 u90 90),Z1718,Z1718⟩,⟨Z2643,Z5773,Z2643,Z2643⟩⟩,⟨⟨Z265,Z3895,(R (R Z6788 u40 40) u104 104),Z265⟩,⟨(R u84 Z947 84),Z4861,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5423 u93 93),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z2857,Z5986,Z2857,Z2857⟩⟩,⟨⟨(R u65 Z430 65),(R Z4256 u90 90),Z6886,(R u65 Z430 65)⟩,⟨Z1177,(R Z4992 u100 100),Z1177,Z1177⟩,⟨(R u107 Z2228 107),(R Z5539 u93 93),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u121 Z3059 121),Z6184,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u92 Z591 92),(R Z4410 u93 93),Z7200,(R u92 Z591 92)⟩,⟨(R u92 (R u84 Z1440 84) 92),Z5241,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R u107 Z2438 107),(R Z5639 u117 117),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3427,Z6408,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3760,(R (R Z6688 u40 40) u104 104),(R u1 Z36 1)⟩,⟨Z801,Z4750,(R (R Z7803 u40 40) u104 104),Z801⟩,⟨(R Z1759 u100 100),(R (R Z5362 u90 90) u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2663,Z5827,Z2663,Z2663⟩⟩,⟨⟨Z296,(R Z3996 u93 93),Z6810,Z296⟩,⟨(R u84 Z1012 84),Z4902,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u7 Z1992 7),(R Z5452 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),Z6032,(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z479,(R Z4292 u90 90),Z6944,Z479⟩,⟨Z1217,Z5030,Z1217,Z1217⟩,⟨Z2258,(R Z5566 u93 93),Z2258,Z2258⟩,⟨Z3211,Z6236,Z3211,Z3211⟩⟩,⟨⟨(R Z650 u93 93),Z4462,Z7300,(R Z650 u93 93)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5267,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R Z5664 u100 100),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3489,Z6460,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3805,Z6728,(R u65 Z69 65)⟩,⟨(R u65 Z840 65),(R Z4793 u90 90),(R (R Z7836 u40 40) u104 104),(R u65 Z840 65)⟩,⟨(R u107 Z1808 107),(R Z5381 u90 90),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u84 Z2696 84),Z5854,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4058 u90 90),Z6828,(R u71 Z328 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4947 u90 90),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u121 Z2117 121),Z5502,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2950 121),(R (R Z6082 u40 40) u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u107 Z526 107),(R Z4315 u93 93),Z7053,(R u107 Z526 107)⟩,⟨(R u121 Z1276 121),(R Z5195 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2313,(R Z5584 u93 93),Z2313,Z2313⟩,⟨Z3322,Z6296,Z3322,Z3322⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z4500 u100 100) u117 117),(R (R Z7474 u40 40) u104 104),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1602 u93 93),(R Z5307 u117 117),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2576,(R Z5690 u100 100),Z2576,Z2576⟩,⟨Z3550,(R (R Z6514 u40 40) u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z163,Z3854,Z6757,Z163⟩,⟨(R u84 Z891 84),Z4828,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1876,(R Z5406 u90 90),Z1876,Z1876⟩,⟨(R u126 Z2816 126),(R Z5871 u117 117),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4192 u90 90),Z6862,(R u71 Z365 71)⟩,⟨Z1121,(R (R Z4975 u93 93) u117 117),Z1121,Z1121⟩,⟨Z2164,(R Z5520 u93 93),Z2164,Z2164⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6128,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4376 u93 93) u100 100),(R (R Z7113 u40 40) u104 104),(R Z572 u28 28)⟩,⟨(R u92 Z1372 92),(R Z5222 u93 93),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2409,Z5607,Z2409,Z2409⟩,⟨Z3373,Z6356,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z740 71),Z4645,(R (R Z7557 u40 40) u104 104),(R u71 Z740 71)⟩,⟨(R u1 Z1663 1),(R (R Z5327 u90 90) u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2612,(R Z5707 u100 100),Z2612,Z2612⟩,⟨Z3651,Z6594,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3661,(R (R Z6612 u40 40) u104 104),(R u1 Z4 1)⟩,⟨(R u71 Z749 71),Z4662,(R (R Z7607 u40 40) u104 104),(R u71 Z749 71)⟩,⟨(R u65 Z1689 65),(R (R Z5333 u90 90) u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2623,Z5736,Z2623,Z2623⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3862,Z6762,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z906 84),(R Z4839 u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1897,(R Z5411 u90 90),Z1897,Z1897⟩,⟨Z2827,Z5960,Z2827,Z2827⟩⟩,⟨⟨(R u1 Z389 1),(R Z4207 u100 100),Z6868,(R u1 Z389 1)⟩,⟨(R Z1128 u94 94),Z4980,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2187 u110 110),(R (R Z5526 u93 93) u100 100),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u57 Z3022 57),Z6144,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z577,(R Z4392 u93 93),(R (R Z7158 u40 40) u104 104),Z577⟩,⟨Z1384,(R Z5228 u93 93),Z1384,Z1384⟩,⟨(R Z2426 u43 43),Z5615,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3384,Z6372,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3737,Z6660,(R u65 Z25 65)⟩,⟨Z787,Z4708,(R (R Z7723 u40 40) u104 104),Z787⟩,⟨Z1726,(R Z5350 u90 90),Z1726,Z1726⟩,⟨Z2649,Z5780,Z2649,Z2649⟩⟩,⟨⟨Z271,Z3955,Z6794,Z271⟩,⟨Z969,Z4883,Z969,Z969⟩,⟨Z1956,(R Z5430 u93 93),Z1956,Z1956⟩,⟨Z2869,Z6000,Z2869,Z2869⟩⟩,⟨⟨Z453,(R (R Z4266 u90 90) u100 100),Z6899,Z453⟩,⟨Z1202,(R Z5000 u100 100),Z1202,Z1202⟩,⟨(R u107 Z2237 107),(R (R Z5547 u93 93) u117 117),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6204,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z609,(R Z4417 u93 93),(R (R Z7260 u40 40) u104 104),Z609⟩,⟨Z1464,(R Z5247 u100 100),Z1464,Z1464⟩,⟨(R u107 Z2446 107),(R Z5647 u117 117),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3439,Z6428,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3775,Z6708,(R u1 Z41 1)⟩,⟨Z806,Z4774,Z7814,Z806⟩,⟨(R Z1764 u100 100),(R Z5368 u90 90),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2668,(R Z5833 u117 117),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z313 7),Z4010,Z6815,(R u7 Z313 7)⟩,⟨Z1023,Z4926,Z1023,Z1023⟩,⟨(R u71 Z2016 71),Z5487,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2926 u128 128),Z6044,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R Z489 u90 90),(R (R Z4298 u90 90) u117 117),Z6990,(R Z489 u90 90)⟩,⟨Z1223,Z5045,Z1223,Z1223⟩,⟨(R u107 Z2269 107),(R (R Z5573 u93 93) u117 117),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3257,Z6260,Z3257,Z3257⟩⟩,⟨⟨(R u30 Z655 30),(R Z4473 u100 100),(R (R Z7372 u40 40) u104 104),(R u30 Z655 30)⟩,⟨Z1566,Z5287,Z1566,Z1566⟩,⟨(R u57 Z2512 57),(R Z5669 u100 100),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3501,(R (R Z6476 u40 40) u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3824,Z6739,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z851 65),(R Z4799 u93 93),(R (R Z7846 u40 40) u104 104),(R u65 Z851 65)⟩,⟨Z1826,(R Z5395 u90 90),Z1826,Z1826⟩,⟨(R u84 Z2710 84),Z5860,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4068 u93 93),Z6838,(R u71 Z333 71)⟩,⟨Z1082,(R Z4952 u93 93),Z1082,Z1082⟩,⟨(R u121 Z2126 121),Z5507,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2955 121),Z6100,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z546,Z4342,Z7066,Z546⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5201 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2321 u61 61),(R Z5590 u100 100),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3327,Z6320,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z713 7),Z4530,Z7506,(R u7 Z713 7)⟩,⟨(R u30 Z1608 30),(R (R Z5313 u90 90) u93 93),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2589,(R Z5695 u100 100),Z2589,Z2589⟩,⟨Z3591,Z6526,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3670,Z6622,(R u1 Z10 1)⟩,⟨Z765,(R Z4679 u117 117),(R (R Z7623 u40 40) u104 104),Z765⟩,⟨(R u65 Z1698 65),(R (R Z5337 u90 90) u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2631,Z5746,Z2631,Z2631⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3868,Z6770,(R u71 (R u65 Z221 65) 71)⟩,⟨Z932,(R Z4844 u100 100),Z932,Z932⟩,⟨Z1908,(R Z5415 u90 90),Z1908,Z1908⟩,⟨Z2833,Z5970,Z2833,Z2833⟩⟩,⟨⟨(R u1 Z402 1),(R Z4239 u117 117),(R (R Z6874 u40 40) u104 104),(R u1 Z402 1)⟩,⟨(R u71 Z1165 71),Z4985,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2219 107),(R (R Z5530 u93 93) u100 100),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u121 Z3045 121),Z6154,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z583,(R Z4400 u93 93),(R (R Z7166 u40 40) u104 104),Z583⟩,⟨(R u92 Z1426 92),(R Z5232 u93 93),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2430,(R Z5628 u117 117),Z2430,Z2430⟩,⟨Z3390,(R (R Z6384 u40 40) u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3753,(R (R Z6674 u40 40) u104 104),(R u65 Z29 65)⟩,⟨Z794,(R Z4735 u90 90),(R (R Z7782 u40 40) u104 104),Z794⟩,⟨Z1743,(R (R Z5355 u90 90) u100 100),Z1743,Z1743⟩,⟨Z2656,Z5786,Z2656,Z2656⟩⟩,⟨⟨Z289,Z3974,Z6799,Z289⟩,⟨(R u84 Z1002 84),Z4892,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1971 u104 104) u110 110),Z5442,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R Z2875 u117 117),(R (R Z6012 u40 40) u104 104),(R Z2875 u117 117),(R Z2875 u117 117)⟩⟩,⟨⟨Z460,(R Z4273 u90 90),Z6928,Z460⟩,⟨(R Z1206 u23 23),Z5007,(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨(R u107 Z2241 107),(R Z5559 u93 93),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u92 Z3117 92),(R (R Z6216 u40 40) u104 104),(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨Z621,(R Z4424 u100 100),(R (R Z7273 u40 40) u104 104),Z621⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5252 u100 100),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z5653 u100 100),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3447,Z6436,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3782,Z6718,(R u65 Z62 65)⟩,⟨Z810,Z4782,(R (R Z7823 u40 40) u104 104),Z810⟩,⟨(R Z1787 u43 43),(R Z5372 u90 90),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2674,(R Z5839 u117 117),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z320 71),Z4025,Z6820,(R u71 Z320 71)⟩,⟨(R Z1046 u23 23),(R Z4939 u90 90),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u71 Z2022 71),Z5493,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2939 57),Z6054,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z496,(R Z4304 u90 90),Z7036,Z496⟩,⟨(R u84 Z1227 84),Z5050,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u107 Z2275 107),(R (R Z5577 u93 93) u117 117),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z3261 u128 128),Z6272,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z679,(R Z4484 u100 100),(R (R Z7418 u40 40) u104 104),Z679⟩,⟨Z1586,Z5297,Z1586,Z1586⟩,⟨(R u121 Z2541 121),(R Z5681 u100 100),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3517,Z6486,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3829,Z6746,(R u71 (R u65 Z125 65) 71)⟩,⟨Z859,(R Z4819 u93 93),Z859,Z859⟩,⟨Z1833,(R (R Z5399 u90 90) u117 117),Z1833,Z1833⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5864 u117 117),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z337 7),Z4082,Z6852,(R u7 Z337 7)⟩,⟨Z1103,(R Z4966 u93 93),Z1103,Z1103⟩,⟨Z2140,(R Z5513 u93 93),Z2140,Z2140⟩,⟨(R u121 Z2959 121),Z6112,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z551,Z4358,Z7076,Z551⟩,⟨Z1361,(R Z5205 u90 90),Z1361,Z1361⟩,⟨(R Z2344 u110 110),(R (R Z5594 u100 100) u117 117),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3339,(R (R Z6332 u40 40) u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z720 7),Z4566,Z7532,(R u7 Z720 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5317 u90 90),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2598,(R Z5700 u100 100),Z2598,Z2598⟩,⟨Z3618,Z6576,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3677,(R (R Z6636 u40 40) u104 104),(R u1 Z16 1)⟩,⟨Z775,Z4691,Z7661,Z775⟩,⟨Z1706,(R Z5341 u90 90),Z1706,Z1706⟩,⟨Z2635,(R Z5770 u117 117),Z2635,Z2635⟩⟩,⟨⟨Z247,Z3882,(R (R Z6774 u40 40) u104 104),Z247⟩,⟨(R Z943 u23 23),Z4849,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R Z1923 u117 117),(R (R Z5419 u93 93) u100 100),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R Z2848 u23 23),Z5978,(R Z2848 u23 23),(R Z2848 u23 23)⟩⟩,⟨⟨(R u65 Z422 65),Z4246,Z6879,(R u65 Z422 65)⟩,⟨(R u71 Z1172 71),Z4989,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2223 107),(R Z5535 u93 93),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6172,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u92 Z588 92),(R (R Z4406 u93 93) u117 117),(R (R Z7197 u40 40) u104 104),(R u92 Z588 92)⟩,⟨(R u92 (R u84 Z1437 84) 92),Z5236,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R u107 Z2434 107),Z5633,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3422,Z6396,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3757,(R (R Z6682 u40 40) u104 104),(R u65 Z33 65)⟩,⟨Z798,Z4744,(R (R Z7790 u40 40) u104 104),Z798⟩,⟨Z1756,(R (R (R Z5359 u90 90) u100 100) u117 117),Z1756,Z1756⟩,⟨Z2660,Z5823,Z2660,Z2660⟩⟩,⟨⟨Z293,(R Z3986 u90 90),Z6805,Z293⟩,⟨(R u92 (R u84 Z1007 84) 92),(R Z4898 u117 117),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z5447 u100 100),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z2885,Z6022,Z2885,Z2885⟩⟩,⟨⟨Z467,(R Z4283 u90 90),Z6940,Z467⟩,⟨Z1212,Z5015,Z1212,Z1212⟩,⟨Z2255,(R Z5563 u93 93),Z2255,Z2255⟩,⟨(R u126 Z3197 126),Z6228,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z632,Z4450,Z7289,Z632⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5257 u100 100),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2487,(R (R Z5659 u100 100) u117 117),Z2487,Z2487⟩,⟨Z3471,Z6448,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3789,Z6724,(R u65 Z66 65)⟩,⟨(R u1 Z823 1),(R (R Z4787 u90 90) u100 100),(R (R Z7833 u40 40) u104 104),(R u1 Z823 1)⟩,⟨(R Z1791 u43 43),(R (R Z5378 u90 90) u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2683,(R Z5848 u117 117),Z2683,Z2683⟩⟩,⟨⟨(R u71 Z325 71),Z4038,(R (R Z6824 u40 40) u104 104),(R u71 Z325 71)⟩,⟨(R Z1072 u117 117),(R Z4944 u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2102 57),Z5498,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2947 57),Z6068,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4309 u90 90),Z7049,(R Z517 u43 43)⟩,⟨(R u57 Z1239 57),Z5056,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2294 u100 100),(R (R Z5581 u93 93) u117 117),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3319,Z6286,Z3319,Z3319⟩⟩,⟨⟨(R Z699 u94 94),(R Z4492 u100 100),(R (R Z7463 u40 40) u104 104),(R Z699 u94 94)⟩,⟨Z1598,(R Z5303 u117 117),Z1598,Z1598⟩,⟨(R Z2556 u117 117),(R Z5687 u100 100),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3546,Z6502,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z156,Z3835,Z6752,Z156⟩,⟨(R Z887 u20 20),(R Z4824 u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1843 u40 40),(R Z5403 u90 90),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u126 Z2812 126),Z5868,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4114,Z6857,(R u71 Z361 71)⟩,⟨Z1112,(R Z4971 u93 93),Z1112,Z1112⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5517 u93 93) u117 117),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2963 121),Z6122,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z559,(R Z4371 u93 93),Z7080,Z559⟩,⟨(R u92 Z1368 92),(R Z5210 u100 100),(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨Z2401,Z5598,Z2401,Z2401⟩,⟨Z3353,Z6348,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z733 71),Z4587,Z7542,(R u71 Z733 71)⟩,⟨(R u92 Z1649 92),(R (R Z5323 u90 90) u117 117),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2608,(R (R Z5704 u100 100) u117 117),Z2608,Z2608⟩,⟨Z3645,Z6586,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3712,Z6650,(R u65 Z20 65)⟩,⟨Z780,Z4698,Z7683,Z780⟩,⟨Z1720,(R Z5346 u90 90),Z1720,Z1720⟩,⟨Z2644,Z5776,Z2644,Z2644⟩⟩,⟨⟨Z267,Z3899,Z6789,Z267⟩,⟨(R u84 Z948 84),Z4862,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1946 u40 40) u46 46),(R Z5424 u93 93),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨Z2858,Z5988,Z2858,Z2858⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4259 u90 90) u93 93),Z6894,(R u65 Z431 65)⟩,⟨Z1182,(R Z4994 u100 100),Z1182,Z1182⟩,⟨(R u107 Z2233 107),(R Z5540 u93 93),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6188,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u92 Z592 92),(R Z4411 u93 93),Z7208,(R u92 Z592 92)⟩,⟨(R u92 (R Z1443 u90 90) 92),(R Z5243 u117 117),(R u92 (R Z1443 u90 90) 92),(R u92 (R Z1443 u90 90) 92)⟩,⟨(R u107 Z2439 107),Z5641,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3428,Z6416,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3761,Z6694,(R u1 Z37 1)⟩,⟨Z802,(R Z4768 u90 90),(R (R Z7808 u40 40) u104 104),Z802⟩,⟨(R Z1760 u100 100),(R Z5363 u90 90),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2664,(R Z5828 u117 117),Z2664,Z2664⟩⟩,⟨⟨Z297,Z3998,Z6811,Z297⟩,⟨(R u92 (R u84 Z1013 84) 92),Z4903,(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R u7 Z1993 7),(R Z5453 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2905,Z6036,Z2905,Z2905⟩⟩,⟨⟨Z481,(R Z4294 u90 90),Z6953,Z481⟩,⟨(R u84 Z1219 84),Z5040,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2259,(R (R Z5568 u93 93) u117 117),Z2259,Z2259⟩,⟨Z3231,Z6240,Z3231,Z3231⟩⟩,⟨⟨(R Z651 u93 93),Z4464,Z7303,(R Z651 u93 93)⟩,⟨Z1553,Z5270,Z1553,Z1553⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z5665 u100 100),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3491,Z6464,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3806,Z6730,(R u65 Z70 65)⟩,⟨(R u65 Z843 65),(R (R Z4795 u90 90) u117 117),Z7842,(R u65 Z843 65)⟩,⟨(R Z1814 u100 100),(R Z5390 u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u84 Z2699 84),Z5855,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4059 u90 90),Z6830,(R u71 Z329 71)⟩,⟨Z1076,(R (R Z4948 u90 90) u117 117),Z1076,Z1076⟩,⟨(R u121 Z2119 121),(R Z5503 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2951 121),(R (R Z6084 u40 40) u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u107 Z529 107),(R Z4316 u93 93),Z7060,(R u107 Z529 107)⟩,⟨(R u121 Z1277 121),(R (R Z5196 u90 90) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5585 u93 93),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3323,Z6300,Z3323,Z3323⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4504 u100 100),(R (R Z7479 u40 40) u104 104),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1603 u93 93),(R Z5308 u117 117),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z5691 u100 100),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3564,(R (R Z6516 u40 40) u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3858,Z6758,(R Z164 u20 20)⟩,⟨(R u84 Z894 84),Z4832,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1879,(R Z5407 u90 90),Z1879,Z1879⟩,⟨(R u126 Z2818 126),Z5872,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4196,Z6863,(R u71 Z366 71)⟩,⟨(R Z1123 u94 94),(R Z4976 u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2166,(R (R Z5521 u93 93) u100 100),Z2166,Z2166⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6134,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z573,(R Z4379 u93 93),(R (R Z7123 u40 40) u104 104),Z573⟩,⟨(R u92 Z1373 92),(R (R Z5223 u93 93) u100 100),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2411,Z5610,Z2411,Z2411⟩,⟨Z3375,Z6358,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z742 71),Z4646,(R (R Z7559 u40 40) u104 104),(R u71 Z742 71)⟩,⟨(R u1 Z1668 1),(R (R (R Z5328 u90 90) u93 93) u100 100),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2613,(R Z5713 u117 117),Z2613,Z2613⟩,⟨Z3653,Z6596,Z3653,Z3653⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3663,Z6616,(R u1 Z5 1)⟩,⟨(R u71 Z751 71),Z4666,Z7612,(R u71 Z751 71)⟩,⟨(R u65 Z1692 65),(R (R Z5334 u90 90) u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2625,Z5741,Z2625,Z2625⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3863,Z6766,(R u7 (R u1 Z205 1) 7)⟩,⟨Z909,(R Z4841 u100 100),Z909,Z909⟩,⟨Z1898,(R (R Z5412 u90 90) u117 117),Z1898,Z1898⟩,⟨Z2828,Z5962,Z2828,Z2828⟩⟩,⟨⟨(R u1 Z392 1),(R Z4208 u100 100),(R (R Z6869 u40 40) u104 104),(R u1 Z392 1)⟩,⟨(R u71 Z1158 71),Z4981,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2188 u110 110),(R (R Z5527 u93 93) u100 100),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u57 Z3029 57),Z6148,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u92 Z578 92),(R Z4396 u93 93),(R (R Z7163 u40 40) u104 104),(R u92 Z578 92)⟩,⟨Z1386,(R Z5229 u93 93),Z1386,Z1386⟩,⟨(R Z2427 u43 43),Z5616,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3385,Z6376,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3738,Z6664,(R u65 Z26 65)⟩,⟨Z788,(R Z4709 u117 117),(R (R Z7725 u40 40) u104 104),Z788⟩,⟨Z1728,(R Z5351 u90 90),Z1728,Z1728⟩,⟨Z2651,Z5782,Z2651,Z2651⟩⟩,⟨⟨Z285,(R Z3959 u117 117),Z6795,Z285⟩,⟨(R u92 (R u84 Z998 84) 92),Z4887,(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z1957,Z5435,Z1957,Z1957⟩,⟨(R Z2872 u117 117),Z6004,(R Z2872 u117 117),(R Z2872 u117 117)⟩⟩,⟨⟨Z454,(R (R Z4267 u90 90) u100 100),(R (R Z6912 u40 40) u104 104),Z454⟩,⟨(R (R Z1203 u20 20) u23 23),Z5002,(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨(R u107 Z2238 107),(R Z5548 u93 93),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6208,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z615,(R Z4419 u93 93),Z7262,Z615⟩,⟨(R Z1473 u61 61),(R Z5248 u100 100),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2451,(R Z5648 u117 117),Z2451,Z2451⟩,⟨Z3443,(R (R Z6430 u40 40) u104 104),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3776,Z6714,(R u1 Z43 1)⟩,⟨Z807,Z4777,Z7817,Z807⟩,⟨Z1765,(R (R Z5369 u90 90) u117 117),Z1765,Z1765⟩,⟨Z2669,(R Z5834 u117 117),Z2669,Z2669⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z4012,Z6816,(R (R u7 Z317 7) u23 23)⟩,⟨Z1032,Z4935,Z1032,Z1032⟩,⟨(R u71 Z2018 71),Z5488,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2928 u104 104) u128 128),Z6046,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4299 u90 90) u117 117),(R (R Z7011 u40 40) u104 104),(R Z490 u90 90)⟩,⟨Z1224,Z5046,Z1224,Z1224⟩,⟨(R u107 Z2271 107),(R Z5574 u93 93),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3258 u128 128),Z6262,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z657,(R Z4474 u100 100),(R (R Z7390 u40 40) u104 104),Z657⟩,⟨(R Z1574 u23 23),(R Z5288 u117 117),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R u57 Z2515 57),(R Z5670 u100 100),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3503,Z6478,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3826,Z6741,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z853 65),Z4812,(R (R Z7848 u40 40) u104 104),(R u65 Z853 65)⟩,⟨Z1827,(R Z5396 u90 90),Z1827,Z1827⟩,⟨(R Z2713 u100 100),Z5861,(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨Z334,Z4069,Z6849,Z334⟩,⟨(R u30 Z1087 30),Z4953,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u121 Z2128 121),(R (R Z5509 u93 93) u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2956 121),Z6104,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z547,Z4347,Z7069,Z547⟩,⟨Z1341,(R Z5202 u90 90),Z1341,Z1341⟩,⟨Z2334,(R Z5591 u100 100),Z2334,Z2334⟩,⟨Z3328,Z6324,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z714 7),Z4532,Z7510,(R u7 Z714 7)⟩,⟨(R u30 Z1609 30),(R Z5314 u90 90),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2592,(R Z5696 u100 100),Z2592,Z2592⟩,⟨Z3609,Z6528,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3671,Z6628,(R u1 Z11 1)⟩,⟨Z770,Z4684,(R (R Z7625 u40 40) u104 104),Z770⟩,⟨(R u65 Z1700 65),(R (R Z5338 u90 90) u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2632,(R Z5748 u117 117),Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3875,Z6771,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z938 u20 20) u23 23),(R Z4846 u100 100),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨(R Z1920 u117 117),(R Z5416 u90 90),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2836,Z5972,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z415 65),(R Z4240 u117 117),(R (R Z6875 u40 40) u104 104),(R u65 Z415 65)⟩,⟨(R u71 Z1167 71),Z4986,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2220 107),(R (R Z5531 u93 93) u100 100),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u121 Z3046 121),Z6162,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u92 Z584 92),(R Z4403 u93 93),Z7173,(R u92 Z584 92)⟩,⟨(R u92 Z1427 92),(R Z5233 u93 93),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2431,Z5629,Z2431,Z2431⟩,⟨Z3413,Z6386,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3754,(R (R Z6676 u40 40) u104 104),(R u65 Z30 65)⟩,⟨Z795,(R Z4737 u93 93),(R (R Z7787 u40 40) u104 104),Z795⟩,⟨Z1744,(R (R Z5356 u90 90) u100 100),Z1744,Z1744⟩,⟨Z2657,Z5787,Z2657,Z2657⟩⟩,⟨⟨Z290,Z3976,Z6800,Z290⟩,⟨(R u84 Z1003 84),Z4893,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z5443 u100 100),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z2876,Z6014,Z2876,Z2876⟩⟩,⟨⟨Z461,(R Z4274 u90 90),Z6930,Z461⟩,⟨(R (R Z1207 u20 20) u23 23),Z5009,(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,⟨Z2242,(R Z5560 u93 93),Z2242,Z2242⟩,⟨(R Z3118 u128 128),Z6218,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z623,Z4430,Z7275,Z623⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5253 u100 100),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5655 u100 100),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3449,Z6440,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3784,Z6719,(R u65 Z63 65)⟩,⟨Z811,Z4783,(R (R Z7824 u40 40) u104 104),Z811⟩,⟨Z1788,(R Z5375 u90 90),Z1788,Z1788⟩,⟨Z2677,Z5840,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z321 71),Z4026,Z6821,(R u71 Z321 71)⟩,⟨(R Z1047 u23 23),(R (R Z4940 u90 90) u100 100),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R u71 Z2023 71),Z5494,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2940 57),Z6056,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z499,(R Z4306 u90 90),Z7037,Z499⟩,⟨Z1228,(R Z5053 u117 117),Z1228,Z1228⟩,⟨(R u107 Z2278 107),(R Z5578 u93 93),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3263,(R (R Z6276 u40 40) u104 104),Z3263,Z3263⟩⟩,⟨⟨Z680,(R Z4486 u100 100),(R (R Z7439 u40 40) u104 104),Z680⟩,⟨Z1588,(R Z5299 u117 117),Z1588,Z1588⟩,⟨(R u121 Z2542 121),(R Z5682 u100 100),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3519,Z6488,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3830,Z6748,(R u71 (R u65 Z126 65) 71)⟩,⟨Z864,(R Z4820 u93 93),Z864,Z864⟩,⟨Z1834,(R Z5400 u90 90),Z1834,Z1834⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5865 u117 117),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z339 7),Z4084,Z6853,(R u7 Z339 7)⟩,⟨Z1105,(R (R Z4967 u93 93) u100 100),Z1105,Z1105⟩,⟨Z2145,(R Z5514 u93 93),Z2145,Z2145⟩,⟨(R u121 Z2960 121),Z6114,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z553,Z4360,(R (R Z7077 u40 40) u104 104),Z553⟩,⟨(R Z1363 u28 28),(R Z5206 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2345 u110 110),(R Z5595 u100 100),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3341,Z6334,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z722 7),Z4582,(R (R Z7534 u40 40) u104 104),(R u7 Z722 7)⟩,⟨(R u92 Z1637 92),(R Z5320 u90 90),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨Z2602,(R Z5701 u100 100),Z2602,Z2602⟩,⟨Z3620,Z6580,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3707,Z6644,(R u1 Z17 1)⟩,⟨Z776,(R Z4693 u117 117),(R (R Z7668 u40 40) u104 104),Z776⟩,⟨Z1712,(R Z5342 u90 90),Z1712,Z1712⟩,⟨Z2640,Z5771,Z2640,Z2640⟩⟩,⟨⟨Z261,Z3883,Z6776,Z261⟩,⟨(R u84 Z944 84),Z4853,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1924,(R Z5420 u93 93),Z1924,Z1924⟩,⟨(R Z2850 u23 23),Z5980,(R Z2850 u23 23),(R Z2850 u23 23)⟩⟩,⟨⟨(R u65 Z424 65),Z4248,Z6880,(R u65 Z424 65)⟩,⟨(R u71 Z1174 71),Z4990,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2224 107),(R Z5537 u93 93),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u121 Z3057 121),Z6176,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u92 Z589 92),(R (R Z4407 u93 93) u117 117),Z7198,(R u92 Z589 92)⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5237,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2435,Z5635,Z2435,Z2435⟩,⟨Z3424,Z6400,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3758,(R (R Z6684 u40 40) u104 104),(R u65 Z34 65)⟩,⟨Z799,Z4745,Z7793,Z799⟩,⟨Z1757,(R (R Z5360 u90 90) u100 100),Z1757,Z1757⟩,⟨Z2661,(R Z5824 u117 117),Z2661,Z2661⟩⟩,⟨⟨Z294,(R Z3988 u90 90),Z6806,Z294⟩,⟨(R u92 (R u84 Z1010 84) 92),(R Z4899 u117 117),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨Z1977,(R Z5448 u100 100),Z1977,Z1977⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),Z6024,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z470,(R Z4286 u90 90),(R (R Z6941 u40 40) u104 104),Z470⟩,⟨(R u84 Z1213 84),Z5019,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2256,(R Z5564 u93 93),Z2256,Z2256⟩,⟨(R u126 Z3204 126),Z6232,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z646 u93 93),Z4452,Z7290,(R Z646 u93 93)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5258,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z5661 u100 100),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3472,Z6450,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3801,Z6725,(R u65 Z67 65)⟩,⟨(R u1 Z825 1),(R Z4789 u90 90),(R (R Z7834 u40 40) u104 104),(R u1 Z825 1)⟩,⟨(R u107 Z1802 107),(R Z5379 u90 90),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2693,Z5850,Z2693,Z2693⟩⟩,⟨⟨(R u71 Z326 71),Z4042,Z6826,(R u71 Z326 71)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z4945 u90 90),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5499 u117 117),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6076,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4311 u90 90),Z7050,(R Z518 u43 43)⟩,⟨(R u57 Z1242 57),(R Z5193 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2295,(R (R Z5582 u93 93) u117 117),Z2295,Z2295⟩,⟨Z3320,Z6288,Z3320,Z3320⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4494 u100 100),Z7467,(R (R Z701 u94 94) u110 110)⟩,⟨(R Z1600 u93 93),Z5304,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2560,(R Z5688 u100 100),Z2560,Z2560⟩,⟨Z3547,Z6508,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z159,Z3837,Z6755,Z159⟩,⟨(R Z888 u20 20),(R Z4825 u93 93),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1844 u40 40),(R (R Z5404 u90 90) u117 117),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u126 Z2813 126),(R Z5869 u117 117),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4116,(R (R Z6858 u40 40) u104 104),(R u71 Z362 71)⟩,⟨Z1115,(R Z4972 u93 93),Z1115,Z1115⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5518 u93 93),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2964 121),Z6124,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z561,(R Z4372 u93 93),(R (R Z7090 u40 40) u104 104),Z561⟩,⟨(R u92 Z1369 92),(R Z5218 u117 117),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2403,Z5602,Z2403,Z2403⟩,⟨Z3357,Z6352,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z736 71),(R Z4633 u117 117),(R (R Z7547 u40 40) u104 104),(R u71 Z736 71)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5325 u90 90),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2610,(R Z5705 u100 100),Z2610,Z2610⟩,⟨Z3647,Z6588,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3713,Z6652,(R u65 Z21 65)⟩,⟨Z782,Z4700,(R (R Z7707 u40 40) u104 104),Z782⟩,⟨Z1723,(R Z5347 u90 90),Z1723,Z1723⟩,⟨Z2645,Z5777,Z2645,Z2645⟩⟩,⟨⟨Z268,Z3915,Z6790,Z268⟩,⟨(R u84 Z950 84),Z4866,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5425 u93 93),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨Z2859,Z5994,Z2859,Z2859⟩⟩,⟨⟨Z440,(R (R Z4260 u90 90) u93 93),Z6895,Z440⟩,⟨Z1196,(R Z4996 u100 100),Z1196,Z1196⟩,⟨(R u107 Z2234 107),(R Z5541 u93 93),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3071,Z6192,Z3071,Z3071⟩⟩,⟨⟨Z594,(R Z4412 u93 93),(R (R Z7210 u40 40) u104 104),Z594⟩,⟨(R u30 Z1450 30),Z5244,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u107 Z2440 107),Z5642,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3430,Z6418,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3762,Z6696,(R u1 Z38 1)⟩,⟨Z803,(R Z4770 u93 93),(R (R Z7809 u40 40) u104 104),Z803⟩,⟨(R Z1761 u100 100),(R Z5365 u90 90),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2665,Z5829,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z304 7),(R Z4002 u100 100),Z6812,(R u7 Z304 7)⟩,⟨(R u92 (R u84 Z1014 84) 92),(R Z4921 u90 90),(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨(R u7 Z1995 7),Z5463,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2908,Z6038,Z2908,Z2908⟩⟩,⟨⟨Z484,(R Z4295 u90 90),Z6957,Z484⟩,⟨(R u84 Z1220 84),Z5042,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2260,(R Z5569 u93 93),Z2260,Z2260⟩,⟨(R (R Z3232 u61 61) u64 64),Z6244,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z652,Z4467,Z7305,Z652⟩,⟨Z1554,Z5274,Z1554,Z1554⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R Z5666 u100 100),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z3495,Z6468,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3808,Z6731,(R u65 Z71 65)⟩,⟨(R u65 Z845 65),(R Z4796 u90 90),(R (R Z7843 u40 40) u104 104),(R u65 Z845 65)⟩,⟨Z1820,(R Z5391 u90 90),Z1820,Z1820⟩,⟨(R u84 Z2701 84),(R Z5857 u117 117),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4060 u90 90),Z6832,(R u71 Z330 71)⟩,⟨Z1077,(R Z4949 u90 90),Z1077,Z1077⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5504 u117 117),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z2952 121),Z6092,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u107 Z535 107),Z4318,Z7061,(R u107 Z535 107)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5197 u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5586 u93 93),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3324,Z6304,Z3324,Z3324⟩⟩,⟨⟨Z705,(R Z4508 u100 100),(R (R Z7481 u40 40) u104 104),Z705⟩,⟨Z1604,(R Z5309 u117 117),Z1604,Z1604⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z5692 u100 100),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3570,Z6518,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3859,(R (R Z6759 u40 40) u104 104),(R Z165 u20 20)⟩,⟨Z897,Z4836,Z897,Z897⟩,⟨Z1885,(R (R Z5408 u90 90) u117 117),Z1885,Z1885⟩,⟨(R Z2821 u117 117),Z5954,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4199 u93 93),(R (R Z6864 u40 40) u104 104),(R u71 Z368 71)⟩,⟨(R Z1124 u94 94),(R Z4977 u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2177,(R (R Z5522 u93 93) u100 100),Z2177,Z2177⟩,⟨Z3018,Z6136,Z3018,Z3018⟩⟩,⟨⟨Z574,(R Z4384 u93 93),(R (R Z7140 u40 40) u104 104),Z574⟩,⟨(R u92 Z1375 92),(R Z5224 u93 93),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2415,Z5611,Z2415,Z2415⟩,⟨Z3376,Z6360,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z745 71),Z4650,Z7577,(R u71 Z745 71)⟩,⟨(R u1 Z1672 1),(R (R Z5329 u90 90) u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2618,Z5715,Z2618,Z2618⟩,⟨Z3654,Z6600,Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3666,Z6618,(R u1 Z6 1)⟩,⟨Z754,Z4670,(R (R Z7613 u40 40) u104 104),Z754⟩,⟨(R u65 Z1694 65),(R (R Z5335 u90 90) u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2626,Z5742,Z2626,Z2626⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3864,Z6767,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z915 u90 90),(R Z4842 u100 100),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1899,(R (R Z5413 u90 90) u117 117),Z1899,Z1899⟩,⟨Z2830,Z5964,Z2830,Z2830⟩⟩,⟨⟨(R u1 Z398 1),Z4232,Z6871,(R u1 Z398 1)⟩,⟨(R u71 Z1161 71),Z4983,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2216 107),(R (R (R Z5528 u93 93) u100 100) u117 117),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u57 Z3031 57),(R (R Z6150 u40 40) u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u92 Z580 92),(R Z4397 u93 93),(R (R Z7164 u40 40) u104 104),(R u92 Z580 92)⟩,⟨Z1393,(R Z5230 u93 93),Z1393,Z1393⟩,⟨(R u107 Z2428 107),Z5626,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3386,Z6380,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3739,Z6668,(R u65 Z27 65)⟩,⟨Z790,(R Z4716 u117 117),(R (R Z7771 u40 40) u104 104),Z790⟩,⟨Z1729,(R (R Z5352 u90 90) u100 100),Z1729,Z1729⟩,⟨Z2652,(R Z5783 u117 117),Z2652,Z2652⟩⟩,⟨⟨Z287,Z3966,Z6797,Z287⟩,⟨(R u84 Z1000 84),Z4888,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1960,Z5436,Z1960,Z1960⟩,⟨(R Z2873 u117 117),Z6008,(R Z2873 u117 117),(R Z2873 u117 117)⟩⟩,⟨⟨Z456,(R (R Z4268 u90 90) u100 100),Z6924,Z456⟩,⟨(R (R Z1204 u20 20) u23 23),Z5004,(R (R Z1204 u20 20) u23 23),(R (R Z1204 u20 20) u23 23)⟩,⟨(R u107 Z2239 107),(R Z5549 u93 93),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u92 Z3106 92),Z6212,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨Z618,(R Z4420 u93 93),(R (R Z7267 u40 40) u104 104),Z618⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5250 u100 100),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2454,(R Z5649 u117 117),Z2454,Z2454⟩,⟨Z3445,(R (R Z6432 u40 40) u104 104),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3778,Z6715,(R u1 Z44 1)⟩,⟨Z808,(R Z4780 u117 117),(R (R Z7818 u40 40) u104 104),Z808⟩,⟨Z1768,(R Z5370 u90 90),Z1768,Z1768⟩,⟨Z2671,Z5836,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z318 71),Z4022,Z6817,(R u71 Z318 71)⟩,⟨Z1041,(R Z4937 u90 90),Z1041,Z1041⟩,⟨(R u71 Z2019 71),(R Z5490 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2929 u104 104) u128 128),Z6048,(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩⟩,⟨⟨(R Z492 u90 90),(R (R Z4300 u90 90) u117 117),(R (R Z7017 u40 40) u104 104),(R Z492 u90 90)⟩,⟨(R u84 Z1225 84),(R Z5047 u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u107 Z2272 107),(R Z5575 u93 93),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3259 u128 128),Z6264,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z663,(R Z4475 u100 100),Z7397,Z663⟩,⟨(R Z1577 u23 23),Z5291,(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨(R u57 Z2518 57),(R Z5671 u100 100),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3505,Z6480,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3827,(R (R Z6743 u40 40) u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z854 65),(R Z4813 u93 93),Z7852,(R u65 Z854 65)⟩,⟨Z1828,(R Z5397 u90 90),Z1828,Z1828⟩,⟨Z2735,Z5862,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z335 7),Z4072,Z6850,(R u7 Z335 7)⟩,⟨Z1088,Z4964,Z1088,Z1088⟩,⟨Z2136,(R Z5510 u93 93),Z2136,Z2136⟩,⟨(R u121 Z2957 121),Z6108,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z548,Z4348,Z7074,Z548⟩,⟨Z1355,(R Z5203 u90 90),Z1355,Z1355⟩,⟨Z2336,(R Z5592 u100 100),Z2336,Z2336⟩,⟨Z3335,Z6328,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z716 7),Z4548,Z7516,(R u7 Z716 7)⟩,⟨Z1614,(R (R Z5315 u90 90) u100 100),Z1614,Z1614⟩,⟨Z2593,(R (R Z5698 u100 100) u117 117),Z2593,Z2593⟩,⟨Z3610,Z6532,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3672,Z6632,(R u1 Z13 1)⟩,⟨Z771,Z4686,Z7629,Z771⟩,⟨(R u65 Z1701 65),(R (R Z5339 u90 90) u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2633,Z5767,Z2633,Z2633⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3880,Z6772,(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z940 u20 20) u23 23),(R Z4847 u100 100),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨(R Z1921 u117 117),(R Z5417 u90 90),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2837,Z5974,Z2837,Z2837⟩⟩,⟨⟨(R u65 Z418 65),Z4243,(R (R Z6876 u40 40) u104 104),(R u65 Z418 65)⟩,⟨(R u71 Z1169 71),(R Z4987 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2221 107),(R Z5532 u93 93),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6164,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u92 Z586 92),(R Z4404 u93 93),Z7179,(R u92 Z586 92)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z5234 u93 93),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u107 Z2432 107),Z5631,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3415,Z6392,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3755,(R (R Z6678 u40 40) u104 104),(R u65 Z31 65)⟩,⟨Z796,(R Z4739 u100 100),(R (R Z7788 u40 40) u104 104),Z796⟩,⟨Z1746,(R (R Z5357 u90 90) u100 100),Z1746,Z1746⟩,⟨Z2658,Z5788,Z2658,Z2658⟩⟩,⟨⟨Z291,Z3982,(R (R Z6801 u40 40) u104 104),Z291⟩,⟨(R u92 (R u84 Z1004 84) 92),Z4895,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z5444 u100 100),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R Z2877 u117 117),Z6016,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨Z462,(R Z4275 u90 90),Z6938,Z462⟩,⟨(R u84 Z1209 84),Z5011,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2253,(R Z5561 u93 93),Z2253,Z2253⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6224,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z625,Z4437,(R (R Z7283 u40 40) u104 104),Z625⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5254 u100 100) u117 117),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z5657 u100 100),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3469,Z6442,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3786,Z6720,(R u65 Z64 65)⟩,⟨(R u1 Z814 1),(R (R Z4785 u90 90) u93 93),(R (R Z7825 u40 40) u104 104),(R u1 Z814 1)⟩,⟨(R Z1789 u43 43),(R Z5376 u90 90),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2678,Z5841,Z2678,Z2678⟩⟩,⟨⟨(R u71 Z322 71),Z4030,Z6822,(R u71 Z322 71)⟩,⟨(R Z1049 u23 23),(R Z4941 u90 90),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2083,(R Z5495 u117 117),Z2083,Z2083⟩,⟨(R u57 Z2945 57),Z6058,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z514,(R Z4307 u90 90),Z7046,Z514⟩,⟨Z1232,Z5054,Z1232,Z1232⟩,⟨Z2280,(R Z5579 u93 93),Z2280,Z2280⟩,⟨Z3317,Z6280,Z3317,Z3317⟩⟩,⟨⟨Z683,(R Z4488 u100 100),(R (R Z7456 u40 40) u104 104),Z683⟩,⟨Z1589,Z5301,Z1589,Z1589⟩,⟨(R u121 Z2547 121),(R Z5685 u100 100),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3524,Z6492,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3831,Z6749,(R u71 (R u65 Z127 65) 71)⟩,⟨Z882,(R (R Z4822 u93 93) u117 117),Z882,Z882⟩,⟨Z1838,(R Z5401 u90 90),Z1838,Z1838⟩,⟨(R (R Z2744 u54 54) u61 61),Z5866,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z340 7),Z4094,Z6855,(R u7 Z340 7)⟩,⟨Z1108,(R Z4968 u93 93),Z1108,Z1108⟩,⟨Z2151,(R Z5515 u93 93),Z2151,Z2151⟩,⟨(R u121 Z2961 121),Z6116,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z555,Z4362,Z7078,Z555⟩,⟨(R Z1364 u28 28),(R Z5207 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2346 u110 110),(R Z5596 u100 100),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3351,Z6340,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z723 7),Z4584,Z7535,(R u7 Z723 7)⟩,⟨(R u92 Z1638 92),(R Z5321 u90 90),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨Z2605,(R (R Z5702 u100 100) u117 117),Z2605,Z2605⟩,⟨Z3642,(R (R Z6582 u40 40) u104 104),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3708,Z6646,(R u1 Z18 1)⟩,⟨Z777,(R Z4695 u117 117),Z7671,Z777⟩,⟨Z1715,(R Z5344 u90 90),Z1715,Z1715⟩,⟨Z2642,Z5772,Z2642,Z2642⟩⟩,⟨⟨Z262,Z3885,Z6786,Z262⟩,⟨(R u84 Z945 84),(R Z4855 u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1931,(R Z5421 u93 93),Z1931,Z1931⟩,⟨Z2856,Z5984,Z2856,Z2856⟩⟩,⟨⟨(R u65 Z427 65),(R Z4255 u90 90),Z6883,(R u65 Z427 65)⟩,⟨(R u71 Z1175 71),(R Z4991 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2225 107),(R (R Z5538 u93 93) u117 117),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6180,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z590,(R (R Z4408 u93 93) u117 117),Z7199,Z590⟩,⟨(R u92 Z1439 92),Z5239,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨Z2437,Z5636,Z2437,Z2437⟩,⟨Z3425,Z6404,Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z35,Z3759,(R (R Z6686 u40 40) u104 104),Z35⟩,⟨Z800,Z4749,(R (R Z7798 u40 40) u104 104),Z800⟩,⟨Z1758,(R (R Z5361 u90 90) u100 100),Z1758,Z1758⟩,⟨Z2662,Z5826,Z2662,Z2662⟩⟩,⟨⟨Z295,(R Z3994 u93 93),Z6809,Z295⟩,⟨(R u92 (R u84 Z1011 84) 92),Z4901,(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨(R u7 Z1990 7),(R (R Z5450 u100 100) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6028,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z473,(R Z4291 u90 90),Z6942,Z473⟩,⟨(R u84 Z1215 84),Z5020,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2257,(R Z5565 u93 93),Z2257,Z2257⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6234,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R Z649 u93 93),Z4460,Z7299,(R Z649 u93 93)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5264 u117 117),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z5662 u100 100),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3488,Z6452,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3803,(R (R Z6726 u40 40) u104 104),(R u65 Z68 65)⟩,⟨(R u1 Z827 1),(R Z4792 u90 90),(R (R Z7835 u40 40) u104 104),(R u1 Z827 1)⟩,⟨(R u107 Z1805 107),(R Z5380 u90 90),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2694,Z5852,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z327 71),Z4046,Z6827,(R u71 Z327 71)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4946 u90 90),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 Z2115 121),Z5500,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2949 121),Z6080,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4313 u93 93),Z7051,(R Z519 u43 43)⟩,⟨(R u57 Z1248 57),(R (R Z5194 u90 90) u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2310,(R (R Z5583 u93 93) u117 117),Z2310,Z2310⟩,⟨Z3321,Z6292,Z3321,Z3321⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4496 u100 100),(R (R Z7469 u40 40) u104 104),(R (R Z702 u94 94) u110 110)⟩,⟨(R Z1601 u93 93),Z5306,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2570,(R (R Z5689 u100 100) u117 117),Z2570,Z2570⟩,⟨Z3548,Z6512,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3839,Z6756,(R Z162 u20 20)⟩,⟨Z889,(R Z4826 u100 100),Z889,Z889⟩,⟨Z1871,(R Z5405 u90 90),Z1871,Z1871⟩,⟨(R u126 Z2815 126),(R Z5870 u117 117),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4191 u90 90),Z6859,(R u71 Z363 71)⟩,⟨Z1118,(R Z4973 u93 93),Z1118,Z1118⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5519 u93 93),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6126,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z564,(R (R Z4374 u93 93) u100 100),(R (R Z7102 u40 40) u104 104),Z564⟩,⟨(R u92 Z1370 92),Z5221,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2404,Z5605,Z2404,Z2404⟩,⟨Z3372,Z6354,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z739 71),Z4644,Z7550,(R u71 Z739 71)⟩,⟨Z1659,(R Z5326 u90 90),Z1659,Z1659⟩,⟨Z2611,(R Z5706 u100 100),Z2611,Z2611⟩,⟨Z3649,Z6592,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R (R Z6654 u40 40) u104 104),(R u65 Z22 65)⟩,⟨Z783,Z4702,(R (R Z7713 u40 40) u104 104),Z783⟩,⟨Z1724,(R (R Z5348 u90 90) u117 117),Z1724,Z1724⟩,⟨Z2646,Z5778,Z2646,Z2646⟩⟩,⟨⟨Z269,Z3947,Z6791,Z269⟩,⟨(R u84 Z952 84),Z4867,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5427 u93 93) u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2860,Z5996,Z2860,Z2860⟩⟩,⟨⟨Z443,(R Z4262 u90 90),(R (R Z6896 u40 40) u104 104),Z443⟩,⟨Z1197,(R Z4997 u100 100),Z1197,Z1197⟩,⟨(R u107 Z2235 107),(R Z5544 u93 93),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6200,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z599,(R Z4415 u93 93),(R (R Z7222 u40 40) u104 104),Z599⟩,⟨(R u30 Z1455 30),Z5245,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2441,(R Z5643 u117 117),Z2441,Z2441⟩,⟨Z3434,Z6420,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,Z6700,(R u1 Z39 1)⟩,⟨Z804,Z4771,(R (R Z7810 u40 40) u104 104),Z804⟩,⟨(R Z1762 u100 100),(R Z5366 u90 90),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2666,Z5831,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z306 7),(R Z4004 u100 100),(R (R Z6813 u40 40) u104 104),(R u7 Z306 7)⟩,⟨(R u92 (R u84 Z1016 84) 92),(R Z4923 u93 93),(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨(R u7 Z1996 7),Z5472,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2911,Z6040,Z2911,Z2911⟩⟩,⟨⟨(R Z487 u90 90),(R Z4296 u90 90),Z6976,(R Z487 u90 90)⟩,⟨(R u84 Z1221 84),(R Z5043 u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2261,(R Z5570 u93 93),Z2261,Z2261⟩,⟨(R (R Z3233 u61 61) u64 64),Z6248,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z653,(R Z4470 u100 100),(R (R Z7365 u40 40) u104 104),Z653⟩,⟨Z1557,Z5275,Z1557,Z1557⟩,⟨Z2507,(R Z5667 u100 100),Z2507,Z2507⟩,⟨Z3498,Z6472,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z88,Z3821,Z6732,Z88⟩,⟨(R u65 Z847 65),(R Z4797 u90 90),(R (R Z7844 u40 40) u104 104),(R u65 Z847 65)⟩,⟨Z1821,(R (R Z5393 u90 90) u117 117),Z1821,Z1821⟩,⟨(R u84 Z2705 84),(R Z5858 u117 117),(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4065 u93 93),Z6833,(R u71 Z331 71)⟩,⟨(R u30 Z1078 30),(R Z4950 u90 90),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5505 u117 117),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z2953 121),Z6094,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u107 Z538 107),Z4319,(R (R Z7063 u40 40) u104 104),(R u107 Z538 107)⟩,⟨(R u30 Z1293 30),(R Z5198 u90 90),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5587 u100 100),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3325,Z6308,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z707 7),Z4514,Z7485,(R u7 Z707 7)⟩,⟨(R Z1605 u93 93),Z5310,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5693 u100 100),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3572,Z6520,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3860,Z6760,(R Z189 u100 100)⟩,⟨(R u84 Z902 84),Z4837,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1888,(R Z5409 u90 90),Z1888,Z1888⟩,⟨Z2825,Z5956,Z2825,Z2825⟩⟩,⟨⟨(R Z386 u104 104),(R Z4200 u93 93),Z6865,(R Z386 u104 104)⟩,⟨(R Z1126 u94 94),(R Z4978 u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2183 u110 110),(R (R Z5524 u93 93) u100 100),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 Z3019 57),Z6138,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u92 Z575 92),(R Z4390 u93 93),(R (R Z7147 u40 40) u104 104),(R u92 Z575 92)⟩,⟨Z1379,(R Z5225 u93 93),Z1379,Z1379⟩,⟨(R Z2423 u43 43),Z5612,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3378,Z6368,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z746 71),Z4652,(R (R Z7600 u40 40) u104 104),(R u71 Z746 71)⟩,⟨(R u1 Z1674 1),(R (R Z5330 u90 90) u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2619,(R Z5728 u117 117),Z2619,Z2619⟩,⟨Z3656,Z6602,Z3656,Z3656⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39216 ok39216)
