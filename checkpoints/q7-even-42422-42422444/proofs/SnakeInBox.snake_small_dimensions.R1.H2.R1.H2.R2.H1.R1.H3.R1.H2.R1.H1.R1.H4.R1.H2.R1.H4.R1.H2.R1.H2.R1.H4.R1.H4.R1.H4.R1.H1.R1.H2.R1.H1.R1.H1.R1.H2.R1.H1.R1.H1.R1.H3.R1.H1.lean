import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s36620 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457387) (lf 134703328297008) (lf 155653)) (node (lf 1008911880453030032) (lf 1144000075715379228) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 57729796874309) (lf 8855401024664405458996) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500755045) (lf 1008922871475208276) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1400971) (lf 1008908577555300359) (lf 1130534363252768862) (lf 1400971)) (node (lf 90068884478223274941366282) (lf 1008911880922333248) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62128917192781) (lf 963870382929657910) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584210993) (lf 1035951067651424352) (lf 7584210993) (lf 7584210993))) (node (node (lf 14161240211) (lf 7896017195049270280216) (lf 108857020432432) (lf 14161240211)) (node (lf 12550824083) (lf 819749695013699628) (lf 12550824083) (lf 12550824083)) (node (lf 66526426882121) (lf 1144016568390074426) (lf 66526426882121) (lf 66526426882121)) (node (lf 1720444884563509310) (lf 1130491476795719692) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 85232590831888008332066826) (lf 981868288764755992) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362592289) (lf 1144008871808679980) (lf 4362592289) (lf 4362592289)) (node (lf 140202699612375) (lf 116556286296136) (lf 140202699612375) (lf 140202699612375)) (node (lf 3309873) (lf 1130507970812559392) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335443) (lf 3506553) (lf 1103490773108179006) (lf 1335443)) (node (lf 55528894341157) (lf 1080949679992897564) (lf 55528894341157) (lf 55528894341157)) (node (lf 99739700883462732043010058) (lf 1144013269855141940) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449960547) (lf 1144030862041350228) (lf 7449960547) (lf 7449960547))) (node (node (lf 112711552966797) (lf 9329000548) (lf 891787498379329544) (lf 112711552966797)) (node (lf 3020251173) (lf 112161461141580) (lf 3020251173) (lf 3020251173)) (node (lf 14430134467) (lf 100063612059702) (lf 14430134467) (lf 14430134467)) (node (lf 1666396739890462770) (lf 139646433427556) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 117108525703317) (lf 819738703118647320) (lf 8191327255104513048646) (lf 117108525703317)) (node (lf 3691421721) (lf 8265006130714777223212) (lf 3691421721) (lf 3691421721)) (node (lf 123709622509721) (lf 918839884214009920) (lf 123709622509721) (lf 123709622509721)) (node (lf 3318163) (lf 1130525561656688652) (lf 3318163) (lf 3318163))) (node (node (lf 18143888187405) (lf 1143997876692516888) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624729795) (lf 837768491569725492) (lf 13624729795) (lf 13624729795)) (node (lf 123710025212121) (lf 1144037459110920264) (lf 123710025212121) (lf 123710025212121)) (node (lf 3178821) (lf 137999715532836) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074084997) (lf 810733704162213916) (lf 1130525565414785092) (lf 11074084997)) (node (lf 56628540137507) (lf 94569275260972) (lf 56628540137507) (lf 56628540137507)) (node (lf 42336231399437) (lf 7527136373262611120182) (lf 42336231399437) (lf 42336231399437)) (node (lf 827437) (lf 8855473100950141190230) (lf 827437) (lf 827437))) (node (node (lf 1695889) (lf 6715317487938654404632) (lf 8191327223218675843084) (lf 1695889)) (node (lf 4228243495) (lf 1035947772337766490) (lf 4228243495) (lf 4228243495)) (node (lf 121510330671253) (lf 102261292859450) (lf 121510330671253) (lf 121510330671253)) (node (lf 9224480056518695862450) (lf 1130488177992351752) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14429905049) (lf 9371810764144247308312) (lf 14429905049) (lf 14429905049)) (node (lf 105015911211163) (lf 918828888695078956) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956933029675162) (lf 981890278594658368) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326221) (lf 137998642053140) (lf 3326221) (lf 3326221))) (node (node (lf 990878240020267148) (lf 774704904525938716) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 954875284410613892) (lf 9371810779537410097204) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 6778806341) (lf 8265105227498765598796) (lf 6778806341) (lf 6778806341)) (node (lf 3342673) (lf 137999849750566) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9740205143286557491204) (lf 98962757812235) (lf 1130525565817438282) (lf 9740205143286557491204)) (node (lf 1035927981531652258) (lf 981884785599922230) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 5302214727) (lf 100062672257078) (lf 5302214727) (lf 5302214727)) (node (lf 110621361574202983892762670) (lf 119854821310554) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 9731940489) (lf 92369178148888) (lf 7969849211738563002400) (lf 9731940489)) (node (lf 11216124835161333678096) (lf 11275272298) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14564384967) (lf 8486484160886587736122) (lf 14564384967) (lf 14564384967)) (node (lf 16577781975) (lf 1103492968507588616) (lf 16577781975) (lf 16577781975))) (node (node (lf 14563877013) (lf 9371864807339775852568) (lf 14563877013) (lf 14563877013)) (node (lf 106115691405487) (lf 8486484153190006341676) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332690034775) (lf 105561170198592) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277089) (lf 1130511268944838682) (lf 3277089) (lf 3277089))) (node (node (lf 87046201075363972919787536) (lf 8043618171436002656284) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 117661570228418) (lf 918833287144243252) (lf 117661570228418) (lf 117661570228418)) (node (lf 131407277777095) (lf 1035940072535146572) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490139) (lf 134701583302698) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 286731) (lf 3309935) (lf 138002265882672) (lf 286731)) (node (lf 2886000675) (lf 8855392004271011168284) (lf 2886000675) (lf 2886000675)) (node (lf 57729259970569) (lf 981883681524891700) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500755017) (lf 1035944469373681748) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 42334217805837) (lf 105559827677191) (lf 7231844327605877866504) (lf 42334217805837)) (node (lf 102815948431523) (lf 105564391538752) (lf 102815948431523) (lf 102815948431523)) (node (lf 101553901283135817486237712) (lf 981884782378696758) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7584161873) (lf 1080987063925211232) (lf 7584161873) (lf 7584161873))) (node (node (lf 46732801155093) (lf 8486313005409049673752) (lf 1071975465952673840) (lf 46732801155093)) (node (lf 3557072917) (lf 819749696892747820) (lf 3557072917) (lf 3557072917)) (node (lf 66526963769429) (lf 918839882200711232) (lf 66526963769429) (lf 66526963769429)) (node (lf 140203773386943) (lf 1130496974353940492) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 102814874558611) (lf 1008889887468552216) (lf 102814874558611) (lf 102814874558611)) (node (lf 1581246) (lf 819754093060210740) (lf 1581246) (lf 1581246)) (node (lf 1144037465621479638) (lf 117654858416200) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3506485) (lf 1103492970118201376) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1089541) (lf 3359103) (lf 138001460625470) (lf 1089541)) (node (lf 99517413499043) (lf 8855473069064303984668) (lf 99517413499043) (lf 99517413499043)) (node (lf 113813212455107) (lf 9371981916323250487348) (lf 113813212455107) (lf 113813212455107)) (node (lf 7181262891) (lf 9371927891819419615318) (lf 7181262891) (lf 7181262891))) (node (node (lf 7527046286980976582794) (lf 8053882887) (lf 1044909887320621064) (lf 7527046286980976582794)) (node (lf 95119165653132) (lf 1008922876038611028) (lf 95119165653132) (lf 95119165653132)) (node (lf 8043744303020015894674) (lf 7896071256936496496698) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007251) (lf 1080990362460094566) (lf 2007251) (lf 2007251))) (node (node (lf 99516339626117) (lf 837753100688637976) (lf 1044953867785797712) (lf 99516339626117)) (node (lf 8120623129) (lf 918828887084433452) (lf 8120623129) (lf 8120623129)) (node (lf 119311374647448) (lf 8265096213702441074752) (lf 119311374647448) (lf 119311374647448)) (node (lf 3449251) (lf 1130488178797658132) (lf 3449251) (lf 3449251))) (node (node (lf 1279039888305586188) (lf 92369446305820) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 15235375299) (lf 9371783757939645825076) (lf 15235375299) (lf 15235375299)) (node (lf 1013431976714764448) (lf 8053882952) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3293511) (lf 1130512369127571492) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221601413) (lf 963856091493089308) (lf 1103492972668338246) (lf 13221601413)) (node (lf 10847144912193109417990) (lf 963869287578779700) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 112713566560397) (lf 8265006136212335362102) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856929895) (lf 117655798104150) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 113261375783050) (lf 8855139800492854706200) (lf 7010483405318030360596) (lf 113261375783050)) (node (lf 12819226795) (lf 1144034163394855002) (lf 12819226795) (lf 12819226795)) (node (lf 9003002017000365523092) (lf 1144016568389795898) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523817079) (lf 1130493675550572552) (lf 8523817079) (lf 8523817079))) (node (node (lf 14362787992) (lf 981868287690866712) (lf 14362787992) (lf 14362787992)) (node (lf 1126002723126591642) (lf 8265096202707324796972) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101305051) (lf 1008911876358930496) (lf 15101305051) (lf 15101305051)) (node (lf 3260687) (lf 1103509461987557396) (lf 3260687) (lf 3260687))) (node (node (lf 4228112411) (lf 810733701544968220) (lf 4228112411) (lf 4228112411)) (node (lf 116561924366468) (lf 981883680853655604) (lf 116561924366468) (lf 116561924366468)) (node (lf 13134550210374361710628) (lf 981896875664425036) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3473749) (lf 1103490771497566246) (lf 3473749) (lf 3473749)))) (node (node (node (lf 92919001391241) (lf 98965375615028) (lf 134704670638160) (lf 92919001391241)) (node (lf 128104447385737) (lf 1080963977402253366) (lf 128104447385737) (lf 128104447385737)) (node (lf 7449731143) (lf 8265060179407863906358) (lf 7449731143) (lf 7449731143)) (node (lf 140203907735759) (lf 9371981937213971415130) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1204243) (lf 6641602569237720039448) (lf 891800692518862880) (lf 1204243)) (node (lf 3959857203) (lf 6715425585324827770924) (lf 3959857203) (lf 3959857203)) (node (lf 14967038151) (lf 9371927876426256826426) (lf 14967038151) (lf 14967038151)) (node (lf 8121032793) (lf 1103500665089097736) (lf 8121032793) (lf 8121032793))) (node (node (lf 88520954912905) (lf 954846691000483864) (lf 88520954912905) (lf 88520954912905)) (node (lf 140200686117039) (lf 1008900881645305900) (lf 140200686117039) (lf 140200686117039)) (node (lf 69825498701855) (lf 1144019866925072448) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211559) (lf 1130522264061280282) (lf 3211559) (lf 3211559))) (node (node (lf 123705863938201) (lf 8043645193033766928412) (lf 123705863938201) (lf 123705863938201)) (node (lf 1035945575865442498) (lf 7896161325630509187124) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 131407143526567) (lf 1080976068808933452) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342687) (lf 1103490771766001706) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424627) (lf 138003205521456) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 963856088875843612) (lf 15235063971) (lf 15235063971)) (node (lf 57730333745161) (lf 1008905279289163828) (lf 57730333745161) (lf 57730333745161)) (node (lf 66528037642313) (lf 1144030862041186388) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 81000834017453136398098442) (lf 1035940073810214988) (lf 882780298319101960) (lf 81000834017453136398098442)) (node (lf 837765199746654346) (lf 119858042454088) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 5839167571) (lf 1008906380142968886) (lf 5839167571) (lf 5839167571)) (node (lf 16175186152) (lf 1080990361923141732) (lf 16175186152) (lf 16175186152))) (node (node (lf 86321931657363) (lf 9371756720948718764056) (lf 8560181070686570725444) (lf 86321931657363)) (node (lf 134152566751380) (lf 7527109346167288709164) (lf 134152566751380) (lf 134152566751380)) (node (lf 66526426865689) (lf 105559827742784) (lf 66526426865689) (lf 66526426865689)) (node (lf 1148555359906676926) (lf 1103489670241091596) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 837755303000948874) (lf 1080947480969642008) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1597507) (lf 8043600170231632674868) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 119853881704520) (lf 1843297) (lf 1843297)) (node (lf 3359035) (lf 1103500666699710496) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630585349) (lf 3473791) (lf 1130534361105285182) (lf 4630585349)) (node (lf 99517413499013) (lf 85769960898588) (lf 99517413499013) (lf 99517413499013)) (node (lf 927853687049044106) (lf 1080962874669400116) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 925803) (lf 1008923972329013334) (lf 925803) (lf 925803))) (node (node (lf 253963) (lf 126450951569419) (lf 7231790286609372577804) (lf 253963)) (node (lf 1433647) (lf 1144030864859971668) (lf 1433647) (lf 1433647)) (node (lf 48933972254741) (lf 8486367067296275890234) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023635) (lf 1144046255204073578) (lf 2023635) (lf 2023635))) (node (node (lf 6641530511650192507012) (lf 7896071238244798824472) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8120705049) (lf 1008900880974020652) (lf 8120705049) (lf 8120705049)) (node (lf 52232909840411) (lf 8265105220901695832128) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211529) (lf 1103475377126588436) (lf 3211529) (lf 3211529))) (node (node (lf 86322065875085) (lf 6641602571436743295004) (lf 86322065875085) (lf 86322065875085)) (node (lf 55530505183301) (lf 7896071253637961613364) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859683) (lf 131948912394312) (lf 1859683) (lf 1859683)) (node (lf 3195211) (lf 1103500666968145956) (lf 3195211) (lf 3195211)))) (node (node (node (lf 7231862348606289805445) (lf 126455112318987) (lf 1103500669249847366) (lf 7231862348606289805445)) (node (lf 100617059377319) (lf 98967321657396) (lf 100617059377319) (lf 100617059377319)) (node (lf 120960038027404) (lf 8855301946572114755638) (lf 120960038027404) (lf 120960038027404)) (node (lf 69826572574799) (lf 1008926170010091610) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3288473613) (lf 819747501359153176) (lf 7453367392674450538516) (lf 3288473613)) (node (lf 16040583343) (lf 11275157604) (lf 16040583343) (lf 16040583343)) (node (lf 103367511432038939215151174) (lf 8265060181606887161914) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523800679) (lf 1130496974085505032) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214797333) (lf 83569997840408) (lf 2214797333) (lf 2214797333)) (node (lf 69823350956091) (lf 9371900847131911159852) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101305045) (lf 105560230625344) (lf 15101305045) (lf 15101305045)) (node (lf 3277083) (lf 1103469879971020826) (lf 3277083) (lf 3277083))) (node (node (lf 18144022470681) (lf 9371756723147742019612) (lf 18144022470681) (lf 18144022470681)) (node (lf 98531217785703672605851654) (lf 1080962874132201524) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273252903) (lf 1008918474770874444) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408215) (lf 137999850012710) (lf 3408215) (lf 3408215)))) (node (node (node (lf 92369178402948) (lf 100064887078966) (lf 138004279394384) (lf 92369178402948)) (node (lf 1044928033423917192) (lf 981886984623177786) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16040714443) (lf 7896161326730020814902) (lf 16040714443) (lf 16040714443)) (node (lf 1144046262788341966) (lf 9372026973210245202010) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1220755) (lf 774702705502683160) (lf 8560262115688654241824) (lf 1220755)) (node (lf 12282405043) (lf 7822230229749414133804) (lf 12282405043) (lf 12282405043)) (node (lf 1777753) (lf 102262635266106) (lf 1777753) (lf 1777753)) (node (lf 2056379) (lf 1103509461182251016) (lf 2056379) (lf 2056379))) (node (node (lf 1269787) (lf 8043744270026546003992) (lf 1269787) (lf 1269787)) (node (lf 140200551833775) (lf 1080958476085919788) (lf 140200551833775) (lf 140200551833775)) (node (lf 105785658228184424395685918) (lf 112157300195400) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3326247) (lf 1103472079396962336) (lf 3326247) (lf 3326247))) (node (node (lf 106113677861009) (lf 9371810766343270563868) (lf 106113677861009) (lf 106113677861009)) (node (lf 40136939708425) (lf 8855392017465150701620) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266394310) (lf 963886875201421396) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3490145) (lf 134701583564842) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1597573) (lf 3408249) (lf 138004279394352) (lf 1597573)) (node (lf 12013887651) (lf 981870487788011548) (lf 12013887651) (lf 12013887651)) (node (lf 50032947060803) (lf 1035926877187637300) (lf 50032947060803) (lf 50032947060803)) (node (lf 131957033582760) (lf 116556286476372) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 112711552868493) (lf 1035947767908483083) (lf 7305793433487435923464) (lf 112711552868493)) (node (lf 26941055131685) (lf 131952670539848) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698586323) (lf 100063612010550) (lf 14698586323) (lf 14698586323)) (node (lf 974947) (lf 8053932132) (lf 974947) (lf 974947))) (node (node (lf 117108525670547) (lf 7822239225953552613400) (lf 8560262135479863541828) (lf 117108525670547)) (node (lf 4228309031) (lf 8486340038001930223660) (lf 4228309031) (lf 4228309031)) (node (lf 66526426767385) (lf 7822338327135587500096) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195139) (lf 134699570298892) (lf 3195139) (lf 3195139))) (node (node (lf 1286173) (lf 1080947480969691160) (lf 1286173) (lf 1286173)) (node (lf 13356277955) (lf 8855256909476329340980) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401457315920) (lf 1035951066443415624) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522875) (lf 1103473179177041956) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483200005) (lf 819738698689216523) (lf 138001863278660) (lf 2483200005)) (node (lf 810740302977712260) (lf 94569274867756) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1679437) (lf 837769592960401462) (lf 1679437) (lf 1679437)) (node (lf 925797) (lf 1080981565830103126) (lf 925797) (lf 925797))) (node (node (lf 647215) (lf 8053932043) (lf 720652909414711308) (lf 647215)) (node (lf 7449485359) (lf 117659019329622) (lf 7449485359) (lf 7449485359)) (node (lf 119311307530389) (lf 9371810782835944980538) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056371) (lf 1130480481410842632) (lf 2056371) (lf 2056371))) (node (node (lf 7822230220957683957892) (lf 8486367048604578218008) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1414164371814629402) (lf 94566053642284) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610379350171) (lf 8855401031261475225664) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326217) (lf 1103489670777962516) (lf 3326217) (lf 3326217))) (node (node (lf 121506572181645) (lf 7822194192156302082076) (lf 121506572181645) (lf 121506572181645)) (node (lf 97926681079912863791333380) (lf 8486367063997741006900) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007363) (lf 139646433427528) (lf 15504007363) (lf 15504007363)) (node (lf 3178833) (lf 1130534359360454692) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1122313) (lf 819754091852234763) (lf 1103512763877933126) (lf 1122313)) (node (lf 127005875364007) (lf 864791195288076342) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436465227) (lf 963870381587365942) (lf 5436465227) (lf 5436465227)) (node (lf 69826438291503) (lf 9371954915616207143002) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5435957257) (lf 954855490180513816) (lf 8560262109091584475156) (lf 5435957257)) (node (lf 11215908654132681342992) (lf 126455112351846) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 119311441748167) (lf 954865383637680186) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986798647) (lf 1103489669972656136) (lf 7986798647) (lf 7986798647))) (node (node (lf 5972959257) (lf 8265060162915189489688) (lf 5972959257) (lf 5972959257)) (node (lf 69823216705567) (lf 963864885371519020) (lf 69823216705567) (lf 69823216705567)) (node (lf 14832803997) (lf 1035933474525855808) (lf 14832803997) (lf 14832803997)) (node (lf 3490077) (lf 1130496975293464602) (lf 3490077) (lf 3490077))) (node (node (lf 53330676293661) (lf 819740900799725596) (lf 53330676293661) (lf 53330676293661)) (node (lf 118211393151171) (lf 7896125296833490157620) (lf 118211393151171) (lf 118211393151171)) (node (lf 108203214782563847118569510) (lf 1080976068271964236) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3359067) (lf 1103509463195516966) (lf 3359067) (lf 3359067)))) (node (node (node (lf 352267) (lf 864793387331960839) (lf 1103509466550960216) (lf 352267)) (node (lf 32438747504683) (lf 105564391145536) (lf 32438747504683) (lf 32438747504683)) (node (lf 1071978770998051014) (lf 954863184614424630) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1144045712428351662) (lf 1080987063388242016) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1269907) (lf 7084360455804573614104) (lf 8560262121186212380714) (lf 1269907)) (node (lf 12550856883) (lf 810742498040643628) (lf 12550856883) (lf 12550856883)) (node (lf 48934106603545) (lf 1035930176930496570) (lf 48934106603545) (lf 48934106603545)) (node (lf 2089087) (lf 1130484879725854732) (lf 2089087) (lf 2089087))) (node (node (lf 50029859659795) (lf 963853891194765336) (lf 50029859659795) (lf 50029859659795)) (node (lf 1144019871287656622) (lf 8855473077860397006892) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 123710025162959) (lf 1008922871206674504) (lf 123710025162959) (lf 123710025162959)) (node (lf 3178801) (lf 1130496975696117792) (lf 3178801) (lf 3178801))) (node (node (lf 864779649611399312) (lf 85768618442780) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 57730333745223) (lf 8265105214304626065460) (lf 57730333745223) (lf 57730333745223)) (node (lf 9076870068535266164902) (lf 963886876543598676) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457381) (lf 1130531061228175402) (lf 3457381) (lf 3457381)))))) (node (node (node (node (node (lf 286725) (lf 3342701) (lf 134703462531120) (lf 286725)) (node (lf 1335331) (lf 918820092602056732) (lf 1335331) (lf 1335331)) (node (lf 44535120437257) (lf 963869284357554228) (lf 44535120437257) (lf 44535120437257)) (node (lf 57731273498697) (lf 1008922871877861460) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1663115) (lf 102261695397895) (lf 1103512766159634536) (lf 1663115)) (node (lf 90068884532267570048622602) (lf 105564391374912) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 62128917192777) (lf 963870383869182006) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856913489) (lf 1080987063388291168) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1220629) (lf 8043591147639215128600) (lf 118753162035248) (lf 1220629)) (node (lf 1482805) (lf 7527091331768779194412) (lf 1482805) (lf 1482805)) (node (lf 48934106505241) (lf 1080966173204283450) (lf 48934106505241) (lf 48934106505241)) (node (lf 140204310388959) (lf 1130493675819008012) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 85232590957989897477251082) (lf 9371927857734559154200) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738356162593) (lf 1080958476622889004) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202699612367) (lf 1008923970718318664) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326257) (lf 1103489671583268896) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1597587) (lf 3187075) (lf 1130512370872401982) (lf 1597587)) (node (lf 10773132750418740527108) (lf 85769960849436) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 99740291179273090748661770) (lf 1035926877456089140) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449960523) (lf 981902373222563926) (lf 7449960523) (lf 7449960523))) (node (node (lf 6346382602072256233604) (lf 131948912345095) (lf 7969885227341442498568) (lf 6346382602072256233604)) (node (lf 26941055082509) (lf 112161461190732) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134419) (lf 1144014369366818870) (lf 14430134419) (lf 14430134419)) (node (lf 2023669) (lf 1080990361923174502) (lf 2023669) (lf 2023669))) (node (node (lf 99516071190661) (lf 9371765728147973521432) (lf 8560262136579375169606) (lf 99516071190661)) (node (lf 8120623157) (lf 864785693166534700) (lf 8120623157) (lf 8120623157)) (node (lf 123709622493337) (lf 8855355995265201438784) (lf 123709622493337) (lf 123709622493337)) (node (lf 3326211) (lf 1103509461450686476) (lf 3326211) (lf 3326211))) (node (node (lf 1279039888305635348) (lf 774711505353801756) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 14161600707) (lf 8043618184630142189620) (lf 14161600707) (lf 14161600707)) (node (lf 123710025212065) (lf 126450683117640) (lf 123710025212065) (lf 123710025212065)) (node (lf 3227973) (lf 1130507971080994852) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221568645) (lf 864776894657298439) (lf 1103509465208782916) (lf 13221568645)) (node (lf 56628540203047) (lf 819754099502661684) (lf 56628540203047) (lf 56628540203047)) (node (lf 5167996941) (lf 7822284278442500816950) (lf 5167996941) (lf 5167996941)) (node (lf 630829) (lf 1035945570093285462) (lf 630829) (lf 630829))) (node (node (lf 1433739) (lf 7084252369413516525592) (lf 8560262104693537964044) (lf 1433739)) (node (lf 7449468967) (lf 119858042585178) (lf 7449468967) (lf 7449468967)) (node (lf 9003002018649834406084) (lf 102261695512634) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007253) (lf 1103469878763061256) (lf 2007253) (lf 2007253))) (node (node (lf 14429905043) (lf 918817891968155672) (lf 14429905043) (lf 14429905043)) (node (lf 1126004372998078634) (lf 918828889097732140) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9224371956933029609626) (lf 981890278997311552) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162383) (lf 1103500665894404116) (lf 3162383) (lf 3162383))) (node (node (lf 990879889489035404) (lf 774704904928591900) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 112163408068740) (lf 918833285130944564) (lf 112163408068740) (lf 112163408068740)) (node (lf 7047258181) (lf 963882477154910284) (lf 7047258181) (lf 7047258181)) (node (lf 3375445) (lf 1130507971215212582) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9740205143287027277830) (lf 98965375451188) (lf 1103509465611436106) (lf 9740205143287027277830)) (node (lf 92919941079177) (lf 1008906383364194358) (lf 92919941079177) (lf 92919941079177)) (node (lf 6375989323) (lf 1080963973643829302) (lf 6375989323) (lf 6375989323)) (node (lf 140203907735783) (lf 1144034160576069722) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10805715085) (lf 1080956279747117080) (lf 7305793446681575456800) (lf 10805715085)) (node (lf 11216124835161333661712) (lf 139649252049002) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 122609976631495) (lf 981886980462428218) (lf 122609976631495) (lf 122609976631495)) (node (lf 16577781943) (lf 1130514566271811592) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805780617) (lf 7896161310237346398232) (lf 10805780617) (lf 10805780617)) (node (lf 140200686117051) (lf 981879283881033772) (lf 140200686117051) (lf 140200686117051)) (node (lf 53332690034767) (lf 1144019866924957760) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178789) (lf 1130512368456482842) (lf 3178789) (lf 3178789))) (node (node (lf 87046201075363972785569808) (lf 837755299711893532) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 126457663250626) (lf 8855355988668131672116) (lf 126457663250626) (lf 126457663250626)) (node (lf 131407277777063) (lf 9371981929517390020684) (lf 131407277777063) (lf 131407277777063)) (node (lf 3539291) (lf 138000118186026) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 286739) (lf 3482023) (lf 16442327088) (lf 286739)) (node (lf 11208532131) (lf 954848890963263516) (lf 11208532131) (lf 11208532131)) (node (lf 57730333810761) (lf 981883681927544884) (lf 57730333810761) (lf 57730333810761)) (node (lf 66528037642341) (lf 116555346903124) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 80999653353768227677749252) (lf 105559827677195) (lf 7305631303900850290696) (lf 80999653353768227677749252)) (node (lf 102816082649251) (lf 1144019869743693888) (lf 102816082649251) (lf 102816082649251)) (node (lf 101553901350691461298487312) (lf 9371927874227233570870) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7583965233) (lf 9372026976508780085344) (lf 7583965233) (lf 7583965233))) (node (node (lf 46731190509573) (lf 810731502924365848) (lf 7969876249829001691198) (lf 46731190509573)) (node (lf 1387137825643986964) (lf 819749697295401004) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332287332377) (lf 954868679756546112) (lf 53332287332377) (lf 53332287332377)) (node (lf 1148555360443678942) (lf 134699570036748) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 120407060603027) (lf 9371954879332323426328) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953567392) (lf 7527091336166825705524) (lf 12953567392) (lf 12953567392)) (node (lf 1144037465621479630) (lf 117655797940296) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3522869) (lf 1130514567882424352) (lf 3522869) (lf 3522869)))) (node (node (node (lf 872488965) (lf 3383707) (lf 1130525565012131902) (lf 872488965)) (node (lf 99517413531813) (lf 1035913684256079900) (lf 99517413531813) (lf 99517413531813)) (node (lf 120410416455883) (lf 1080962874132480052) (lf 120410416455883) (lf 120410416455883)) (node (lf 61030076604459) (lf 1008923970986836054) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7527046286980775231620) (lf 8053882891) (lf 8191327221019652587528) (lf 7527046286980775231620)) (node (lf 11611226276) (lf 116559507652692) (lf 11611226276) (lf 11611226276)) (node (lf 1744981) (lf 8043645209526441345082) (lf 1744981) (lf 1744981)) (node (lf 2007219) (lf 9372026979807314968678) (lf 2007219) (lf 2007219))) (node (node (lf 117108525670533) (lf 864774696171208728) (lf 1071975465952673872) (lf 117108525670533)) (node (lf 4362510361) (lf 954857684640268332) (lf 4362510361) (lf 4362510361)) (node (lf 123159866687640) (lf 954868680830386240) (lf 123159866687640) (lf 123159866687640)) (node (lf 3514795) (lf 1130491477332590612) (lf 3514795) (lf 3514795))) (node (node (lf 88521223397525) (lf 963862689703706652) (lf 88521223397525) (lf 88521223397525)) (node (lf 8338874188302428700867) (lf 864790089333997620) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709958095008) (lf 139646433263688) (lf 123709958095008) (lf 123709958095008)) (node (lf 3342663) (lf 1130514568150859812) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074183301) (lf 85771236081692) (lf 1130514570432561222) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 981883686088294452) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121509793849485) (lf 864791190724673590) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826572574827) (lf 1144031961552863318) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1187857) (lf 702645112806801432) (lf 7969714097152671875092) (lf 1187857)) (node (lf 16040452267) (lf 123156577468512) (lf 16040452267) (lf 16040452267)) (node (lf 9003002018649834291348) (lf 7822338323837052616762) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8121147495) (lf 1103473177297993736) (lf 8121147495) (lf 8121147495))) (node (node (lf 14362787986) (lf 1008889885857742872) (lf 14362787986) (lf 14362787986)) (node (lf 9224227823600260169882) (lf 954857685714108460) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832853205) (lf 1008911876761583680) (lf 14832853205) (lf 14832853205)) (node (lf 3293455) (lf 1130531059751780372) (lf 3293455) (lf 3293455))) (node (node (lf 6375596059) (lf 810733701947621404) (lf 6375596059) (lf 6375596059)) (node (lf 1630279) (lf 1008905279020531764) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 9371927886321861476428) (lf 1892455) (lf 1892455)) (node (lf 3490133) (lf 1130512369261789222) (lf 3490133) (lf 3490133)))) (node (node (node (lf 756688309946753156) (lf 864791188308672523) (lf 138003205521488) (lf 756688309946753156)) (node (lf 92919873962120) (lf 100066833399862) (lf 92919873962120) (lf 92919873962120)) (node (lf 7449862223) (lf 918834386253217846) (lf 7449862223) (lf 7449862223)) (node (lf 140203907735727) (lf 1080983764853407834) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1812111379) (lf 7527046284777389129752) (lf 8560181050895361425440) (lf 1812111379)) (node (lf 3959873587) (lf 7084360466799689891884) (lf 3959873587) (lf 3959873587)) (node (lf 16577716439) (lf 1035930175722520634) (lf 16577716439) (lf 16577716439)) (node (lf 1693419988264484952) (lf 1130522262853320712) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 119307817394325) (lf 8855392002071987912728) (lf 119307817394325) (lf 119307817394325)) (node (lf 105015911309487) (lf 1008900882584829996) (lf 105015911309487) (lf 105015911309487)) (node (lf 69825364451415) (lf 963882476215304264) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227943) (lf 1130525562596212762) (lf 3227943) (lf 3227943))) (node (node (lf 106113677893777) (lf 864776897073512476) (lf 106113677893777) (lf 106113677893777)) (node (lf 44535120453701) (lf 8265096207105371308084) (lf 44535120453701) (lf 44535120453701)) (node (lf 127008828350631) (lf 9372026965513663807564) (lf 127008828350631) (lf 127008828350631)) (node (lf 3375457) (lf 1130512369530224682) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138821) (lf 3506547) (lf 134705073340464) (lf 1138821)) (node (lf 11476983971) (lf 8486466129995403804700) (lf 11476983971) (lf 11476983971)) (node (lf 99135754527527676485877828) (lf 1008905279691817012) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789404841) (lf 8855473099850629562452) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 112709673787525) (lf 1080976070084001868) (lf 891787497708060680) (lf 112709673787525)) (node (lf 837764100167843978) (lf 123156577386568) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6107603027) (lf 1035927976699265078) (lf 6107603027) (lf 6107603027)) (node (lf 1974510) (lf 126451891093604) (lf 1974510) (lf 1974510))) (node (node (lf 99516071190675) (lf 7084369463003828371480) (lf 972885277557784644) (lf 99516071190675)) (node (lf 1098977826827436180) (lf 8043618180232095678508) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526963769417) (lf 105560230395968) (lf 66526963769417) (lf 66526963769417)) (node (lf 9408965512754617893054) (lf 1103490769752735756) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 981870491076804746) (lf 83570937593880) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 4765294659) (lf 8264961099116549947444) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018385) (lf 1080983764853276744) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391803) (lf 1130525562998865952) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409392645) (lf 3506559) (lf 1103490773510832196) (lf 1409392645)) (node (lf 6641602578041397330052) (lf 1144000075715657756) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 981897982156300426) (lf 1144013269855305780) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 876645) (lf 9371954913417183887446) (lf 876645) (lf 876645))) (node (node (lf 253959) (lf 1144040757645852683) (lf 7453151215494289850380) (lf 253959)) (node (lf 3288719403) (lf 981902377785966678) (lf 3288719403) (lf 3288719403)) (node (lf 1531272257522516036) (lf 864793390150582330) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2023603) (lf 139646433427562) (lf 2023603) (lf 2023603))) (node (node (lf 7822122132367603810436) (lf 8043645190834743672856) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1405158271735988248) (lf 94564711465004) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 1558297154224275530) (lf 963875880085143616) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227913) (lf 1130496974890811412) (lf 3227913) (lf 3227913))) (node (node (lf 121506572230805) (lf 6862963500321660567580) (lf 121506572230805) (lf 121506572230805)) (node (lf 55531042054213) (lf 8043645206227906461748) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040483) (lf 8053932104) (lf 6913040483) (lf 6913040483)) (node (lf 3244363) (lf 1130525563267301412) (lf 3244363) (lf 3244363)))) (node (node (node (lf 73735) (lf 864785690750451719) (lf 1130525565549002822) (lf 73735)) (node (lf 127005338443943) (lf 1080962877890625588) (lf 127005338443943) (lf 127005338443943)) (node (lf 990904631520952460) (lf 864791192066850870) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 69826438324327) (lf 1008926170412744794) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5435957261) (lf 864783497632940056) (lf 882786896194338836) (lf 5435957261)) (node (lf 1071961176664260774) (lf 131952670539876) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12618104422856315822162) (lf 918836586618650682) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 8523800663) (lf 134699301601288) (lf 8523800663) (lf 8523800663))) (node (node (lf 1677893641) (lf 1080947480969412632) (lf 1677893641) (lf 1677893641)) (node (lf 69823350956087) (lf 8043744281021662281772) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101305037) (lf 1080969471202197568) (lf 15101305037) (lf 15101305037)) (node (lf 3375389) (lf 1130491477735243802) (lf 3375389) (lf 3375389))) (node (node (lf 35736342749213) (lf 7084369465202851627036) (lf 35736342749213) (lf 35736342749213)) (node (lf 98531217821732469624815622) (lf 98964100153396) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61029808136231) (lf 9371954907919625748556) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424599) (lf 1103500667102363686) (lf 3424599) (lf 3424599)))) (node (node (node (lf 92369178460297) (lf 100062672109575) (lf 134706147213392) (lf 92369178460297)) (node (lf 127554691580040) (lf 1035930180151722042) (lf 127554691580040) (lf 127554691580040)) (node (lf 14966972615) (lf 8265096208204882935862) (lf 14966972615) (lf 14966972615)) (node (lf 1144046262788341934) (lf 1144034160576233562) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10403094675) (lf 774702705905336344) (lf 8191327237512327004198) (lf 10403094675)) (node (lf 12550840499) (lf 8043591158634331406380) (lf 12550840499) (lf 12550840499)) (node (lf 53332287348821) (lf 1144016568390025274) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056413) (lf 1130531058946473992) (lf 2056413) (lf 2056413))) (node (node (lf 32437673631771) (lf 8265105198911463276568) (lf 32437673631771) (lf 32437673631771)) (node (lf 864796144299327662) (lf 94566053871660) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 123710025195735) (lf 1080976068271767624) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162411) (lf 1130493677161185312) (lf 3162411) (lf 3162411))) (node (node (lf 123705863905425) (lf 954848888547246108) (lf 123705863905425) (lf 123705863905425)) (node (lf 48933703852103) (lf 954862085102796852) (lf 48933703852103) (lf 48933703852103)) (node (lf 9076870068535266394278) (lf 8486466160781729382484) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3514795) (lf 138000118448170) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204363) (lf 3424633) (lf 134706147213360) (lf 1204363)) (node (lf 15235113123) (lf 1008892085149630492) (lf 15235113123) (lf 15235113123)) (node (lf 58829979623499) (lf 98963160858676) (lf 58829979623499) (lf 58829979623499)) (node (lf 15638249640) (lf 1144030862041235540) (lf 15638249640) (lf 15638249640))) (node (node (lf 95118293049477) (lf 119853881704455) (lf 882780299124572168) (lf 95118293049477)) (node (lf 26941055131661) (lf 11275272264) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916739) (lf 1144014369366769718) (lf 14295916739) (lf 14295916739)) (node (lf 974899) (lf 139646433312868) (lf 974899) (lf 974899))) (node (node (lf 117110136283283) (lf 8264961083723387158552) (lf 8781623064364780814404) (lf 117110136283283)) (node (lf 12819292327) (lf 837764095804915756) (lf 12819292327) (lf 12819292327)) (node (lf 103972048137830297584074776) (lf 7896125303430559924288) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3219847) (lf 137998105182220) (lf 3219847) (lf 3219847))) (node (node (lf 18143888236565) (lf 83570937643032) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624713411) (lf 819754096281436212) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401457315872) (lf 123152416637000) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3277119) (lf 1130494776941264932) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4630683653) (lf 954846693215076376) (lf 1103500669115629636) (lf 4630683653)) (node (lf 810742502000967812) (lf 918828893258481708) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535388921925) (lf 837769593363054646) (lf 44535388921925) (lf 44535388921925)) (node (lf 925773) (lf 117655798054998) (lf 925773) (lf 925773))) (node (node (lf 81605370723245044590002182) (lf 9329115242) (lf 7010483400919983849484) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 117659019444310) (lf 3154468903) (lf 3154468903)) (node (lf 117112149942421) (lf 954865381221662778) (lf 117112149942421) (lf 117112149942421)) (node (lf 1859795) (lf 1103463281693196296) (lf 1859795) (lf 1859795))) (node (node (lf 7822230220957885309060) (lf 864774698452910104) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1414164371814563866) (lf 1144008871808401452) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 122610245066907) (lf 963875881427320896) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178765) (lf 1103490770289606676) (lf 3178765) (lf 3178765))) (node (node (lf 720662262378037388) (lf 7895981168451274506268) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 117111747289283) (lf 864790091615698996) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007331) (lf 954875277900152908) (lf 15504007331) (lf 15504007331)) (node (lf 3211601) (lf 1103475378334548006) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9739988966106397196292) (lf 864790088797028363) (lf 1130534361642156102) (lf 9739988966106397196292)) (node (lf 819750800968704162) (lf 100066833006646) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 5436465223) (lf 1008906378532159542) (lf 5436465223) (lf 5436465223)) (node (lf 110620845065368920025317422) (lf 1035947767908565082) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 3288604689) (lf 963862689435271192) (lf 720660605996105754) (lf 3288604689)) (node (lf 11216124835161333678124) (lf 1080990365681320038) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 122610110881991) (lf 8043744288718243676218) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114783975) (lf 1130511267736879112) (lf 17114783975) (lf 17114783975))) (node (node (lf 5972893705) (lf 918817893578801176) (lf 5972893705) (lf 5972893705)) (node (lf 96114251527134608856825886) (lf 9371909854331165917228) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 14832738461) (lf 8855473088855513284672) (lf 14832738461) (lf 14832738461)) (node (lf 3522845) (lf 137999044444186) (lf 3522845) (lf 3522845))) (node (node (lf 53330676293657) (lf 819740901202378780) (lf 53330676293657) (lf 53330676293657)) (node (lf 127007486173379) (lf 8043699249423435006004) (lf 127007486173379) (lf 127007486173379)) (node (lf 128108608643271) (lf 112158239916108) (lf 128108608643271) (lf 128108608643271)) (node (lf 3391835) (lf 1130531060959739942) (lf 3391835) (lf 3391835)))) (node (node (node (lf 614411) (lf 918836583665713159) (lf 1130531064315183192) (lf 614411)) (node (lf 58827831877675) (lf 918839888374759488) (lf 58827831877675) (lf 58827831877675)) (node (lf 53331750412361) (lf 8265105215404137693238) (lf 53331750412361) (lf 53331750412361)) (node (lf 1974385) (lf 123153356193888) (lf 1974385) (lf 1974385))) (node (node (lf 1466515) (lf 810731500642664472) (lf 972881979022753840) (lf 1466515)) (node (lf 12282388643) (lf 8855247897879028072492) (lf 12282388643) (lf 12282388643)) (node (lf 53332287348809) (lf 9371981919621785370682) (lf 53332287348809) (lf 53332287348809)) (node (lf 69826438225983) (lf 1103466580496564236) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 50031738740763) (lf 9371909843336049639448) (lf 50031738740763) (lf 50031738740763)) (node (lf 1144019321196298414) (lf 9371981911925203976236) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 140202833862871) (lf 116554944118856) (lf 140202833862871) (lf 140202833862871)) (node (lf 3211569) (lf 134700912214048) (lf 3211569) (lf 3211569))) (node (node (lf 1008894837687255184) (lf 85769021095964) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 48933166964745) (lf 963869283015376948) (lf 48933166964745) (lf 48933166964745)) (node (lf 9076870067985174806694) (lf 9371909876321398472788) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359079) (lf 1130534359763107882) (lf 3359079) (lf 3359079)))))) (node (node (node (node (node (lf 548869) (lf 3244399) (lf 138001997414448) (lf 548869)) (node (lf 2617548835) (lf 954848889621086236) (lf 2617548835) (lf 2617548835)) (node (lf 57730333745221) (lf 9371909858729212428340) (lf 57730333745221) (lf 57730333745221)) (node (lf 66528037642343) (lf 8855446078252865290324) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1155085) (lf 102263910383674) (lf 1130534363923857512) (lf 1155085)) (node (lf 90068884532267569981440010) (lf 105564391424064) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 53331750363153) (lf 981884781036519478) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856913457) (lf 123153356243040) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 29139004497941) (lf 8264952076524132401176) (lf 999917870841004080) (lf 29139004497941)) (node (lf 3557187621) (lf 8043600165833586163756) (lf 3557187621) (lf 3557187621)) (node (lf 66526426882073) (lf 9372026955618059157562) (lf 66526426882073) (lf 66526426882073)) (node (lf 140204310388927) (lf 1103473177566429196) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 85232590957988797898440714) (lf 1008889886126374936) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 4362477601) (lf 9372026947921477763116) (lf 4362477601) (lf 4362477601)) (node (lf 140202699579599) (lf 117654455763016) (lf 140202699579599) (lf 140202699579599)) (node (lf 3375413) (lf 1103490771094913056) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597603) (lf 3219847) (lf 1130514569895690302) (lf 1597603)) (node (lf 95119098552483) (lf 1144000075715608604) (lf 95119098552483) (lf 95119098552483)) (node (lf 99740291233317385855918090) (lf 8855473082258443518004) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7449960491) (lf 8855419057754612645974) (lf 7449960491) (lf 7449960491))) (node (node (lf 7526974222789667537028) (lf 131948912345099) (lf 8560181037701221892104) (lf 7526974222789667537028)) (node (lf 3288703013) (lf 1080976072030158924) (lf 3288703013) (lf 3288703013)) (node (lf 14698569923) (lf 1080963974181027894) (lf 14698569923) (lf 14698569923)) (node (lf 2056437) (lf 126451891126374) (lf 2056437) (lf 2056437))) (node (node (lf 117108257235077) (lf 7084387477402337886232) (lf 8781695123058330501190) (lf 117108257235077)) (node (lf 4362526745) (lf 864785693569187884) (lf 4362526745) (lf 4362526745)) (node (lf 123159866687700) (lf 918839885153534016) (lf 123159866687700) (lf 123159866687700)) (node (lf 3350935) (lf 1103512759985618956) (lf 3350935) (lf 3350935))) (node (node (lf 1279039888305635340) (lf 810740302372831260) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 15235342531) (lf 837768493448773684) (lf 15235342531) (lf 15235342531)) (node (lf 123710025179297) (lf 7114358856) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162439) (lf 1103489671851704356) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000375941) (lf 864776899690758172) (lf 1103512763743715396) (lf 10000375941)) (node (lf 10846928735012479320070) (lf 864790095776448564) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5436448837) (lf 7896071254737473241142) (lf 5436448837) (lf 5436448837)) (node (lf 13429734147099646853164) (lf 9371981935014948159574) (lf 13429734147099646853164) (lf 13429734147099646853164))) (node (node (lf 1695883) (lf 702645111464624152) (lf 7010456383720266088468) (lf 1695883)) (node (lf 7449600047) (lf 1080983768611553370) (lf 7449600047) (lf 7449600047)) (node (lf 9003002018649834406036) (lf 1080966172667084858) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007221) (lf 1130491476527284232) (lf 2007221) (lf 2007221))) (node (node (lf 12215058578) (lf 954846689523990552) (lf 12215058578) (lf 12215058578)) (node (lf 1126004372998078618) (lf 8855355984270085161004) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9224362949183415074970) (lf 981890279936835648) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211535) (lf 1130522263658627092) (lf 3211535) (lf 3211535))) (node (node (lf 2214846491) (lf 6715425576528734748700) (lf 2214846491) (lf 2214846491)) (node (lf 116561454579844) (lf 954862082686779444) (lf 116561454579844) (lf 116561454579844)) (node (lf 57731139018789) (lf 963882478497087564) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391829) (lf 1103489671985922086) (lf 3391829) (lf 3391829)))) (node (node (node (lf 92918464454789) (lf 98963160465415) (lf 1130531063375659082) (lf 92918464454789)) (node (lf 128104447402149) (lf 100066833236022) (lf 128104447402149) (lf 128104447402149)) (node (lf 7449731147) (lf 100063611781174) (lf 7449731147) (lf 7449731147)) (node (lf 132507192058063) (lf 1035947768177016922) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10805715081) (lf 92369178263576) (lf 882793493264105504) (lf 10805715081)) (node (lf 1466419) (lf 131952670605424) (lf 1466419) (lf 1466419)) (node (lf 14967038163) (lf 8855419042361449857082) (lf 14967038163) (lf 14967038163)) (node (lf 16577650871) (lf 134699301863432) (lf 16577650871) (lf 16577650871))) (node (node (lf 14563942553) (lf 8265096191712208519192) (lf 14563942553) (lf 14563942553)) (node (lf 106115691372719) (lf 981879284820557868) (lf 106115691372719) (lf 106115691372719)) (node (lf 69825498701915) (lf 1080969471739166784) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227941) (lf 1130514567479771162) (lf 3227941) (lf 3227941))) (node (node (lf 88521223381137) (lf 864776895194464284) (lf 88521223381137) (lf 88521223381137)) (node (lf 126458200121538) (lf 918833288083767348) (lf 126458200121538) (lf 126458200121538)) (node (lf 128108608413863) (lf 1080976068272013388) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277151) (lf 1130507971483648042) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548883) (lf 3359091) (lf 16844980272) (lf 548883)) (node (lf 11476967587) (lf 9371900838335818137628) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852041) (lf 981883682867068980) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129454227529) (lf 1080980466318475348) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 81000833945388945089052676) (lf 105562445217856) (lf 720650712538939400) (lf 81000833945388945089052676)) (node (lf 6862972516324592599178) (lf 112161460944968) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 101553901350691461298454544) (lf 1008906378800791606) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129454063665) (lf 1144037459111116896) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 46732801187861) (lf 8855247886883911794712) (lf 891820483728162884) (lf 46732801187861)) (node (lf 99517816152213) (lf 819749698234925100) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426865737) (lf 963875879145504832) (lf 66526426865737) (lf 66526426865737)) (node (lf 1148555360443678910) (lf 137998104920076) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 120409073885339) (lf 1035911484024848408) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953567392) (lf 7822239241346715402292) (lf 12953567392) (lf 12953567392)) (node (lf 1144037465621446862) (lf 1144031961552699464) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3227961) (lf 134700912476192) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1409359877) (lf 3408255) (lf 1130531062570352702) (lf 1409359877)) (node (lf 95119098552453) (lf 9371981903129110954012) (lf 95119098552453) (lf 95119098552453)) (node (lf 120410282221763) (lf 98964100431924) (lf 120410282221763) (lf 120410282221763)) (node (lf 58830516477995) (lf 1008923971389489238) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 253969) (lf 9329115236) (lf 8560262102494514708488) (lf 253969)) (node (lf 11611226252) (lf 116559507701844) (lf 11611226252) (lf 11611226252)) (node (lf 48933972369429) (lf 8265006138411358617658) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056439) (lf 1144040757646000230) (lf 2056439) (lf 2056439))) (node (node (lf 117110136348821) (lf 7527136356769936703512) (lf 8560289168072744091736) (lf 117110136348821)) (node (lf 8120705077) (lf 963864884029227052) (lf 8120705077) (lf 8120705077)) (node (lf 123159866671256) (lf 954868681233039424) (lf 123159866671256) (lf 123159866671256)) (node (lf 3383707) (lf 1103473178103300116) (lf 3383707) (lf 3383707))) (node (node (lf 88521223397517) (lf 92369446535196) (lf 88521223397517) (lf 88521223397517)) (node (lf 1613893) (lf 7527136372163099492404) (lf 1613893) (lf 1613893)) (node (lf 123709958062240) (lf 1080990361923141704) (lf 123709958062240) (lf 123709958062240)) (node (lf 3457353) (lf 134701180911652) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13221666949) (lf 100066832859147) (lf 134703462613062) (lf 13221666949)) (node (lf 100616656707747) (lf 1008905283852566580) (lf 100616656707747) (lf 100616656707747)) (node (lf 120960038027460) (lf 8486367065097252634678) (lf 120960038027460) (lf 120960038027460)) (node (lf 62129856929871) (lf 9372026971011221946454) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1140957193) (lf 9371648634557661675544) (lf 7969741118750436147220) (lf 1140957193)) (node (lf 12819226791) (lf 123156577583200) (lf 12819226791) (lf 12819226791)) (node (lf 1761367) (lf 7896125300132025040954) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 1130494775062216712) (lf 8121147479) (lf 8121147479))) (node (node (lf 1253401) (lf 83569595187224) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 954857686116761644) (lf 1564735) (lf 1564735)) (node (lf 14832853197) (lf 1008911877701107776) (lf 14832853197) (lf 14832853197)) (node (lf 3326223) (lf 1103512760522489876) (lf 3326223) (lf 3326223))) (node (node (lf 6375858207) (lf 8855247889082935050268) (lf 6375858207) (lf 6375858207)) (node (lf 56630687899719) (lf 98962757976116) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029942616135) (lf 1008918473428697164) (lf 61029942616135) (lf 61029942616135)) (node (lf 3539285) (lf 1130514568285077542) (lf 3539285) (lf 3539285)))) (node (node (node (lf 83572548509828) (lf 864791193341919286) (lf 138003608223824) (lf 83572548509828)) (node (lf 127554691580068) (lf 1144014372185554998) (lf 127554691580068) (lf 127554691580068)) (node (lf 13893198023) (lf 918834386655871030) (lf 13893198023) (lf 13893198023)) (node (lf 140203773452495) (lf 119854821359706) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3422773267) (lf 7822194189957278826520) (lf 8560199065293870940192) (lf 3422773267)) (node (lf 3959840803) (lf 810742495758942252) (lf 3959840803) (lf 3959840803)) (node (lf 16577650887) (lf 102261695742010) (lf 16577650887) (lf 16577650887)) (node (lf 2089211) (lf 1103503963624030216) (lf 2089211) (lf 2089211))) (node (node (lf 119307817394313) (lf 954846691940007960) (lf 119307817394313) (lf 119307817394313)) (node (lf 140200551866551) (lf 1035922479141126188) (lf 140200551866551) (lf 140200551866551)) (node (lf 69825364451359) (lf 1008918473160097864) (lf 69825364451359) (lf 69825364451359)) (node (lf 3260711) (lf 1130531060154433562) (lf 3260711) (lf 3260711))) (node (node (lf 123705863938193) (lf 864776897476165660) (lf 123705863938193) (lf 123705863938193)) (node (lf 48933166964805) (lf 954862083760619572) (lf 48933166964805) (lf 48933166964805)) (node (lf 135805726941351) (lf 1144026463994839116) (lf 135805726941351) (lf 135805726941351)) (node (lf 3408225) (lf 1103492970789290026) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 138003608223792) (lf 1204357)) (node (lf 12013854883) (lf 963856090218020892) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 1008905280631341108) (lf 1663051) (lf 1663051)) (node (lf 16108036326) (lf 1035944470581657684) (lf 16108036326) (lf 16108036326))) (node (node (lf 95118293082253) (lf 112159515148364) (lf 74772159791112) (lf 95118293082253)) (node (lf 837765199679471754) (lf 11275108424) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6107619411) (lf 100062672486454) (lf 6107619411) (lf 6107619411)) (node (lf 16175186152) (lf 1144040757645852772) (lf 16175186152) (lf 16175186152))) (node (node (lf 117108257235091) (lf 819738699897421848) (lf 1044942872669454404) (lf 117108257235091)) (node (lf 134152566636692) (lf 8264979109117012951084) (lf 134152566636692) (lf 134152566636692)) (node (lf 53332287234073) (lf 1080969471201968192) (lf 53332287234073) (lf 53332287234073)) (node (lf 3162371) (lf 1130512367516958732) (lf 3162371) (lf 3162371))) (node (node (lf 981886983818403978) (lf 1143997876692353048) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 5033730115) (lf 819754094939258932) (lf 5033730115) (lf 5033730115)) (node (lf 53332690018337) (lf 1144034160575987784) (lf 53332690018337) (lf 53332690018337)) (node (lf 3440955) (lf 1130531060557086752) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483134469) (lf 702645114081869848) (lf 1130512371275055172) (lf 2483134469)) (node (lf 810742502202319010) (lf 1080949680529866780) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 981896882577490058) (lf 7084387493895012302902) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 876621) (lf 1035945568885309526) (lf 876621) (lf 876621))) (node (node (lf 385055) (lf 131948912394247) (lf 666609716033650700) (lf 385055)) (node (lf 3288719399) (lf 1008923975550238806) (lf 3288719399) (lf 3288719399)) (node (lf 1531272257522515988) (lf 8855301948771138011194) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2056419) (lf 1144046255204139120) (lf 2056419) (lf 2056419))) (node (node (lf 7822230220957885309074) (lf 8265006119719660945432) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 34638576050203) (lf 94565114118188) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558297154224275482) (lf 8486466149786613104704) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260681) (lf 134700106907668) (lf 3260681) (lf 3260681))) (node (node (lf 88521223348365) (lf 7084324429206577840156) (lf 88521223348365) (lf 88521223348365)) (node (lf 55531042086981) (lf 8265006135112823734324) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181475939) (lf 131949449314376) (lf 7181475939) (lf 7181475939)) (node (lf 3260747) (lf 1103509463061299236) (lf 3260747) (lf 3260747)))) (node (node (node (lf 319495) (lf 94567328940076) (lf 1103509465343000646) (lf 319495)) (node (lf 127005875314855) (lf 98967321772084) (lf 127005875314855) (lf 127005875314855)) (node (lf 120960037978252) (lf 9371810780636921724982) (lf 120960037978252) (lf 120960037978252)) (node (lf 61030076833871) (lf 8855446081551400173658) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 2214731785) (lf 92369177870360) (lf 909808493958610964) (lf 2214731785)) (node (lf 62126769446957) (lf 11275272292) (lf 62126769446957) (lf 62126769446957)) (node (lf 12618104419557713788998) (lf 9371864826031473524794) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8523800631) (lf 137997836484616) (lf 8523800631) (lf 8523800631))) (node (node (lf 5972893717) (lf 83570937364504) (lf 5972893717) (lf 5972893717)) (node (lf 69823216705591) (lf 8265105209906579554348) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101304989) (lf 105561170149440) (lf 15101304989) (lf 15101304989)) (node (lf 3391773) (lf 1130493676758532122) (lf 3391773) (lf 3391773))) (node (node (lf 35736342732825) (lf 819740898920677404) (lf 35736342732825) (lf 35736342732825)) (node (lf 98531217821735768226848774) (lf 1144013269854912564) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108203214782563847118798918) (lf 1035940071327170636) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490135) (lf 1130522264866586662) (lf 3490135) (lf 3490135)))) (node (node (node (lf 106507) (lf 100062672109579) (lf 138004682096720) (lf 106507)) (node (lf 127554691563656) (lf 102265856540730) (lf 127554691563656) (lf 127554691563656)) (node (lf 16040714439) (lf 954863183272247350) (lf 16040714439) (lf 16040714439)) (node (lf 1080995317645164718) (lf 1035951066443448416) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 12013707411) (lf 774702706844860440) (lf 8560262118987189125158) (lf 12013707411)) (node (lf 12148170915) (lf 8264952087519248678956) (lf 12148170915) (lf 12148170915)) (node (lf 48934106603593) (lf 1035930175990972474) (lf 48934106603593) (lf 48934106603593)) (node (lf 2007261) (lf 1103512759717183496) (lf 2007261) (lf 2007261))) (node (node (lf 50029859676187) (lf 963853889852588056) (lf 50029859676187) (lf 50029859676187)) (node (lf 1144019871287689398) (lf 1144008871808630828) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 123710025195727) (lf 112158239719496) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195179) (lf 1130494776672829472) (lf 3195179) (lf 3195179))) (node (node (lf 123708011454617) (lf 981870486714122268) (lf 123708011454617) (lf 123708011454617)) (node (lf 57729796874311) (lf 9371900851529957670964) (lf 57729796874311) (lf 57729796874311)) (node (lf 8781695141208057757862) (lf 963886875604074580) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375461) (lf 1130522265135022122) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1335435) (lf 3449251) (lf 138004682096688) (lf 1335435)) (node (lf 8338730055520019054755) (lf 1008892085552283676) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979639883) (lf 1080962874132430900) (lf 58829979639883) (lf 58829979639883)) (node (lf 131957033582760) (lf 1080980466855444564) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 112710479093893) (lf 1080983766665396314) (lf 7969876220142187741192) (lf 112710479093893)) (node (lf 3288703019) (lf 139649252048968) (lf 3288703019) (lf 3288703019)) (node (lf 14295916691) (lf 1035927976967716918) (lf 14295916691) (lf 14295916691)) (node (lf 811091) (lf 131949449314404) (lf 811091) (lf 811091))) (node (node (lf 86321931657349) (lf 819738701776470040) (lf 972886377069412422) (lf 86321931657349)) (node (lf 1107989974220161190) (lf 864785691287486508) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123709622509781) (lf 8265060184905422045248) (lf 123709622509781) (lf 123709622509781)) (node (lf 3252619) (lf 1103500665357533196) (lf 3252619) (lf 3252619))) (node (node (lf 18143888236557) (lf 1143997876692402200) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161584323) (lf 9371765743541136310324) (lf 14161584323) (lf 14161584323)) (node (lf 12986944728738332016672) (lf 1080987063388209224) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3350935) (lf 1130496975964553252) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 774704900767711239) (lf 1130522266879852612) (lf 9463472261)) (node (lf 810742502202318980) (lf 94569275097132) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 5436448843) (lf 837769594302578742) (lf 5436448843) (lf 5436448843)) (node (lf 925741) (lf 1144031961552814166) (lf 925741) (lf 925741))) (node (node (lf 1187979) (lf 6346382606463792283672) (lf 76971183046668) (lf 1187979)) (node (lf 4228243499) (lf 1144031964371599446) (lf 4228243499) (lf 4228243499)) (node (lf 121510599237781) (lf 981886979388538938) (lf 121510599237781) (lf 121510599237781)) (node (lf 1859763) (lf 1130484879457419272) (lf 1859763) (lf 1859763))) (node (node (lf 12282175635) (lf 8855301930079440338968) (lf 12282175635) (lf 12282175635)) (node (lf 1414162721943142426) (lf 7822338316140471222316) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610245001371) (lf 9371909865326282195008) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195149) (lf 1130514567077117972) (lf 3195149) (lf 3195149))) (node (node (lf 990879889489084564) (lf 8043555121041219354652) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 117111747289221) (lf 8855301945472603127860) (lf 117111747289221) (lf 117111747289221)) (node (lf 126459072495778) (lf 8855392030659290234956) (lf 126459072495778) (lf 126459072495778)) (node (lf 3244369) (lf 1130496976098770982) (lf 3244369) (lf 3244369)))) (node (node (node (lf 79791760533807327459983364) (lf 954862086377865268) (lf 134703731048522) (lf 79791760533807327459983364)) (node (lf 1035923583082487970) (lf 918834390816620598) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 6376005711) (lf 100062269603894) (lf 6376005711) (lf 6376005711)) (node (lf 110621361578709332567638062) (lf 119853881786458) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 5436088337) (lf 1008898685709058072) (lf 7010483408616565243930) (lf 5436088337)) (node (lf 11216124826914795126800) (lf 1144040760464621670) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14967054551) (lf 963872581550260282) (lf 14967054551) (lf 14967054551)) (node (lf 17114783959) (lf 1103490769484300296) (lf 17114783959) (lf 17114783959))) (node (node (lf 10805780629) (lf 8855355973274968883224) (lf 10805780629) (lf 10805780629)) (node (lf 96114251522628260181950494) (lf 8265123224305089069100) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 8265136760400524181660) (lf 1035933475465379904) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3178785) (lf 1130507970409906202) (lf 3178785) (lf 3178785))) (node (node (lf 87045020344130017658339344) (lf 819740902141902876) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 127008023044291) (lf 8265060178308352278580) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108608643239) (lf 1144026463994675276) (lf 128108608643239) (lf 128108608643239)) (node (lf 3440987) (lf 1103512761730449446) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1155211) (lf 981886979388424199) (lf 1103512765085892696) (lf 1155211)) (node (lf 58827831894059) (lf 963875884648546368) (lf 58827831894059) (lf 58827831894059)) (node (lf 53331750395977) (lf 963870382527004726) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584211049) (lf 1144037459110953056) (lf 7584211049) (lf 7584211049))) (node (node (lf 1728659) (lf 7527082313574408159256) (lf 891820483057057840) (lf 1728659)) (node (lf 12282388627) (lf 810742498980167724) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769431) (lf 1080966172667363386) (lf 66526963769431) (lf 66526963769431)) (node (lf 1720444884563640414) (lf 1130488178260787212) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 50031738707987) (lf 8265123213309972791320) (lf 50031738707987) (lf 50031738707987)) (node (lf 1581121) (lf 1080958476085968940) (lf 1581121) (lf 1581121)) (node (lf 140202833862863) (lf 116555346772040) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244337) (lf 137999447097376) (lf 3244337) (lf 3244337))) (node (node (lf 1008911880453062808) (lf 1080949679992668188) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 57729259986953) (lf 8486466143189543338036) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 981901274113589332) (lf 1908841) (lf 1908841)) (node (lf 3408231) (lf 134702925594672) (lf 3408231) (lf 3408231)))))) (node (node (node (node (node (lf 548871) (lf 3285391) (lf 134703730999344) (lf 548871)) (node (lf 2885984291) (lf 954848890023739420) (lf 2885984291) (lf 2885984291)) (node (lf 48933166948361) (lf 8265123228703135580212) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129454243913) (lf 1008922872817385556) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 42333143932933) (lf 981890281211904064) (lf 630578719991365640) (lf 42333143932933)) (node (lf 102816082665643) (lf 1080969474960392256) (lf 102816082665643) (lf 102816082665643)) (node (lf 101553310987325458780586000) (lf 981884781439172662) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 62129856716849) (lf 1144037459111002208) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46731190542357) (lf 810731502521712664) (lf 1044953867785797680) (lf 46731190542357)) (node (lf 3557187605) (lf 8264961094718503436332) (lf 3557187605) (lf 3557187605)) (node (lf 53332287332425) (lf 1144016568390189114) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204310257855) (lf 1130494775330652172) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 85232590957989897410068490) (lf 1008889886529028120) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953567392) (lf 7084369478396991160372) (lf 12953567392) (lf 12953567392)) (node (lf 1008928926708973774) (lf 1035945568885194824) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3391797) (lf 1130512368859136032) (lf 3391797) (lf 3391797)))) (node (node (node (lf 873787397950750852) (lf 3416479) (lf 134702925742142) (lf 873787397950750852)) (node (lf 99517145063587) (lf 1035913683316555804) (lf 99517145063587) (lf 99517145063587)) (node (lf 99740291233317385788735498) (lf 1035926878395613236) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7181459499) (lf 981902374564741206) (lf 7181459499) (lf 7181459499))) (node (node (lf 7527046280383705464964) (lf 131950724382820) (lf 972852292208951304) (lf 7527046280383705464964)) (node (lf 95119232770189) (lf 963886879764824148) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569875) (lf 1144014369366933558) (lf 14698569875) (lf 14698569875)) (node (lf 2007267) (lf 1144040757645885542) (lf 2007267) (lf 2007267))) (node (node (lf 117110136316053) (lf 8043618169236979400728) (lf 999917870841004112) (lf 117110136316053)) (node (lf 8120705079) (lf 864785694508711980) (lf 8120705079) (lf 8120705079)) (node (lf 1008925627905638552) (lf 7896161332227578953792) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3416479) (lf 1130534357749841932) (lf 3416479) (lf 3416479))) (node (node (lf 1279038238836817932) (lf 837761900137103388) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14161633475) (lf 837768493851426868) (lf 14161633475) (lf 14161633475)) (node (lf 123709958095064) (lf 131948912345160) (lf 123709958095064) (lf 123709958095064)) (node (lf 3227975) (lf 1103490771363348516) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074117765) (lf 954848892238331932) (lf 1130534361507938372) (lf 11074117765)) (node (lf 10847144907794593103878) (lf 954862088324022324) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388872717) (lf 8043645207327418089526) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 1080981565830152278) (lf 1957999) (lf 1957999))) (node (node (lf 1695919) (lf 702645111867277336) (lf 720657307461222420) (lf 1695919)) (node (lf 11745452199) (lf 119858042699866) (lf 11745452199) (lf 11745452199)) (node (lf 9002984002601856041108) (lf 102262635036730) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023543) (lf 1103472077786349576) (lf 2023543) (lf 2023543))) (node (node (lf 14362542226) (lf 963853888912949272) (lf 14362542226) (lf 14362542226)) (node (lf 1126004372998013082) (lf 9371864818334892130348) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9224371956382669815962) (lf 9371927879724791709760) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244303) (lf 1130525562193559572) (lf 3244303) (lf 3244303))) (node (node (lf 4228128799) (lf 810733699665920028) (lf 4228128799) (lf 4228128799)) (node (lf 954875284410613892) (lf 963869282075738164) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 6778560549) (lf 9371909871923351961676) (lf 6778560549) (lf 6778560549)) (node (lf 3424597) (lf 1130511269750145062) (lf 3424597) (lf 3424597)))) (node (node (node (lf 92919001325701) (lf 98965375500340) (lf 1130534361910591562) (lf 92919001325701)) (node (lf 128104447402121) (lf 100066833285174) (lf 128104447402121) (lf 128104447402121)) (node (lf 6375989319) (lf 8043699250522946633782) (lf 6375989319) (lf 6375989319)) (node (lf 132507192058031) (lf 8855473103149164445786) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 87970662154376) (lf 1144006674530418712) (lf 8560172043696106668064) (lf 87970662154376)) (node (lf 3691421747) (lf 1144046258022760560) (lf 3691421747) (lf 3691421747)) (node (lf 135804653068487) (lf 981886981401952314) (lf 135804653068487) (lf 135804653068487)) (node (lf 1144050110474928310) (lf 137997836746760) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 14563877001) (lf 954846690597830680) (lf 14563877001) (lf 14563877001)) (node (lf 140200686117047) (lf 1008900881242652716) (lf 140200686117047) (lf 140200686117047)) (node (lf 69825498701911) (lf 9372026958916594040896) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162407) (lf 137999044706330) (lf 3162407) (lf 3162407))) (node (node (lf 106113677893785) (lf 7896071240443822080028) (lf 106113677893785) (lf 106113677893785)) (node (lf 126458200178887) (lf 9371864822732938641460) (lf 126458200178887) (lf 126458200178887)) (node (lf 131407143526599) (lf 112158239965260) (lf 131407143526599) (lf 131407143526599)) (node (lf 3318163) (lf 1130511270018580522) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548899) (lf 3391859) (lf 134704670638128) (lf 548899)) (node (lf 12013838499) (lf 8265105201110486532124) (lf 12013838499) (lf 12013838499)) (node (lf 57729796874249) (lf 9371927873127721943092) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500738633) (lf 116556286427220) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 81000834017446539126980612) (lf 105562445267008) (lf 8560009900915381501960) (lf 81000834017446539126980612)) (node (lf 783720904639398026) (lf 116559507521608) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1728595) (lf 1008906379203444790) (lf 1728595) (lf 1728595)) (node (lf 16175186152) (lf 126450951569508) (lf 16175186152) (lf 16175186152))) (node (node (lf 46732801122309) (lf 810731503863889944) (lf 7969885260326791331908) (lf 46732801122309)) (node (lf 134152566751396) (lf 7084387488397454164012) (lf 134152566751396) (lf 134152566751396)) (node (lf 48933972287513) (lf 1008911876090298432) (lf 48933972287513) (lf 48933972287513)) (node (lf 1148555360443547838) (lf 1130507969470382092) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 120409073868947) (lf 83569998069784) (lf 120409073868947) (lf 120409073868947)) (node (lf 1581216) (lf 7896026217641687826484) (lf 1581216) (lf 1581216)) (node (lf 1144036915530088654) (lf 119853479051336) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3277113) (lf 137999447359520) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2483101701) (lf 3441023) (lf 1103512763341062206) (lf 2483101701)) (node (lf 99517145063557) (lf 1080949679992946716) (lf 99517145063557) (lf 99517145063557)) (node (lf 981897982156300482) (lf 1144013269855191092) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 13355938164155175485482) (lf 8855446079352376918102) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 647185) (lf 126450951569415) (lf 7010429357724455305228) (lf 647185)) (node (lf 11611177100) (lf 116559507816532) (lf 11611177100) (lf 11611177100)) (node (lf 46734814781461) (lf 864793389747929146) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023651) (lf 131949449314410) (lf 2023651) (lf 2023651))) (node (node (lf 117110136283269) (lf 7822284261949826400280) (lf 8781695132953935151192) (lf 117110136283269)) (node (lf 8120606745) (lf 981879282807144492) (lf 8120606745) (lf 8120606745)) (node (lf 1794139) (lf 954868682172563520) (lf 1794139) (lf 1794139)) (node (lf 3178761) (lf 1130494775867523092) (lf 3178761) (lf 3178761))) (node (node (lf 121506840682651) (lf 92369446584348) (lf 121506840682651) (lf 121506840682651)) (node (lf 46734412161093) (lf 7822284277342989189172) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709823844512) (lf 126451891093576) (lf 123709823844512) (lf 123709823844512)) (node (lf 3162443) (lf 137999715794980) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221798021) (lf 105564391079947) (lf 138001997496390) (lf 13221798021)) (node (lf 127004935774371) (lf 98967321608244) (lf 127004935774371) (lf 127004935774371)) (node (lf 112713499443340) (lf 864791191127326774) (lf 112713499443340) (lf 112713499443340)) (node (lf 69826572574823) (lf 1144031961552978006) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 2214731789) (lf 810740302104395800) (lf 972858889278455828) (lf 2214731789)) (node (lf 16040452263) (lf 126455112319076) (lf 16040452263) (lf 16040452263)) (node (lf 52232775721031) (lf 8043699252721969889338) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121147447) (lf 1103475376321282056) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143619751945) (lf 1035911484024619032) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738356244535) (lf 954857687056285740) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832853149) (lf 1035933474257403968) (lf 14832853149) (lf 14832853149)) (node (lf 3195163) (lf 1130534358286712852) (lf 3195163) (lf 3195163))) (node (node (lf 1318945) (lf 810733702887145500) (lf 1318945) (lf 1318945)) (node (lf 98530627489893313900199942) (lf 98963160629300) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029942616103) (lf 8855446073854818779212) (lf 61029942616103) (lf 61029942616103)) (node (lf 3359063) (lf 134701315129382) (lf 3359063) (lf 3359063)))) (node (node (node (lf 92368641532036) (lf 100062269456395) (lf 134705744511056) (lf 92368641532036)) (node (lf 1044928033423917192) (lf 102265856262202) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14966972619) (lf 918834387595395126) (lf 14966972619) (lf 14966972619)) (node (lf 140203773452463) (lf 1144034160576118874) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5570256915) (lf 8043555118842196099096) (lf 972865486348484640) (lf 5570256915)) (node (lf 3959840787) (lf 7527082324569524437036) (lf 3959840787) (lf 3959840787)) (node (lf 9076798002144061571270) (lf 1080966172667314234) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056411) (lf 1130525561388253192) (lf 2056411) (lf 2056411))) (node (node (lf 972865490711117960) (lf 9371900836136794882072) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 140200551866543) (lf 94565114347564) (lf 140200551866543) (lf 140200551866543)) (node (lf 105785658228184424664121374) (lf 112156897542216) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3309863) (lf 1130534358689366042) (lf 3309863) (lf 3309863))) (node (node (lf 123708011454621) (lf 864776898415689756) (lf 123708011454621) (lf 123708011454621)) (node (lf 57729259987013) (lf 954862084163272756) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407143297191) (lf 8265105231896812109908) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440993) (lf 1130514568553513002) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 134705744511024) (lf 1335429)) (node (lf 15235080355) (lf 9371909845535072895004) (lf 15235080355) (lf 15235080355)) (node (lf 50033081294923) (lf 9371954894725486215220) (lf 50033081294923) (lf 50033081294923)) (node (lf 131957033582760) (lf 1080980466318524500) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 112710479126669) (lf 116557561659476) (lf 7969849198544423469064) (lf 112710479126669)) (node (lf 1417261) (lf 11275157576) (lf 1417261) (lf 1417261)) (node (lf 14430150867) (lf 1080963973644058678) (lf 14430150867) (lf 14430150867)) (node (lf 1974504) (lf 131948912394340) (lf 1974504) (lf 1974504))) (node (node (lf 99516339626131) (lf 7527091320773662916632) (lf 8191327254005001420868) (lf 99516339626131)) (node (lf 1499191) (lf 837764095402262572) (lf 1499191) (lf 1499191)) (node (lf 66526963769369) (lf 105561169920064) (lf 66526963769369) (lf 66526963769369)) (node (lf 3187075) (lf 1130514566540247052) (lf 3187075) (lf 3187075))) (node (node (lf 981886983751221386) (lf 9371981900930087698456) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 5033746499) (lf 819754095341912116) (lf 5033746499) (lf 5033746499)) (node (lf 53332689952801) (lf 123152013983816) (lf 53332689952801) (lf 53332689952801)) (node (lf 3506491) (lf 1130534359092019232) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630618117) (lf 810731505138958360) (lf 134703328395332) (lf 4630618117)) (node (lf 774711505958748292) (lf 9372026939125384740892) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 981897982089117834) (lf 8043618185729653817398) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 876589) (lf 117654858530902) (lf 876589) (lf 876589))) (node (node (lf 647199) (lf 131950724382826) (lf 7010456379322219577356) (lf 647199)) (node (lf 4228259887) (lf 117659019280470) (lf 4228259887) (lf 4228259887)) (node (lf 1531272257522401300) (lf 864793391090106426) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2056403) (lf 1103458883646619656) (lf 2056403) (lf 2056403))) (node (node (lf 7822230218758660702340) (lf 864774698050256920) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1414164371814629418) (lf 1080958476085690412) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1558295504352788506) (lf 963875880487796800) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293449) (lf 137998641790996) (lf 3293449) (lf 3293449))) (node (node (lf 121506840682645) (lf 7527046286976412385308) (lf 121506840682645) (lf 121506840682645)) (node (lf 97926090784102505085681668) (lf 864790091213045812) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7181492323) (lf 1144046255204073544) (lf 7181492323) (lf 7181492323)) (node (lf 3293515) (lf 1103512761596231716) (lf 3293515) (lf 3293515)))) (node (node (node (lf 581639) (lf 94567328989228) (lf 1130531063107223622) (lf 581639)) (node (lf 127005875298467) (lf 1144013272673927220) (lf 127005875298467) (lf 127005875298467)) (node (lf 1695823) (lf 954863182198407222) (lf 1695823) (lf 1695823)) (node (lf 69826438324303) (lf 1008926171352268890) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3288473609) (lf 918826693161484312) (lf 8191327227616722354196) (lf 3288473609)) (node (lf 62125695672337) (lf 139649252048996) (lf 62125695672337) (lf 62125695672337)) (node (lf 12618104422856315822150) (lf 8265096210403906191418) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 7986798679) (lf 1130507969201946632) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214797321) (lf 1143997876692123672) (lf 2214797321) (lf 2214797321)) (node (lf 69823216705583) (lf 963864884968865836) (lf 69823216705583) (lf 69823216705583)) (node (lf 14832804045) (lf 1144019866924908608) (lf 14832804045) (lf 14832804045)) (node (lf 3440925) (lf 1130494776270176282) (lf 3440925) (lf 3440925))) (node (node (lf 53328528777241) (lf 7896026204447548293148) (lf 53328528777241) (lf 53328528777241)) (node (lf 98531217821735768159698950) (lf 7822338320538517733428) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108203214782563847118798886) (lf 112157300392012) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277145) (lf 1130525563401519142) (lf 3277145) (lf 3277145)))) (node (node (node (lf 221195) (lf 100064887128118) (lf 1103503968992739416) (lf 221195)) (node (lf 1400875) (lf 1144016571208810554) (lf 1400875) (lf 1400875)) (node (lf 16040845519) (lf 954863183674900534) (lf 16040845519) (lf 16040845519)) (node (lf 1144046262788145326) (lf 123152416669792) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 14161191059) (lf 6715425574329711493144) (lf 7969885246033140170794) (lf 14161191059)) (node (lf 12148170899) (lf 810742497637990444) (lf 12148170899) (lf 12148170899)) (node (lf 66526426882133) (lf 8855473085556978401338) (lf 66526426882133) (lf 66526426882133)) (node (lf 16779215068) (lf 1130534357481406472) (lf 16779215068) (lf 16779215068))) (node (node (lf 50031738724379) (lf 8855401009271242670104) (lf 50031738724379) (lf 50031738724379)) (node (lf 1144019871287689390) (lf 1035922479409578028) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 140202833862875) (lf 963886874261880904) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244331) (lf 1103475377931894816) (lf 3244331) (lf 3244331))) (node (node (lf 123708011454609) (lf 1008892084880998428) (lf 123708011454609) (lf 123708011454609)) (node (lf 44535120453641) (lf 8043744285419708792884) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076843046387410583718) (lf 8855401042256591503444) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391845) (lf 1130525563669954602) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1597579) (lf 3473785) (lf 1130511271360757822) (lf 1597579)) (node (lf 1351717) (lf 85769021325340) (lf 1351717) (lf 1351717)) (node (lf 58829979607107) (lf 98964100382772) (lf 58829979607107) (lf 58829979607107)) (node (lf 16108036264) (lf 9372026969911710318676) (lf 16108036264) (lf 16108036264))) (node (node (lf 112711552835717) (lf 126450683117579) (lf 8560172030501967134728) (lf 112711552835717)) (node (lf 24741897609229) (lf 954875282463555660) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698602707) (lf 1080963973644107830) (lf 14698602707) (lf 14698602707)) (node (lf 679987) (lf 1144046255204073572) (lf 679987) (lf 679987))) (node (node (lf 99516339658901) (lf 819738702179123224) (lf 1044943972181082182) (lf 99516339658901)) (node (lf 4362526773) (lf 8043645201829859950636) (lf 4362526773) (lf 4362526773)) (node (lf 119311441764505) (lf 918839883811356736) (lf 119311441764505) (lf 119311441764505)) (node (lf 3285391) (lf 1130522263121756172) (lf 3285391) (lf 3285391))) (node (node (lf 15944730714125) (lf 1080947481506611224) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235326147) (lf 7084387492795500675124) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401054597152) (lf 123153356161096) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3547567) (lf 134701180649508) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 774704900767711243) (lf 1103503967650562116) (lf 10000343173)) (node (lf 1368103) (lf 94569275146284) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 864791188845625398) (lf 44535388921869) (lf 44535388921869)) (node (lf 827469) (lf 1035945569153761366) (lf 827469) (lf 827469))) (node (node (lf 1433745) (lf 6641530511643681980440) (lf 8560172032700990390284) (lf 1433745)) (node (lf 7449468971) (lf 119858042536026) (lf 7449468971) (lf 7449468971)) (node (lf 119311307415701) (lf 1008908577555415098) (lf 119311307415701) (lf 119311307415701)) (node (lf 1728691) (lf 1103466580228128776) (lf 1728691) (lf 1728691))) (node (node (lf 14429659283) (lf 864774699392434200) (lf 14429659283) (lf 14429659283)) (node (lf 105015911276715) (lf 8265060173910305767468) (lf 105015911276715) (lf 105015911276715)) (node (lf 9224371956933029675210) (lf 8265123235300205346880) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244301) (lf 134700107169812) (lf 3244301) (lf 3244301))) (node (node (lf 990879889489084556) (lf 8264916049926136627228) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 116561924366530) (lf 864790092555223092) (lf 116561924366530) (lf 116561924366530)) (node (lf 7047258211) (lf 954875279242330188) (lf 7047258211) (lf 7047258211)) (node (lf 3293521) (lf 134701314867238) (lf 3293521) (lf 3293521)))) (node (node (node (lf 9740205138888510980100) (lf 963869285632622644) (lf 138002265931850) (lf 9740205138888510980100)) (node (lf 1035927981531660455) (lf 963870387090407478) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 7449747535) (lf 1035927976699035702) (lf 7449747535) (lf 7449747535)) (node (lf 110621361578709332299202606) (lf 1080983764853358682) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 5436219409) (lf 92369178099736) (lf 972865486348222496) (lf 5436219409)) (node (lf 91882494649641645491191824) (lf 131952670539882) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 135804250415303) (lf 8265123232001670463546) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114783927) (lf 1130512367248523272) (lf 17114783927) (lf 17114783927))) (node (node (lf 10268876937) (lf 918817894920978456) (lf 10268876937) (lf 10268876937)) (node (lf 106115691405495) (lf 981879283478380588) (lf 106115691405495) (lf 106115691405495)) (node (lf 1826911) (lf 1080969471202246720) (lf 1826911) (lf 1826911)) (node (lf 3244321) (lf 1103489671180615706) (lf 3244321) (lf 3244321))) (node (node (lf 87046201075363972919820304) (lf 7527109337371195686940) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 127008023109831) (lf 918833286741590068) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805726957799) (lf 8855473095452583051340) (lf 135805726957799) (lf 135805726957799)) (node (lf 3473755) (lf 1130534359494672422) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1269899) (lf 981886982677020730) (lf 1130534362850115672) (lf 1269899)) (node (lf 90067113590792198824411146) (lf 981890283158061120) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62127843418185) (lf 8486466144289054965814) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584211025) (lf 8855473106447699329120) (lf 7584211025) (lf 7584211025))) (node (node (lf 12013756563) (lf 7822230218754297856024) (lf 107757508788272) (lf 12013756563)) (node (lf 12550824099) (lf 7084369473998944649260) (lf 12550824099) (lf 12550824099)) (node (lf 53332287348761) (lf 102262635315258) (lf 53332287348761) (lf 53332287348761)) (node (lf 1720444884563640382) (lf 1103469879031496716) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 85231410240267290920763402) (lf 981868288362102808) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362592305) (lf 94566053920812) (lf 4362592305) (lf 4362592305)) (node (lf 122610245099727) (lf 1080980466318344264) (lf 122610245099727) (lf 122610245099727)) (node (lf 3260721) (lf 1103486373048336416) (lf 3260721) (lf 3260721))) (node (node (lf 1008911880453062800) (lf 85769960620060) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 48933703852101) (lf 963869283418030132) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129454243941) (lf 981901275053113428) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457383) (lf 138001460478000) (lf 3457383) (lf 3457383)))))))
set_option maxRecDepth 524288 in
private def p36620 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fec84082090b1e162c4de8375062e09143b387690e2e1c6c3bc877505b209fc90186ef02f60504477833116c926f605a80b1015a1bbc1be920705b23dbc3bc81c50e2e3e5c3b981ef04fe05ec0b989bca40f1bc43779200a40b1bc437781cb24073dbc900c0f9032d47fe16c91fd81761de48fdc8230e8547e637780df05b21de438b87430176116422d91f0a3ef06640cd819d1e9e3c9c8fac045014547ce377846708c647c682d919320cd47be37886ed23db02fc1bd51eb859a082c12d51e9897e04da8f3c20b04b9479605f91e3871e0dda8eec6c90dfe44fe89f86eaa3b303840374b178de21bbc396c07f032d13962728b730dda2dd41a686c90dfe20a4396881723b241fc58b88f10a322cca58bc4e516e61bb45ba834d0d921bfc414872d102e476483f86f1162e1bbc5af88550de61adc3528141027a2d5c0cb84f71ede2d2c0bb84c5024227028ecc6ed16ea1b2435a86ad09e21bac2fe91d90be6095451e44e589ca47745b944e58dde2d7c3768b7516ce159484084e5018e162a8eec6ed0de20dd48ee8b08a3c31bc4376837aa3bb0e3c19481f511e1476e37886ed05a20dda8ecc6ed16ea0d345b686d116de194c37f88290e5a205c37585fd0c0a476a394c6630e191c1e28984830c22468a272c4e50e0e0dcc5b38b7323b21ca210ac215042e1b028d3c55b234d1ca627287070e522d9a395c72b10411ca658486cf069a157c599872906d22dd48e588290e5a205c8ee86ea8e532ccc584837b0e121ca28efc6c30ded1ca6367855f23be1fbc394881b0dd617f4308869516e1477e1c781cf0b351c1e1a68b670abe2dcc383836716ea1b2439388290e5a205c8ec86eb166647762fe861123b71a5c5b851d783ae166a383cb7323ae1c1a8ecc5131665475e5918331028223c28eac6cb0c121baa8e9c17703451c9e36487008e0f13945918b7316ce157c5ab872709fa1b3437687090e0e2ccc8e986eb2346206c23e872916821fbc2cd81d91382156c19686f70d8a2bda8e9c5fd0c1228f45b682550bf217cc23983a507c146ce8d987908f0f209c3c351d1823e45ae362916aa387073c1c751c18dae0f34268516b85e20c42393c377018e1632272c34d0abe470c584836d16ea139439688290e021b245b944e596ce470c58482f906d61c9c372836d22d62c8c2af87c30fd6205c8e0859b0b3207648e889c1169613948e98b730d8a0cb457b51d396ea1bc442a86c123a62d7c24984b316e62ccc36484010dd5474e0c6834904360a3a8e8c1d903b627048de88f0a38347045b351cfa2f2009a8e0cb330a262dca393d1c316120db45ba916b16461bc41a68b670abe2d5c2c685890da611bc3808829105a1cb439387530f861fac3ed91c1169612642a5854502e206344e081d903461b0c2cd810309e213128e0c4f32381470e8e18b72a39b1f1c25a51cb8daa1c028e4c599238f1f1441387eca38745ac1938b22a383124425a84b30b36166408181cf03b227048e081bd02e2063429a8b5ea383153c2ad8b5f168210ec89a51bd8d86125c28f8559024213128b5c6f1069a2d9c42a855f06c60d7c1b08b7516121b5438088290e5a1f0c40b8b73065223c48de91c10b16032424f81f123862d2c28486eb0bfa0c8c51e8af700d21b14179917d0622047c08980e704e6012c11380ab04c2009c2dc86e1085a45ac1ee83aaa387127c361851f0a961314093832315ed470619488f10afe2d7c8e0850916961b0c19191c315ed471636191c385e6049c18851c186462bdc36282f30622040c0938b4b237f124c25a51bd96ce0ca44788b5709fa0c8c57b86c505e60c4408181271696124425a481190221a823abc7570f8f20743e347d98fb220ac3a951bb8fc21fcc3cb51b98f8646de41587d8a36b1f648d9c82b102d46c629a86a10fba207440851af89a21f0c3e7c82b0f9d46b63788345068e0bfc14751ab8042008c2de51a98ab6025c0f681bea34f07ac04b81bea34b0b1c14751a38dd646862cc919f903620743f7519d89ea466e24884b2a333005401183c0a32f0d141a48081041a0b24147519586c60d128c9c08308da0e8421b51918d8a0c3a8c7c15d1bbf03c40984dd59baa377c2ff860b1bc1377e6f486011bbd37566ed8dd90c0a37528c6d18d214e0fd4851518da30242a41fc90a0a3170b748c4c76710461de21a4c6f10691461e23984e90b0d461637686f6a30703040fd518188160fcc852517f81ca05a4036517d85e60c3a8bdc0c5004d45e610782110d8145de23683e0a2eb11bc21b517381ca058c0fc517188ee0322254c0f7095145be2a98450a2db1164245516b80460e741cf8139061a1b028b4c0e502c607ea8b3c0e502da01b28b2c16b0a59458e0ae916181e204ca8afc55308a9457637686f11a01456e134806ea2b30f3c24391578f4a455641187b8a2a7044c1148026a2a33b8c2988eeea29f0e641f1514d8d6e1aa48a5c55b0ded45261658290a28f084c146514590321fde41387f6a2871adc35491418aa61bda89fc817227b20ac414513b8202064a89cc49b093a009a89bc213058e098289ac56122671254299441389f611f42094c7b98f613f42808d0e98f734342898d3098b344cc62c851318f544ce27e850118b5298e899832714c613f452f513394fa13f45405131864e29a26e8c47f09063742209c3cd0825) (ReplayFast.packedGroup 6 0xb2414a523f800e490c8ac8fc10586015437886ed12923c3427280751fc64904923924901760dec06180c7240e3df410482c300aa23bc9268f5b200a072c2e99015048e48fc8065207838a481c7ad524d8dde1bb44778f5b03964054925c4e90b1d492610480750586015437787430e8a1d1c38b871b0e3a1cbc3ba876b048e173c2e99019200a464c804862b05020a7c7d082691daa00ac02d814d02b605242709010a48f3c34069900ca48b010c0365241a2b2001c920900ca4871bbc23284692012464c80252419f8225242728fe304120b0c02a8317048a1dac38e87471e1a01d4069845f017623bc7ad81cb038a40547be923f80ea117c3b787210f521da438d87b1170a11bc2399009200a18ac21f923d872e108a5c2c45f00aa1bbc376858b0b1e169426684e9202240141f985d307a92de63768b7916fa194c5c2517f807e45fa91dd19320a548e67b191931ec948de020915a85bf0b7c05d522fa45e117c7734d6781160b643bdc73d104a1dea6adc6ed1ace357c3298d5aa46b0e147c35233870a3e4a918c8150e8d48be15c92271dce02ec34382df8e960b7c916c7210f0148ae00283d0a45301dc03c8f58a44f037c06b8ee6a3eb1bc43769208a3c301f40da91f4a2b30c6c8ac40b18de21bb40584a778de21bb413d8a770ca629ca8acc2cd23c126063789226800f1bc4003898100fa45640ac82cd0556489e109829482b345647dc8fdf040a015400382970de21bb40ac80ad016a407415582c906f60ddc909c31706fa47da0acd01d22b23ee47ef8205130201f400382970de20aac164829500422c5c7b7807702b2484c91141598592260403e815908ae0322911c2b500aa1bc437680bb23fe1d1c1be871d06ea1dac90dc3170489483e901837d062e0dd2904c31b06f5480690d8766a2b32604913831724023bdc0298007203a0a9c7fd82b32412488c80e92011dee035c8ac8f970e5e483a911c98122b23e5c9138317000e40749008ef700a60a9c7fd82b302b20a5c91192098e2e1d9c9019208a447035c029872f0ef20b641be81f9036a488a913c981000e40749008ef701ae014c8ac8f97054e3fec15982970de21bb41ba837d05b21df438e8733241e051407892239e9e00b40a9805aa41f014c0a6815d00b600b47a752019302011c8ac8f9702b2485a8acd159059a48047ef5205870a0b62900c981000e0a9c7fd820900aa407406d81cf05660a5c90f8385062e47de16c91890489461e4118766a2b3073c37886ed23c5260600389498de20ab4157808105921ed20acc0070de202f405f8159055a249e15787b5841a0a520acc6f10dda02fc058c37701c60e3a003c4e51ff602c40ac901d05363c9c07184e51ff6056480e80b105363c9c03e82991f72011c05181b51e9e06b47b787b50332001a3dac047029a054c0368ef6800f47dc05884e51ff6056480e829b1e4e01f414c8fb9008e028c0538439056601e4003875120ce14c484090750f6a133426e907f124e13a482d492788b20e5c1f98057079e1e9438b872f0f7212243468063210a456c77b47b58de21bbc376858f0b12031c0f783768ea310e437786ed2326112482d904720ea015c22d839307d60614840846f0b16163c2c884cd22b11c7e41187a4830b116c02b81cb01761d0c3a387170e3a1ee43d384870ac20f3a003d01d05363c9c0da8f4f01d60acc03c86ef000e419c8c9844920b6411c83a805708b60fac0c290810396060405d874f05ab20943a241858dde1bb4237858b03d22522003d01d05363c9c0da8f4f01d610e4159807d00f21bbc83a869308b2001c9029081124e1ed438f8751030a09ec4c08e6b03ce0b546a1492780f21bc43778425084209ec1cb892720b607a48c3400783021d3c3a8871b0e3e1d143da80bb000e10828fbd213203905667cb86f10dda0564913819924420e3c7b78377017e47da0acc4e51ff6487c18d8fdf0576082402a83171f2e480403c814d02a205647a7907f01e2051c26e908123e6479491180bb241e1d2a8f2c6f10dda4792913c6f10dda47942728ffb243e0c6c7ef82bb04120c5c7cb92012446407402a8385048a07743b388230eb948960ee91fb817647ec3ae52239f2e1bcc06780d51e4e3bdc03e803d240e028c0de815f00d9488637886ef032b01fc0ca51f7a3ee067403e8f26a43f1bc4376838f06e948760788144a437208c397521590562032058c4e501623fea272c6f1047b020411e40b189ca0df40588079242a0df437886ed06f60c5c18d8fdf00aa082415d82450ece1c5c3bc901d05b2032c80e838f01a2035c7938ef7243300f490bc16300d9485615882cd1fbe407402a921089cb139437886ed06ea0ddc18b831b05620b247ef8ffb00aa082412280790ed21c6c3ba86330501484e06f9074a42347e483a5175810645d2907c245241b1c843b7520b8ede02ec390874a847b0b2414840b18162407211ac235002e08f2900c6f10dde07147b789bd80fe4802058c6f10dda02c41bb837d06f60c5c05a80ad05b21de438b87670f4a26f406282911ff602cc904c31b1fbd02ce05a80b32407082412249bd862e02dc05a80b30dde1bb44778f6f0396420418d858f1fbe133426e84e920ea091483f905b001e0fcc1e748ef80fe481a058c0b5016602c405686f10dde1bb406180c7059a0b249028fdf203a)) (q (ReplayFast.packedGroup 6 0xdd41be82e120e3193c3248e6e96331bbc2e98feb23263fbc23286ed001e109c32486530d2639c216bc8ef000e2e1415c91590dde2c648c98b6105ae41c47de8ff71eb23fbc235807b243201545b08ff70de21bb40e591e3017647fc3a3837d0e3a0dd43b583170491486606580db01ae03447bc8ed124323c228f1cb611fee14c40e5807b00aa23bc14b91e30176032c06b80d11da23c24918d27724f9478e14b807b00aa1bc437687450e8e1c6c38e874f0f621dac1248247062e002c00791ef06f6060421080c3033210e404480a91e1141c6378880581020b24148829524d6089413689490de21bb401e80e104d201b415581630592478a16bcb1916c223bc0038b850572456416b865b0c562dec7ab88051fad2dee03c80550412485c44dc2810ed220943ba4805800e45645c28b1905ae196c315846504ee01e415c86ef0d6a1ab40e58531113639945b185f3055608ac73682691816489c19691fe8cb701e45b086ef232623bc7b28fcd20c2072c104846b16f6488a16bc07916c21bbc8c988ef0572196c34382d7100a3d947e690610396015490b846b24153a8e918876a900b1bbc315906d100a0154838889a900b11948368079100a1c743b592171fa122be0f7838e900b1d1c05d81cb1ecd196e5b088ef05723a8c232862b0cb6201438e876b115e3f5c45ac055242d22be37788b50d22184c45792451cc922d637788b51cd6491690b90718a623d5a751c07916c21bbc8c988ef05723d947e6906100aa485c23581cb0ed61c743a380bb16f7037c82f4b6188e6481a58ccb85248a0a74922915924b21ab435a85fb11de001c5c282b916323d5c90b87670e2e1de43498f6701be1a1c92e4b19a48a09dc5b082ab163201e48ac92590d5a1ad42fd8007170a0ae437786ed0d262dec92d8ea30d0e1a1493d8fd1209e41c4104921708d209a43b492270e36488c3ba817b0502495e3258e689d4701f447782b90de21bbc37692791d46399c67b8eab012a49dc0508657244e10cc0639256a4b701e437886ef20be48ac7e680df0d0e08249118e6702f633da5bdc62b1d4618e47474b799f9a3b8c90b80d723152d868ac86ad0d6a17ec5bc8006963349148ac92590d5a1ad42fd88ef000e2e1415c894916322dec5b0829b16f31a4c5bc4b6180f23c1c77e8f01242e036c0e2920a96332e140038b6116322dee22f8469209d2d8606f80d11e352c664a4924500f2456492c86ad0d6a17ec4778007170a0ae437886ef0dda2dec05f80c106ee2c640fb829b0b162d825bdc949248a456435686b50bf623bc5c280070d26496c5bc829b1e2a3bf478d868707ee49e493b8eb896f31bb45bb8b7b0c962de25b0c0791e0e3bf47909271242d2c6615c86f10dde1bb45b08b1916ee2dec3259256a48b456492c8007170a0ae4922926b1f7a3fac768846901ae49b4784928324e549b6922915924d63b449368feaa50b0124053526da4da4a0e1fb8ff2a4d71bc404082c9052249ac4a452458de21bb4922808105920a4414a83771292005c070806d2503058c1c7527f81a20a8c16e527d80fa00f4051527b8de21bb467d864b19e949e637886ef1cce33dc0bb8a28a4ef1bcc93a806d02c6057c0de52758de600f401f81c0a48b001c7f5846911de48a48ac92590d5a1ad42fd8b8505721bc437786931fe6037c3438e6719ee36b492b83f307d602fc7fa8fe702ce4912939c02b0e42017c123872f001e1c5c3d283d0a4571194234904a8e4b1eac05d87250e991c863b3876f0e2e1c8439787a9245549b68ac926b24b21ab435a85fb11de001c9368b84a4e31dac0e5926f8e3a1d1c05d526d8d2649a2935c07d0de20b2414882a704d549a691382b90de21bbc9148f591fd63fcc76884690d0e399c67b817b24cf02ec3a187470e2e1c7439787a7245748ac02f5265902a1e9a92bc8ef0de21bb41bb837b06fa0c5c17087790e2e1d0c3b380bb0492495a931c2a7052149867fc86e91fe9497e3b787e70f51496e03c92590d5a1ad42fd82b90d26495492d92170ece1dac38b871d0ef21d1c92e8687209e3d9c8368469039602ea92ec6f11d4633dc13d82dca4b701e415c86f11fa23d5c7eb845f0d0e072c7518cf7017609ec3a5922d05b9496602a80571f95495603c82b90de21bbc92a845f0d0e3a8c7338cf704f60b743bc87170e861d9c05d921724af05ec7ab52558dde1bb47e8904f242e11a43b787210f520f441ea8397099a417c237858ea49b080c14a523f854e08ea90bc209048d2e1691f8b850196493401e900d01ba485c7be52538b1e481c266900524a3174c927c39707ad493676a924981b24032923c14d00d92e1691f807d22b23f04003924724923f8c92780c70412490c16180550dde23bc7ad8b85048e172c2e990052326493480480bb0c561d1438d87b1240e4054298842707220f8a903c6ef0dda492a5c2c8ef1eb6490c16180550ed61dbc38e87210e8e1ea405d920703963df480a8b852019493e8ac8fc1000e48fc9248fe3041201f492392430586015437886ef0dda1ad4356837b062e02c412280c911de1dac7ad871d0e8e02ec0e5901508e611bc2fd90052012174c3158cf502f63992924c07d0de21bb41648291054e0ddc14a801701620e3c90b826aa48f1bc403b80791eb63f8c58b82c900420a52920c0550de2091490182031fc6) (q (ReplayFast.packedGroup 6 0xd546b152a38dda328c1a88c4ea5431bc4376837685430d4c61d427991de09e415086f11eba3d6c1c4923d86fe32ca494c67b0ce50a8614b84e511de3d647ad829905363d5477e804725321bb437883770de2221405880a3071e079c150892884f323bc13c42a1a52a3ca40a981551d82459c7b44279852e4a842728f59054209e23dbc6d30ace1c0213cc297254213947ac827925324a8c37686f11eaa0dec18d8f5700aa480c3b787e70f6e0a5c27292291eb24a6416b8f5b05363bf403e80470162029c064843908ae11c423a8f65247a3d8a950d2a1255723bc7ae52a391de4a8a954d02508ca40c2951c31725421bb43788f5d25320dea950c6ed069a4a841aa834f0712358a950d2a111de0a5c3788f5925460204952c20305254a8e14b86ef0dda1bc47ac808105260a440128213018e0ac416584371eae3d6c7b78f6500aa091403d84650ede1f9c3a58f670d26037c34380bb06b23ac2950c34d11de4a849518351254a1ae43568389189e0c746a8825504ca35647b692a78c023582952cf5505323d6a951c34d0dda3d6c1c4837f1ac54a863768355069e358c94fc34d07114a7648f832f172d4a6e94a838ea5330b4416b529785d60d5419c529581c64782949c7990f3e1f8c29a4829905620a43935291815e28fc947c63314794a367ac862b1ec9479607291e4a517058c0385151a2a23b022b6c17b0ada3daa944c6ed08ee1a5c33b40af8dda1bc416b82d106f613948fa82d705a21bb4378831706ee0df41c780af08ea19e42f0827304da03943dfc1630ba3010403640af91de48a43b292590ba2032c05780d101be3fcc3c080c508e211dc9138fd11e363d9c836905f209e480c01e80a7072e14c43b784390fce1edc21047818d6a1ab437686790cee184c2fb476585660ad47de45d1a4b223bc91486b50d5a0b643be88150eca1dac3c081630ba2480c7ab87bf0bee03941348f9b040e01b48bf80291e5e0c2411147bf8dda19e416f84772515174692c8fbd1fd6092412285d1040a3fe41348f9c8f030b643be88150ed61ccc92c92290f02480c1228ed11fd6000c941805e8f030b643c087e70f7e49643768f571f963b34944867b0cee115c23b91ff2517072c7eb52899fa21bbc376845b07ee195424681cb0b223f5c943c4770b1547d616b82d123e9478e1cb8010a3b300fc038518b81c249f2795c0f3162d3be6795918b1df2066c77e518b834206747944f2b9e563d4c0cf8f0085bf1bb433986790cf6115c16f42d585a20ad402a86ed0412488c22b86790cee172c33d918b242d0a0614080bb05aa1dd2402d1e3100a3c2253bc03d23b11c763778fef23263faa38bc055057202ec3a3871d0ed61d0c38b87790de21bb410492172406488c2e5831714ee0dd4571837d0c9e0b8293bc08105921bc41488295052e080c911526d8412174c125525d80aa480c12485d31fd5496e05d920f9d46480a8f7c8150ed5478e151829b1f391d7e3af9065902a1cca2e7c0550b9d415e3158fcc9fb71bbc23284691e7b3f348c98fca9e07037c05d479190561e425c2c6ef2326413a58cc0db01ae3b1238dc20900aa1bc437682810ee61dd438b871b0ef21da490782d8900b0a6478145cf805a016a16bd1590de2201416b45cd9f9a174c82542d785ae23bc0038b850572456437792291632478c93885cf1f9a464c92c8fcb08d249b42e686490ca61a4c32d473d904a1cf232dc6f10dde1bb47388d0504f605ec32ad1fd05b917368ac8b8524da001c37791931f9617347ed8655000e456437791931f9611a492c8b850572196c16e87790e2e496c92e465b8dde464c7e582991f3609a476686931fa20fdc6d846558d0e3f422e7c00722b223bc16b91e324e22c649148b8505721bc437786ed00aa173c32a919316c2196c8329061052e0a6414d846b03963eac78b826900fa011c77180d701761d0c3a387170e3a1de43b59203062e0dd48f7921f06fa028c8f081e705c23cf4327864902a6267232ac0070ba6082402a8b8505721bc437690570caa0a043b987750e2e1c6c3bc876924060c5c1ba837d05b64916343904e8cab001c2e986550c92194c5c286f10dde1bb4349904f1ce2341406f817b2445415e00385d30b9e415c5c282b90de21bb414c8fa904d21a4c827922708be1a1c922865304f63412922c20900aa1bc437786ed1cd633f4922817b0e2e02ec3bc874705c21c741be876b06ea49ce18b9202a4e31bbc7ab8f650ba6464c7b151e3963223bc16b8b8522b2001c37986ef0dda18ac8f18f570ba63d8c5b08f6b24d61a4c7358eb10ad615947238e8309c2169a935c6871ecd478e0038b190c561194477922905ae2e1415c915923c649ac7eb8b6124b23f2c2e683971fb60a74340926d05ba1de438b87af24b6109a936c0df1fa149ae37786ed0a6239bc327925d8d2639aa92dc7430ee60a04141820702f63e6c05d826901ae3b328f1c007163223bc9148b85053a478a922c7430ee602ec0bd8284a433413c5b0906ca42b3c545b08f20a3c7082402a862b05721bc437682810ee61dd438b871b0ef21da4901831706ea0df434082da8feb1a8490a87f4963323bc91482d7000e2e1415c91590de21bbc3768fbd1eb201542e98feb23262d8490c8fef1fee11940e5853101761d0c3a287470e2e1c6c38e87790f621dac58c8245062e) (ReplayFast.packedGroup 6 0x9f633d82e082fb4c347d4900505324a42058c17d02f61bb4378827d23c640ac168837b06363f5c37682d10de20dec18b80530de61bbc83680d924b602c4830525ba0da01dc22c931b24b63fda98dd06d08b201dc93b9014a3c701dc37883351fee020495782cb264a0a547eb9061040608341608fb3005e41b402986ed01b2116490580bb0b961d1433c882508ea1c648f1905284fb4c6c13e930d05a214c40bd80770de61bbc99393290163020c2388433086e03241cd80b108a94ca682f845d26514c9e13e931b0a6205ec993930b08ba4c9482f427d82f614c498d8467264e01dc3779329010611c4219843708720e4413e82b105a20614814427d80ee05ec29884672652020c377847108661bcc21b839b08aa0e4421c80c9012e09f4058902884fb05dc1fb818504fa27ea994c0530dda1bc4812905f05a203641bd831706363f3492dc2bb24b54c9e37986ef264e020c2388433264a10dc7f2839b05a2115405880c8a64f01dc3788fef204a417c04082c924474abc14880d9052a3f3414b82032446402298dc53102f601dc378833526364c2c04092af05960a541019323264b1bc404082cb052a00943778471086d4c8e02986ed2096417c7e6847501b2117416086792643172c905531b866a05ec98cd31908ce14c403b86f30dde4c5c0418471086610dc21c802507220e6c22a931b01c60614064931f85963fca98bc0530de23fbc82f8081255e0b2c06c9316a63b0adc7f1531988ce14c403b86ef0de24c640418471086610dc21c802507224c6c0c28ff305960a520c2c07701b20fdc0c2531b8de20ac415b82951fc54c6602986f11f163fbc82f80d501024abc1659317852a0fdc7e6820d05823eac98ac0bb005e4c4e3a3906500bd4c463a680baa61f0cd496bc62b083e4b5a984d2d5261147c637791f0a61b1bbc811902b232614c4812530b8e3a14c47fb53099fca0afc8185307887210ca982cf7903363cca981c439090d4c06029802900bd4a36057928d1edd4bfe3158426a5ab0af496a52fd80620fc402f52d78506190c21152678dda4b5a20fc2bd066a00340078187083e0a12328c05324cd1936376864d0ca2358a915d22b20b6118483352fb8e8602ea97cc383066a2c3a97bd2d9056e3f9297ac0bb0caa1d0c411877923e63f9414c8fa2a5e748a47ac92f18412482a91cc6ef08c6119c91c52efa032178480252eda5da0b0c1628fc2a5db3f7c1609030a47748ec83052eb8c56338a905d20b048d4b4e377846508d24b4a974c24923120b82973c827101f203c35052e5841a0aba61bc6ef0dda1bc461b834f06a633a2971c6ef0dda1bc46238d4706aa32aa970c053005e016a96fd0650ef94b7626685910b114b6e2e58678a5b30af41598ffea5af17bc33c52d5858a3fea8f9c38305c13a8e23591f299173a8c1244c378dde1bb43788c8b06a230da969cf8b23263e1a968c46301754b3e13c8cb2a59b1bc47d08fe30f6b02043da52c7a58e3dba965c7a7079d4b2626e8146a58f0cd47fd47a3902a1e8a962c79d0f5508ce02382a7041a08ca961cfe3066a3ffa960c081255d4afe3af81dca57b419439f52bb892a158429a4ab9957202ea957c6f1255d1e4e4138792a5731ae4356831ca56f1f043ce8740a56b14345e752b383ea16ba957c213058e0a52953c96912162fbc08389ca92d325a40828109140d25a64b4810d118d487e0e7838aa3f71ab435b8f2b82ca13ba794d1fb03bd2ae640387488e571cac3e548e1a33e166a44dc535105a1f6e41387da9037191c2f9415b903a206a057cf29015e1bbc56186ed15c61a9435c8ab914a20c44187804b113623bc0ae80f1251623840a38ec102b63da426e8f6b0aca2b2c0f7851d22c5226e0578ab914a21ae435283111e521bc453a86ed15c62a141a892ab06ea0ddc795815d06360c5c05f82b105923d6c7ab81f91eb2226c0da829b1df92ae60578ab9243e238255cc8ef1e5202bc37986a50d6e05940ae8f69098a2b84556832309ee299c0a08ab8a43f02bc1978ae09e531bc40578a750dda2b8c794834d06a24a9a794cf2911de3d4a794d2ab015e3ca447092af243e20b441387db0dde02bc56186ed15c6050455c84950ad614d2794d2ab015e05340a8815711de3ca4760803f23ca01aa958c7d50fe620ca3e2c8270f894abe3778ac30dda2b8c3798ae10e4e157c2b2856b15962ae429085a8a54f0e2c54252a385d20ce2057c8ef015d457637686770cf20a86309869684f30df437882a0815f02bc3788f5d04f24a9c1be82a1a5460a848ae52a7815e3d7413c8389249b1bc4926427984f202bc35c86ad247b094418e51f58d0e33f24c0c6ed0de22c6c5c083511649226e02a8f592452082444d920284f302bc13c898123ea3d5a4c0cf5d247a1bb43788981255e09549538b1b17020d441c48b24a54f3d6c7ae82ab04ca0e247b6837f1aa24a9c6ac52af9eb63d74378838906fe49369518cb2a3eb02bc11f838923e948f6040807d055a215a8facf5b015e3d74378923d015e3d7435c86ad063a4a8a38dc0550de2480c122924d1eb102be37686f125320ddc13c88ef1eb647d47ab82b500aa02bc4a4807d05ae4a6437686f106fa02c41bd80c9062e11c47b28f6700f6037c38d82d91eb21df414a881504061dac12252a1a5324a82956c25506394a8e37692a3069e)))) (q (q (ReplayFast.packedGroup 6 0x3fca048c0a90ea20244960930b25823fcc1fb8ea300ee072c02992d501761d0c41187b91ff61bec37686931fc61a1c75892498c6a12223a8c0d724910246054834d25da1ab4377829d23261ad42fd80831d46072c03b80530dda1bc405d874310461cec3a886fb26560a4414a8025086a02440bb8d01265f33ec32486931a0928de015808e812310e414b805301761d0c411873b0d5a1ad42fd86ed01223c540508693145b28dc519864914593c5678d8f071e2a0fdc2e98650a6571bec0548ea300ee072c1a692ed00a602ec3a587e710121ab4377829d23261ad42fd86ed26163ef42e98ea70c62197a3a8c08300ee1bbc3788ffb05220a5414b8025041a10d47dc84390ea200bc0478f26a4b70dfc1ad429d815214c48338ea3039601dc82f80d9053a496c7f7932b204a0b3494c8fcd0e2e402292dcea300ee072c82f80d900a60ac405d874b0fce202483382c9204a402437d86870cba18dc32a429d8a62417c06c80a920ce3a8c0e5807700a60a749978fef057e02ec3a28747104a20543ba876b2662496c8ac9024a6630afc37686f11f9a4cc4812837b062e4cb2998cfcd04120afc03b833522bb457413f532f80a61bc404092af052a3f3401282030586482c2e583e30b990a76298905f01b202a48338ea3039601dc02986ed0de211e41e5829d1fde0afc05d8747102a1dac995930d06f60c5c996831b1f994cb60299202a65714c492dd06720be0cd437d86930dda1bc468286872011410618c8fcc853b0314054853120ce3a8c0e5807700a61bc495782951f9a0084101820d05863eac05d802f0e861d1c41188150e5e1dac02d82450163053418b814481531bbc05480b10106464c2388433086e414c21c83910736410401883f120da01dc02980d908b605e415882d120560724989417988b6036437686770cf219ec2e5848922ae269a058c0a920c201dc02986ed20da036422c80b1018e0ac416782d1059640547eb902b1fee08240e4920b0b9619c433d829d0ca902c6054906120da116406c80530dda1bc40bc86770cf602c47fb925b016a0724815837b06ee0c5c18d837d202a3f5c978c2e12312480a92dc6ed0cf2172c054906108b2036403b8053265a05d482992671fae0aec978417588b2014c1cb8174934f014c0bac3f707a102c637686770cf619e4054906d01b202c403b80530de202049578291052a3f5c14b820d0192405434b82af056a1954309809502ea269a0bcc0a920c241b422c80d900a61bb437880c5018211d4829839707ee4cac815837b06ee0c5c1be81791fee496c05a831b1fae4054993d2030ece1c8413ec8230b961de413e8672a4b71bb41fb80a920c20e5c22c80d9016201dc029932d07a2172c339867b24b6116405d87430e8a208c41287b90eea4c9a996d06108b2036403b80530f4e20543a380bb24b70acc80a41798dda1bc41bd831720da036403b8053255e0a547eb8203041a3ecc017805f0e5e208c38a801102f2496a995c0a908ea414c1fb83970182031422c80d9016201dc02986ed03924be47fb82bd01761d0c3a287471046209440a87b90eea1e9c1e885cb0ce619ec993c4890872106c21d843f050641047909285852e4a1297cc0530de24abc14a8fd7041a0b0498a8fb2a447014c233926f00a61e9c3b583d107e2485c7e3417d853a09fa054c0a905a20ac406380c30a621bbc0be930d204a40a4219843708720e440c2417d81520b3c15880c7018614c40e580b100ee014c37786ed02fa488c8c98433086e10e41c8839b25f2172c338867b264e4034827903901ae119c01883f126274c4c05d5327839601dc02980d908ba061405d90350e86100c41193238f72122297cc1cb00ee4be4806904f2072035c233931987e2194297cc1cb00ee014c06c845d030a4bc47e5522380a61bb482f90091f9a036422e82090176482c3a187450b96208c41286710ef21dd433d82dd22bb18dc142417d81520b2c29881cb263102a605480b10de61bbc91192f92646020c8c98433086e009400c839b01921154071809922ba16ac11b817d264e0fdc994c3f120714c9e37686f11992159465f53238152488c29881cb00ee4ca297cc0a9244614c40e5807708e24ca2911c531039601dc37786ed244619dc33c92f9010610cc992843708723fcc38e8391030a1a5c7f185e30ec94be6812905f1fde036422e8081255e3f3493b9008a44701dc37880c508ae11c4812905f24463fba97acf17055a478e14d92f881530d340e580b100ee014c37986ef0dda478c13b82bd0152020c8c98471086610dc06486770872009400c83910736032c33d845501c602648ae82372646413c7c3900508ba4bd2991c1cb00ee014c23381851f1e4bd480640a98a62072c03b80530dda417c06c845d01761d0c3a38823102a1ee43d3876b015219dc33c867b0b964c6c8259267242e3f3298dc45d01b2014c1fb848d0ac20f52054c0770a62417c06c81cb00a6117405d8747102a1e9c3a288250eea1d3c3a188230f721cbc06280c108ea412c1fb8cd504fe02a40bf80e9001a000402ec3cf00ba13340a6814699ab014c001805e81530664379829719aa028c05480490899335682f845d0de61bb437884511e2e022466a8565090d478e29881cb00ee478c9929319a6321c728f1c6f120be3fbc22e8081255e0a5498b82032645) (ReplayFast.packedGroup 6 0x1c6404881c900ee33d4797cb611f9533d6162805301762d843b1c0810e8e20543b5874310461de439782c500a61bc48028763052e0a4c0108203041a09147d4831725c205340a24763858a491416e4719858a01dc0e4805301761d1c40a876b0f4e1d0c411872f0796088c7e685cd048e09240078003062e0f5c02d84cd19e9088e03b805301761d1c40a87a70dde1bb41cb92fd0446031c2c784cd079e0fdc7e8422381021d1441287190e86208c3b1872f00ee014c3788291052a0a5c00b8021040608347cd802f0022016c111805f01d6053418183fb07e23cbc7ea91e91f8d4bf61cb808100a602ec3a388150f4e1bbc37686f10ba60f5c266858f018e0a5496ac203241549e60298a2ca4c70b1403b81c900a602ec3a388150f4e3fbc7de926324df2d847f552638ba605d47f9525b812202a4833925b24bb2d84915525b9ff60204957834d25da072403b805301761d0c3a38823102a1cbc3d3865b24472d8482d465b872e196c818c3f720e9196e04080530dde1bb437883cf00be1334015802f0b1e3c9c7dc80c724c502a60e4807700a611dc32d92c1059e499c7f58f1501521e9c40a8747263a02ea32dc7170cb62d8478ac79b209629ce22c904e8f37118422d905e8e2f0adc1608fc08cb711dc0e4807700a61bb405d8747102a1e9c3b580a916c23fac1ae82cb25b5194637682cb0cee19e42f0869686bb014c3788fcb1fd6020416582950406091a054c6ef0dda11dc2c784cd00a64c5c1cb83d7079e172c1fb931f0cf1024637786b50d5a1bc4054809121020d748c990530cb61e6c328902b0e2e05ec8ac82d71fae17ec2e98a728e2f420438b82bf08d201dc0298209145b174c90546518f3601dc0e4833521020afc51686ef2326414c23490150ca241b4682c6ed0de21a1c3498d050ca633f267ac14d0291196e054809121021bbc1ae919320a611a404180771fee4abc7eb82c30ba63c5432d902b039233d278ac0910f3533d651686ef232619448294a2d8dde464c82983f720d90d76048835d0f37035c80a456d8bf6174c67a435d81520244840906108ca0d74815865b1fee18ac2b68717a2b23f5a2b6c0a90122420432d8ff700ee05c437686f1202a0b5c57187170ada29d232dc0530dda1bc404092af059213947eb829506f60ddc14b82c304060c5c1be82450ece208c3bc82d920290d7605480912102119403b805303920b1405d8745104a1d3c3ba87b106ba4b049878ff686bb02a4048908108ca01dc0e48053058a02ec3a288250eea3f5c1ae8ff70c560cd4104828486bb0244054908108ca01dc0e48053202a0a76340829c86b70b141aa864f04910a7604082c50de2195414b8293041a0a947d9409181520a74048865b06b60d7406c865da2b240a21aec09101520a7432d835b19f60afc75181cb00ee014c05d87430e8e1d2c41188150fce1ee43d3880922b23ffc9869029030b0614343865d0106014c37783f70cc219241ae466187ee020c02986ef14590d7624684890ac210e41e7839108690d6e0e58077066a1d4415e8ea300a602ec33087490df6201c3cd835d06b61bc437683271a0d28b64d383d50722158498184348cc33a8c15e805301761d24403879b0e8e20543d3874310461ee4377919320b6407483a818524b5196e3a880a9053a024432d866119f6020c37780c7086e0e6c1c882b123263a8c0e5807700a602ec3a188230e5e40c491185d325fa3f1a330c277069a0b4a32dc751012202a45168cfb057e1bbc14e91931d46072c03b805301761d0c3a38823102a1ee43b5903124ba3c547518077039633ec15f805301761d2c3f388090e8e20543d3874310461ee432d85d3263618c4330465b8d2633ec15f807700a61bb47e086870cb63ac292ec76b0f4e061478a503199f6408c7e5900505ae1c5a78ac2bf00a61bb43788fd1205208242e9837b062e092a516c0a9053a02440e58077066a28b437d86ed0de2340435686ef23261ad42fd932e945b28b406c9074945b3f7c10482bd0dde464c0418ea300a602ec3a1874510462094397877504fe4074995829b07363c9c2248434830b014c1fb80830dde15ac2b283cf090e0e4421c8434812302440c2848ba58245647f241858152024467d829d01063a8c0e580770dde061424580c705620b2421b930d1f863ffc1cd85d301ae4c6480f448b830a02a40488cfb053a1d442458a2785720b0c7e0448b8dde020c3788295004a10d421c8291052e1ab48c986b50bf63a8c0e5807700a602ec3a188230e761ee451b8f15089202843498a2d0aca289c93c848b1fa2174c8274a278c96193c93d8177144d33ee0039030830b0244377829d232602a475181cb00ee014c7fd8fbd1fca0b0c0c2875124de33ea0c2c0a91ff63ef4161930b053a020c37780c7086610dc21c8391030933ee3b582c30dda1bc41bd831724b9024614e808301523a8c0e5807700a61bbc04880c7056210dc1cd8cfb25824c2c7f38fe300620fc406b931299f70a7404186ef0122031c21b802505621bc496a82930ea202a435686ef053a464c35a85fb010610dc1cd84331d46072c03b805301761d0c411872f26561bec516c6f30dda1bc422a8693014228b40bb8d0119f619246824a2d8dda28b2995c05320b64bf482352d5853a020c3778091018e10dc1c8843308720ac49858185830a)) (q (ReplayFast.packedGroup 6 0x17f42f092ef25d23f2a32ec17b01220a0c15fcb61204505ee14182bf0cba05ea217c6ed206105ee15f848b0506024403b8053085e33ec234903d144e1e9c40a8747017605ec35683cb0d6a17ec7e886930ba61dca217c2bf0dde122c3de87ab08c210bc1f88cd5010610dc1cd9038885f122c15f80910dde1bb42c784cd050610bc3de80530dda1bc433b86790cf6172c814900d0e9a0ddc1e9837d0f051ef67e882b520191eae15f80910dde1bb4245858f099a0a0c02986f120520b441bb86770cf20df433d85cb0e9a40341eb87838f560b843ce87828e9b0e441cb915720bd10be1689028857f1bbc04886ed0916162c2c8858f099a0a0c03b805308b60fdc21792c1110a33ec8ac8fe51ffe0afc343848d0f7a1f0440a879d0f4e1d341ea80bb02f63412442c2cf249110be1fb845b0dde0244376848b0b1616442c784cd050601dc029925b19f6289c442817b017633dc21748858d5a0f2c35a85fb110a2b9a92dc3f708b6014c92482b105a20b2c7f28fc3041249541e78391072e455c81252558dda1e943d488230fce1ee43b7848d048e19ec2e58670a493116c37686770cf219ec56ec5cb15b940f623483cb0dde1bb42c784cd00a640f41c8839722ae173466a83d4a2af1bbc835c083086d40f623486ef0dda163c266805307ae174c7e84ae788d249ec56ec3d522ae1232217c46907961bbc3a18747104620543dc87a7090e0f3c1ea8439072210bc2e647198cf61bb43788d010c9e1dca245c28301221ad435686ed08e611dc67d848b20461c64802869322b20b5c56cc6870bf62b6c56f865315cd122e141809108ee33ec23986b50d5a1bb424590290d26456416b8fd10bf6174c56c8adb0c962b72245c283012211dc67d846f08ae01dc02986f107ee122c15f8693207a45648128fff0c561a1c67e817b01761d0c41187b9087a122281ec09108ee1a4c1418cfb09160afc1fb846f08e6115c03b817100a61ad435686ed0de217ec81e862b19ee02ec0bd87731a02193c67e503d80a640242e6925499ef1d1c40a87a70e86208c3dc83f700a61bbc376839702ea0f3c2e984cd1f821624343906a89170a0c245809108ee1a4c1fb828319f611bc2398457018e03140b886b50d5a1bc42fd876305220a5c111817b0ee622162e98d051f811dce378927b19ed088e513807700a6088c80486870ca91d8e02980591fc63ef42e9926885071d44141471988e6413a15ed05f20ea18ac15e456d8e9e1dd43d88884857b0f2c35a86ad0de215b47e8428381221c6415e8335050610542378763207a1dcc5c2915d8dda117c81891f08ee7020c377809108de10dc1cd9193206a01dc7e58b85041200c4029840300be1cbc411877322b940f63b180910dda0a0c237871908d2116c83a90310f37020c377846f086e0e6c3cd4fd587f60fc481e479b857a014c7e8903900620fc402f872f10461d9c7ea47638dde0244376828308de162c2c8858f099a020c21b839b072210cc21c91930e320af40e4807700a602ec3a18747104620543dc87a70ec640d45c28403090d1d8e029876326520f3a141c09105061e6c924925aa4bb0b3c933524981220a0c3cd845923d32d848274f2f870632ca141c719057a0724048807700a602ec3a288250e9e1dd43d882831e5e221492d4f2f850602448f4922324923cbc92dcb612095492637682cf0cf2178c9444f2f8dde024437691e90b16164438c82bd00ee072402980bb0e8a20943ba874310461ee419a855f1e5e0824142841b24464914338867b22da4862922c053264147a6239847720b533561fb905e85071c6415e80770392014c05d8745104a1d3c3ba87b1050622143a188230f721cbc19a905f07ee335414290090d0e4922835c5910919221619a82bd039201dc96b428381221bb4442828320ce11dc818c2cf0cee19e42f1869685071c6415e80770392014c05d8747102a1e9c3a288250eea1d3c04886ef0dda107c14180c7059e163c2669031079d221638c82bd00ee072402980bb0e8e20543b588851f9a3f5618c9202910b1c6415e80770392014c05d8747102a1e9c3a288250eea1d3c3a188230f721de419a8277069a024437786ed083e47a47e38fd50b1e162c16984cd079e0f5c1fd85cb0ce219ec806906b0b4a47cc7c742838e320af403b81c900a602ec3a388150f4e1d1441287750e9e1d0c41187b90e5e0cd404886ef0dda1bc420f8fd507ee1d8c1e78439083610fc2669301110a0a0c2c78297018211dc0538f26a3d3014c37786ed07ee1d8c1e7841b099a0a142c7820908ee3f7a7eac0530dde1bb47e3858f099a0f5c2e5867920e93f1e23b90748ec7014c37786ed07ee0f3c96e84868e33072404880770e3210543b18fa9264a3f1c8f8845f17093f1e234845b20e93ea620a871d19eb116c7f947638dde1bb4237858f099a020c21b839b0722464c1a6805319ea4abc99292ed01761d0c3a38823102a1cbc3d3932b1f521d8c7e54fa980a60f3c1eb83f10ba63f1a67ac6ef0dda11bc2c58591010610dc1cd8391086610e420a871d1fce33d41f887a510461ee42438ff28e330244054925d24b60b140e4809100ee014c05d87430e8e208c40a87b90f4e1c649608fef24de4b0402986ef0dda0e5c7f98fe30d0e0fdc24692dd079d33d602986ef0dda163c2669283079d1c6692d809124c6) (q (ReplayFast.packedGroup 6 0x205439787a70ed61974266858f0f0624a44d3c6870cb524a626680531fbe017c0318003029a091418b81488f070f2c35686b50bf61bbc3768fff1f82407480a86fb0ba639a20bdc22307ee0f2c04886ef085e05ec1688781152105ee111842f0dde1bb40bd81c92072163c2c584cd0b22496a0bdc3f700ee014c0bd92d901761d0c3a38823102a1cbc3d3876b04fa0cd47e1920300be018c18b8005029a0f3c266814884fb024437786f1197905ee13e817b0e2e0ad47e1417b84fa088c1fb807700a61bb405d82b1264a0b2c96d817a856301dc02980bb0e8e20543b58745104a1d3c3a188230ef21cbc04886ed1f7a3f943d5805f0b9600040018671030e091433d834f05c109f67ff8fe3264a0b2c05491e12029088e04886ef04464b0413e91590d261c5415881c9207233ec7f2846f0d0e1d8e812862b1cd50ac60488223258209f48ac86930e2a4c241fb807700a61bbc05d87430e8a1d1c4118825102a1cbc3a787a705621ccc19a8cfb0d0e18947354733812201dc02981870002017a38ac6ef0dda1bc4961901d19c633a4267c64b19c90ac634986ef0dda3f947f18ffb0d0e39c473586fb0ca63fdc0ba846f1fdd09f611180c70dda1bc423b827d241240e213ec223018e1bb4378920908e211dc06080c7018a0fdc048807700a61bb413e92d901761d0c3a2817b104620942e5872f0f721d3c33993010cf61234244843905624184815843f066a3c840c1819901490ac63a388150f4e0fdc04880530dde1bb44d39025072e36541e7427d88e211dc11192c1018e0fdc048807700a61bbc3768fe51fee3f8c15b82b084470fdc1e580910d6a1ab413e86930bf60b8c11181c919f6196c34384cf1ffd196e37786ed1ce239ac3298e66899f014c7e087830ba61c82111c27d05c61a4c063809100ee014c37786ed0de202ec1118747102a1dac267837b02b20b5c18b926d1f8217363438ac4899f09f4171822304ee01dc02980bb07961ab435a85fb0d260fdc32d84cf1fae3f0c7ef846f066a33dc2e687728cb709dc1718091099e3f0c9338fde899f01dc02980bb0e8a20943a7874310461cbc04881710f56017c2e9800119f64b1c0c342e3a5da289c0ac4223818e0314378817107ee09f42678291052a08341578297004a0f2c03b805301761d0c3a38823102a1cbc3dc87a705c61c5423c82230cb6419a38ac3f707961bbc21a843908921224343932a899f0f2c35686b50bf61a4c3b18ffa85c73f04966901d040a49e213ec0c707ee014c37686f108ee09f405a81cb20723f5c80a837706f60df418b8283264e3fda141c0c7018a1bc414a829104060a5c8fb427d88ee031c03b80530dda1bc4141837b062e09f47eb9015056a02ec907901e84fb09f413b82e30eca109e15d8fc085c709f437680c70de20a0c1bd831706ee0df4238807700a602ec3a388150ed61e0c171932d1f990b8e03b805301761d1c40a87a70e8a20943d8874310461ee41fb80910dda0e5c0ba8427079e172c266867305be19ec13d848d0b22336a13ec6f1018e1bb4141837706fa11c406283f700ee014c13e829505220084101820d052e407c26782b51f9a3e6c017805f0e5e1ccc41188150f4a1df40ba82e30b9624a2267c0c700ee014c80492cd072e00bc02f872f10461e9438a83cf0022133426780eb20223cdc0b08146a03f031c06286f107ee1bb41bb837d04fa0a4414b805301761d1c40a876b23fe1e0e37680c70de20dec18b80c524823f0213ec0530dda3f8c7de82b501761eac13e8742850711dc06380c507ee024403b86ef0de20a0c81592f90f050a0e23880c7018a0fdc03b80530de2407c1418295041a47847e18fff1f460ad498a51e187ee024403b80530dde1bb438b82b181761d0c0bd82b11046172c3dc86730cf612346cac5671b29407e23880c1018e03141fb807700a61bb496c80bb0e8605ec41185cb0f7219cc33d848d0912269c21c90251ffe10fc21d86551e1e4a1480f428388e20304063809100ee014c3768fe31fca3ef415b80bb0f561d0c3a282b10b96208c41284cd0ce61cbc3bc874f0cf6017c16e8283005600b414b8f0923c23cca933c6ef0dda1bc419a86fb19d1498e23b906ca49313a47f5523b8dde1bc48298ff72102464c19a92eb20c11e0e3c18ff6a3d30e5c97f4cdb8dde1bb43788ce919be159c66d503da5821bbc37686f10df633a473783350c461c72573d0231fd62b9c82550398392072c81549a781221bbc37686f105620cd42b38ce882f71d1c40a87a70e8a20943a78175134e05ec8124c8b991602ea682c2bb2405335637686ef1b292b9e19a862919c52b6641287b0910b020c219465d80a60fdc32e47bd8dde117422c923a84970c6412547ab80a602ec3a188230e5e017c001920a8f070cd465e465d87960f3c1ea8391072e455c2e690668563014c3a28747104a20543a787a702f60f3a141c6b90d5a0a0c18e814a8507072406380c500ee1bc401080e901e20a540c38181066a4c120bdc1c9012201dc0068397030e0cd498b40918ea20a0c0bd91e901210a0e14191590cb90a0e0bd809105060ac467d865d05ae2d84245c6930d6a1ab43768ad920090ac60bd848b0dda1e0c15886770cf21a5c2fe85e125de0ad47e54783891605ec32e874d80a61bb437882d106ee0dec33b867906fa0c5c33d86970b96) (ReplayFast.packedGroup 6 0x4b047f94001801a056403b805301de4bb405d87430e8a1d1c4118825102a1cbc3a7876b02f606048148091001a4bb437786f1066a338c5c2800120ae3f7a000c00d02b201dc0488335030e00040748053240602c402d4181801a40a40068fd1001a056403b805301de4bb407680910dde1bb47f9869320ea06042e590710cb5060604080bb0e86208c3bc86f11916482c18b8203186e0a4c14b82d882f7003407780910d5a1ad41e585fb0dde1bb47e8869320ea174c2468e6682b3072481440ef81de003404886ef0d721ab43789029066a0c741c48c37195503be076800d0de23f447f99029058202041658295052207241018297056103b6806800d801a115c05c845b08be11643de91f122ba1d345b0845f08b611648f8845701221bbc37890232096020c21b93251f520e6c19a9035080632f2006c0910dde003434980ed22b2056416b85cd02f60034076915902b20b5c24582e30d2601dc0298fc101de02ec0e58b61202903be02986ed0de21d143a38825102a1ec43b580ef1fc60204164829506f6080c90d40ef8dde464c804809100ee18ac2128e6b08fe3642076c00d0d2605ec04886ef0dda1bc4076835d01de4b0421381810d0e05f4672923b066a49242c74181801a03bc960930900ee014c048817b0d2603b421381c901761d1441287b10eea1d3c3a188230e5e05c437786f1044503be1ae80ed001a1a4c0bd80910dde1bb40778181249640e20c0c00d25da03b4349817b012201dc02986f1030233ec7e184270d0e269c04085cb0caa482c13ec2972549060600692ed00ee014c05d874310461de4076869301221bbc37686f103021a1c7388ce506a20b820c0c27d01020034976807700a602ec3a188230e5e02440bd869301da03bc1ae91f11fbe060402f840d080641fc823839909c20f820c0c07700a602ec3a288250f621d3c0488029000a0004001802b084206041588f270872066414b80aa84fb003497686ef012205ec34980ed01de0d74376924b04f90d76076800d0d2605ec048835d25824c2421381c9083d109e3778cfb20463f9434391930ec5107e03b805301761d1441287b10eea1d3c3a188230e5e4b04006869302f602440b886ef0de2109c239923b207a088e8f88ffb258e107c1118732884f1bbc378905b1fd61a1c19a8ce486bb03b4006869302f60244077847320721bbc048817b001a1a4c07680ef23264bb406380c500ee014c378835d19f640943438e6b0caa18ac14b82911fc90d76048817b001a1a4c0778473018e0314378827d052a0a44101829705623f7c0be8fd6856301dc02980bb0e8e20543b5809123fe091418b8c3684fb01dc02980bb0e8a20943d887750e9e0034349817b012205c437786f1247605f48f88ffb258e107c13e822399ca11fc210417d8dde1bb434386fb1ce103be35a86ad20b617ec4d340ed801a1a4c0bd80910dde1bb47ff9005203a1c540779207202a1bec07681c900ee014c16280bb0e961f9c4048749100e1f9404886fb0ade197c2418cd481df02049578fc1058a0724048807700a61bbc37686f1018e11cc14a901504061bec90580ed9cde1924738400d82f61bb4378800d05a20dec18d80ed01de1d343b282b50ca23f2a077c6ed0de20b441bd831700ee014c23b84751f96414c15a81cb24ee02ec9078fea81db401423a865124ba1d342138fe2801b05ec04886ef0de20034960842f08e211d4573400d82f603b437786ed01de00340e490392496408a006c17b01da03bc048807700a61bbc376800d20463f0c8c98651056a40947f280bb04121d1492288250cf219c43a787b1018602fc33d8655052e0a6c14c8f0f1f46011c05380a308720664212827b030500360bd80ed012201dc02982b701761d14412874f0eea003419a8187001605f2006c00d0d2e01dc029817b01da0adc05d8747102a1dac07782231fd60ac42f0840307c60e647f342238dda0b2c32886790b960d72006c07700a605ec07682b701761d1441287b10e9e1d0c411872f01de024437786ed0de219c411183350e66061c672800d001611fc92284211e79088e376817b01da03bc33885cb0cee0b2c03b805301761d1c40a876b06ba0ac42f0840f1ff103be048807700a61bb437880c5018e11dc23a90391f96408c16080bb0e861d1c41188150ef21dac07785cb0ce619ec32a82e1052e30dc148831724063faa077cfcb00a6485c1ae40ed8c8e024403b80530dde1bb43788fff200a07248c984750ca2402492e8fe325863f0438b820919c633a492280bb0c5a19c467087450d2e1b4441285fd0baa1d3c3fe8187104e03bc076880e82f7024437786b50d5a1bb41e5817b0d26088c8ac81590bf6269c32d8fc10ba6123692b8e64844705ec349822307ee024402986ef0dda19749608715091a072481c8cfb0b1e162c34389a7099a164456e448d82f61974960930901221a4c38a822307ee01dc02986ef01761d0c3a28823104a1ee43d8848d19f63f9434391e9113a12249839024891b05ec32e92c1261201dc02980bb0e8a20943a7874310461ee439780910d261c5411183f7091a0cd4399448d8dde1bb47fd86871ce2123437d85910b163fda32ec17b0d26088c1e5809100ee014c35a86ad25da17ec32e80bb039233ec4d38ffe8cbb0f2c35686b50bf64bb434983f70dde1bb43a187471046))))) (q (q (q (ReplayFast.packedGroup 6 0x17684086f30b56017483a409186323f7a02ec6ef0de20cd49338cdf0b2e3e5a004c5f70ce5000600491590001001e23b842e800323bc048808300ba02b405a800900021bbc37686f11eae3d6c0038f5905920ddc1bd829506fa0c5c01280e9086d001e0008f5b1eae1bbc04891931ec6105402e80b7015a02d400480530152001c93892170e420fdc7b340a980ba02b405a80090dda1bc4168847106ee0dec33b837d062e19ec005409191de017405680b50012000402986ed0de23d5c7ad8091010213941648295052e0ddc1bd8203242502460008f6500ba02b405a80090dda1bc40cb8f5905a20ddc1bd837d062e002c059867b0ede19dc33987e708ea172c3d48f6702ea3d8a02ec0090ea24564477805d0dde464c004800100a61ad43568f571ec63d6c15a8187000e0b5c2fd84690ba64bcc428927680bb00248ac875100ba23bc0008f57056a3d6a02ec8ef00023d6c7b28f5700ba11647b3405d80023d9403d800900a61bb437880bb24ee1d1c0cb8f59102a0b443b5927306f5002600092ab0002014c37786ed0122020c8c98009258207340c0805d015a02dc054846f0b1e455c21984cd07220e6c21c88ef09ba3d6c7b18f6f1faa0f3c7b387a522aa05f202ec6ef2326000402e817882fb0fdc343848880bb000402988ef1eb648a47b780d708d202ec3a187470e96208c40a87e70e5e1ee43d3880902fa455c011839107363d8401883f100b905f60008f6f08d23d6c06b846f1ece1a4c7b5818502f9060637684712061002637780912326000402986ed001202b405b80a908de163c8ab84cd07220e6c47784dd1ec23d8c7ea80310302017a004c6ef0122464c000800902f323bc7b14009812223bc38b8187082a00040298f6f1eb63d5c938846901ae4bcc0bc915707363d841f887ab0e420024123417980023dbc234841524e23d5c37791930d5a1ad42fd846f02f23d9c0c18898830f1bbc8c9800100a611c4992915700460e6c58b8f611eb63d8c914803107e2035c02f872f10461d0c05d845b1ecd024604882b1030e024497688ef00023dbc0cb8f5b1eca3d8c7ab807b08ca0b045b080a88583035c02980bb0e861d1c3a48823102a201c39787790ed61f9406b808100021bc45b08f6b0df60b040108293052e49ac16e42c18102000402982c125c2016c7aa80290062083401383991ec10b060008b611ed6014c0a68145028e0c5c26684e1048a15c47b480030a2a017a0c3c091030e0ac696088ef032d0a0e8048fe30c5640720c3c09125da23bc1e586ad0d6a17ec91580010dda3dbc7ad8f651eae174c0c386931ece1dcc34383591d55061e2e9807b00023d6c06b80530632322a0bcc0810002014c37880c7052a080c905824701521c841fb8186812305e404888ef00023d940008f630ca2088e7ac8629015d05e6477809100023d94217839708c200047ad82b701ae1bbc3768f5702f20b2c7ac82090446163c14184dd1ed10a0e37786ed0b1616442c784cd0002014c1fd83cf24aa3d9a111c0011eae05e41658f590412118403d82b701ae02bc02986ef0dda1bc405480bb24161d0c3a385cb1046205433887790f721dac33d82dd05c209147b3827b06a60fdc244841b19d105e61cb83cb000202bc37787811ece0fdc0bc841b152102464778090839b4b6497b8fe28123000423b80a90ea211d422b80c1018e03140298f5b1eca3d9c7b182b700f602440068439087610fc2e58f611dfa0124053829706fe0b7a0cbc0012519061e06380c5000202bc37786f11f8e11bc7b3905f032e18ac01082951fe5060e0008f6f1eae174c1e586ad0d6a17ec16280d908ae014c37680a908f23dac37d88b301761d0c3a38823102a1ee43d3866083030f3c076c71f0e5d02a60e688ef1ed5024603d83f700a61bb400680bb0b961d0c33988230cf64c8a006c05300f61c940ba40018ea20004076400b80a64bc2000c00d000202a400586ed08ae0b4433b8679016e024403b86ef0de2403421786971fa2184c16a8a7104f62b0a005c00b201902a605480ec82f70e0c6554159a5720e2407740a98152000400686ef20520564827919320be118c90c41598002115c217800d08c2119c82f879b20d903be61b92e2815302a4076c001001a1bbc83a846908ca413c8c9905e8163490c80e40a9800201647f28cf50e3a105423180a91fed016622b93250ca23c52000c09101da0004058800722b20b5c17180ef00a6016437786b50d5a1bb43788a7115922b0c329827b0c56192c5608b79232617ea077c00101da003400540e980a60a0a005cff30592002a058c001001a1bb437882d106f602c418d8fd0816303b405882b30dda000437882d106f60c5c1bb837d001a01dc02992030ede1d9c3f388230e961de405d82e1039619ec9318676816303b4006800105a2002e37686f106f60c5c1bb837d00a63fcc04092af09ca0a547e8829704060ad48fb4001801a40a4000800b001a024419a86ed0de21bbc6748ce30d26133c83a4001801600340ac807700a603b400092c125ee02ec3a188230ef202447fd8fe525ee1bbc376838906fe350c6a3864b05c1002e006815900ee014c076800125824bdc05d8745104a1dd43a780b12052003404880770dde1bc419a887f030e060c00580eb033209fc14b829b05323d0478d8faf085e012c06080a28163) (ReplayFast.packedGroup 6 0x38401e924703c1077e02a80810de2031c7e38291052e47e20c2c55f0e2e072403b86f30dde1bb40df8159018e162c2c78591099a06147ba8f9725a63c0402a80d101761d1c40a8b610f4e49447c34185839201dc1c180db03be3c1c0ce88430309077e0e4807700aa06140ce8f2708ca02ec3a39215102a0e5c2e987a707ad061637781de82f301640bc82c1030a036c1ac846500aa072403b829c832f174c3118d58830b0d64840417986b23e4a058c717039201dc00086f30dde1bb476a8fc11efa02c480e8359202a05e401e80e1056201547be80810de2031c2398295201a401410180dd145905e602a81c900ee1bbc3768f0d019e02ec3a388150f4e0564063925282b302043788927052102d61c680590e2e072403b86b50d5a0b4c05a815902fa05e403e80e10192115c239869324b217ec0c28335032e107c3a288250eea092c104856d1fbd092e070803d0de209fc14282990c563ee47cb838322b632d40c3c68d210906167fd8f791fe60e0c0bfc6871ab505e602c838d016a1bcc37882ad037e05fc2128059071a02d437981bf02fe056437786ed02f2082402a83350e2e072403b845708e6061c4128745030a065e15e904e830f0cd403b87750ada09fc14d8f2682ff0ab47bc8f09070606744da863713d905f600086f11dee3b44762862b066a3cba0acc059071a0d740bd80b70e2e065c02e8fd6816b1c5c37686f105063f047f192c3016240744418d0119661bec1a9856d202a20943b48b6124da401202cc717039201dc37880b501020b2c1488295052e0834157817d01c60164064815908ea402482f9259030d056605a808105961bc41488295041a0abc0be80e3052e1c5c0e4807700b2032423b847524b205fc0ac853124c6061e06f837f23fd002623a86b50d5a1bb434b800882fb02d437882cb01020a4414b8717039201dc0be8fcd20123e2c02a838301b601648ff417d816a020416586f105220a5410682af04060a5c38b81c900ee000402c817d08ee032407084371da905f61c68717039201dc37986ef086610dc07080c908ea16ac92c81871fa23dd40be8fd6830f01dc0e48717030e1d1c40a876b0e86208c3bc86ed0496172c339867b06b23e4c06d91f2886f00047668ec5163201541c191fe88671bcc37786ed0de23df480a85310b5640342cb8d3f19be0d4472c4427807a0f2a212cf7523c63c1a1e5c61300dd0d761c68180816b1ae435686f1016a40247f78335063a0e24820837f18690b8e072806c84471bbc3788cab0dda32e40008ee30de641842b58565195232b411185a885bf3fbc80486f125e9077e0ef89ed13d21d8420e8ab885ab1d2405d417f86b240520bdc6f30de20ab40df817b066a05fc16a85311f26478c79042d58dde1bc46558b1307060a6c780417f8dde1bc47be8f0d202a067429889e082f71bbc7f18f091ef23fdc0ce83830a6227a205bc0010dde1bc47688ed51d8a454419a817a816b1c5c0e480770dde1bb437880b502fe3f447de8fc108b2037c19a80b7058211dc2c582d507960a5c1c4837f10f247fa16acfc11f7a3f4437986f1055a1144783843f05362c42160c3591fad02de0bf8fbd066a3f0405a86f30dde1bb4378838d016e3dd4070803d070632ac29882c11fad05fe05a86ef0dda015416a817f08ee162c2d282df05c60d741e5441f88b23c0a1e5c03d01ca49f40f4806c86bb082419a80550e2e01dc14b827f0eee205418c876b24050b8e23b86ef0dda163c2668717039201dc7f18ff31fea037c17142df88ee1bbc376858f099a162c2d2855f00aa1c5c37986f1055a11441ae833505be403478d829b16362c4c20d8b1085bf01540e4807708b20f2c7868f1f01be02ec3a3881505be48521e5c33501ca1bc421f8b1105360a7c3df8fa086bb11dc37786ed0b1e133438b81c900ee3f8c7848ff31fea0344171c45901762d843a38feb102a0b7e1cb83f3259505fe02a871703920b7c171833504120d64836845901ca01dc80a80df01761d14412874f0eea09fc14b927d252a06647a380eb81d605fa171c3591fed0b7e37986ef0de20ab422882df066a0d74171900d20da0a6c2988b1286bb3c841acc53102b10b8e37786f1087e2c44667829b0a62405216fc6ef0d721ab437686f11e123fdc7f98531087e333c6e58355063a319a16ac0b50e2e1bcc37786ed071a02dc070803d032e0b0623b82b18b16163c2d782238a4201b20cbc055039201dc0c083350412061c3a288250eea09fc14b8182830f06148068f8f20da036c968418588b202ec06f80dd1ef9060e070923083031bcc2d586ef1fc63de47fb8ff302fb0e0c29885971a7d02de1c686f30dde1bb422881bf02fa0ab437986ef0de216ac0c08335016e14c44f08ccf19be32ac589808903b23c020c0c6f30b563f8c7848f791fee3fcc21f83830b2e347205ac717039201dc0008ecd1dce3b4476a805501be116419a820901761d14412874f0eea09fc14b829b05323ae4764807d008e02d494a80e31d7a028c075819902fd02d619a86f30dde1bb405a817d88ee05e62c5858f09ba16ba0bac68f20ea3c9c842843f1ba903a631592ce80bb14c4933805c816f1bc47908f9320da067421f89de816b1bcc2d580010dde1bc48a88eef1dce3b14059c59719bd02b61118f64815340ac7c086f30dde16ac81485971ca5)) (q (ReplayFast.packedGroup 6 0x4b0435286b901620cd405a800704ce098c1c482ab061e02dc05486970176033c378816306fe32dc5cf832f1249033e378901905064074806868319f902ee1679288816f1bc480480bb1f5502a635c86a5061e0cd405b80a90de23ecc05dc37f05322c3a05bd015015314c405440b580ba001c059c38922e649d4945400781620cd402c92c100021bbc3788ed501660e24003837f1955001e000800722a102ce0008ed51dc63bdc34981788163016496081cd0392017491480010d4a1ae47688fe31fde02c4133826307120aac7ce830f06fe02cc01e92951e660c245df916724c102ce3778f09100a03444c08b1f10a610748ff40b180b24b0402e838900023b44058927522e502c600092c125163b42054c6ef0de232ac673832d1745024667d92c11fca3ffc0008ed704ce098c348902d1f460aac342829916f9017602e902500b24b047f2809119f618ac7c08fff071a1a4c8148687070a357a048d2c11fca10bc23b902b0a6218a4054405d871a016496080010dda1bc402e8ee320123e2c7f782df07060cd401e80e1197232cc111800720ce192c3298cb519620f2c348405d812201641c680b703924b040e680b5066a02c402e826704c60aac05d80e90166038406740e988b2119483a40cf8de601f4053927d089a06f41cc806d02420f12059c05925820e3404880b5066a1bcc37786f108a202cc43e8883083621ea059c05925820e3405b805d04c60aac1338091016a0cd40e481cd2452033c059825502b203a40c380ea81770aac35692290d6a48ac2f880bb0306033e379845102ea02cc315871880bb01641c680b72582024405a83350162017403786f30dde1bb4060858f0b1616bc2908070816b1a4c7f18ffb1ef23fcc1c186870c46357a02ec18100ba0cd480a8f93070602d2059c0b3019e3df40688f00819f036c0678f0c81771bc402b8879246a4012059c0bb0e86208c39d80b31efa3e84786819d006a0a7c04540b3900a1952058c6f30dde1bc401f803d24ea010c77c845313c2278c20d89de81230164167838d016e4b040e692290dda10bc060847702f60604219803d012219cc34b826700dd024637985ab258202c405981dd039201bc12a826301de05fc048853101be0a6491991fe816f4b040008ed5016e001c0be41dd88c229ca0bfc6ef0de23e3c8368ff30a620cd41c08caa81671bcc2d586f100ae3fac829904f1f0e0cd42cb8880816311d492e40918dde1bc47ce8fb31ee60cd429880b280b3024402c800102fe3b02048c0591eae01547b2807b1eba1c5c7ad80af0de23d4c0e3838301b60244058928d1ede020423280bb0e86208c3bc91ff23e60a5c32492d5052502c67ae8f57016211845b08f628163036c0e3805500f602ec3a388150f4e07740588f6683bb036c0e3805501761d0c411877923e506160409148816311dc37786ed0cf61a343388f6d0b9617842c781851ec5024602c8f5b1ea6036c7ae8383038e0e347ab80551eca01ec38b86b90d5a1bb43788f6b247202ec3a18747104620543bc876b063a0c648f98c3518aa21b438d8c8b0cf60d6c06385cb0ce23dba02cc05901620e2404841c582c60b8a048c00101223b5a058c0591f863ffc15a8055204a01dc7c081c501b602c467d92a901761d0c4118779070a0b84343902881633ffc7c080db038a0e347e182b500aa01dc1c281dd205602c405d8461057d02c623b80db056a1bb43a188230ef20b8433d80b10cee0b2c7f241dd80ee1bbc37884630a6247fc4438cab1a860a5c13d91491fc9065e165867881631d1c40a876b08ee02c20c2c4cd249d02c615a80550dda19ec33885cb242d016600080b100b23b8c0bfc3890123058c07281f924ea01b202cc059016202441c486b90d5a0c740ef862304f103a6378833501d103ae3788ff31e360cd414d837f161d024638b81c900ee1bc480e8fdf20ea015422c80df01761d143a38825102a1d3c3ba876b01d60204048837f242209f412240eb80023bdc07281c900ee3fec963820904fe0a5c14d8f2724fa4a540cc80eb1e9d05e600086f11da23b9c19a862b23e90566378828325864b3a05ac6ef0de232ac65985310c564202058c38d00b21c5c0e4807700021bbc37680b11dc63f3480490671f1601541c180db016a05e4830815902fe162c0f08761100e1d243bf80bb0c9a47ca0bfc457050905668048f8b01b601dc37986ef0dda3c5c0df8159033a031c4f889ed0b16195c2c88f2882f300047718f8b20ce072403b86f30dde1bb43788ea30df602ec6a38cb90e8605dc41189f10eba49d40df81dd01c2491a05ad0091f160e0c833838d0dda1bc47f78335196632e43258693196902c61c68059016a02c40bc818502fe0dfc5b0819683bf188c92641979f2e3dd435a86ad0bf6065c7c3417f8e2e072403b80010dde1bb41c180db03be3f7c7668fdb02fe162c0f08761100e1d2405d8b6124b105fe7ef86b50d5a11cc3498fd10bf605fa0efc0db0706072403b86ef0dda01540ef846501761d0c411875d04960a140f0858a850b015404086f1018e0a4414b91fe8497072403b80db00aa119405d8747102a1e9c1c180010dde1bb4125858f099a2d849288ede8497020400086f1018e0a4414b922e83bf015406d8383039201dc00086ef0dda3bdc0ef858b03c21d8440387490176118491141e18b22) (q (ReplayFast.packedGroup 6 0x2a7c1d88a8e8433086410d86c095cf1f6c3f6859a95bb048c13c4ac988ea0f9a146c20d05192b1601189e9227204ca035c0e5008201aa560c60f0c1636b255cc6050c1218046d348299052205a404c49f101129ce51380c900fe0d2221fc43f087642c2538c5b30b6e325251bc475057d03b622d83f701da0f522f3c4db074a0afc2f383e2945b012c09b408ba57a022a513c081059203224f8c04f004d27a62dc86e30d81278e04c82ac93c31a1c17049b589c2269e07c814a90db11b4436498186be0be410449298ab602840e149278c16293a492c34d243d22ce0fa838e9163124427984b4913b124444e489f8b36130c419489d89e61edc25a87c7105d226608f827a910f049c13d48838aa21bda440c55104fd21fe24f829e827703cc0c841358276005409a487d8dde153c37b487b85920de243cc49904fd21b61d083e2879301341e143bf877e00641e4485380920f06224839b078121462b2859a9087152c24c82b090570bcc1a448278f8a12ca412c49904f9208e1a8833a903b1bbc37b481585e60c4a409c2f304f5204624b8282901f125c158480d8abe0a7a405c54f1013063414f4807892620168e687dc90070b241bb480184561d323ffc12b04f91fee28484b3075a11523fcc49905211fce4588633113d1fc633580c883db07b406447e982420ac23f3c60b0dd51f9636191848ea71e443a947e185e608223ebc2e906791f56106828e8fa7158495d87cb8fb61fb43e0d21f0b3514de24985368f7f0b241a0837a8f7b1b7418747b180fa038c06447af8ab6469c064807d037d1eb62a682928f57012405247a7910a41ac1cd915e8f4b036406680d721791e7e1e880ed81da017a3cec6c504711e6e2aa81c2807b00f405247998afe127c148478f81f206420f0c53b03c11e3606080bf0ced1e2e2c387838dba0b4a059c383038e02ca3c0c49f0a9215cc148477f828a052c26e816e8eef03cc0d581908eeb08d411b82f504f500de0698037088e023a3b9c191032a0404148476f8d561bda3b6c02f00bd1dae2de86c08ed31b1437b47678aae477a3b1c5590ded1d862bd85a68ebb0e941d186c0836f06dc37b475b8aa6113220ec41d0ae11d661cf83c08eab04dc2ac81be8ea319a415f474f88ea0f8a3a6c2f123211d2e36e857b05791d262aa86f68e8f452c0534745826604ec07a91908e8703c40a5473b873e0f12390c4730e411cce16891708e530d94064472187321c82387c70f068d1c9617483368c3319ec30c47238aae0ac2390c4e907c11c761cc84db07c11c6e8bc82368e33045c11380268e2f45e411d471588ea453a389c39307a11c4636e82be8e1f1db41ae83328e1b11d4064470b8e120b441bc46a1804203ec13d823a8cc30b44064465f89160d6a32ec3990789196e0a9805a85c70104171439f873e0e7436046578dba15ec15f465589861662328c2b500eb034401a82a300e9091606882b5006a081415182450ed2461c39e877901160b640cc837d22e519360a386e5063902a600c80a880eb01d46b3464580aa322a006c4610019002e15a800a80af015c390462d8246454a311c2b723e5173e2fe918c8b9b1bc48cb4009818e00222b7c075146d15b615d8b7a800300048a84547881a46022a2c6f12329017e029805e80b7014c02d406180a60182031c05300c5091602a8244811f01d404743d380ae0f4a1e8c05707a1022e03a808a884701ec21143cf80ae0f3a1ebc05707ad0f5602b83d4848f0154123424980aa0922210c07b0841023603a808c8a8720744084541903a1f4a29fc8270ea914c640a878c899f208c97d44cb90461eba264c79f0f31131e3cf878a898b1e7c3ad44c38fe61fc2246c7f30fc1122e3f987d488cb1fcc3e544638fe61d6221bc80b100110d640587fe8867202c3d6443190161fe21acc82b06b110be41587fa81ab1e7406a44258f3a1fa220fc79d0f81107640387e48797201c3eb435d900e1e3a1adc8130d410d6640686a081ab200c32240118e460042059c0d500a602ca1a5c2c906c60a521a3c0551a090d16070803d00d50d0e3768728866b02048d240ab80fa02aa053c07d014d0c4e36283128633020c2184315810610d214ac08105290a36040828c851f020414743118102451a187c6ed0e250b7e376871085a71bb438642c18de20d1215fc6ed0e150af6376870e85631b0c262429f8dde150214ec6ef0a850a4e377854485231bbc29f40a580fa0292051c07d01450a1636184ca85071b0c263427f8d86130a13ec6c3099109ee362831084f31b1418a424b8de20d2a111c6f1068d0826378834283c301fc89d419380fe064a0c8c07f0321077e377854683bb116c3de41cd8d8a45f20e4c3a122ed061e021916683070004777418180023baa0bfc0011dcd05f60008ede82f7000476d417980023b520bac0011da105660008ecc81df000476240eb80023af2074c0011d71033e0008ec08177000476b40b780023bca05ac03d01c201b2059d2bf00b502c60ae921c815b035c2e740a9804a08ea048c58b0b1a127c2a2405d8ace2d4a003c8ef000d016601180150789001e02c92c1015a016496080010d4a1bbc35c80071dae40947f28fff00ba099c13183891f460aac1878299015214c481580bb19f618ac04840a995e62d941968b1e80bb001c02e800101663b5a003c05d00b2) (ReplayFast.packedGroup 6 0x4016283850913fd3ffe3188e9c9ff7141c2848da89ff3141c2848db29fef18cc7e84ff5943e18e45174ff3865e23427f7cd2b0c6634b27d1cfa30f1d0b1e1918c4a8427084c16382948f3f0b7c15e86db0f3d3fae863837f21913f9e7e68639143d3f9605f8295004206427f1c0f302713f7e283850909e6362a7edcbbb1faf30b47eac327172d2e665de8b99064e30c24b4c9690c661f627e8c6311aa53e8e7d1854d085a020c0c78289004e115402782ae9f9b18c47e5c63314413e8e216809f1f453f1e31886331cf13f0e70086331c053f06608863318251fce3f986929f7b18c43198e0c9f73385c31c8e0a9f672fb43198bee91f3243c47c832711ed3e8e07c8fa303213ebe1918c4e9f570cb46a84fa99d5e18e474c4fa381063e6a7d0c2cb0ced3e6e14480269ec73d8c8344823974e208c6174f6f983e18cc6164f65977618cc5db4b9d864e2e727b1cf910b2e41da7acc5070a122f4a7abcf830b2e40fa780cf011e07306c3188c1c9e0318e43198c2a9a3b155468e47478de21d1a2f3c4df0bcd1c6611787188d4303c43504c8b906e322a4f0c0df13c103b606c80ec8cb7036c902400d81b20032005c0d70015023e016865a806b00d40474ee787fa3b9a76dcf011e05356e1988d5a99d31b0c6744ac18c022b02311c0db0c4520262a78f9a8d6b156c76d45d38aa62172213c54f1011038607084268adf03342b7407b80ee1bbc03d8f6523263d8c03c8f5925823d5c9928f6f0d6a1ab42e94311858e0c427cec04704753e6e0c6829c9f2f0a7c35f83489f2711dc3f9c2cb0191174e2e985fb0fe51c76239871c9f1f1acc1044f8b83de338a2a2c6b30a893e1e17c831c9f0304243aa4f7d8d9a1baa7bcc3671cb13dd61a68e589ee7008400a82389edb03c400a8023078a3b8c1e14f6b8d7a17da02bc0d700ad3da617982c08e8705243a1816e8f3f11c4165867480af1e7c02b4f6788ee1c242c54de58b0221fa69fc04b0271225644a8d3f0c7618e46eb4d3f912a3a5c31f8de4912b18c469f486990d222b44258895021a0ed479c4f618aa20ac27aec6d70d9a1b4c7564f4f8c1a3d3a7adc60d0c0e18447494eef87ee3c522e7ceef0b9d3d567aa8bab065e24aa7aac32d066223ea2a3ceef2152151c8564ef9979a35ec08689f89ddf3be4777489d821a22727a9ca951e9f184456a4ab9876a0ecc54645ff8bfe18343058dae8a7736a455c8da2811700ac0454101820214ea01ec0e100793d1e01f80f102be04ca7a0c5491e7b126414f4f378d820e7c799c5bb004d26b6364913f0df926961a4837a8e9f17843a7433584260cd2045c0cd0116016a4d1c9a3135a08844d2467384160982338c671018e19ca797c04901453ca627c84ff0a0a381a793c55b03853c862ab827c835b06b40524f1f892612ca413c493104d3c6e0e7859e9e2f148c0fc4f159e2a100c204911e9e2b443420791109e1f15342284f0d8ab2203a784d089211a0fac8454ee787ea3b9a047c2a3011d1cae39586ea9e0f0fe420290989e073c0c887841122213c0e203840922453c061f883fd07f6446277ed04d080640ca77cc3fb07ee0ff489448b5857622d277bd0a507da427a3d9c18d0f653bce87183f721c93bbe777840d081e448a777d11d0822447a775c359102d3b9e1f7909a8bf31b148a545f58bf21abc2fa4ee38aae203a76fc6c90df93b6e05084549daf0c242e4479f801e000c3cf4ed589224702768c54d0ed13b362ab87689d934b7c16e4ec583f6432a760c4bd0ded3af638086558caa20ca75cc36307193a8e2a586f69cdf156c099465f8dae197c8e04e69892247042cc87cf0fd5015e02b82469ccf1aec35f821c91870a543d9c2f905811e8e3d187b2917f232c461832d117d39960e383812449396636f82d28a7714ec3964e53842a096a3a3c7470145375607181ad014536b62508d9587521b026b3c15d028d1e662a6842b0f31356e1958a549a8f07dc2d54d3f8c6a18cc6ec4d1d837e1e6c079872c9a0b278c0644a0588e20ea418c48c583da338a3ecc7d91a0a23140848a049a0b041408689668fb3241c4e4810717d9069629a87d90349340637886f699f7198c67bc6db057d33d636586ea99d3125c673c6e50d81339624d83c299c715542d54ce18dbe0d9c15e4cdf8d921baa66dc6e509dd33562b28532997302841564cb58a46210a658c169071d32b63e784d2995707d41c543438db60d0a654c869021a212a645c54d10b9319e2a98840986f44f437f485d810601f400f801310b930d61ad846509652e8e20d9134973f156c228478b8f160b7a5c2c6470dfd20ee2a4883a90bb0f1422948478aa214744074841810601f4228483b810601fc2bb829c906f020c03f854b170920d641a8841106e043441d4841820e041442e4835906a210408488468eab124427c84b4898f131c3e641bb80fa006c009807f0eaa06ea5c2c49905252dee015805a916f01f415648a180fa0204156485580fa0204156885510ae190445048558c6618dc42a48a7914e18e431988b6914f228431888a6962701f403f8b1196262c44864819f21752c4e58990dc96f315ec2d44b658036004c36286c302712d862b2853496a7079c1c54b1f80fa01fc2aa81e9037d2c6639584b4962f150c4174b13a18a068485b4b11833606748574b0f858e084c12e4a9f9556)))) (q (q (ReplayFast.packedGroup 6 0x3f1e289851712993ef68578d60918f07644634fb38b36467c3754fa3a2a23582711c5671c453a1e1638e988fff155c1de87fe9cb70c8c64b4e2d8a2614047164e179a2237f61938c5c9343180c2d99070861f3f545dd42879f460a1c2ad80a1061e268439681c1037e057451682ae934300840118295018e41aa3fdc023003204da3facfb31fde41fc70c47df8ca6396a317c72d03810c3e1438fa3228e0c3a21bc32d065e24ba19dc32d0646310a187c62f06760c3c7e38436858f0cb416346ff8646311a317c33b061e1bfc7de8f8b014210543ef86330c6239e43fa8e9e867b35a419589a086773ffc187c4371f5218bc84584371f5218bc05084151bfa0c3c19d9015065e0cf40f48ce2867b0cb449d433b8fea4072187cdfd092610dc7d4862f0de2028419d830f067a406428487fb1c2e3a1c3058ea79aa20c9c64a4e878dd61b3c1968c4e9c2f357c1938c9e9bfb3ea421b913b0c5f1bfc7c5862f1c2e37f470d913f1c0518be0508f8b082a18bc7538e87065e02842ad84151cee3a0c4c3860b03ce06fc0b885370fba056c89a8cde9d0f3e2c7434ea7892614243fa87fb1d623a6c872860b1d4e1bac36386cf19462b8c17c835f25594546195899aa293128401351479f4641b414350cb865a355a83fc6331c1d41b619d8692a05318cc7304fef865a3fba7facbaf064e2e325dad029176d1e7e3cf8bb49f730c9c5c84f7583ca04da34cc6990dd50c3e1b6830e8ff7156c40c87c50ff5208e19889068feb124c2ad8cd50fba1f1c3fd47d78662242a21bc33b0d263c0219ed1410d460afa19dc47120d60e6c35a42879f460a1c13b841506760cf43eb84370fbd1f8e37084ee886f18cc3188e0d144210dc67747df8c6618c472f47d79f460a1c19d833d0fbe3fd419e87d6861f1b7c18747d784ee105483f81770fae1e5c24685371f711f7e7d18287067a18be8658e6a89931fd42e4443782ee14dc8dd87d6867b1a4c23882cb228d0cee1438fa3042609dc20a8fb31e0218bc4118633174a30244e48c2102ee14dc3ef87e3086e1324836833b067a4a5c60c834d05ca2e54371831c90472e9c60589cb1eea05dc3f184c910460cec94f8f649eeb2e9c6059149139518be67d91510c662e9460f8c09139230640bb84930b6e1b2c29b87dd0fbe1f8c2a1843709920bac317833b172a191c7ba5151974e306c6168c0b1396308c0bb84930b66180436585370fba056c2a18cf505d613dc2888b9717fe453e0a0890aa29305dc29b5147852a0094835513f8d9215943838d7ca2770cb46a151358a1214346cd50e58c0a33d286ec5090a1a3672864c6bb0d5e13ba858c6110dd541062fe8cdea01b193c30291dc9fa303e40c94fcb86a62e5a461c69f09691e7e1938b928dff0d8c3cf428791860a1c7d19193082a3f447f386fe9f8f0cb47fb46ff9f8e154c37891430dee1aac35186a71e021bfc3188fff1f7a09dc7e6810d0c663f2c74f8e5f092612d43e48465086e20848368cdf1d2217f42f84fe788e219da7e5c4f109ee13bc82046ff9f72450c7e58fa91fce450c08690cb203a1b242498639201a12d43e18465227a46dc410853719be05c433e82c1069a1bfa806c4f109ee13bc71b4fcb9cd6432475784931f9612d43e191b70a6e05c419683230582357c1af8c9e9f9713c427b84ef1c8d3f1e780900d1f7a3f1c3188fcb021a3ffc31985091d3e437472f500d9f7240348729135143228cc51890b1143d44d608686391f5239744028e9aa1cb3ac473590c91d5e201666a84930a122012858c6c90a12182c8585039865a354a7e8cf0120721e7c1b683631fa140e63cf836306da40e478050e38a0e43764038cd4a19718e472e499d9ac60cac4ce50c9945e043470b48cd821a04244664c258c96194c61248c3a0ea230a863c4fd0a2635da858c6eb092642c266ac49319a943162498cd50a1246d466f44d1896613441f585988b9f128c36045478b9e151a85dc493217614da85ed13d0f6d42ee8dc84b2a16f194c8ee508d809e0f12840d0b71d09230e1448fa320d60064846802307360ea41d3828721020a9c11c90bb0d261a5c309819702960db446150bb8de2115437a86930d2e184c0cb86dd0d820cfc15e50b78aca39b2840c2870106420415750b1a36a3352857c32d15c142367d1906b0046064a845c32d1a5942263198d2aa10b18cc6a445dfa36e1faa1a5c289050e1bc483a906b074e0ea41cd908508aa1bd4349869707120cfc1a586c10bbe065a842d0750106420604c80c8a0eb11c43494fa3a0ea3e8a462c2c911892b7e56f863915a141fe67e863919d941de28484b6a0eb41dc2a69074a0ef020c21680a103164b9401382af009e1ad283ad14d053d40fe81f8e0ea0e30f342ea506d8b6e194c31750678b6e0d62830c5670b35417e1a88cf08c43188437e505b99be1bac3668c04a09f0ecc8ce4fa39f46413a82bc4651042337a829c3e10bf520762a6881ca09f1534825c29f208f1aa440e4fff8c663ffa820c6330c6238e281fc32d1a553f46319903d065a3f4281ecd55063e326281cd0351f5f0cb47d750359ac240c618f8ca0a05b0cb46995023a046355a815c32d1a6d40a61938b94a04b0cb474e5023865a3a8280fca35021a387280ece9b0c723ac280cce85202b0cb46a55011865a3522806ce770c723a0a804c3231919) (q (ReplayFast.packedGroup 6 0x3c5e1938b88970f2e1c78b820e9e6f0cbc48e4f17a03a49f2743c32314c9244e1968323065e244a50fc32d143d378e23e859887f3102c20283f9221934162b58e2a99ab14047154b87841e1b0c2a58d008793152c24c83c8969b1b243658de296870c7c5864a1f865e24da50cc6e10d810f2613f884307360f224f2c329170d26762d58f170b4d18864c9851f1c750d2e3718f36850f152c24c804f009609f2107c287041e382c7cb86411699083e4ce82872506188483f820f06960a1c349847120d6009401189e506c20b2c10482230d5637540c949e5851e26044f2444b81920d841c4434ba0da0d2c22549e5864618cc63a499d8c6626724e1d1a119bd092e17c824a933b0a1c81f86219a0a0a1e31091e3133a270c94182871fb6279492d8621133a270c8f1830e93cb478c743499d841e0d8c4ce82df050e11c444249c38c42478c1079283050e267490f86330c6e48d24cec36305be3e3c238866b255641aa462c329120d1d1e1918c9a8d1f270c3208a1e8c43438c3108cd5041e26747cb8a1924c2124c7c5832f0d1e23145a1468f9f162d0c2a985ab0b4e1d1c27884710d1e17f466f88190f8a12cc19689e503d224ea7c5c9cb19c63e2c89dc1e9218b1f5c5dd4a19981639b450c8f8b227526766178a3319c63e2c0f4899c99ab18841078f97082a2e04952926119aa39dc3208b6899ab1b2466a8565218a12342fe8833247348e437e52a596c6190472e4fab9f56306a8acc507076612ca7bac6331ee93756378914a9a8f18fc5f348c59f16351a310c20f0c42456490785530b5641d43a3c08320d61e9c00c80e30e8e375405186ab06922314160515b97820cc448851598c42438c8ac828723ee18d4319915b19c60cbc0f4895aa2b30a1c8ac52898ca61b4437e4621841e3e5c944921f24aa10543198620960b0c8c5824621a54a1884402c63716cd188624986c919aa1594402848d060e20cc310835aa54b18dc5af528b86be375e12a8dd6a49718cc925524d81ba39927cbc20f20ea2214143cf97050e32e2871d28b249a083c9528199248e04345c08b431a8e438c32084152551438e8718e76a557009414750e39cba10548718da4a54b493494592a5248d4aa65b18b6921c62cd2952d2611f564a7e196864116492e0674d864117014a563208af8a517083c0cc8f9724f949ce31f8c1aa49b49cc0cc820f25063e5c9268d4725164a226a3d0751a8d4a362848c8ca49b49340cc92831f2e4952945c10d0c66105431b8b5f16ce438c59952898c6618dc5ba528581c6028a926d273250606647cb863324994a0e107927da0ea221293dc32d150549e608389109a8f41ac00c85530f4e351c05152778d461a9c2f852758aa6169a939c19922b23e5c90f5271865a2bfa3f1c4f10fc549be2b386fc95ff0c8c57f526d903e49ae21a85d4a4d316dc3299070a4cf0c8c6395263a4c618dc3208e0aa4c72d2c927c633169913462898bc48917130c24584650da6134291dc50913ed1346248856709a1486624f8cda9eeb18dc4e04097812e06fc7ba81c0841f48641079249249e48ec930ce9924b719045bf523ba4b648ec914c641245148ee92d854d065a190491d8b249187230c185525ba4b649761918c94a4b71534196923b1aa1495e0b881a2a49f083c92792558c66494e31b8b72a49f083c924924f0c6618dc928c3231611493e319820f243249242a6923b249b0cb4925c6371645492690f924795f249163208c1aa4870b2c1045241866a3e1a91dc98106be340419a86a31f0d487e319921ea473191c347523596120c7c5915233864e2eda918cae9064e2baa917c6470d2502ae02380aaa4570cb44f5522986462c2a6cac3a71b2948961d78bcea44713dc2848e2aa43f18dc57b521b8bfa2e143475219841e485e9078b42a42b0be41af82c09baf1b8c7c34b439bae190431f8b429baf2dbc3218dd6a4271ac414f5211a41e2dfc3218de6a41f18d431986371681482e02380a4a28f0cec5f98ff5a28e34ba19dc33b1fe9482618f8c90a40f180467a5205865a2b32901c085055947e68ca8e98a34b46946a851f78c6a18cc6ed518d8c6646328fac6cd1a790c3e7d7830ea3e70c7c63751f199b605042965181865a2a128b9c03d055d083e8f8820f230245cc319863f1bce47a41918c6ca3e346048b991f123d232541918e98a3e346048b9820f0c6a376c8f4832318d547a61af8388a3c70db48f0c6df057947365ef8635183546ee1968d20a33f0cb468f5181a2e6083c8cf9180a36b13dc2868d88a33f18cc8cf91a58c7e34828cfc633065a465631f8de6a30345cc10791812329465e73d84f31c7546566a89193865a3a628c0d181231b18d468f5181865a18d46ed517d9836183c5e75173841e45ca7e5cfcb185d45de3198bbaa2e745648b8cc1b22bb18fc5f0515b8c6618d450151598c6a18cc5ef5155831a0a7c8a9c6a91a0127964f583b313c9451e18f8c7899130c7c6444f8f9f1e0af27cbc287041e112e37882ad20ea112c37b906b0d56008c0c98348841f020c143842b0a9a3e5c0c7842d041d34163198bec841f34148a382ab041e08248a8c2d10d25451e013809f055944fe37686dd0d81439637085faa15f155c3f2508b864e36a280ec5570d86340280ac083227209fc158839b0232009a7f7c60b0c1e2f427eac2c72079) (ReplayFast.packedGroup 6 0x24148d68171031a2ba499c87cb130224123e5c5090fa61b74969855f0a120d8c3e58aea8fa70d8c57a8c850fa631f257ac36315d61f4c579c32317f52bae6048c4726892ba61738e0b0c6e2d2a482c7bd05ce24149558b23064e2c22482c7bd05ce18dc6a88327255632523f3c32d17d91ef6173878b96e618dc74c42e7920a1b7498387bd0fce2ba457591ad25a605c42af878b248219045b48af516ba2c1c2da84930d9e0b9c8d84aeb8f7a241436e864115d62e445834aeb8fce1ef4320832716412ba63f389050f7a2ba43c58beb2482499a3c5c363260e1e2a574c7bd0fce34a49a587bd0fce241436e82f315d22e4c8718c7295d30bcc1b68b9318e51f9e3de934e8fbb40fc60a47bd920a4c1c36e924f0f7a4d5428486411f722bac8d692d324821e0c03f81710abe16143ee87cb16091f762848af315d24b346b986cf0fba2bec0ad87e695d71b74575832d0dba438c57f4aeb95d60c9c8718ae89f730d8c1b6927124611f2e3e592cc8dff1bfc1968fb88dff1bfc5d94b43964e2d0c57e5031a06230b2644c6630d2130368f98be496c7322460647bda60e4ce49839355266a19043198b631ed205c43f0850905e6124c0e6820d051e0b2c98f87bca66b0db432093350c664cda99ac63326694cde1938b0aa66b0bcc6278329266d4c7e2af931ea65f161415f4b93864e0ca499a4b9186da438a482d32f13022e449aa8905064618cc6474905a65e26045c8935326aa0d8c5c98b5312092e469978981235a0634927935526722e449ab8633064632029abc509235a06340b883630fa64c36320863316c52e464c091ad031a05c41b18b91171e0ca45a98900972314241b187d3261a2e429aac6410c662dfa9a9d32f26a346b40c69338a69f18cc742534b865a2faa997d34b16de485c3208633265e2be45bf934f1f5d2c96320924b16494d3e1b686df23c64d3616986690b0d4cbe6ea86ab265d493e320924ea65f06342a7932f25e64b742e683491f160cd400b821b012e4bc29a5c6c526814b3e3e788169ae719ac96780c8876b0ed41d98d72a6930ed49a44805900a39da9a4c3b31ad94d1e36984950ad6226c38052dd80424b7204ec09d1e4d4d16642832112fd483e6ea920ea687153c680489f913e1c025b7cb6f0c6218dc3198b709c4b15942b38e2480bb159402e49718aca159c4b8480b8a9e063440590c7a18e0a4a9a0cdd5242d4c8e0c69322a65f160c215829ca63f4cbc29a4425a63e4b32008c42500214cfe3ae83e89ca70b3c729533d81821632992c18d26494cee28a8d80a64f124c993533986c61e2e3f0878b051e08340e6478b818e0b2c3c55337913224ea99ac899125d4cce250913ea66322644c3532fa6421f72996c2f3113130de61b87c2a657159424982f30a124c843ee882f16c21c9c0b8834d1ed14c863e39320a65347246f3532785e64c8699084b4a64b0bcc991c5cd03994c86081827aa3930ebc23e850723923c7a98fc7dd0f8e3c7a98ec049038121ee1a4887b0581361e3688d86a35b0d8c8d6531b88de0c6298cc6cd0e56467298bc3af23394c5624f92c2a627207c21a85d6a0cf1f0c3659066a617191c15f4c4786460cb49858c46a61f079c1c7530d86c60ca45a98902a6170d8c5a95309a612190c31a8b0aa61331b431b8b02a59b124c29a498193020cd436f92cc96c3124c5b053078b02109a980d30125e94c16284850d0a22252a981ca43064e2912980c50b0a1e367a97fcc910a0e31927acd2ff1a5113462688bd3182a141c5f944d1a6023d642685301979614345f552ff8a26342a97ecc730a1a316a97dcf5517a625541958d16a5f329ac18f8a8894b30cb41918a5891a70cb446952f593122554283896c91f3248447c52ef8a262512863c46f0b19360e6c18fdf218e4bba978c21d05160322794cd831fbe08044b68f291bf1360e97a8d8325e14bde4d381bca5eb37bc70385011af1360e27b850d1b054bce03f801d1f154bc66cf84f51c614bbe6fc84fb1b014bb627e8bc6920b0ca44824b9b921e2e6c1928bbea5d70cc45d852e9825a09ea5fbcbf7181e15846024bf78ace15945fb4927924e294a96cc64b1359088e160822301024b62971c07f0102088a100c51709fa144c4a341bb817a08040dd52dd83123e2a96dd2db0a0a14646c152db929614044b952d985fe0c0401352d780fe01f40e051ad84460b0404086b32359248649092d68a8b1514969492186fa244c18f832b12414b5e4898c53064224fa8d6c363235a088c16582d2a5ab0eac01352d386c60af2968c323065e247a4b0c32f12c14a9623e85130b313b7e95286370c622e0a32ac56709fa195476f52cf83d60e32956c6e325594b361af8f86a5970d7c5a952c78ad63b7a624d03f06460cb462452c38bee17cc23a83e0a57f159c27e89aca1c70be4871524186be26043729240a5730be41b682c0a55f0be41b68208a5570be4954c36d0dbe438a952ceaf0c7a2dfa941c56723ad49f61af838aa4c30e6c18a4b7d88e20afa5b7cb7d0c7a18e45b7525b992a18e464f4b7d9d2e19045be5235865e24ea904c513179d468627e85131b11388e2b28e229f2f1b0c7cb50e3a4820822836c6e30b761b0281fd2091a993f6e2b585651c6132266448d449f2f1564680482390462eda484c33112113e2e1a482c105920a3a5cecb9d1781))) (q (ReplayFast.packedGroup 6 0x3f6c7138e56948b341c6b443ab89420eaa472cf5d1c89234e4728a4511a649c24f4c2f113d1342e68584f70a1a343214dc57310fd03a60bc829b01d1173e37085cea21701fc04083488df71bec885511ba59e1a5252bc08314ad1bee88b86fb223548a6358931499cf062c914492b893e339a048c0910539139661f832912550a6e2729291053605d2986c58b19b5335e07c814494af0e6c01348e791ce295a65dccbb197e143466b4cbb8a1232ea983c2d106f5239e19788e6a6070b2414a5157a2ae001a980c27d25fb1afc13d4c57a5fa144c62b51a79eba469a12ec2cd04b929164698a44a5ff0b4433c4d079a0e0d3c653464da3a20bc432652f985e2339a880c42d089943fe19888e694db0c9c5365095a12a43fc1f8910098b70fbc8514c5798ae316c2848c64a5eb2a6c55785071599314e37182fd0d8130f661e8c52a5b70e64974420184024b6a65dc513197503f607e86c0a5e702fc1bb52f1822e009a595cb310a122caa974c2f505ee009a17ec2fb05f92dae967869296732ce45b58507169d4b761748c34a59f02fc0608678a463127c91852cba59e470217ec2fd004d4ac6167825c9297252c4a285171af1252e2888509129532de1968a4898a732dc1aa8c528b3f11f42cf4e278ace389a902d30125ea4cec7034a4da40a2932251c6e509460bf436052a9892a15ac8e0529f8ab244e401381190561456e0508b9e9783047c13c49418d7e0c7219ec94122b60cf24a0c9411ad20cbc5e0515b865a456a86fc52d1eb305042924d5b89a2343c196831f18f34bfc63c4d0f9512345c69785071a992a267ac850d0a12343a4bec1e90b5925ce1bf838121bd25c64b8897d0ad625ca4c1c9830ac225ea472ca891ab62392938cd5b119d499e544925394d60c9447248d186620c9c4684c3d86a60d4461e40f581ea03dc360525185fa0c72920c55b08a548c62a7829091a70cbc4695205a40a2a0268ec1ed0192025468e5229894e0a7a722c6cb1c8947d652c92f914a9296652c9302835706ac8c851f3a3ea47cc28784f91b15486e90d916ea43f114490dc7a7085245d290ac8ff0a322f12907c50d0a32258a5f6c01b17d946d631991b51afa14046fa4d0b9a16140469351f59bf225b42818d80a3e7255427a89788fc31f543f051b1864223928d6ccdf0dd60cb48fa49e58d921b34726491386622eea47cc91311f20cc44f251a9831a0a4a8d3c6d11c85438e05f83789f7b3ef4616433d867a30ca838c61f0be140fe1cc83e497232e44618501184e617441364fb98c063aa27d5c60f0c162a6279bc32315dd3cce1d98bd09c171b2440c882d24361baa6b9c32d172d35263788768995b184c6444c5595fe4642623c5551a012fb6009813725ad2fae324907097072e0c1108c30976b1994349489b8da615ac24a889b0df920269798097031a46a4064842b0aea202257ac36f0cd60b4a3dec32318210b9e4c285051c55025e3de80971009086e8048c10812f3e5c3de821b1d320b9c7058e9b176a2bd464a86e5012e39749958c1b065a438c1af8d50812f0be4992809695eb1ef410d8e9905ce3a6c7058bed0f7a086c74c932515e92ed63de821b1d320b9c74d8e0b176a39749958c1b065e0cb45f5898e976b2ed417c821b0f7a3a640c69323242a3eaa5dac7bd04363a641738e9b1c1632545da8bed9cba4cac57a4beba61e35425dac21b0f7a32541738e9910161afc9918af58646306a10dc21b0d56483a10dcf97043515fe27e8c4684372ed42bf924117d61ef410d8c54918b231479b8b94918b0c8c462421b976a15fc10d82e717d915fe96e8bb515ea1ef45f5857f18ab18dc928921e981b0c8c604457f85ce15fc5f6c7bd17d6226462a8bed181a0ca4995896697db0ca44ca4bb597d61ef45da8bed17d61ef49258637066223c419691d1243d311e28b897497db2fac3de82c725d21ef45f582c70f7a2fac5f69323188e0c9c62a4c7389fa37c262acc75190a4cac64d4c479a56355c9958d4097db2fb43de8beb176b0be417982c7858e2ed25f6d2ab17d93036642832912fd2fb65f68beb0f7a0b1a5f6d2a917d61ef45da92e905cd2fae92987bd8f7a0be4482863324521ef431982f325292e760e788e097370ca447d4b9386460cbc48c4b918c1a2f4a5c0c6e10d8229ce2dc8f328f7b1ef453989050c662e041978323130e4b2c6474b818f7a29cc319901896e741b401347bd920a29cc3198c1316e61ef444c8c8f0652261a5b9ca730c66304c4828d4b06624cc25b4cbf90a022f2a596c3bb04f92c8e95884d29643144c27e8b2c960f1a7c29a4a7394e62414319929f0c820cbc98788f2960b46f45f74af586be2d4c0a34a7395ea18cc94a457f8a9e0b9c8a9880a812f4b740c6849f084e153c1608f8b052615fc1b58017004a0c6404b8a7295f732b440b492192422e6a10dd2f3031a17347c58349066a086a57ad2e9120a2bd457d924e95ff089c117802695f74c8c995930c94ff29fc1938a60835717340d5827a95eb0b9c575c633170126065ce8323065a3152482d3550f15086e0c68349043600942a78427093e15fc14992f1234e0c623e9cc331ad20c7c65347cb981a34923dec2f311324b741af90e30dca051a173c2e70f7a1f2c3e98c11120a0c8c4c08c8c95d3404460847d3a6a20bcc6a48899066226123e5c7bd05ce) (q (ReplayFast.packedGroup 6 0xb2e16582949dff09541364efba4e20af20cdc19b1ea2068477d419b833e066c77f533786ca0e1a56dcacf2669290656a8a5504422902567cadb15a618145674adb8c02182c56d533595362b543068ae48cef0b4433b5331803e0f0a8efc55123bd4c9696f82d88ebf1d7c02d40cfa442033a991c63d0c722cca98dc1911bbf00546ef491192220d9c47b530985d60ce28fec2b923fa0e2a6efc023078527de2e58205048d27d650089f70aca27d2236c0f9028d0fa601f8dde874311b41d083e8a5770bc4025827aa4af0e6c98d446b88d6117c2cc5241816a09aa8ffc5490aee0a7a8fcc2cf04bd472e2ba85a69883472c620832d1715472e1938323175946de09382789d93035c764805ea36715842cd51a9859e19ca8ccc32f15dd45a6027823aa26b4ba4013811304f542ee2dc83dd0bed415e24884f720ae12d2858c12d22d51bf636586530df90ea635d829f05260ea498d4b17962e1c024f4c6c513d13ebe1b283889f03207c9034a1b943618cc50e4f6983e20e3a79ed169071d20c621a88309e2f44dc136445d81be11748ff4ed18dde3b4275cc04f14ad359e3f6882d0b321a0c37e4d1d863e134202bc2b500ad339e8fb91f8963311841cb83ce8e97073c3a54ac58a963cf24f0c6d7186921e606b805e8fd315643f447c18bfa1f0437548758a9a4612439c17725751f0641084c30f811f968d983388f9b0fc488a474b8a2623848ea4571821a12da262cb190dd5106605282ae882f45ac11c438b857227821a1c6131e2d0bbe050924085db153c8d4403581a200d214dc549053507462a78ce6834f152c43c41a581e2359a043c025158900460d28ca100220d0c1988eb9189d00460088c770aa21f92008cc3b034a110c6438ca106861be42c8887510e61444249838b19021d2c2bd834d0b56338c2a989db18da041c3ab81d102ee318425a83af0f861f3485d91b70f22131420b84190a6a0ce40d3857105de0bb40438010888715248e5438b99420d0c7b48c3b088612441a18ca10a221bb41c584b51f02041c5cb89db0f5f1b143a4438b8abe14bc61d81a50f8646dc29a817102ee276c1c581a50afa21dc1b48d1d0f5e4c22221c49119420d0c28881a50b56338c2a989db18da041c0bb84b50f861f348db84c50a6e110c0d34759809a1d6248fc04d233204ca3a1c22b232119be36d866f05a51c1624a81770a6913e6636836f8c7e32521a1c91f034a0d0c32b8c8109f20dbc2d585af0abe15dc2918c8718ee328463084950d9a1c143e88819238242c464e8c9f195a299a1b7c36f034a0e3a1b7c91f06de2e5c7d78ca086df0d0c32b8c810a92321c24a855118ee13e4630870510321d0c2d08ca10d9a0dba3a1c3430cae06943a1815f1ae7052c2d6c2f704f513e61a18657034a13c42d78551226a32821a1cca109f21d2c64081a51ae616bc2d685490aa2157c6438c77226a12541a18c60a1df066c21d90eea33b01a406443438e96320436687050fa220648e090b1193a0d0c64f4d7389f21d2c64086cd09e2148c63b8c6109221c1440c90b1193e198c8ea8c9c8e0b06943e287050b5615dc6438f1f07663252382c55309660ebc63644f9834a1c242d585ad0aa2154c63084f10a4231dc6368ca119020ebc366919d08ca20841b7c6eb23aa184464e8cfb193d06966508705034a0af415f82d106de0dcc62784f91ed2247c2d3816b102635ca7b4c331189d0dbe38281a524ae0af20d2c8770afa069462781f7252106969918c9f194215ec6408577190e12542be84f9039e21dc198832d123e2e5c0f481f313b603240d2817102ee30ec1b78f68834b321c2af81a5010a18ec90f8c6ca6471c1443b932505a61b1c0fb9322a64b4c94995c7090d254c963828877057e0af43a882d125860324991d323189d4b0e0fb92709f1f313c198891e8fe3148c7b047058d4613e48c246c78cd21fc227cc5510aaa168c63b89db0e0a07d427c891f020e3e3c3a582bd05be320436386db0cd2328427b8755193a327c302872a9f1f495c382c55318da168c96193250e0a1d447c7531f84560732382c705263d4b0e2d1855318da313c961887705be3284198891f03e603243348f8ea64b168c2a98c6d09f2313c961887701924c8e0f9891f06623282961d2c305a24c7e3498f8ea5870b7c3358f8f8c76327a27cc55513b6154463b8549190e168c0e7887703ee07d493880c9123e1d2c16f82cb19023e3c27c87571875495e0f789db03ea247c0fb81cf10ee0d8c9388c3b0afa4b0c35886a30dba320492b8ca0a62b10ac14852578a0a4c5463b81070eae1d5464387cd0a920a7c2629256a62b1bb444152c383de276c1b18c3b10ee07dc938857d03ea247c0e786ed0ea20afc64f847125861dcc2d3829d09e2321c3ab91df18ed1d5e2498107096a1d5c8e952c38aa618ec6365291871249c61b480c8a39715dc2d551a783b2166a89acc7709ee3202523d1351afa144c70148299052337a46cc8d9065e291a87dc5652395114e03e808308a53f6e03f80830525316e76d909d18b642b278bc6670d2931263718255258525ce4b990fb070a4382490c32d1e2d1e7e624879e91f323e4490496392c614646bb4e578a2214344a34e458d92469a2f6c5ed0d8131e637185f698af315c63c4e2783d60e3a0ddc55925ae04840dd4a2d838606fc0798a2c9a0f) (ReplayFast.packedGroup 6 0x18cc4cd450f8a1e1b141eac50d0a2223ea0cdc0030d861b141ea81550006066c36192ef12d9066e00186c3033605544b2419b8006066c36189631bf1066e00184f10d86146c0aa819b12d9146e00186c326a6000c3618b92890f1bd43b0419ba6a21b0c196892f03360e3c1c481f70e510f560aa88fe87971b0c1e5400380064a0427881030d8638240b781f51b0605041ea8c5687af410c027935687ab1b0c36284d1200a0c8c1e5cd1d1c31000e00186c309e21bd43628163079605042d78d5a87971b0c27886f50b5e360a161d05507e641ba09fc639146903b6203840d206d02e616182b5203500ce102800f856a091a001c03309e21bd436186c51422003c001840d206e4d5c390804f0b4e3eb418484d08007003c0a6813f000600cc278803901721bd436186c500c21cd41e5851b1092050427485a71ab5003e6ce814d027e000c0198a11007202e436180ed0e5e1ce4007871f083e410c82a83bf07f62c6421c906310a63c8c83780cd08b6121a076c3d300c1003e09f86150b9628440198003001e40cc0769036801f04fc0018033001e0f4e20683fb2099003e36183bf08721ce420f873507961cbc01c80b9029a13c4362800f0a3621240a08d5b209a0f5c06c848710a6116482440b98d861b142c8935d1fbd003e8c3871f0c2a172c07683d507a602e4234800f048e41cc2f18fce806700cc76c8a11896200e201dc099055d00ce36180331d8e3674778813f09e2040c37a86ab0d8a05bc18484d103d200ec0a08a110092214c32e87811dca1d8476e8fd107e63afc43d8ba1138e05dc5e44a118c2a0f5c3d4c5e504d50f5e36183bf0dea1a8c35484ef0ae6487a01dc6c51092300a019c13f1b3a3bc430a85cb0dea1b0c1328ecb1da60ad401c84b11db20efc027865d078a3b741c8839b1dc211841eb87a9241a00cc22840398d861b148a38141109237e2019c0470d8a091c45a8203247e3b3a001cd9d0d8600a4001802d006600ec01c8ef11db23adc76386150cba214c13285cb1dba3b847658ed31dca118415a83f307aa497c12347a18e3e1e821e3c0490d863e14761802d00c21cbc38f8b1914223e2422483c6942b04345f24a1196320e441cd83cf08b6417244bc6c5207a307a3f9c6c526e50dae31c82c686771b145088bfa827f343c4598d0f26d613c437a889710aa066c064813f0b4d066e37a85790b4d04fe44b8d0f027e066c081836b142a0cec3f986c51ede1b0c0868ff4942b15cc0f489bd1ea10cee36186c5142a0cec36186c50a1a043477c8633179d285636186c5142a143477c8df38c6627ea50ac6c30d8a0cea3f9ca230c6628c209fc4f1112e066c687936b0d56442c1608209027e15e43f9413f8dea1b1435485a9027e07a40c98b870521225e68784f10dea1b144248c031be62852424c6c31a161b149bc832d0a1a2fa21b5c6a30d5648f20cdd36b1a1e4dc40a086c506d60dc41b693770aee15f40cd81e91306032444b832d10bd066e08186f5019226f403e92d7033621229bbc4f10dea169a1b5d37106d64dd68a8837686d713c4687936b0dea1aac885836b01924db42d353719a1e4dac36186c526ea4ddc19d850d26e24de636186c51a160cb45e353778d56030c8858372a6eb343c9b584f10dea16bc44b86c503d24dc49b9ca1518054dc69b7915106f14dbe3638656942b1b0c6fc810d1429343e3618d8309e21a8c3548d0f26da13bc23a8692a6db11dc349507f8b0a1d42802c6c50d861344086900514353476361907e9a1f4dac42a86c3019234746879151071134763618d830282315c3628d1ca6d713c49b586f5141d4dae7b486c30d8a4d746c153699c1e3fec73d53638a1a4d8a9b3cd971ff635ea9b2c47509dd4d8e2898e009b3b36749b0c5fd0d2d4d7e021865ca6bb05046ad53578d8619726cecd9d26ae4d6e6d493598c7236d29abcd9d26b24d5c27886f50d8a141c9ad8c1f1cf604346f98a22a6b74d6437a86c50c1a30c4744810d1be628d29acc6c326b536763618d9d26b2183c3088e0c9b3b4d5c27886f50d861b1428685091b3a365c6f98ef89b3b1bd43628fef0c1604344fe8df31b394d5e9ab935d0a1a14444a9860b12994d7636193590a32183c4b353598d8635ec3058d7ea6af1b0c9ab935926b7383c70e860d1b014d66084850ea6af264c4cf860d12a9143e362890f0a1e2f4a9a9c15512d9282e36186c517e625b40828a0a939f282c08489cea6a3040c37a86c30d8a4b5c41a4e0983ce05ba654c6c3195218143058e0899531b0c70686011c25225e08186f50d861b1496b8ca9112d37ce0f485ae94230434508497792ea182c4bb4def88ee13ba509c6c3154d283e0f985ae93cf1b0c3628a1317fa04346f9498b8d861b145078bf9021a37ba4c1c6c30d8a349c5d8810d13cd25c64b88983131547f606f91fc8ec71b0c3b140fd8d8603f46748146a69f0d8c1c4534b86da375a5f5c9850c66261a303c36707110d2e17e834a8707181c5f5407587060adc03a5325a64a4b828d1c3671cb20e1c0f886c69d471b0c3778ea296471b342b091a28f471b4c5918700877315242aa8192872b0e5421187a307714d168ab839b000d4cee42385510a3a4ce6026827ea35f466c24891ae8cef11dc33b53118ab209f27a8c6f503792506358894081bb071c06e93108ceb19c433a84770579)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5c416a8639127a1a5c2fe855f0d8624bc03b86c50d26191c97d89ad07660cf42c0842512650b5636186f50b5624d42968f6283cb0e041bf8f7a80e7016c01c838f00e5016e01c81030dea1b1418a890f05aa070c361896d021e25e4001838f03ca0e2c1e584c900b61cbc38f83d71f223e342708f8508b60fdc1e783c707263e0a1ebc6f5070a403c80584dd0b56404c2cb898887973b0c1c28ed28717040c37a82d5016a070a18ac03902a20c54195838f03c90c560018f910dea1b0c3628c0309ba16ac29642d59416042408688ca83cb1b0c49f81091a5d061e95e856e82ab18e46184039807205543628f6e82ab00e41e581550072042408681871326288c0f38141112d061e08480390c66266c0868155007228c40f38187063e35820c3c1411941055601c8e3b029318cc724405587ee100c1eb403980aa00e40a486c51ec9052602a86c502922fec3198bfe82930c9c02a86c5062a2e54072c633172d01560c3832d007201542fe86971aa6183c68a4055865a0c8c02a80390d8603946938141188503960aa8187065a0c2402a80390006040c08682d502920c5439489831a72079434b86930c261b1c3238d351a7a16cc0724149865a0c8c36291f5187e31441d986970c260524626435da28a172218ac14100a90b5637a92d7108909161fb8fa682ab0cb41918055007205520c3c32d0646015401c863902ab34cc0a08c4a80ab00e4001805482a71b14243832f25d50156362807700aa0cbc198917681cb1b2c35186ab19be477440f834d086a0c7411f85d680ab1b147aa805500e71b14039807680ab015403b86c511a61b0c184832d125e0ecc072893d0d2e184c49c81498b6617242188f8081cb18e403bc6c500ee24dc196890680ef1b141978331176d015636186c50bfa183c30886971c1a26440848c1c8073000c3628149095a00e446280550bfa182c307869718c60ca44a94055a6a20e24361805506c60da4072807703de07ac296870d0c8e0552072c6c5118a1b0c194832311f623fc1d980e50a5a07dc9b786391219039681d8f6d0289015636288c500aa0ca419180738c66242a02ac389069a0df436180e500ee06640f7852d00aa403c83c8073016a17441338f1d1f6219447e940778d861b1403b832f0e722e3203bc6c30d8a23dc48c810d11810156361852d20d2403c774805302a6248c48a883912364774414847b0ad100e6256935102920e241be80030d461b0c354831706ca0d9c49380e5007207bc2969069201e41e406f80c900aa3ba40478737245a0e2c83e84751bdd015618b8073016a17441338f1d1f6209147e94039800612b418b838906ce052449380e506ca0d7c9a8834d06fa073c37a86a903f603242c8857908ae169c01c8153065e01540c380b500da115400a801903220a7c03b91dd0c8e0c54270847880ef1b0c3628c0f17ea27443ab8ba880ab0d347728ed31dda0c6c3c780df1d963afc02a82b500ee072c8fe82d523ba107201cc6c50d861f641c4835d11f623fc48880390766337c3cc8819104e240a1aec6c50d8625a2072c389069a0df436180cb03ee03940f5852d20d2403c7748153011e1cd439b835d245a0ccc1c591dd119a25ba493c6c30d8a17f434b8927129e03940f582730fb20954560494f8bfa0e2418d9010924f1b144938fab065e237a256c1490282058c256800306fa0594834900f1dd2037c04792df071524c612a861492033a7c3198eb08e1b1a8c1bd932f019112b60a4838900061aac256870d00fe020406189a48e1b000c1c481f10e1a0594330907c8e1b000c35186a902ca41f43999364895b07c41b4816502a907162fd861482ab1a8c354907d0e1213bc42a870c82930e241a68003067641a480781550bfa0714349864723ba05240f881e7095a215436344ad8d861b146028dfb021a285a0a4c6c502920d9c602832f12f5071606f833b0006187c30a85cb095a052418b82551fa60ad41248147230e005439781c5011e3ba2256c0df0676000c36186c503ea079c4c58901095a30042418bc69203172c18b82551fa60ad41248163230e3ba4397808e82ab0cec001869702aa41e219dc6c30a5207d429241558d862404197815512ee079c256833b04aa058c139433b93ce32a4300833a92031b145fd860b180115a62b491fc87af0f5c82a484987ee415239cc1071389055650981550e52043446d81e713551ca655d832d14f9143e1fb9050895b0c8c1968c71188a04340f389d6890f1b144808979065a24c20aaca130d8a042452440398d8a241c31f88fc8007000c0aa8039090e143c39481410d861b142689005095912c636284b08e531b140f384b08a1f121c01c815500061b14509850f03ce29342848aba8a1f000c5098487131614243f944c981b2035c8054487807205540fa80030d8a121c258c14123e9121e01c815503d207d400186c50fe632dc4c1403982aa13c4081816f02aa121c1c78038895b315c1918aae890f000c27881030dea29dc0e185af2009066e36280410472083411a8a77055905560aa851b00061b0c36288d90a1a2354001c0030336143c084851b0a1a25340cd80030a1e042428d850d095a395c27886c31296121c4ab44ad8336367400184b1095a143c084851b0a1a132431c87290542254a394c50d129d132636485b306120c1c264451b9326) (ReplayFast.packedGroup 6 0x9ac55cc2cd04c114ce3198b34888b05dc984443d892a10f422285332372466a54fc56523ad2a3e17592e68913116c2444a4d86a21eda306c60d0c1636e21dac3b51afe0ec46de4a49825612fc96a4a458bc647e236dc6db0afa28d633682be942f1c9c507c82d0f261f6c5838338941328245078aa08ff701343fd83c487c31d741f04a13802e00840994a11817e07e2507ca9f14120ebc54a4a0b8252045c5394a0995722a7a39dc0490e7527c60df8045037907fe05e81fe81ef03dc8a449e78a020f3493691d493af154409382b106271afc24d849d15fe0c4a4e8c19725fe08224e6c2f113d22dca4e2c63f0c6a3a6a4dcc0f3032526c6071804501491f763ae83e48f3f1e7c3ee49ab987a329a4d2c56515ce14d24c1cd071d1914ee29d8f5b1306183c3048e9093073d6c4c18e9c9317345c632831f17a51ab635186ad0ded260e7ad8fb892f7008400a823680e301040384977877246123efce630fbe39724a9c12912a525be11682ae92d3125c24d8c4892cb0ef47904963a5761d324afc2f102460c4a4abc2f1232208c40a1802692a708c440a494f8aa216ba4a5c023003204c2084c94b020e04244e6494b941204145f8477f81061dfa49fca35020a30c249ac5611c9924ce72a8e251ce124be4768403214524b64228a0f019111ce239858c901f147c40746af804e44e41dd93108bff1af4357831c8a7714ec56085ff1b69249e1918bcc9247082c488490389fa142469340d98062100c06c47718e124bfa29cc53903251d3e15989028e27116c1f587128bdb0e643a7431b863644da2f4c46f0a7a41aa1e8d06b0632153414f40618bd217b2002c771230e4b1439783d1000a018248dc2190529133e06b92e0868f46241a3447585a21d3c23a801f01910aee6d98e850a0e3862103c2070576091a15bc4cd0295071e0e382b7099d24461cf89f081b3036402f490385320b722b6c2990ad923de363869291db23b484e83f7222523b61f583f1214d23ae902894b260a1464289896491d346448b588cd809604ca220c441119a0cbc1958d24919b2eb41988be4918323c445fc64312b522ee32088ba917b408c61048bb8c7e2d1a339c63f11d5137e82f8d54869f326c6ab834f19e50d4e1a98c4b06aa32ba1a9c35306a230e226cc4df09b21b0212fc67304bd225e61e8a448ce719cc13a485f9a5e27bc0868bbe90a71c344b748499092214c4dc81091361214e082810715e1212647688bd021a23a2220c95f11fa0cb4496443f887e434a21dc43b21aa110485a443b888e10ec85948458afa1d42287c50f20d120e693d8a4e9057011409c43c180921b0c1e04827809a04e23f9ca8f0a122a4a3bfc46f01911d7e95b84888e7304e475d473580924d5a394c39b07891c46362814d11a51c36466927913a103fe07f81908e17190458e46518da6361a2cbc63f165115be1fb83eb213d15a6200911c896300941e244ad83b2474a243c497143111e6096855925ad115e08681a8884b124427b84b4883b15548c243d786f60e22048c6ef018a020c03f8090879f1acc35e85f08797095413943c78bfa0ff478a419fa172067c86d438b8c6622ea19ec6b31ed50b56040807f06da092a111c08100fe20aa0f2c2550c2609b20f1c22b1781054e01184a503221eb20a8c0a10316009c9728cb8821f009c0c7822281cb10ac2ba829080ef08ac155405b8b021c4201cc0e500ee0cb402d8039071e043c2588a7c821f00e408186f5071e039403b832d0006016c184832302a2260c0e186c31a4e04340878d33029a343430783b302a607948218f832002036c81d82690a4a3b642c8875f03c5079637a81c3008e1b0c36283bf078a24a40128f9c82a73ec47d68fa500924d5c7d383f702ce3b1a0a8c38f0282312c3198c4e80ef0394184805b0072040c37a86c30d8a01dc1c78d3b1aaa34bc0f2810d1a9a27bc0e184b11a2e0ecc0a08151008e054c81b8853078a00947ce915b077d054e37a81c3008e1b0c1c78d2f1aaa345c1d986c508fa120c6928d6512521a5c7ce8269004200943bf83c51ead05463618d2f1aaa345c1d98fa5077e24a43208b2680ef054c072830900b600e403b82d50006054408186f50d8605046fc8e3b0fe6362c0e183b3008e059c1e583f7062a0e147c1865d1f090c5636190010cba400a16acf9f070a3dc20a9c0e5063e0df402d803902061b0c3628c83228e225c0f2810d19222774632807708fa31bc49486411619039602d803900061b1407281531805079637a85210b5d054e362838f177e079403b81510a4230545e9848318621a4c0a0815302ce0f2c27083f71f09054e1c285971ffa1c2c8094151a01e0e147c840e580b600e400180e50d8a0e3c5d88327171e01dc0f28cb717f61b0c5f4885f0dea2f1c30783b302a60e147c88f831efe14942d5855f0e3a20a40a88f8482a71b0c3628be917f62f1c1d9860f071e2ec41938b8f00ee079465b885f0dea403c7fe90010a4a16ac2af871d1052400c0a8cc0507ee15f41b8919d0795039601c838f00b61b140728bb7064e05045ca40e58072016c0a0838f0d8a45dc19386c501c901de7c68385201501ce778884920dd016e01c800300b601cc0a88f910dea1b0c362838f11f2054c26e85ab21bd01ce02d80390006040c36186c5071e01dc0a98073065a24bc08688bf1ea2)) (q (ReplayFast.packedGroup 6 0x306c32386631342308a03cc079177630b41938b970662453a120cc2d048202bc60988e119bd09065e780af1826090c5f78c1b048201e45dd81d9139630b4923915d0766183c0e789290142040c83b82af0f92119410f843110421a642e4424380f22eec0578c1303b2272c0ad80af182601e45dd81db121607644e591bd17fe2f3c0578c13185e159c60d824100f22eec616860f070220a2120c079177602bc60981d91396076c4858c2d09fa14245828bfe83d719ec78041738ace3af20adc6ed0ec501e67808079183505460bb8b6080f3134c0578c13185a01e45ff8151185e159c3e04151985a01e45ff86cd02a2338467d8b97184616cc903881903d62a3c9a78ba682a3470c2af80af182630b403c8bff0d9a166c3f7815b26c21baa03cd295238630b419c85a3172e1b3c36e80af18260a5c03c8691057e17f42af8fb280f330b419c85a3172e1b3c36e80af182605444e5886510ce191c33186c71846032c2d98601240e206440f88210f2610d426185d70baa166c121824108ce157c96982bd174e0d3498482eb02e601e419b45a3815e304c6168ce11ef2157c331859b18461fbc0ad9206867302bc6098c2d02a230bc19c863f17c21f042b28c0b093e153414f8291170e1e3a0f5c4910fad05460578c1303d6157c0a88bff160e159c2b08c2f181633ec6708c23172e306c2d986d90a9e3a8c8aa8c2d17de2e9c24882eb1dd6481a0a8c1eb0abe02bc609886709a6168c61785651816127c918854f053e109c60d924515f23a8c5f7863f17c2028465c842d02a20abc00b804b009e2f3c165829512520ecc16481e70a5a1bea2d1c1eb0abe219c36e907f1c4e3bea0f5c1eb09a7134c5e741eb90ce168c5ff81eb185a1f0661780af18261b243f48697069a1f02405cb9d0dd507ae36e907f07120e3c0f592708b472c1c1c4834d185a1b343f48367172e0ca42d147e9815e304c61788290bfa244a3ebcbef092a3a8c6054751841a0b2a34fc5830ea1168e987890a89a702bc609851318590ce62af8c2f0d9202bc60987d70fd2168c5dd8fd7015e304c2d18bbb0fae30bc2668afb0e0220bc2a08833098627c48d389cb15e202bc2d18bbb0fae13342c48c2f15f61c0441984c310162e9c4178541105a1e4c0b883390d3e134a578c0af0b12153c86349f1891e134a405c0af1826469c4e5854f10ce0be4578880b012e06340e784a5094e27c47cd834895f72eec617834d07020d447e58ba715e21fbc0ad8c2d128e375c61191d5179d2bc6057859b1825168e05787d71826168c3f4c4fb179d1f5e0578c13185a48245ff87e91216168c5dd832702822e5a2d1c7d70b4602bc6098913185d1fa63eb85a30fd230bc0578c13185a145c489d1c30b361fac89e92388fd32eec1988c2c8faf168c6168bcf0bfa02bc6098c2f0a261e0691789ac8b47306c31c8c2a8b432bec375457b8a461fa2107c553230907b67e892b8815f3c048b88c2d015e07b443383af041e242a1d7c535053707cc47b420f985a15ec48940af83da14d493a84f10af644ec2bd8bbb03da083c5f09275015e2ffc29087d6841f272c61785a10af62eec0f6820f174e0d4414d8bef075e302c0bb934717fe147442384972676463c2d443af9e8204ec65a87d68537168c1078bcf075e302c98b8bff0f1e0a6a2d1c5a3185d0ebe5e783af0af62eec6178ba706a23c7c3e28e0a8b43154c8b8457ba6c2168461781ed0af649cc93a8be08b4307b46708b97065222cc485457b89e207b437c8cdf103214fc3e2857b139649cc5f080af0a6a2ffc0e781f50a3a242c5f78107237e068c6058171053515ee0f681ef0af5083e378820f23be2fba107c1ed170e30bc0f6936119be20643e2820f17c2154c2269143075a0a4478f8c0a841f48948cd8f1f17fe1e0460540af985e07b42a980af17de1684107844d075a466c2d1c4651042410434b45a1939630bc0578bef03da14d45d386970d2617f4323905723ba041c1a8890b03ea2eea057c0af0d864502057c9cb0de21bbc0578ba702ee302a2bdd1710a6b154c2d541ed8d2630b42af86470a6a07b4278857b185e4d844d6457b8a6a07b42788c2d0abe15dc2bd866318162ffc611849526c22c7229ac647185a157c2a885550aa615242d085a317de272c5f08c0b09262c9c5ff84f726c22bc440c87c50fb6466c212913321de14d2593d3610af630bc616855f165107b63238c2d0abe1a5c2fe8b2717fe15ec0f68c2f17de2ca695a89ac964f219c2d786970bfa191c616855f164e2fbc27b89ad185e1c0c363866b16512c9e34b85fd0c8e30b42af8b07135a30bc3818b2683db219c2a885af0d8615ec2bc8497108e4cec13f8693168e199c0f6918e968f4bfc9a286f6960f2c1c6164b278d2e17f42a88c2d10ce15dc2bd86630d8e19ac6058bff1846125459385af165324b40fb90c4964f30b42af84f1163b2bc49658bce961b16cc30185d4960f14045e74af199be30bc2bd8f7d17fd24be497911c95cf2ae489b820894a304340d14981877e0f14024916e928f3ef48c08a508ca72e643298c51065a3292329c31f06463592325c64b1d52194c757464b8c96193c75247d393021f4a324cead1d6a19247594945928a14049074945928a14142888d76928b251427b89468ff7155c13f4281897e1fea03cc07905010c2e174830a9583) (q (ReplayFast.packedGroup 6 0xe241a68cc513fa05dc98487950a8616d46d84cc58dda17e21cacda7072a326c99149279982182c662410b82164d646538d050216249c31c8bd113ab0c8c3038c62924f343436286391b26181c631820f0d9e124c86e86eb10321f142b1ca8f0b823c7a29bd14b13a9042e6828ca71b1e33046d48da70c62042c1cac9270c0e3172085c49308721bb436286070bf2083c62e89f91b2e1b3c0bb8509098a1bac08588190f8a1f6c78f92cd0a6e158c1ca4d159a2a35fa68ec6331af9345631c8d7a966b18e46874a97952e200459a4d0f9b4e18c46d24d059a0a18e468a86391b6a0c9c63186390c822cdc1968bd110022a62686c63919893416688908b18ba369c6d49323065a2f344008a94994f329c6b78cb78c6635c2654c6331b65150e17586cf0a85329e31f8c9f8c6a369264dc22b04f209d48bf838e99231bb43b44c83865a2f32638c32d00f10ea62a583a898df344c03c832d1b6531962bb85a6968f147c421497782263152325c64b168d151696986a30a8a063c4bb487f8a52335c43f44a7894e0642628c3bb0ff5313609492f0988b310c4aa832518c9310e19383311229310656a832f149d0e0e2db8382985f0cbc03c4c2d8aee0afa1dbc5510ed10e4e1c983b69857154c3b44c23a2ca0e3a60dc3f121d1305e35f8f60904b152c4124c1381420aba607c12d25fa4c425b8c04d26391f365b886431bb115be2b790a90f9a447a141c5671f6503ee093916b110e0a0c28f80fa98170b441c443cf8d7a1acc35c86bf0bee394c1e74bf98c3e17da141c855024e09e444386bf0506013c96d82b10aae0bdc359916b17f1301e5aa850116612fe65fc8894980b09940e24c019b4a18dc5994bff8592246a5fcc38f071207c40a584ef17ef1ccc349456f9dde15bc8524bf58ab20a123c1c6c724e21e0a5f8c02322d61c643a646838d061a348844bef84260aaa5f0cbe1163a183c305832318c52f865f089ec97c70c8c60e4be18c222f341918c5c979f01fc0644b7397ee2dcc6034bc1a66a3eac7a98ad28ad339842b28e7a87df0fbc2b444178aba1bda131d11922460fac894419f833e2c42037c2630082082c037807102be105a5dfce790caa38e25dec177268d2eee1118376976f44e413e4a7d8c623a6252fca5f14fa0c9c55d4bad8dde1b045d4c4a7094a009a5d3ca6515aa0c9c54143a7874e27a25cec4f70a122ad25ccc0f1028d2e5e25d84a8943f01a40f980e6927b287c49e832f1779287e1968a1e972744dc1354b919cf238e42b38e9e971f0cbc60e437f845609e20cfc381069a0dfc0cf8fea86230c4411e831c810302047c9405787ee015a5bdc389071e07c43304b73982e15ac5fc4b639a0a39f21b1c3630411096e2868509166101be03780bf04b5243619188fe91930424464810d12192d8689586852205192e26682011b3e13fc4aa46498c9619225a3c20112f2362c28a8e30965b1acc35e85f296531144797844c94a3184c34847c78dbe15dc15e479786e219ba3abc3e10bf5197e27d84950ac2197a2cac6d10aca1c02285c1d70a161d5a246c7950f2e1f1c231848d237e29442ca92cc8ef700d43bd927e962714248df45dfa59a177c8d349cf86a2273a517c013266128367e68a2e90a715944e7484b9626212a386c70d10a628340828bf4964f008c00c8138942f05dc24992932611273e0bb8a16933f013c32e496d844a08b401340cd819a2dea440c4971101041e4b689cf020e04145f9496d92da232c086890e927f24fc4cf4b1d9fde2e42583c63917c52a96550863915490aee9b4863305752c168cf8bde92a32534319895095f70cb46914a378c7218c451b4af98ae649d23c7c78f1bc9287664b8633193d26666a986331abd261e4c389910c6626624c3c6390c62263a4aec21305511f2e4ad863912b9076e62087ca83ab076c6a58a1d03aa261a263c4b7098e0c2a50fc3311219208e6a9902518390cae1958353943e208a1a7c353069d2bc66888bcd065a36a251bcd51232601e24f8cc1d1cb63a72195cd5513260cac60f491b8d661aac35c86bf123527b672d8c1c9397161451b40fb81f6052a10cc6bd0d661ae435f821904260b2c2f949b183220a4a4d0c3550f6d24be8148e6c92571ae43b349139b2218cc6c7490b9a0e39ca476c115024a009a1a5c13d0695122e27a848a91cb1b4c937456f87ea15ba243c6c3090d054e216815288f315248e541bb88f206ea3ebc6bb0fad1ab62a986ac91c3155c59640e9929203a2072c54901c919de384867687d3057c1f448d18dc242ea463c4711f4121a637c8e448ff3152c3fc4867836a26c2432c6dd20fd20be24b933a810f007c04347e98d8a21a23ebc4a5245106ae17981aa8f83156480a46a1802a1a823d5c54d22011bfe36292f88df71bbc49546d98d92239234cc94523e5180646892528bab0bec83645a38392114229cc0e30f55134e37f8b62835b038c0d644678096473a1fdc131026a01340d343398aa616ba19bc04b0475090e024839b08920f0a0d9c0f3036614e2120c24111da0fec1f983ed213509061208243080e0ffc8504243a21a103484c4241925e443a0edc24103ae076c4f64241918e24ea057c127101d01e6616917d185a02bc609807917fe13f41218c2f0ace0902121cc2d015e304c03c8bff09fa1b3437581eb18562f3c40f84350d26) (ReplayFast.packedGroup 6 0xe523f9c4a117011c2e0fb838e8d230bcc8c8822f0b9a204c07981328b6b44e4628450b8592142c631832317a24c7c54c450b8c7231741648323179a2a541798743072913961aa90fb0aca05dc50742c9835e0a6e6548da8835f2e2402d829b09ca0c8c46a81af17aa2e845e68bcb138e0d544298bc91d46134431f8bc30d2e15342fe85b4835f235427283230d9e06bc14d8b8900b6296c47d850b0e161a443f9838906f60b2403b864116551a464d483550d222a4c4298a910c7e3b44546469187120dec16882c900ee1a442fe8cdf102e44f43208951166243ec59749a9953a0e241bd82c900ee190459d470b8d9e28043858a1b13520d541c4838f039e227c1bd89f5059229e2285ccc914de142c65f8389071e0d340e7889f06f615941648cbd14f301dc4a848fb835e016c54a838906f60b2403b8c0091ab06bc272805b065229e4191832911aa22cc47d48d587122bb445988d495db1b141bd82c9253201dc8a0859694f322cc4a64a5b80b603ec2a1c389071e47b40fd41af997606bc1938542835f06bc65d49d78a46275a4f9c6ef0a921da24a8c6410b2e3b4457647578a3a22022b1c4930ac51c2e91d89f285370a6c98784e506522542272cc610c66317214dccbb09ca1d5c14d832714f2078c385429b89ca1d5c52d81e305352a3e050855b037d1d8692082ae8c5f1d84050862e8b6b0d543648cdf105220642af8793252e05c414f848f151e16d451ac32300f1183602d8dab0c1a36da11cc0470471016e02d86ed0ece30d402d86ed0ece2e6a502c63318e127ee295884293f319ac72c498b86ce0e1a154c7b10551235652d832911a925ce33a82d292d33da49484931892e2e02490cda91f8e365a44cc12722d5139662284e51a2d21964b280268fff46dc13d823104521afc47091348eaf1d5c4c5462f8ab2210c158849d0c5d1e5636e858514691d862ac884305620a1424e849b0e5a1d823c7c2bb12991e0e2b08fb28ec32dc41e14757924230fc1918baa8c031ffc35745df87921fe22aec6bb12d1151635d86bf0ead105e4988274820315642bd81210a4607a42d4810103790d06432878285770cbc5e6410b8aee151202dc05b269e042a02dcd0500b6150c68841af8c66318202dc05b035e1d846d441af80b61d84641405b8f1e1e5402d88eb0282315c19382ba80b7016c37686c502161bdc2a687951baa06bc6548b890f2a016c08586c51baa1bb437b854d035e105c1a087c50c664c9c6c843418fda206419392070682157c8d38d990a6f198c34944178dda1b1437b854d1baa0c9c0f68536835f36a46cb89f91b1e348c2af85df02e24ae46fe405b8f1e1e545c4810b035e2c7402d8d0d11d506be3ca878f1712042c0d7841700b7016c2cb434199f6478c62f405b85e61b1436e86ed0ed215742c0849f00b633ec15e913f140a077c1a080770c361a5a20bc10b0d8a1bb46d48d230b02105a0d7c9fb0f2a1e3c2cb810b05e622645c4810b10ca088c36e8af501920254157822b0dda1da4296860106da4ae40d7897293f71e5408580971b52310c54a478f996e1d8465b8d0f196e32a43ca8d8302160bcc65386ed0d8a1bdc2a68cb70f1e1fbc31989fb1b3607648d98d9093f71bb42fc89fa996f329c3ca810b0dda2bc436285f90dee153465b47b38dbe0db48f187b32699349e31f8942883b1b1420e4d23a3c637f2686d32d0215310e0f18801188532ee70b8da8996f360c6d48d111b0a365c4fc8af11b1e076417991b30f1e1fba54bc6330c7236c23c7c49109ee4c822a1c6331a25042e682810b194e153465d878f0216329c65b8a970a8634346548d831a1e16fc319860718c1343e3198d889a1b042c5c48ca7196e153437687691b5236945e6832f0c6e253468e8b329977329c6378cc2996f042c6538cb71da21d8265bc10b194e3b445784c9f98e2344a2cbc6410b2d30d631f8cb69737327c6b747738ee60a722dfc6cd09220bac5cd85bf0b8630d25cdc6cd09221bac40c87c5151e17048cd4b89966a343c3198db09603047c4944a978a9a15dc67092750a6a07d443f49138d8a0bc41f0450b9976331a14dc6411601042e6618d05194e042c54b829b18de150c28589128537228414d8d8311d624564328f690f05142e48a89ff02ee142c5e9810d237e1f0c3c8838912ab0d34951450b8dda1b1468e914112aa142c6cf4915973624545c44b9b9a1a0a6c58e4b899be6347431989510a16366a48ac6ed0aa61da430388b317120cbc191891497132e6c5c44d0d93f234346cb850b129a34764508d15871e07c447b4d0d9b52124c37685530d261da46d28663179a3be46d182e920ce46fa54bca971a0b34746bd4a97952e330e2998c00963b3fec6cb4a978f2a150c6538b1d152e1d82637c6ed22961a8c6098cb9041a2cde14a82cb05920b4a54bcb1d052e18cc6d98d13064e2a5c6304b1d9b1e36a46888d971906142437685f913f205dc28585df129a15846c2832713fb050462e49279652249c05149d58dda30aa493c01922e914ce32085328f2b329c2a986ed0ed21e543b0c63318dd0a6e633855309e216bc3b0829b0d311e5665385530dda1da4578460b990634422a1ccc10c66330a1cac3950c72190459b4395a646369a085cd151a0a329c085935b178217f449383950c16364c2a189d51639150e249860718c6)))) (q (q (ReplayFast.packedGroup 6 0x2eae0618bba91f7088c47d4ba1824e4bf43f84b9b84862bfc13c496585ea090c4b292e88e1f43e438790f492770c9c194893a96c34ba45cd406b80d60e3a341c68316c10876127821c973b04842ac81bc8aff34cc2128d2a85cf15fc1734b9ba26a008462a4b8f80460c624bbc97710252e268988a8695bb08bc56e421d851208725bbc10d08492dce63a84f718f92dc636686cf18f92d8e8df84251c5127a671189e8966b1b3c3658c9292df026c4b7426f97de09ba20cc017044a10621e7c6ab079d097e12f82729137488c44d4acb8d962b2a53aca7516592a760238a9c96630bdc0a24b2fa5d2313413d4a6d94da2a2a4e9c3290662274a596cb2d161218cc5854b2d8c6e1f563208c9486f30de417981cd0faa08222facb250be923368c8827b12f62332347cf750d1d2b8e03b822b1e2d2b2e36686cf18fd2a5e54b82aa958b25d44214a43908e252c30649318d8624c21e3c3c71dce426420090a0919f290c1918329119d2b0e974824304f5290e7f98a4294eb0c8c92449b18a9226c24d7cae3159629d44d784e51585184607885fd26c20e545e0860f0c22325c5968ac5192e326c5f14b2da6c22dba58ec5010a1a37c249bc327065224da589c6b90e912bd61c48f690f2a49c2576c0b504e92b46362822b263e01dc10c9190959f0c8c9194ac5864e354a48ecc4b066224724b3c5190a1a259a55fca730be527e619488de925b23fc36f85510a4624b247fc37113f122065ce8880886f10dc47f4aa991da1fc24cec55108ee267247fc8ff06622eba481c9031a6213dc6944aa78c6a01e254ed11b01452a660ec859e952f482c1564a938ace469a07ad1ab01e924e649c832f177104062a886c31a020402548c6f118552a3659986431add128e17888e92356128a541c6410c662dda53cd33d16512426196890894df0cb45fe4a5b8702166a50dc025003208da4cbcc29065e265a505c91321ad28065688637147927a65b18e50939f2b142378974929f148c0fa894e938f46846cd498b904a4c6c56249758932152c4d880f3052525c63198a3e922725c41978b7291a3310446f489b98e63802440caa709fa2aa240dc2890555021e00c8086848704bc12142b18cca199c064427f8aae1fe4158827f077623b23fcc557093644e447683bd05091f5e2dd86bb0b7223b415847a38a9a3c3c148809317511d5617c846d058108e6155823905591cee226873b08a11c666c284f71af51836417860c8df74ce41584689905e1474306c3c31101182e0b285aa8c0b0b8c1c7428789320a1a2fad24b1aa103c69b080f0890f338423b8f7881e303c43078a9685774a848ab40f181e214ea0c5c1f30cc103c615d818b10aa17f45e0825511a205044c880f1171d0aee29d8611031621542fe81411782253412a88d101e20aea0c5c53b090e17d40c586071d3d062e2438e390316264428286e310aa17f45e08255065e307417880f10c161c6472f45f5890e062c30289908487046c013418b831618340fa898b090e18340c581f524fa33bc2fe93370dc638e41218a211d3e2f046d382550a0204f42fa86891cbe05dc30586fb11351a262a487d7136117d60e48fe70be91836243818b0c1a1bb436d8bc110461b8c12a813d10aa17f44af891314e631e2306c4871aa61b8c71c824314423a7c5e08da704aa14043068e5f0ad6182c4e782f919dd18362438bc104aa354c42a85fd0dde1f5c30686888e3b152463247198dde1f5c4f446fb8c8e2cb2306c13d0d8a257c4e6460b8ad6125418e834d0f45090e121853a8c0b0cc46a9424384862f021edcb8f1321090e0c588af07b6090c81c8c1c8abb0cc454143db97820f6c457818a87b7090c305418b938e062c1ed8adb10022dba1edc60507b6062c5698243a3a221542fe916b17e21d3412a89750e31062e3028ad30a76181460e83db0c1a181c74f86c903160cbc4c8418b983a4a2c67782e90c0e3a7c12a86e30bfa079c0a08da71c721bec7068559024215740de81c305624c440248243137a21542fe818b0ff229cc38e8c788df71244245883306b623942d8881a8c1b40e4302c3db10aa183436282f123a2181456788df0a2e2804541860722d62b5c858810314161b245558755156e1bec55f856514362c4a3aac5670eaa286e3e28d669403474419888de8c0b0f6c30691d10c0a21548b58bf110021d3438c8a010bfa09544bac8d1028d183630686110f1d1c5e4ba832f17f5183630881410c1a19546c242878d861bbc14387168c1718443054a19a05a2fea507d22b1391280631e8b6c93eb1d7463c46e9a19630821edc3db090f184459a40f1a2d603c44d443db90aa17f45e0853b0dc609541ed8d53065a0cc460e89910d8a0bc44af8141063a04f453992a118f21d7462443db978214ec12a86e310aa17f41e5860707b626441978c1d05e21d344b1916b063a17440788f4723ca29cc243814687b72f0429d86e910aa019c0a083db027a29ca1edcb911d3e2f0429d82550dc6369c2fe85f318f2312432383db07322efc2c6840102ce445a344c32d183919f62b3889e8cab1a2433e865492bf08bc4af49c79b2e184473c49a995fe1d32316c2f122d618b48c849519a9e0cb460c48fb90260bcc8c88227045e4c7c36286f101ee23ec5c08a0b0236044c34848fb81ee286246ac4d10a170c8c62b43958a16) (ReplayFast.packedGroup 6 0xf823cdc5290d320602380cc2b11291b3e31f8990886718c42194683a1220fac849456f84e62ae41c443c7878e15ba333cac1071116fe07483888aff0134027827882fb3b6c77b417b82fe05ec1f5817c8a2b12fc1dd893a8a07140c28a84fb12f1140e4c485031c6114868ec807104f113de341912f220e1a1c89444ad895a13da217c42f0f8513e623e8de889ef38bc745856b126512b6712893512651116063837a886718cc5694413a32209ec025916086df0dfc98f822b12561d121accccd0ac233421a7c36d0f8d070e09081c2867f486c93a430f99e6330466e926919d50b9636586cd1a690a0e366857e815f12b41a7830f015e029c4648a67067e2cb2057c34f165a0d3c2568c8f1192313c05389db03b20a0c18780af18ee142443b861114ce0dfc137931f0e86048c64e82e525d21b2c67a8a7102a6205c1ac8493190d02be6478611015e199c2ab8c810d9a3ecc2b38c9119450a0e256834f09f1029e1a780a70506232418784451659029e256834f1192104c141830f06de029a209c4ad069e31b41418011194623243088c810a4231dc27b8cdf10321f1498b8c6085070d3c256828324b50dbe0f18a6685070d3c2568c8f05060dbc6368c61095a0d3c46491bd18ee14243088c95061e0ecc6628ca319be20643fb87c50c824564585869d1826087c2e4436f869e12b41b7430f895a0c3a141c4ad069e32043668611191e13f437588190f8a2084630828318ee4c5c2458c6d194633141874283895a0d3c6408c61191e2324090841318da0a0c3ea8b0a850713f4366861102b624a465181cf0505104e366861109fa1bac41084c3103e10cc23e8de31396157c2b38c871946209467d83ad08263272290d1bd12390b3e16782d2895b1c04256834f11921b3c2df8b2d088a148450e46cf8e021e6c1a786110d9e18cc63e8ba718ea2dcc13786eb1926292440c4667815e3162256c34f165a0d3c2568633191912b6464834f0b7e1c043cd8633189621c45d3866706fe078c98f87431032040c09189d9187214fc25692e902a632123cdc701069e23244b28b2c8e0318cc16346cf8d9a297c1378aca8ccf0d3c3088ba70cce09bc67a8c928ccf4a3463a45bf869e158a2bdc63f1715158e319863518d50d3e19385f5064e0d3c2bd85630cce20544644563864e0d3c2bd879b0d9e23243088d511a96223465987ff1a5a14242df86eb1a6e206440b8793227a158c6a1854d093e32446b18355252e05c440687008ac71f142b147ff911e049c3ff488d869e15ec98f8a848f370c9c3cd4815867e2a123f0c6391abd1e6e1a791a48ccf0c9c1a788c90af6078c542457b861e0d3e19385f511920d3c481857b0f361f847fb85218a420ce4633833f24ea07cc2bc869701921a4c333861a8fc323241a789030af61e6c05786cf119218448448a890dd618cc40c888d174e1f141bf931f0206048c8df8b6102a63502057c557015d1e6e0f18936823f14842a9833915f249d40f989272435029e29081e90aaa047c5bc879b037a246c4de8815008e029c05f90e30fc1246e290857312f9240e193918c869f0c9c1a7444583d22c0219fcbcb08890b2e35982cb067e0b4a38cc7190a1a14045f44719978e13dc5e24609963a1c622bfc5b70c110d3e319857b12d634ac699857f12060d3a222c6c506fe4c7c11587432282048c157891b01490d3e27b86cf0c221bac40c879313d61b144f98d41231a2a44107834f088a32ba4b5c57b0afe2e84464457f8d9e15ec4b58611126e17d463d86eb10321f141bf81030c6615fa4b5c57b119217d44b2c12706fe24de3198ba6903700944b6881a9207232448181e90aaa15ec08f92f68af718cc56741c383d215540e1809b125215ec2918ce517e924762aa81e902424bda481c6cf1192184448e890312d61bac40c87c512ca24da4b5c8c90f3e2a0408f837f0be924de319893724952596081811f06462ebc4588bb0923b31ec84286110d9e1bac40c881f08661f6c4648121123a2384319888d159e24ee4b2827a923b0c8c4648121123a24ec1d68825181e2ecc0ed8ba3176124ee30886331a662b3c5d38d1f04de104c6a74937959e0dfc5d3491d8c66344235ac6b514ae456a48dc0bf12360aaa464c8c91f1e2324319891c919324dc49d4109919204244b549378c6624da595c4831b992c8e74783cd1b49292624885b725ce0b943a18b2c93cf44e41448e668dbb0aac15791372481179e36e85e692cb1afc4b2497785e625da10cc6ab0431272e27e8b22873b0e745cb46dd8dba272a4e6c05b1b550cfe19f8bfe91c3126c47044b989722922304c60913cd23a636289cc8fd30bc447441c796ca1fa2059c02f0165036e06d81c680ab103c02a410fa5c6043a568c0d72649096e12d8b3887071b5c1c14a1d943a266631c86311929096e595825b0a262d22096c12d1e1925766a58d2d116234da137cbbf04de2004568895d133218e43188ea695a31d0c1bf931f04560aac1098bff04d605a41c3499993320c9c50e495d8c262b42137cbbf04560734137492b808a00fc4ae826a84df2efc137892b04560dfc6098745013e0aba495cbbf04de24ac3a1426f84de184c44a49cf92ea0c6409d89ce84df2efc115826f17a302d41574bcb8d721d0a5e4c66d25212efe1508b6e8b0b16144b44bbb8b724cca5dcc15f04d5)) (q (ReplayFast.packedGroup 6 0x1e9c44b918b01750bde5a586431b75094e057878a82af0c941178227008e055c01f8145112e0bdc129809102a6006c89a4325a3220bd401f82790246044c0238157028a225c17b809104a50bde0a2921083ff37442404157808e0dd401f8127236e09ec11382f7028a225c0ab8b9b11c248420abc1ff1095051602380ae8157190445f40658c7618e46ed403f815600fc03281570e8a08ac055803f00ca055c3a286a10289055e055803f008e02d436281570182438c1d2888282f70bcc3a1830c815702ac1798813039a08bc023817b026603cc43d417b8156055c2a88d48815721540bd836f008e487413d86b902ae1b148a0827901560dd466b87f3015e225c588832511950b263e5863b0d9d05ee0bd81570e861ae41db417b82ae05ec90e8c1704f505ee0ab855102f64c0428a921682f712fc0ab851d02ae1b14164817b242d055e42a815716621d0a0abc37b0d220dec21985ad1e8e011c05788eb08220dd40fe83d7212e055c87043d7987a0f5c4d544338a5a0dee2d6812f02360dec227822715fe44e4219444f86f604bc8c886bf25d210ce6289216882323d431b899a86f724ac113822f06f62b0a205c9931f8e2612202cae704e50f660c9887a864b274c4ee832513dd0f5e1928d688123054c2a68091004d0f3e0d28386876319c416b43a9a18e0a7a186c30d0c7a18ec31c8b40861b1f3431f8641168906de6838983121615847274047836e011c38588b3007f1744036803f04f106de186930f036d0c3679e8046836f011c48e838e808f011c457888d061a011c85891d1025a011c18686c522d606dc1c7412d8a5a04b21bdc02302890c36023838f03ce1fca166c4830b3908de9a48d7881fb0ec41d98b3c808f011c07e82cd100208dc1c783890d2e25241b2861b176a1ec2166c2cd008f011c44680fd11661b148a086e505e2104c28e8757073e183207ec0471166240a023c0fd008e1bbc446837b061a0b34450838f07121a5c4a480e306ca186c1e781fb01920f7c8fd42cd8d720b3413d437b808e0dec11b43a58de61bbc003934510190dee07e80470d7209ec40082cc81fb011c35c827b01fa0cf60ae838e861b1ae413d919104560b3694d85be846f187c20840fd808e1bb4378854280fb007c1e2807c808f011c4b1916b01fa0e3c3b3916280fb01f4041844e8163184c1e5404781fa02c4023893b071e0e2411b886d059a1a5c23a8692859b038c2274253a4aa094a11bc88d01fa011c1c48ed110aa0f3c05883dd059a1ddc67d8279102609ec9748231046d094e7598ca12102205211bc8710c6e2322023c0b10a8e03f44468855046e21b41298279102609ec1d4844f008e4ba41ec8153123e1dd404c837a84a70cf430e830d009619741298936861b0cf430e8855039a46441d482c904a7308c202423781fa2154058888d07ba08dc13c881304f61afc17b83a925d22bfc023861f05920f741ef844f080a136c0c883d0846f2234058854707ae094c025865d061a012c1eb86c50c3e08dc11483a5080a24da11bc61f046e084449b84d90809094e44683dd04a50f5e36283d700960c3411385cf0bb617ac13943d78f5209d21bdd29106f5094e0e6919107524ba4091861f081502c607e888d04a63b441c78389079e02c42bf85ac879f3d9c349437b886621c2129c253068310cc56f425390aa094c19ec33d0d66464219ec2f50c95094e446854701fa094c76882cd067a09ec8c8804b0ffe25940108a1308ce19945bd433d911a1b8435e82f7028a0e3c05881f10afe09e41a087ff250e17ea166c38911f6184c6568273059a0dea129c88d0dc2094c4a6833d04f6012c4b2821104162fe219ec3cf04a7223447d8585044e08bc4b2827b0d7a0bdc0a28af512d60cf412983d692d7223457a88fb0dc23014983838892cb1b1418680f71702044c90e4585911a23ec370827923221afc17b80b1028a13bc2c2826b070e094c1bd494d879e46422a3cecd01fb03f444a43a58d8a14b426c83a52269101e1e384070a8d102e20582c8923f1acc13c477781620e3a277c16109dd1ace113864b8c2a15ba1e7c61f079d15fe058827b0d7e1acc79544678dc229cc2fd43a98afe4b6a07ec88d01fa050407e83a9071e0e240f8888d10aa0d048a8837a87530e3c058881281fb03f429689030c9645aa07ec389071e07ec05e9183111a1b14481874d22d6258c17886e50c0e0d7c3bb91630286125c07e8467074a0ea49864903871e1fce05885ad8b5a0512208cbc1016d04b609688eb0301102e2968404880f12fc48f43b9877216ba202c40712061044202840b213505f662d8edb1e0e05f22e7c5cf0fe6009a21fc40307ee43f221dc43b087e4342203c903129a101c1ff90a8929b427c206911492771a5c2f68692926f0e5454d491d85c62472481c903126e100420190ac926f429c2049128890336d46ba84811b3d0f0e3b383c2926b26e47c5417ba2821d6c0e4817a926715fc041839b158524ae8c882790d72192e3628ec08a07192c1008502924f185413a491da2fe09e248dc6130ccd240e88c9113081e4272026c04d078923269478870911f349c4a6488d911a45ac6b9488d834a0e3a438c9af14cd20565188e1919fe285c736480d88aa22123ffd1eb07110066011801902651d163a282788fab02fc0fd47c785e2104a1f0c75d22f6) (q (ReplayFast.packedGroup 6 0x255a030c03f0422136413e86df05e21bb46748497042e018412e82d28423136413e86df05e21bb43628481080e12fc18e841319d2084464884bd0b7a1d7499590c8880f120426c827d0dbe0bc4376803f0d8a139c25f82290c2e104c67485bd0eba1d9c8ec840700b5139e24084d904fa1b7c17886ed097e012c2098497094513665cc8480897f1d3413e44a3807e1b1438d44838236051a1a2c3450559018601f86c500c24ac2240d16b04f911fe28f881084fb011c13e4453807e2332227c1130246009a13ec0af007e09f221fcd251ac2106c6a2443da2f21daa051c0a30c763732219c43d0b31022e856808b218510a61b4866e88230c9c52e440b93f229921fcc03f0c3d0ee631f8aa286f302bc0d84359a32e383a167c2cf06b10dd631c8d0286b32b4c31d8aa08623325c31d8c6a85eb18e45c442f3807e2e9a167c63f15490b2e34f896884fb2b5413dc63315c109be32086431b850986130851709fa236a130cab50a0a237211ec881159a2aec2798aae845f02bc9334227825e24c210cc16104f50116022838506f1011684a843f0d0500fe01f82f30e8601120d8cfff1f5101de5d4842d0f5a06c45cf403f80ee00fc400804480ef01dc022c0451209083e3198e18836711fc59540f781ee377c4d841ab8c7e37b20cfc4df1d4101de3a182f5059601da0c2c6df108a287c064417b8c7e34920a2ce431c2a13cc74041338c063a02096c26115720b3a094cb8f0321047e43385ae81e7061411e82d2808b01140238801015d03161ac8cce814739e431f8dce808b09bc362814505e201143788223039a204c2e68227045e03cc01380a30dca36b448880c5126a485c2a6844c818b0bc40e688130b9a03cc8e881ab012e0ee49648ce2814705141788045039a089c40985cd01e6088c117802725561b1490b8a91268224d42a6842d175229e41484045828a0bc45b78047242e05ec02280a3003a007c06285bd057633a2051d16b023604bc857855721621b94178804713520eec22a874d01462a7413292f3063901165b7814501e2485c0bd8045025a0d0c3198a46808b1b941788047008a47448b58cc523221ebc0948b6b0d2601b48ed80b704ca0c72022c553023e0112096c14502f6485c07882f1026647448c8852d0bf204b4134907a826705ec90b8145033e011436286f3094501168b58219028611540228132833f05140a0817b96de485c0a2820f2162155c023817b18ce275c13e8b6b03f2067c09783750622457a0cfc557028a42c45b7827d16d62ca463389d7008e06cc3498449133a4bfc33c8a1108da1a3c0cf85f484fb155c648417ba42e0514107827d0a5642bc0bd801b028d05ee2ab90b122d604bc0bd830f049a089c135430f825e16d4121427d828a2264107d217028a083c2788d830aa60ce44a281e903e6257c051827c841f2dbc90b814505e2011c1078529061e154c34b89d526ea2dac0fc916b022e4644132864c841f2dbc90b81450d8a47444af830f0aa6083c1888b6b04f90c465b580a2861f051407880470a4a330c2fa926307f2206440f88170f8a10d489e87cf080a0c4436c840b0c6e0c3c5b38b75149a2d5a205ce9b1c6e39dc5268cec8623330c202814505e21b1437686df06221f74205863716ae2db414183cd0c4a43da205ce8f1c6e1b2c591849109a910163198641209e2d621fcc6eb19ea1b3471f86331c690fbe950800682fb05f402d43a591760e921f6c6df06e248f21ecc5b30bad0f5e31f8641167d0f261e48ac487a347dc74c43b7a3ee46521d2cddd0c862dd21d1c9210a32102a1bfc49718a2090c77143799e123bcc2018c1a86eb12fc10c431388ee163a13ed15f0e522ca2131c6431405094e33c86928367114c0d9422b8e5245ba10cc019009907e60fc85ae83670c4c13e417ba31601b40bd845101824cf41dd84bb02760f420bdd18b08a903de93092571315029e3ae917b267d00fe023817b007e029c11580f682f700fc0bd91910d8a2c4a0bdc03f02f60bcc3a1809682f705ec0d9874300ee086457141b3808e094c01f417b8366011c01f817b04a7029c07b41e38c663a920bdc61302f506ce01f889516de08ac609406580ca0c9474e417b8456078c36e40f7a6aa094a05dc24104d2098a01fc0bb02f62a4405d82f30de21b14111803f12ee03dc3ae83a306ea05ec011931f008e0f640d9854d09ce0a421a1d36726c64da207bc17b01ee154c6a480ba81ef0dd40bd80bb044600fc4bb931f008e03dc0d9c02305e60f642a684a505220d0c2c640f7808e00fc56e80bb044625dc0bd81b31026009407b837500460bcc1ec854d09d60a421bac17b0176088c01f897700460bcc023842d07b106ce1118813004a03dc17986f10d8a13bc43d81b30ded0dbe27a8e0e84c7098c1fc836f222a0fcc888417b817600fc409815f02f50d0e063837884c70dd4131417b86fe02ec111803f12ee0094179817b068610121bfc0bb044600fc4bb82f302f60d0c8e28813039a4c7c37886c504d20dfc3ae84ed0dcd0bde17b863f0c822cf21bfc37b077e0584120437b8b2e2a321a1d31f008e0d0c1bc437587de444c1fa910e86df0ffc1f6911e82f705ec05d43258c7218fc6f440bb81760dfc01f822b00ee084c5dc4157807a2e4a05dc157008e0dd401f8add0d8a485c633914116c21bbc00380af0852) (ReplayFast.packedGroup 6 0x31a428081411b81090601f84ec818b184426880c50a2218fc4b082ef04f2374c07e82af1d460e3c34b82411b96073c433861308fe2d343c18dc68a230e94062c89519be20643c984d101fa09e431f921705560abc7518277007a14441c4838f1ed2090434b826b069a219c20c847f0c2620a43928ab923d20312288c2af055609e410c4509865e2562268c0fd007e09e46a3803f19be208431f84c317ba3a8c5ed91c310a103f607e889488af00fc25f40fd815603f48f48457242d03f605580fd26c21344284850b864631ac3218b0881fb02ac9b084d101fa09e46c1814104f2142a22bc2ab07123da420c930281fb14448f481e526c2134431f8b4d0dd6206429f87930f8a03f415582af07120e3c13b8085069a073c39289df08ae332a07ec6410c7e0dec17b89b701fa15c2288c0ab007e05f4284c2af0d2e3da428444d184f200fc2688505182230845ef8bcd19be11f441084c31e360e3a284c419007a246a282c03f09d318cc03c42c9865e0b22055c50504f20cbc27480aa8a0b00fc13c850509d20572282c279007e13b4274c2af04320aaa25fc4a309d109e6459827888a70ecc22943d587aa485213cc2790a0a1d3425f84ff89fe0572282c2ab055e0e3c1c481f7014b0d7c05280172605105e8b9841704d5098e13189c089ff0cbc05544f38a3a290a276c6410c7e2bba275c63909833a1c52742cf8c72088a154ca27055109e613c84c1059d139e1578419007a199a260c8b3007e2314260863f09cd13a660e863b17bd139e47e8323122d138e194832f0a222e3226cc90d12311306194832f0af509e626082af0d2e0e3c459803d10ce07dc13c80a5119e005c48d44c180c222cc260417d8c8218fc79b817c898300fc46284b9807e12fa24dc03f0a41007600e881a843b16ec10e445b893631421d7cc67075d046608c84b885ff03044ce40bd817a1e8a10ec2ff0439015e22d8056891b043424641738da605ca25fc0ab0c7e19048cc44bd83e20e1a254d213057d128e31f8b0685df18fc31c8dea84330e3c1c4918301c6289a07bc499043203dc17740a792b6280c0538dc282bb2bdc3218bde80c305740304481970e454c148407f80fe020c14e40ab918202ac33944538a1a4c62227c6ef106e1264629443d81821e342a2441d80f20cb491a807887070e0c03c4407921224e20c3cc7b065a061a1fcc6df05f20db472c924312e50f868dd8078878f38b44e343a782820a321cfd02b00f10e767018a93140d0b9636686cb14de0b921b8c5a706270c4c349425984b213f42898d8c84b309646d0416f9eb205ba177c21910490b4e9b6858c84a71f548c18252851b211c4178143026109f61af930284df0974135421384264c0c18e425d82c60e1a12cc5011c65095e66f8cf5132d090e46c85110a122372120c2af0a720e3a111ca690646294a10cc94b139d085e2898c60842325845f340ff81fe0ea20f6c4770b4d073662c8323030f2da428992ec819b061c06641b99a160cb438c4189803200fc87f8a8a82fb18fc3208b0282bb18fc3208a3a8247152414f40a789fe4a0a04bcdbf01122d3a030ca3d0c862a82020c26f16ad006636286ed04fa0bc400c80a70082018411192b9255e062404b8953051229cc2e7836d23a21d52061c11705e21b141148c4d12220e9c17740a784fa1b7c178803f00c20db49578b0f0639018600c8cc5097e09f400c86df0902485c1148c9103722cdc1564041883a006613e86df0dda00fc00c804104460db495c81cd102607b49578f87031e082c0918061161d010600c827d0282010429b827d05e2006436f86ed007e1b140ae916b024e044c09191910452029c0b0815f01863b440be40c3803209f436f82f1007e057c0b086ed0d8a030c1ce839f087905f63ac80c282bb00fc500812f8c8225c2061c61b02f901c636685a0808309f400c82f10d8a01040388bbb16de22843164071808209f400c86ed097e01c45b7916b045208c408988a100c101c625f804104fa006436f82f10dda1b14038916b045208c408983f901860964037829507c205740be827d003245ac093812f0a49057636288b7124504be3768700818709f48b58113046208a436f82f10dda1b1418e9303116e29cc4fa844e80e312fc00c827d0dbe1bb424081270246128c25484bf007e286a030cba911d1010613e8019028209f400c86df05e21bb401f86c50082185c25f820b00de479c06180c7027a244499f821902f9010613e80190dbe0bc4376803f0d8a04f4240812302c2057c30b8adb097e010411480a702fa2284488404184fa1b7c178815d02c2048c093831d06e2053418b86ed007e0c0c50d828d094612a438e823d0e1e441c1c290f08033006413e84d925723f442c091e28033010413e82f109b2006427382130902104c12b86c505e22eec45b82428083136413e82f1003200fc25f804119f63244038805b090213a420984dd09820902020c27d05e2104c26c8019097e010411486c504fa0bc45dd8481114e090a020c4bf09b209f400c86df0dda00fc0208cfb0cc6018435d84a312f6012c02787e909ba2042020c4bf007e13644bd80410fd209f2020c27d0dbe0bc4376803f19d2125c251812f0082013c40885e700b6187c1e340618dfe138c872401989b209f4178803f0422018425f820b23ce030c22984810032))))) (q (q (q (ReplayFast.packedGroup 6 0x2ec15082c8817701841348265044a05bc03e860701e218548f4838f07120d341b284ad01761c2c14a8a9681770efc294869900c200fc8c183e70d2602ec323888f23ba0cbc6a344ad87120e3c0308225007e0a5c75184ad0e1612ba256c67b040214ac169918312260f9c3d8912121e64414855912721820ad41fb802b1d9105be03e86071166134427182a1251604f4273816f04aa22cc79e826a82df360c01f80f1044a08b41348d3f012205bc3198639039e27942568fb31d05139e03e84d109c6095409e88b30542155c4208607251611fc273826f069a18cc31c8a0d19fa39ac48088531d05139e303896d11c218cc31c8a0d079e3a0c7588cfd1cd60d3442943c78c660f1a271c8b30c0e00fc07886150db20e241c7834d0d26191c0d28d8323ba1bac40c87c50c6601e47258e1b09b32ddc51941a5834a1d9a26bc26517dd069635b8165034a1c8a268c07d00c2089425cd1e907123da4257d303152d01f601f807d083b18cc20e44a3a35a416a246c6db0f2e110606482ff8132287a07ec03f01f901f617f86130881004e009807c86ef2dac35683771f0e1ccc240d27502ca14d21bbc55326ea0c7435c876e85ff00fc17f80f106ee18cc64f44578f620aba1cfc45700f10dde17281b90dd620643e2863300f20e7c196904f1a5903f6078863f01f90bfe01f82ff0c260f8210ec52308b6155c12a86e3027a1b0c3eb896d090212341bb86f105f208743fc86c0891b031c168905289030954956894105f62aa223fc6ef0d8612640a985d511da2192220c03f07c30f841968f0087c318cc3f042ff8c2a0f842208c670d26148c93a892d06720bfc2c781a519691106220850488bb093409e80908883110422e4051813e04941de805088bb00fc0c382e501e21bac40b863308af1f3c196818705ca344c6b19019073e35642b383cd09ad112e09e896c888342bc1f0c03f0c6618fc1f04411807e0b22202c639127903962a98fdb01ca03221dcc7c50c720ee42d983070b8e0c2425b43078f8a1e1c3fb85c911860c1c25792e687af387c6fb8e0507ab159c3db89250b350ee67208a2916ee384a1cac36d1f0d0b2616484a286f718fc22043718042051a19fc6390c7e2bec251430d808e05f217ac45b253d0b3e981838882fb0e3c00881e70c6605f2165c58326290aa62ad8f27037e044439642798efe2df208ec5830cda33da04ec11d0139085e202924e835f0ad422e40118c22004405740a594da00fc3e94011808e0bd4008934f035d004600881af215e0292008c011042e18cc6438c8f18ee30ec03c89db02ee0e242468954842f06bc13c80a50a9a18cc50e8877230a1a8c16541af835e18cc6514011835e18cc00841af815e011c0d7863300f20c8c50e8c8f042e0cc20d7c04705ea06bc27880a504f207d419c42798c664a720d7c04705ea011c0d780a504f2233c0fa8523067109e61868a1c835f06bc02382f4835f0aa401f82cf11aa00fc16781af064622cc1ea41af814a1be413c82cf143a154c01f84e309e2319c19f833924ea0dc495980e30af21364225850d035d0b3e167833187120d3418dd22f23b90c3601f86930c8e4774319834d00f232ac968427984f2029476882a905eb0c8c27442a98c66299a13cc2790df2029415482cf943a0c8c28242a9807e153468086ab0d261a5c30989d108ee120213cc2cf04f20aa401f82f4859f011c154c2a904f20b3a154c279007e0aa4177c3231e010aa650e8279815e029437c8ed110aa09e44678389071e11140f886610d2509e637c83890542111497f869282fb4b4403c40118022328a055c9251f650296052803f0c7e011c05540a589d20c8c31f863318d90186052817d00c200fc550406180c202940be8b048483415c555417d82fa0294030824082fb05f41968aa6848300fc3a68ba682fb018405281578c6a3542052c0a502ad057653d833111ad055e50280610c7e18cc69040fd81fa0cb468c8d1b08a6342207ecbd71786114c5ec40a58e9a0184052863f0157104453d40a580c200fc31f81da80c302ac07e8279014a018207ec0ab01fa011c26040a585560abc1c78389043207c405240fd8156031631983b881570314303815d018a055c05580fd04f210a401f817d07123da41c781cf055219b43ca861119ee2dc42af8fb3043505f6062817d02af0314303815682bb03f4062803f04f2016c289821a82af02ac0ab80fd007e05720ebc32318710576285815c82af3da427340fd818a03f4656889481fb031407e86070556055c15740fd818a03f40beccad061903f618680fd0972031401f805b0c7e05f41b38ce123460e1c2af874b112103f613c83d6818b0314078803f17c24d84062c0c501fa27146ee40fd81fa031413c81d71b9a225475182411b9215943c042418a2635ba0ebc895063609e4062803f0482075a131caf7065e23c2120c3a30482144c27e8bcd1b0a0c8c4fe4241874630446cb83230a0232340a08e2a83af09e406280fd19be190c131882116ce130c599859f1bc6075c2af85650ace23c45af8b570a3e177a062c241018a0bbc28b851309fa18fc4a18395028235aa177c37b04f2031422b863f05dd115e1bd82790c7e14221bdc4570483090418dc2af007a0aac1c4869704d6184c18d4241818a0904289837a848318fc12080c504f21424177c3231ada) (ReplayFast.packedGroup 6 0x46e0368d8301e2149434b83bf223218e41da406d822e050408d8557108209fc0a1806d04ea0aac0b6838706be0a520a1c0f10d2e181c36c811704fe13c437588190fee18e441084c3102e44f42ab821f045a18cc08f85b30b920eb45db816b070e0d347238eb10f6e3a0a08fceab1cfe0f54720411b8d2e225208bc24d044a09b207ec01f0d2e0f8205dc1e9125204442aa80a1037e110c1fc872c80a308b402840878a46116c2a985a70afa11041f6806d045a0bf2036c25104d901460338050803f02ec02380bb05e2006407e8087023601b400f80831756319c00386890f5e104a036c06d010e03f405d811b0e9a08a4118916b023e1f1c08b86b50395047e3a6822922d614743ab855123be0dfc08f89331292001a08dc0bb0d8a03f4043849b023642c43cd8748823703f405d87c701fa02ec241916a82273ebc06440bb81fa01b446980870c3602ec450838f071207dc1b2815881fb0504043814313e645ac0938103003201b407880efa36a03bc36480c38c661cac06140ef82f21cac36686331c95030e0bf8aac810f05d402380870dca044c0ba82f1232245ac03680ef01fa23ac296849b0c7e1f1c0c0815d0ab6217406140ef80320bc4858811b0c36126c077822719d22eac2ee85fe81df07f4077863303a9021e0ba8047022601b40ba88a1010e149c79482f1232245ac07e86e30f8e126c0c080c30395077608b86b4839718fc0ae408782ea0bc48c8916b009608a456190b102261b14036826101fa021c295849b0301044e0a088a102ea45ac089812723a20bc48c882290096040c00c86c500da03c407e86e314e6011c5d681bb83761b243668abc837722043758633103220843e284c302f205fc4ae839d1be905fe8df8425156505e65b18ab082eb02ec03680f10286234c1c48367069a239c0ba817904860c6a0bcc34d06ce03c424b8ea30c361a4c32385e1250e1f8c8ee417591ce234c1c4834d04c20c6a0a1c06d0176228430d8143071e0e241b281f102b32ed406441438c66251a07ec06d0c3503ae1c781f1152d02ee036861e80fb18e4471832f14a501b60788317007e01b403e80bb0cf6184c450814101fa0df4303870b115e47a41c483a7026a0d341b280c90af21a4c323847509ae050c3b0896d044a09a4250930319b62a5c27891dd0e1a002e07591411e6a3aec796800b1e6103f601f80f1080e16cc36580fd0aa61a4c323815900760abc60981f9016a13c413586eb047e4c4a0acc03f080e1b2c2d992fb01e2087c0ac84370a1a0ecc1ae86ea82b308b4112803f051a14743b187c107dd02ee03e806d007e03c430a85cb04aa02ec30388b30e1622bc1c4838f069a0d940ac85530ec208b41348175026a2284064857907be169c0a1846709e2191c8ee870d01d61bdc79a8ebb1e5a3cfc02b8f3a82eb463c423415987120d94457870b1166181c01f84f3082e0efc09a920b02b2020c41a843b0c72224a0acc22d04aa03241ef814314e625b42338fe7075502ee036803f0282101203ec06d00fa02ec0a0815902ea0aac1578c13043105d61c4869302820e3c3098607044a08b40a186b523064bfa0acc0bb00da01f40a081590c0e03c44758389069a00fc0bf415980da05040ac806105561d84960876282b301f405d806d02820e241c7861323d219ec3038297062e0894132826904a64c0c3b1817902b205d49138765068e0b720bfc6930c8e477431f821082633da49878119883212e205dc07d0c0e01b401f861504aa4a2c0a080bb0592004c3b08225045a050c4b684a107ba47c423392870d6a054a05dc06d00fa050430a82550c0e02ec112822d02fe155c420813119720bd4270814308ce29cc35788c7023104c62ab88410c2a02ec116803f028625b409888e082ff01b40a08410817709543b0407d80da050401f841c80db01f403688af007e02ec20e406d80fa01b4050817f055e32e411281b9a3d20b3a0dad28b2606033a0bfc0bb040201f4036817f0a56060401f80f125f61d8c21b83b3036a184c172840718261bac2d9821f06b906d601f840480db01f403688af037101b605d807d007e06e430381b505920e3c4b78e2705a6073c0368613007e0efc295820101e2095c41084c3028e008c0e883e5122642ac89091170b360fc411b41b5837202ec295807d23d20e3c1c4862f0ec606d44a441b9817603f601f837a817701f405d855b014203f45a981e7055e22841af8929013a06fc112813d035f1cb403b802681fb02ec03e80fd007e06e406681e91252044404e8c13044a1ad20c3c48d0c29033607e817f014210e40a682970a4a06048a58f1d019a3ba20bfc269182505be3d98c6e81fb070c09081bb11c2112c60940bb80fa4c3c01f80bb0c260cfa05dc0fd00fa04040ad803f0c6603c40c384a3073e205a03ec03f00fa05bc05d81af0542261c1978f00819f09543719251028d01ee12a876104d20dc494582a10b960c5c36184ad11060e2491082d700f6033c0bf817902b24c0c33b80df03ba1d9432281cb030512b62ab82550ec214ac4208371045a44e45cc8722835f181c01f80f10c2a47a41c4834d0d26191c5648195026a1a6429491dd0e1a3d0c7a291410dee0b4c2a68a0a832b1a4c450837d052e3a8c3b38195129201ec96784d7016a1ccc92c80cf02fe060c0bc8159039606ba05dc16f007e)) (q (ReplayFast.packedGroup 6 0x37e46c08bf31c0e16cc31f82e9079a159c32f8dbf1bfe054c16983e52241020e0f3809c80fb1ec415640238282007401f80071b06008c03e83b300b6345c5e98d9f1b1636e436985c30b8e170409d407d803a001c1074023803a027c6c18007041e02dc011805b0dbe001c0418149079a1b5c8cd91af0f92157c21a807d057d020e00381e28047001c00e809f041e360c05b803f0266047c60a8d9f004638c404184911eba0f343e884d4823f001c00e820f1b06047c68b8d8b1b72466c3e187c5227a1fb408c411f800e007404f820f1b0602dc099803f0c663924061c6030b6612447ae919b023e1f2423280c3186504ce6c18e811aba36bc7218ead0916466c41987c50fda04ca05bc613079604f40338069056202da0a1c55b014203342d1912282770c1c3f6882d023104ce721814502323ab2093c96d04d9049624889e0823f141c36883cd0ace46ba08cc56714b61eda061c4310b920c141ad404b8a0e12442b391c0803f1b7c1ca401d803a154429192b3003a148c00f8101125a030c13f8339002e09340258225024209ac0b487f081df040401f83e8803f0074084811f003e061c043401f80a2148c13f8141049a08940e1803f043a1854138812107d21fc200ec00701de0074092809f2346007c1c78ea31ed205a40a081b70b12060c3b38118803f468c00f81412422155c0488365079d03f62a580fc8237095495689410d72058408d87fa824b001c00e83b70aae203c0d2838e81232dac06490751651007e01f825503ca184c0a0813d04e6019c11d8a73004a312200ec0c3215e01dc00f80c30282155c08a812501de1b0c01f8007003a3404093401d812200741dd87aa812300fc0488225049a0fa4135412f83fe3a2427c8db4803f007c85780c2813f001c0d8401f80ee030c2ab88e1025e3c8422a849d013e25b4013801d003d04be06185570d863404097401d803a009a097c00701860504077803f025e049e319807920323acc6d98a311c923584736812719fd04be470807701de210c1de845d0896059c135412783b213ec24a817713490486112824d13ce007a08fc0070649046e09286c3077612ec1a54109800e3b7a07ec499075103be03b80c3018b04842ac86c30142070447786f68187001c6734077800e4d52011c1331b3d007e1268e6710062502003c007003e18cc3208856803f007c02380072492001c01186410c660cbc479405d8a560fea011c01f008e007c4598007025e001c320802304b605040118641003e001c07880c300ba01dc66f40c3a3462dba02ecb5116b6114c59d40238c82001c0a080231642301a011c0070282030c0a6801f01e2008c07e8aeb23d2337c40c87db0c82031402e8b5d16aa2c542b5870480bb1b2402e80ab815620a2011c6c30a9634040788007003e050406180ef15d6337c40c87f70c8218cc01181092491008e24c854b0d860ea40c8813b002a008c41283ad0b9216c42d9844f15050426078814d018a12642a5830901e2337c40c87930a7e0ea40b881a3039e0e1c1a692a3163503164df89b3107e26ec41e80c481fb121c2c38ce081df1b7c1b3828700c201b4137824d04fd031666f88210986205c89e86c90f6e159c47283571f661664235924c81874c3c00f40b78dc609543098abe81071fdc3e284b3096e1a7476b401f803e001c3198641007e28fa03ec647161901de40c87c5042e14ca038c0f10ace01c2025c5570d86148c22d833924ea07cc594846f0576450200fc007164a006e19692488027309403c40078026006c003807d0e9a08a48b5804b05e20774209400781e2004c8b581410036001c0818019007e27cc077401b800e004c362801f01e22e8424d80b72282004c0038ba1008e03f2003c013008e0314009874d22d6012c00c86c500ee006c0418bab000e042437b85571cdd01de00980c503121b243a6822922d6012c178803f0d8a007c078811b21622cbc084855b00ee1b942fc8d01016e084c1a2407782063ca403b80c28237004c06282f1003e0424209843903fa1d34114916b00960bc436280f109562b0c18783bb0c6607547ca90e7093614ac84784cd0dca00c43ae8d9521d643b41f88b190f420e4a084c0c5002603f601f81ca818b004c023801322d6049c8e88103003200fc078814100fa3b440dd407d802600fc0624013803e1a5c009807d01fa0e3c00f801302120f2c1718efe8213046c07e88af002603c400f811f026a0e2408b870b0c0e1a5c13e8671152e0b5c2a986f71e9218e4084411f87121b0c44180b7016a252208dc013003e1a5c03e811b055e004c00f8aec8237004c00f869700fa047c07e8225023606e465c411f803e03f434b801300fa046c1c78389044a0d7c0fd930313c5046e009801f0d2e0b22009c0fd1166004a036c165070d004e009801f0d2e0d02009c0fd003e004c1e5825d069a1a5c30380f1028218e44f283c70dd618cc40b8e471d0642f475840138282007c07e806d0d2e181c0a6837d052e03c418b86d91b06149437591071032207c40b8821086a44f4261811b0c72004c1368c13047e047c1eb83d905720b6c3be853107720cca009c639003e03f408d806d0d2e004c08b860701e2087c116814303ce2d4c050892906be0aa4088807712d9050e36c8d830dd620842618817227a20643fb811f07ae16cc2e483b91e65) (q (ReplayFast.packedGroup 6 0x38d46d18567020d008e3188e9a8027001c1958895000e006c009860700461c2c1c48365019222bc1c78553012a0954808876100f609a409a87d90d3214a40c080fc812b154c30a809503da0b5c27b87670d310256294833b0762220a045cc11130a0cbc73d402387b63a72009c095000e140c195860701fe004c01180cf069a022c07891dd1052191c489854f0249022e73d8e3b025e05ca011c5030a56185429d80b722520f6c0d9878e8027001c00d832b0c0e03fc281852b012a066414b80a10ab632e4609820d004628b40da867105c6185429d811f0116004c3244095812a001c19540958c0e025400380ff00ca001c07883db05ce337c41084c3014618ec0534095812a006c14b8f29026a149c1be8007062e1f6406190cf0b96095486682b5049247bc3be82d90cb6032c7624095803612b43038007012a03c41ed82010f1e1c5c12b80ff103e10d40a84095803612b430380950c0e16240db8132808323fc0c2401b920a006c02088b3120a001c1a98607120a001c1a9800711a22414089800709fd044e0208149115e154c34b8613022505463648151065e0e0c60c4151931e49a44c64149920a001c1ed80070c7a098a082c0070209027e4a7809e82273ebc04840418082330a082c34d1bae067a020c041000e2012020c9050036181c020810480270cbc0094041920a010400d40ab9a820cb4604404180822dbc05581e50162050430240ab8082241428980f1000e0524055930f04ae03fc296838f0712205c41081cf069a44f426188510e4e47742af81130fbd02ae90b8149000e01040558b750c6e3a6a055d1e9120a144c07886c902a2127c3cc815307c647c42af80aa82a303c466f88210986205c89e8007028205420a4c041120a144c0a0800701fe03c412b88210986205c89e8ea302920e3c19781cf10a230220a8c149065e272454f8c08829325fc4c68851124a1652020c041020b001c5004041820a0a8408289050a2603c400386d90dd620840a8814900821ba4084848b1431010607885130dd62084003815505ee0e94245804082ab055400380f10dd620643e2926324921a3c5bb8b570c6e38da07fc0ff184105562a68e27229a0e241698291053e0d942158bce829303c428986d90dd6205c3e78007029205520a8cea302a1006e00d85f482a3241407885130db21bac40b87cf000e05440aac9510dd227a47d98829070234cc9548d4082a3241436c8513029303c400391e902364c3c489880b071d046e37588190fb6046c4f480aa823738f45128cf310e6398a082c105000e2b4c4828105029201c612a86e301e2144c4f286eb1042130c40b913d000e3a7c71c8b91183a1edc2458071254a0cbc1a68e0d091e12546ec89911bae494418e811b1cbe11fc17d86008293041448280f10a262794375881f086a001c74f8e911c7249a474b41478da64a244189268828b0434403815082274864436923082131f9c69541078a26337c41084c31052249416641058cf62dba07fc995065e3a82025c5070ace122c0258e6910661f442a0848508f623943db87c50fde1964458859b021a399205ac6bf01fd002e08081e901420274115915e800f002c003827a810b28c40868e1880ef199430d401f820a021200ec09901cd002e003838b003a00fc003801f028a181c08491e9115e002c08386c30aa201dc15083890d2e1bdc385813b09ae0b5c3b08475032a482a005c01f028a042445791e90cf60df400e803f062e01dc1c486970e16044c83a86930e66135c09d8761016a482c153875b24ea0a040054109803e0514457801d007e001c0848639127d04fe0bb92a28213001c00f810907120d7c1c781cf069a00fc0aa8375027e02160a3830b043e0abc155808504ee06a43a98724828f1e143c4879108c61c940d482772405051600f8007028a0e24482813b01420eda08fc8eb0a5a047a0a2c01f003a01dc1c4838f06ca460c3d8813a818723ac29680c282770ab4157820d04f904ce29d86150a56140c896412b8aea10ac3b9412584aa04ac37181250bf504ae35d846d0751049623981d1028d027e01f809e823f14ec30a912e81fb3d0c37b40c38a76185486c40b78c2a14ec2958503025e44a204fc8af0519025623680fc8047116c94f83bd02560a1200fc01d007e001c3198fa300f10076003838b004622cc011801d05f2027c9a5801f07da04f405b834f05f20db410491e30afa03241268185051e0b0404a8192816f0db472c86df0ce9027e0038023003a02dc04f82f9076e1a4c4e88477090102de150809e803b008c00e800700ee02dc04f80c30dbe016c47f8845030a23dc22081410f6201a434983bf159201140bd40c3813e4d840a08007003a02dc04f820f007e030c68b8bd3198e36e46d78d8b0ca20d4417485b309224b9c349882d1709030e003801d004602dc04f820f007e030c349864706ee08fc1d98633023e16cc092869b0bae1ff43fb87c50b92413c1828c02824b392427a8124823f35747218ead19f20d447ae8c37209d030e1d981ab0c7e21a46e28de117ca334c24884f50b664b7205bc0b7013d008e0a08007007e007404f8023261e47a48d182a1023e360c1c4834d0c663a140618bd31b1636e444e89fe81870e241a6813301863922099cc271c863ab444e8a2a81870ecc061411f9b0614947108e1519b2) (ReplayFast.packedGroup 6 0x1eb47338ba88177407c61840b783c63a4a05ac8ff090e2cdc079820d08ae0e32058c007174d02ae003840a80f700fc03d40a78aee154c35486a3053e30b415e82d101ca02647f282ac8037159c32a801a8147001c462409f800e0b1a04ec00713e1025653591b114a9022e0038a58810f001c8fa4083800e052a020c741083e1cfc93287130082172c30c407b800e08ba03bc007061a02ba038c00711f101b600380ae80a31aac1a4404b994218cc64c40458bc22b22020c3eb0911008e2d281910245007e52286928017008400a823a800f215400f8141001600fc00380470045007e005803f000e006400f916b02062b540788ab715ae090456a401f80160bc400f8887007e001c011cad50aba237a00fc0470017002c0038023000e002c00f838906ca0e3c34b88d103e2032403b8692804720e456a401f80160d0200dd2bf09fa19fc4e1400b800e002c00d801f115e010200fc00b000e010400f80f10046006c00580071166181c1c4809f01fe1e3c1a689670635006e0038045003603c4011800b000e181c0a08389069a03fc1d1831a8037007c005801b000e01040038389027602841e8401f803e001c022c00b0083050419540138026214200fc01b0016001c1c7838923d233c460f814114460d340e7801f1325008e00581410362001c1ed80070c6230bc4c74013a38e46fa005c0130046002c078800700960d4c0388af100a22c1403688bd0dbe23fc422892d008232b447b83bf0f620f9c034804502ad01b65828af10a020d4c66f8819102e1f1489e87cf262e042436185510a46040468083c901564b1c954864714a20252028c00b000e004c02580710036008c57885010d9a0d4c07882a105fe1a4c04a86470d8e0f3445e8cdf103e10d42ec823f06ed012e0098023001603c400388b30c0e0e2407f878f0e2e0d34280831a8047002c0788007009601c403686cd09fa1bac40c87c500a22c1403d88bd0106283c0ad8023262e2732041c007001601c436680f109fa1bac41084c30c6a273454c8d5080f71b3427e86eb1042130c2b38de315e1014600580070026012c03886cd01e201b427e86eb102e1f3c40c87c500360a5c21c8051117a1b7c656816f012a283c57890af00462ddc76a80790abe4c2c14140518d9a13f437588210986205c89e867b257e41842b387b70232191c23582c51386222c44480dd0d2a184c04a86fd01a9012e00580130036001c30382a1071e0e2436c81cf069a012c098808b0a0603fc33e87168097004c00d8389069a0e3c150800b0c0e1b6400380f10d26191c0258d830dd6477440c80ff1c7a308474a89cd1c221f14987828309b1012e3b38949259e02840d281fa8017004c00d804b000e36a4028832b1aaa002c36f88ff108a24b40208cad11ee0f9c22087b100d20efc022400b8026001c60f80510656006c0258da91c7622f474c807b0046020c67384910da6001c6d4800b05421a5c5118e930bfa0434934842f096901ee003807b002e0934112812104d603bc3f8407b8d86154429181011a0209fc51184df19e20f245de8e6080a3006c0258007183e22cc457838f071247a44c98a23039e0d3400f8cf08097339c00380131c76006c73d8051009622f46568e930dae307c0b78af114463a641e685b7215e008c08688b10d2e1a4c3e485fd0c8e49aa025c013000e006c73d8e3b00a2355419586f90da6159c02582550c2602c4082813d15e23a6403384fb23ee29cc44f8c7903b207248ad8a228097004c0038c1f003639ec71d805106563a4c6d480071cf6159c028814d115222ac27d804b1c1e339c0038d551cf6031451191a70fd644f49448e9880a3001c30382a1071e0e247508f5d039e0d342b38da909f6227a011c1091c1d004e44a80130036008c028807b091a02ea03dc0510026006c01181e91252044408185530142168c04e8007116601c40e188bd00f61b8c12a8a730bee17f40d890570211014600380130036008c459807100a2021c24688bd036203c4507810920ae04347804087800e2bc40388083104614ec04a86d70362283c0848491098a04340f540838c120dba03dc007117a208c04a864f00e22bc41e6853b0c2a154c3389125074240fc22640518026006c01188b300a2123410e40518036004c011852304fe089412680511166185404382710242057c3f84023800e006c009802300f6156c05085a315e201b403884fb019a020c29280a30dc609542fb813d0b72049a051c00700e201b457884fb0a76050c1e6809592a23a4a041c0c5003501ee2ad80a103ce2d4c04182af125206fc1af8225022206ba011c007004628dc4114071943238ea036cae91cf5008e009814d000e181c0118d8300e24a2c04a807b00da397c73c8e0d183a28840a28cee812b4a2c3718255027a0644377854d075202d43548941087a0d94064842b0e7501c60388e791c7238346d388a51146307474f804b1d2101c629d8d830a4a1854883868b2251008e00d80130c0e001c011928b027a11fc03d81b100da39e40388da680f7001c7508e7d04b238f407886cd023501b600389e9036203c40368e2b020e3612036c6c913d201b46cb84fd023501b636487070a024b6473b4023800e181c30a853b022e09fc0118b911c72369c74f8e91028e3a5a011c02314fa13c429d807b201a0d34036407b9cea)))) (q (q (ReplayFast.packedGroup 6 0x20dc036870301a2198c36384bd13f603d402e406d8d2603ca01dc0f300fe16042af934f00160064308803b00fa0c345b8889b04363ecc0e7932b071900ee90b80f300fe1534062934f0076217400c858100da002c43a86930d8e03441c681f1026a149c0718f428077228434986c70cd6278c3da803a81e7229c0728f6900fe160c94840c580324c3c07f4097897e0c8c188407f818a4d3c079807f19c20c341918563192901fe2a6918500fe025a062c0f319c20c349a7801910c603dc2a69185012f1aa43518097053e0af415f927113c603147f240f799c20c3400c91cc81e7338400c8a7481cb006407f40e3909218dc95340df8a263f0a069c6a70389027e04f80d281b7027c06d40d188ee1c242c640cf9d42288c73d84e519e1032e023808a8193001c1918a60818f13840e440c38032022a060c09307661fd204fc0070186030404f832d10b200fc42640c3813e0c9c060c0c1008e001c04f830d10de0c8c43040c18182216c01f884e8183027c003832310d5029601f804a813f22ac31988b881333cfc79a86871e99012e025832106520402025c099065e012a04cc14d01120402049c09f0132307a036c0a5012622cc03640a5814a001c0e640bd817a144c01140ab80b6144c05e40a5807e024c05580fb014902ae01f823c8127024c0558088817b335401140b5800e3262053c7a501be03448434001910a0002015c02b000e2a1c534832715c902960038a628133001c7ea408b819e022a04bc54d0595025600380a480f703cc6184071800e134a030c0071ab500c600389ec8057011c07e8ae4804700ac0118bcc805700fc54a4023800e31741918da88043001c3cf400d86aa4d1a005c443000e0084006800b001a008c010400b8032002c2bb8549185a1ac414891ff170e0dcc0638071170e0ebc0f481288047002c41d8669031601c2006c00b004215dc15e82df0d6219a433591ff001a2f3a010c379001720ec2bb800b08864b0c08181f701920b7c33581f50b22185403d4015805600c485f400b8886047406080c7012e15dc670810b0a9207d40f7812b0ee609e42d380190d62008c010801522ce002c03086670129025e2bb8ce1021615244578099012e11e4221801903ea03dc43f4097915e025c04cc10b0a92029c8c240978a9215dc0858097094e04a414840978aee15248ff829d095212948a184710631024e003830d00e1022607f807080a3025c0448a14804f02bc21f84d303b6106c818401f800e3282006c1f300e1001600286ef0a9a1da404c80a9021200342f486f70d561732006c099000a1bbc2a6876901521d9c846844c800b153405a80050dde1da45c3842d0bd20412002cc8b016a009c34b8005001a4abc00f400d813202d402886ef0a9a2ca40028693001a1c24048400d8a9a0a4473380bc800b1534228844d009202d404c805116521a4c34b81130bc6030c0c785cb0bda038c06583ad2316009c37787690cf61bdc04989a3000a1d9c09c4005800a41748058ff11f9e18a42b64005801a0c548038fe11f7e3cd47bd8ed308c20fdc0a78005040d00360068fbb1f923b2c14c83f71471003610282b5048e47bc3be82e10e9e3ddc7678fe91fda074c00640939f5a3b1c7cf8fa700ae3e62048c6f70d560822013c697013202d4028854d0c26009c80e8d0110ba1aac1b1820906c20242013c0b5021e009c0578110804f184c04c80510dde153417c80e5022e0db436f91e105aa092c72c873b03c2063c3638451089a0eec0498027042a0c7208bc613013201442a6811396d62ca2072c2f90a9a1aa4148820901ca1a4a028c18d00a24d02088c0991209043e05a86ef0a9a1da45c3853d020b014437b40b5816a1534082904b0dde1bdc35582c126561bbc3b3854d0ed202d404c81050dee1aac7c5828b101210ac34b842d0d261aac7c58017032e184c1e28455250a0e3c04341058dde14f437b86c5170d02d62a686ef0dee02d478740bf8d8a021a05ac6a905da02642a68b29089a02fc04986c309620a3a04cc109016a0abc155809901021a4a05ac0b50a9a1bbc37b8109020a0a9c78741058d562284156820901322fda05ac1090a9a1bbc29e842b016a1bdc35582c10692289c04c8104816b0424216842b0a7a153401080150602043c1a48a2701320abc22a80150dde02d2084c1090a9a411c14841099da22e1a082c2ad055e11541448eb88097001c0254101829a01c40828100820f05340388101808e0402082c03f1edd040e0fb84290db6032203dc10300f62fac1908329182a00fc5664103800e01c4081830d015603fa081c0071932001c31c8697194903fe003830d118901ee03d851b01fe01ec003804b06423dba03dc0ff00f6001c00880a28203001c467809481ff011c038407b915e01c603d807081fb001c11140f3983a033606680f1800e194a077c071000e243c0be89068037006c0038998803718e418b801b05e60c5c1b5801b8c7203bc00d8ad701de0c5c31c8019098103be318803f1469006e077863901e200fc45987bd0c72006c57940f1808e0c5c27540ef8c7203bc055c03f015503be31c80a2816b0f0c846407d86ce121c36f88ff071a02d403e40e588ee1dc2069c62301b61de2046c0d30ebe023206ed2bd006d03567a58f490ded033e003817d09810336003817c818b304c3a88cb88187) (q (ReplayFast.packedGroup 6 0x9ac3618027002e3b6402c83bf0dea1b14846804f004a0e6c05484510d6a20ac75d8007056e00e200bc0271dca005c36186c507d6100476e8ef10c2a178477a8687000e02ac078809d261e0ecc0088e1c804f00ac014903701da0fc4834904d0dea1b1435480070156031c4da816520ba1134149838f004d00a600a802b1f9e132437a86c30d8a0efc02c802d209a0ff483786150b9600a4846804f004a0e6c05484510d6a0a9c4138ff11e7e22d4900808e805b1b0c00a800f07324234135402b802e0054361840307ee103c0158fd91f8a3f241df8735133e17b421c8f051f323f7415c86870ef500ae1fb840d0806005c36186c50052015430a85cb00563bf481d800701561784822868701e2027498788b3071e00448b280bb1e7100ae37a86c30d8a0efc02c908d009e267c012839b0152114435a82a700962c9c7f48f3b116a48040564029801e00541354017802a1b0c8058ed31f7e132400b872f230e008c20183f7081e40048019017133e17b430a8f9f017227da00bc6c5006a036480086f50d8610341fb83bf201e400c39a84e10b45003e00a80490b9600dc015800f1da63f847df84c9116a461c39780171e9e187c80b40178d861b143b6805f00c63e7c014802d029a3dcc09b8f34801f00ac01b80490b960054362802f046a0a5c11c82030066132400b8fcf056a003c8f791870efa1cbc16c837d00823d3c30f906e802f132436282350472080c00b82971ee600ac2e586f50d861a3402880bf06fa01cc02f8063005a053409b8f2d01aa026402b85e11e7501ce3978737230e48b400782d905663eea028c61f00a901063888062806700cc01540378d8a0144119820d0f3a013c11a8297009200540158073014e01ec7728eb71db21a343438037088e3bc477a80410bc23b7203dc6f508aa1b0c03d8a09206d01ee2e5868d0d0e01ec8218fc5208a015c2f0903280f7172c06c872f0e621c7c39e8713006e3c8c79285e11e2501ce8058ed31e16400406e80d880a300bc30f8bc1202d00be015802f00673b94346861f1de100be00a802b005e3f3c346861f1fb100be024802b00a200bc2e58033230e1cbc43c8f4f00e6187c83780f301b21cd482140518b9600547638f991f5a015c34686871f4e3ed42f08fb68093185c56d901720de00ac343807d2105005636280150092185c56d8b0f00a23ed4155807e80a31b1410580e48093012400a89268093001c1058265002a1a8c35591a9025a2ae4573856f015e037c05e40158d861b1406880f501ee00540288ef11dca17942f182651dba3bd401182af1d8e0fac34380ab1db201ec078805900920c24987873880a3005414b80f701ea1b1402885e50bc6099401180fb011a41cc15c804b15a20df4071408d8d8a0fdc82c82b90d0e012c568837d01e101462648015052e03d4068906f00a2420c2f780fc80a31a9c35186c50c8e0ae434385f105ba04043be8fb520ca015401ac04b00c5005607b824f01ea034437a86c30d8a03fc01a85e50bde41bc84182b908be1a1c0808fb500aa45a47ce8337002a410c791845501aa02747648447011a033402841018d0e0ae436181010806410c1df873508721dec7914101805e1a1c15c82a51d9100d607f80f701ea034407e85e304ca008c07d803520b20fdc83940fb848a3eb201ac0230d861b1407d904d08d20fc40259037099e0efc39787310872132c39e80351e320f0482e8335072e108c3158ff081f71b1407d40ff81ee03d406886c51de23b942f182651dea3b1c07dc687013a03345c140738c3e01ca07bc0fb01ea03442f285ef20de03dc84140fb81a203ec2f180fd80e6008a07dc6a70d4641c207bc687005503d6068901720163b4c2f2900307ee008a068c0d11da6402c207802281a303dc06886850d1a41cc2f7904d07fa008a068c0f70d86008c06883fd081e413481b865d0bde0efc39a804f20e610e478c80f51f5903de3618ee50d1a008c06883f51db23b741df87350cba17bc21c8eb7009e3bd476380f585721dea079cfb50d8a0abc03f4075a00640847c280751e25039611c823481c71a0407840df8d4604b432440d18812100477240c594823ec2061c89b06b102f644b902e80431b1401040ab8d8a022602580890a35025e3628b4280fb41bc778807d004501fe0458a4080fb01cc38a8403208501b62b28493162d008e14d80770045016e036807d00b60ecc00c807900363a140428ff90c723abc025934f0a3633fc26382211a3a2dfa03ec01b1c3101b6003801900f2006c81a405d8a1a037a01dc555163e2fb200dc007015e002e062838f00ba3de418686ed00da1d9c00586090cae0d0a005c05d1ef20c3401d801b0016006404580ff00620e241b484f702da097a036c05d1ef20c3401d8019012d017600380190116302c00d838f0016006412f816301fd00ee00586968037002c0038c8900320bbc50e400b803203fc005801b0c26030a00dc007001617f445988a7061a2bd41c78f69017a2dc40e78bc919ee006c2af8fb31cf1002e2fe861501ca22cc003830d10aa002c48a80aa80170064005805b269e0c3459a8389069a00ec0eb80190016016c9a7830d166a0e241a6803b064632146498cf5102e1e4409f89d880772e5460489c91f822e9428982eb02ee1f94375400b80321bb4005807f0b020314079803b0d86) (ReplayFast.packedGroup 6 0x159c0028cf1005e35540038c99001a268406781711066079c5ce8a8f0986383c06184331bb5000e00a8e3b1cf6004c0028cf1005a3a840018a231d46383c44e8355016900560168005000e326401280cf001e00a401680071932009400280cf001e2b540158343093e33c475083550daa008c73d802f1aaa376c23e8ebd242201942af80148057127c266814d000a152c5a3862112ea069c37d81150792295c2248905044a0aba012c00519e200b47508c9906aa1b5473d801305d2000c8de800f1c1e01b487d882d0f261c943138e98802700dc60f4005800a00d401b802f1aaa22cc60f80251446003c0178d55005a3a8473d80311c1e04341c781cf0686004a012c02d004a0044015400599ce00140d8402d805a06c400c8089115a345201ac01b0a3500ae7508e7b006a1bc46ed802b001e1d8c70791c9004500de01f8ad4806b16442af85670ad2109c71d403386060222018d01d19cd00be1be802d816200fc0494003800621f2015c003268500a6001881c804f000c8a540258006311a010c0032281007600186f680370294083400b801602ba00bd1c30025005607583891ed2289c3df907503bd002e00b8015061a002c011801b00ba1d1c00e9361066100760238015061a00c4318925c80370c3400b801520120c3402380230a26006c3648ea3001e1594383809d071e4d84405401b80160c343a38014802f011c1868016802b0c3402380151e05005e45980a2802b008c02380cb002a002c1868c210c2201e41c482a1069a42dc60c40158a32144c07788b31f81003e4978007001e00541868c84802b005401f8007061a303200ac0c9008e292a008c0031ba9003e038800f007e2b1a007c047000e00fc53f400380460054001800f0d861a4c00d80170086197400892770a760b0a00dc0ab00460054278800f0dea0ffc010838f256645fc0138f3e802f000c34980ab0d8a40dc8229001002e1a1c45980f0802f02ac00a800f0d861b14013806119623ce200ac0030d26003c00b802300220054055816302ce0e3c010903a802f003c00e8003001e1a9c35186c520fa403c83c853b0d0a17c42f9801500de40ec7d885c501390046001800f0d46187c13380d28007191c37a86c30d8a001c0558023002e22cc04987f50006006c28680950c1e00444d681e90abe16aa001c0ab001e057c055800f02ce005c055800303d21bd40de86c50d8622cc3fa8025001e021c03480070d4a16a439989a701f202042b980910e59000e055800f02c6003c05580171166000c0b38339002d000e00780ab0d8a021c03386c30fea008c01083bf007a3c440148f8322ce45fc0014029a002003c05586c5010e019c361838510be27bc79c819d1fc63d7a012c6c30d8a174c01d8a2f038d005e00b800f003b059c05540178156003c36186c5002e4a0403040178d8a005c03b802b0125005e80780ab001e005c0348067000e00940158029003a025c1528fb0805702ac940800e8053003c055801700ce008c36186c50042024c81d8639077e0f1439a80f10142414459386971e86038401c83cd016d0096055800f002e01a403380230d4e1a8c36186c51e3a0094157923700de41e40148021012640ec301865d0bee02da014c0ab001e4c3c79e4025a01e001c00786c5003a3ec41518afd012e0c241c7917f1e850076011800f0d861b1491b80a920f20f1481d840120d1005e00786c30d8a29dc0cd808b055e4bd40624015801e1b0c9af400f801e008c00a8017003a005401183d3002d007634b86930bda03b200bc0150046003c34b86931dca0fcc1ff8edd0bda3b6200ac023002e3ba40128edd002a3b641f58ee4802b005c77480150d86016426e8082802f005400b801d004a1c8481d4025802a003c26d8697008a1a4a00ec0170046100c00a800f0d2e1a4c83484db0089005e011801d0052008c36183bf002d0076011801d004a00a620183f12099009600b8022803b007482886c3002a00a400786930d861bd442e8023002a16947c2802520920e6c1e0804d211a039c7898f3b01f61ccc0d08074804b00542d28f850b22413400786932006035c361843900a619ec20a845922da26043dd87b907222b6406d8421204214bc38484dd0625007636180590dea21740298023002a003c1fb906900561694349802d130241740128461003a3eb4017814d259100760128f8d20160054007867b0d8a45a400e809f0e66409a017cf8d201613240298015001e19ec267809f0e6e409c916873305a21d3c00e828f1fe100b67c6900b002a1b0c1cd83c1009a423478c80e71e7e3eb4399814f034202cc813402b8d86008c1fb9069002a00a626e8524800740ec79c84f50005008636186c50181005600a8021099a00a477480ab0072058475d4029815600842668015005241a40b080391e7d00a6011800f0d2e1a4c01084cd002a1a8c35483f7080600a42f684ef00723cea014d03b09c2005a010c015001e1a4c34b86f50d86011401480211dd100a601186f50d86143c010c5290c16149200bd033206e0fdc76c4015802a1bd427885a7001e1b0c772801700423cfa00bc6f509e2169c34986970d461b0c354802311d6360c07685ed09dd005637a84f10b4e1b0c00b8eed002a009c75d833d11d5009e3618021800613346c14017881a008a00ac5930041003e011800f002a))) (q (ReplayFast.packedGroup 3 0x3e5c70c40118022003600286f1002a003c0058eb300360084742800d003238647fc8016801b001400680790032021200dc00519cd00660028030802b00143778003003a15348ca4013800a2412006c005007e2b82005c0050006002c3768ce7001a008402d400d800a1d9c673400b800a006403c80070036328428d831f261e3582004ca3109ca007a002c00700150006987800517a20002002d30f000201bc450806b0712389c16b826900121982000c0070dde003c37686f1115e0e3c1c480e9088a026c05081ad0b160002001c003005e355400988b30065000e009830301122414001800f1cf600b475080151c76) (q (ReplayFast.packedGroup 2 0x1c0058001001a0c7c004803f00f1000e0028002801b00146b0400b800a3282004c00515c10006002800d19fe0054007800b1d6600447428009000a002c7598015002242047428023001e004c0008763004e4ca470c4011808e22cc044400d800a0054007800b1d6600344578e85210200446f380232392) (ReplayFast.packedGroup 0 0x431980028003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36620 : (runProg 6 (evenMask 217) (s36620,get4 s36620 0) p36620).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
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
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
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
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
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
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h46 h54 h64 h75 h79 h88 h94 h100 h104 h114 h117 h124 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u92 := (R u28 Z1394 28)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s36620 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3806,(R Z6502 u88 88),(R u1 Z5 1)⟩,⟨(R Z809 u79 79),(R Z5001 u100 100),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1830,Z5387,Z1830,Z1830⟩,⟨Z2668,(R Z5768 u114 114),Z2668,Z2668⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4393,Z6708,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1046,(R Z5120 u20 20),Z1046,Z1046⟩,⟨Z2044,(R Z5477 u117 117),Z2044,Z2044⟩,⟨(R u54 Z2882 54),(R Z5845 u124 124),(R u54 Z2882 54),(R u54 Z2882 54)⟩⟩,⟨⟨(R u65 Z431 65),Z4790,(R (R Z7713 u88 88) u104 104),(R u65 Z431 65)⟩,⟨(R u121 Z1280 121),(R Z5210 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2250,(R Z5583 u117 117),Z2250,Z2250⟩,⟨(R (R Z3234 u61 61) u64 64),Z6044,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z621,(R Z4879 u117 117),Z621,Z621⟩,⟨(R u28 Z1612 28),(R Z5309 u117 117),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2439,(R (R Z5670 u100 100) u124 124),Z2439,Z2439⟩,⟨Z3550,Z6316,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3863,Z6574,(R u65 Z31 65)⟩,⟨Z882,(R Z5044 u114 114),Z882,Z882⟩,⟨Z1893,(R Z5407 u114 114),Z1893,Z1893⟩,⟨(R u54 Z2720 54),(R Z5788 u124 124),(R u54 Z2720 54),(R u54 Z2720 54)⟩⟩,⟨⟨Z293,(R (R Z4680 u114 114) u117 117),(R Z6864 u104 104),Z293⟩,⟨(R u54 Z1083 54),(R (R Z5142 u20 20) u114 114),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u121 Z2123 121),(R (R Z5504 u117 117) u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5862 u114 114) u124 124),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z479,(R Z4811 u124 124),Z7827,Z479⟩,⟨(R u28 Z1397 28),Z5240,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2275,(R Z5604 u117 117),Z2275,Z2275⟩,⟨Z3326,Z6092,Z3326,Z3326⟩⟩,⟨⟨Z663,(R Z4903 u124 124),Z663,Z663⟩,⟨(R u65 Z1698 65),(R Z5328 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2481,(R Z5692 u100 100),Z2481,Z2481⟩,⟨Z3632,(R Z6360 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4060,Z6620,(R u65 Z64 65)⟩,⟨Z932,(R (R Z5071 u20 20) u124 124),Z932,Z932⟩,⟨Z1931,Z5432,Z1931,Z1931⟩,⟨(R u62 (R u54 Z2790 54) 62),Z5808,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u71 Z322 71),Z4736,Z7031,(R u71 Z322 71)⟩,⟨(R u7 Z1146 7),(R Z5167 u20 20),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2180,(R (R Z5526 u100 100) u114 114),Z2180,Z2180⟩,⟨(R u121 Z2964 121),Z5968,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u75 Z529 75),Z4837,(R u75 Z529 75),(R u75 Z529 75)⟩,⟨Z1487,(R Z5262 u114 114),Z1487,Z1487⟩,⟨Z2344,(R Z5626 u114 114),Z2344,Z2344⟩,⟨Z3380,(R Z6152 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R Z703 u94 94),(R Z4931 u114 114),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1760 u100 100),Z5351,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u54 Z2566 54),Z5718,(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3696,(R Z6408 u88 88),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4291 u114 114),Z6664,(R Z165 u20 20)⟩,⟨(R Z969 u67 67),(R Z5094 u20 20),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u7 Z1990 7),(R (R Z5450 u100 100) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2851,(R (R Z5826 u114 114) u124 124),Z2851,Z2851⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4764 u20 20) u117 117),Z7457,(R u71 Z361 71)⟩,⟨(R Z1207 u20 20),(R (R (R Z5188 u20 20) u117 117) u124 124),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u75 Z2224 75),Z5561,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R u121 Z3058 121),Z6006,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u75 Z576 75),Z4858,(R u75 Z576 75),(R u75 Z576 75)⟩,⟨Z1581,Z5287,Z1581,Z1581⟩,⟨Z2402,(R (R Z5648 u117 117) u124 124),Z2402,Z2402⟩,⟨Z3472,Z6264,Z3472,Z3472⟩⟩,⟨⟨Z783,Z4971,Z783,Z783⟩,⟨(R (R Z1813 u67 67) u100 100),(R Z5369 u117 117),(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨Z2645,(R Z5745 u124 124),Z2645,Z2645⟩,⟨Z3739,(R Z6450 u88 88),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3824,(R Z6512 u88 88),(R u1 Z13 1)⟩,⟨(R u1 Z823 1),Z5018,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1834,(R Z5391 u114 114),Z1834,Z1834⟩,⟨Z2674,(R Z5774 u114 114),Z2674,Z2674⟩⟩,⟨⟨Z267,(R Z4445 u114 114),Z6785,Z267⟩,⟨Z1054,(R (R Z5125 u20 20) u124 124),Z1054,Z1054⟩,⟨Z2053,(R Z5486 u124 124),Z2053,Z2053⟩,⟨(R u54 Z2890 54),(R Z5850 u124 124),(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨Z456,Z4794,(R Z7729 u88 88),Z456⟩,⟨(R u28 Z1302 28),(R Z5216 u114 114),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2254,(R Z5587 u100 100),Z2254,Z2254⟩,⟨Z3257,Z6056,Z3257,Z3257⟩⟩,⟨⟨Z631,(R Z4887 u124 124),Z631,Z631⟩,⟨(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R Z5315 u100 100),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128)⟩,⟨(R Z2450 u79 79),(R (R Z5676 u100 100) u117 117),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3569,Z6326,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z35,Z3880,(R Z6584 u104 104),Z35⟩,⟨Z895,Z5048,Z895,Z895⟩,⟨Z1898,Z5411,Z1898,Z1898⟩,⟨(R u54 Z2729 54),Z5795,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨Z297,(R (R Z4685 u114 114) u124 124),(R Z6876 u104 104),Z297⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z5150 u20 20),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2131,Z5512,Z2131,Z2131⟩,⟨(R u121 Z2952 121),(R Z5866 u124 124),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z483,(R Z4822 u117 117),(R Z7844 u104 104),Z483⟩,⟨(R u28 Z1404 28),(R Z5247 u100 100),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R (R Z2292 u100 100) u124 124),Z5610,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3333,Z6108,Z3333,Z3333⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4909 u20 20) u100 100),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1704 65),Z5339,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2503 u128 128),(R (R (R Z5696 u100 100) u114 114) u124 124),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3649,Z6376,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4088,Z6630,(R u65 Z68 65)⟩,⟨(R Z942 u20 20),(R Z5079 u20 20),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1957,Z5436,Z1957,Z1957⟩,⟨Z2826,(R (R Z5812 u117 117) u124 124),Z2826,Z2826⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),Z4748,Z7073,(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨(R u71 Z1169 71),(R Z5171 u20 20),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2187,(R Z5531 u100 100),Z2187,Z2187⟩,⟨(R u57 Z3019 57),Z5976,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R u75 (R Z544 u67 67) 75) u79 79),(R Z4841 u100 100),(R (R u75 (R Z544 u67 67) 75) u79 79),(R (R u75 (R Z544 u67 67) 75) u79 79)⟩,⟨(R Z1498 u94 94),Z5270,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u126 Z2377 126),(R Z5632 u114 114),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3386,Z6162,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z719 7),(R Z4946 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5355 u100 100),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R Z2584 u58 58),(R Z5726 u114 114),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3712,Z6422,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z184,(R Z4308 u124 124),(R Z6674 u104 104),Z184⟩,⟨Z1012,(R Z5099 u20 20),Z1012,Z1012⟩,⟨(R u7 Z1996 7),Z5457,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2859,Z5831,Z2859,Z2859⟩⟩,⟨⟨Z387,Z4768,(R Z7469 u104 104),Z387⟩,⟨(R u57 Z1242 57),Z5193,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u75 Z2233 75),Z5565,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R u28 Z3091 28),Z6014,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z583,(R Z4864 u117 117),Z583,Z583⟩,⟨Z1588,(R Z5294 u117 117),Z1588,Z1588⟩,⟨Z2411,(R Z5652 u124 124),Z2411,Z2411⟩,⟨Z3500,Z6280,Z3500,Z3500⟩⟩,⟨⟨Z797,Z4983,Z797,Z797⟩,⟨(R Z1817 u67 67),Z5373,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2652,(R Z5750 u124 124),Z2652,Z2652⟩,⟨Z3757,Z6466,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3837,(R Z6520 u88 88),(R u1 Z18 1)⟩,⟨(R u65 Z847 65),(R Z5023 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1838,(R Z5397 u114 114),Z1838,Z1838⟩,⟨Z2683,(R Z5778 u114 114),Z2683,Z2683⟩⟩,⟨⟨Z271,Z4536,(R Z6831 u88 88),Z271⟩,⟨(R Z1073 u117 117),(R (R Z5130 u20 20) u100 100),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u57 Z2086 57),(R Z5492 u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z2926 u88 88) u118 118) u128 128),(R Z5854 u114 114),(R (R (R Z2926 u88 88) u118 118) u128 128),(R (R (R Z2926 u88 88) u118 118) u128 128)⟩⟩,⟨⟨Z467,Z4798,Z7801,Z467⟩,⟨(R (R Z1337 u92 92) u94 94),Z5224,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2258,(R (R Z5592 u100 100) u114 114),Z2258,Z2258⟩,⟨(R Z3261 u128 128),Z6070,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z646 u79 79),(R Z4891 u114 114),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1659,Z5319,Z1659,Z1659⟩,⟨Z2454,(R (R Z5683 u100 100) u117 117),Z2454,Z2454⟩,⟨Z3589,Z6334,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3884,Z6600,(R u1 Z39 1)⟩,⟨Z907,(R (R Z5052 u117 117) u124 124),Z907,Z907⟩,⟨(R Z1920 u117 117),(R Z5415 u124 124),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 (R u54 Z2774 54) 62),(R Z5800 u124 124),(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4695 u117 117),Z6893,(R u7 Z308 7)⟩,⟨Z1129,(R Z5156 u20 20),Z1129,Z1129⟩,⟨Z2151,Z5516,Z2151,Z2151⟩,⟨(R u121 Z2956 121),(R Z5870 u117 117),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z487,Z4829,Z487,Z487⟩,⟨(R u28 Z1413 28),(R Z5251 u100 100),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2310,Z5618,Z2310,Z2310⟩,⟨Z3352,Z6122,Z3352,Z3352⟩⟩,⟨⟨Z683,Z4921,Z683,Z683⟩,⟨Z1724,Z5343,Z1724,Z1724⟩,⟨Z2507,(R (R Z5702 u100 100) u117 117),Z2507,Z2507⟩,⟨Z3663,Z6386,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z87,(R Z4171 u20 20),Z6638,Z87⟩,⟨Z948,(R (R Z5084 u20 20) u117 117),Z948,Z948⟩,⟨(R (R Z1974 u104 104) u118 118),Z5440,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2833,(R Z5817 u114 114),Z2833,Z2833⟩⟩,⟨⟨(R u7 Z337 7),(R Z4753 u20 20),Z7146,(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5179 u20 20) u114 114) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2210,Z5535,Z2210,Z2210⟩,⟨(R u57 Z3029 57),Z5984,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u28 Z558 28),(R (R Z4845 u100 100) u117 117),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1557,Z5276,Z1557,Z1557⟩,⟨(R u126 Z2386 126),(R (R Z5639 u114 114) u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3446,Z6234,Z3446,Z3446⟩⟩,⟨⟨Z759,Z4951,Z759,Z759⟩,⟨Z1788,(R Z5360 u100 100),Z1788,Z1788⟩,⟨Z2623,(R Z5736 u124 124),Z2623,Z2623⟩,⟨Z3718,(R Z6432 u104 104),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),(R Z4348 u114 114),(R Z6684 u104 104),(R (R Z191 u67 67) u100 100)⟩,⟨(R Z1020 u92 92),(R Z5107 u20 20),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u71 Z2019 71),Z5464,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2872 u117 117),Z5836,(R Z2872 u117 117),(R Z2872 u117 117)⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R Z4778 u114 114),Z7484,(R u75 (R u65 Z415 65) 75)⟩,⟨(R u121 Z1265 121),Z5198,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2242,(R (R Z5575 u114 114) u124 124),Z2242,Z2242⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6022,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z599,Z4868,Z599,Z599⟩,⟨Z1597,(R Z5300 u114 114),Z1597,Z1597⟩,⟨Z2426,(R (R Z5659 u100 100) u117 117),Z2426,Z2426⟩,⟨Z3506,Z6294,Z3506,Z3506⟩⟩,⟨⟨Z801,Z4990,Z801,Z801⟩,⟨Z1822,Z5379,Z1822,Z1822⟩,⟨Z2660,(R Z5755 u114 114),Z2660,Z2660⟩,⟨Z3762,(R Z6474 u104 104),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3859,(R Z6528 u88 88),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),(R Z5032 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1876,(R Z5403 u114 114),Z1876,Z1876⟩,⟨(R (R Z2715 u100 100) u114 114),(R (R Z5784 u117 117) u124 124),(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩⟩,⟨⟨Z289,Z4631,Z6856,Z289⟩,⟨Z1077,(R (R Z5135 u20 20) u100 100),Z1077,Z1077⟩,⟨(R u121 Z2115 121),(R (R Z5497 u114 114) u124 124),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2939 57),(R (R (R Z5858 u114 114) u117 117) u124 124),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z473,Z4803,Z7813,Z473⟩,⟨(R u28 Z1346 28),Z5230,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2262,Z5598,Z2262,Z2262⟩,⟨Z3319,(R Z6082 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z652,(R Z4898 u117 117),Z652,Z652⟩,⟨(R u65 Z1689 65),Z5324,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5688 u100 100),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3596,Z6350,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3991,(R Z6612 u104 104),(R u1 Z43 1)⟩,⟨(R Z914 u114 114),(R (R Z5061 u20 20) u100 100),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1924,(R Z5425 u114 114),Z1924,Z1924⟩,⟨(R u62 (R u54 Z2783 54) 62),(R Z5804 u114 114),(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4715 u117 117) u124 124),(R Z6935 u88 88),(R u7 Z316 7)⟩,⟨(R u7 Z1139 7),(R (R Z5161 u20 20) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2166,Z5520,Z2166,Z2166⟩,⟨(R u121 Z2960 121),Z5956,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z491,Z4833,Z491,Z491⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5256 u100 100) u124 124),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2325,Z5622,Z2325,Z2325⟩,⟨Z3359,Z6138,Z3359,Z3359⟩⟩,⟨⟨Z696,Z4927,Z696,Z696⟩,⟨Z1735,Z5347,Z1735,Z1735⟩,⟨(R u121 Z2547 121),(R (R Z5707 u100 100) u124 124),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3689,Z6400,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z141,Z4255,Z6650,Z141⟩,⟨Z961,(R Z5089 u20 20),Z961,Z961⟩,⟨(R u7 Z1981 7),(R Z5445 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2843,Z5822,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z341 7),(R Z4758 u20 20),Z7168,(R u7 Z341 7)⟩,⟨(R Z1203 u20 20),(R (R Z5183 u20 20) u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2217,(R Z5549 u124 124),Z2217,Z2217⟩,⟨(R u57 Z3033 57),Z5998,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u28 Z565 28),Z4852,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1569,(R Z5281 u117 117),Z1569,Z1569⟩,⟨(R u126 Z2393 126),(R Z5643 u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3456,Z6248,Z3456,Z3456⟩⟩,⟨⟨Z774,(R Z4960 u114 114),Z774,Z774⟩,⟨Z1802,Z5364,Z1802,Z1802⟩,⟨Z2638,(R Z5740 u114 114),Z2638,Z2638⟩,⟨Z3733,Z6442,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4369,Z6694,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1025,(R (R Z5115 u20 20) u100 100),Z1025,Z1025⟩,⟨(R Z2024 u104 104),(R Z5471 u124 124),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2877 u117 117),(R Z5840 u114 114),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z4786,Z7683,(R u75 (R u65 Z424 65) 75)⟩,⟨(R u121 Z1274 121),(R Z5204 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2246,(R Z5579 u124 124),Z2246,Z2246⟩,⟨Z3211,Z6032,Z3211,Z3211⟩⟩,⟨⟨Z612,(R Z4874 u124 124),Z612,Z612⟩,⟨(R Z1604 u79 79),Z5304,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2432,(R Z5665 u100 100),Z2432,Z2432⟩,⟨Z3545,Z6304,Z3545,Z3545⟩⟩,⟨⟨(R Z805 u79 79),(R (R Z4996 u100 100) u114 114),(R Z805 u79 79),(R Z805 u79 79)⟩,⟨Z1826,Z5383,Z1826,Z1826⟩,⟨Z2664,(R Z5759 u124 124),Z2664,Z2664⟩,⟨Z3780,Z6488,Z3780,Z3780⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3817,(R Z6506 u88 88),(R u1 Z6 1)⟩,⟨Z811,(R Z5006 u114 114),Z811,Z811⟩,⟨Z1831,(R Z5388 u124 124),Z1831,Z1831⟩,⟨Z2669,(R Z5770 u117 117),Z2669,Z2669⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4405 u117 117),Z6710,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1047,(R (R Z5121 u20 20) u114 114),Z1047,Z1047⟩,⟨Z2047,(R Z5479 u124 124),Z2047,Z2047⟩,⟨Z2884,(R Z5847 u117 117),Z2884,Z2884⟩⟩,⟨⟨Z440,Z4791,(R (R Z7723 u88 88) u104 104),Z440⟩,⟨Z1288,Z5211,Z1288,Z1288⟩,⟨Z2251,(R Z5584 u124 124),Z2251,Z2251⟩,⟨Z3254,Z6048,Z3254,Z3254⟩⟩,⟨⟨Z623,Z4882,Z623,Z623⟩,⟨Z1614,(R Z5310 u124 124),Z1614,Z1614⟩,⟨Z2441,(R Z5673 u100 100),Z2441,Z2441⟩,⟨Z3551,Z6318,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,Z6576,(R u65 Z32 65)⟩,⟨(R Z885 u20 20),(R (R Z5045 u114 114) u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1894,(R Z5408 u117 117),Z1894,Z1894⟩,⟨(R u54 Z2722 54),(R Z5790 u114 114),(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨Z294,(R Z4681 u114 114),Z6865,Z294⟩,⟨Z1088,(R (R Z5144 u20 20) u117 117),Z1088,Z1088⟩,⟨(R u121 Z2125 121),(R Z5505 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2949 121),(R Z5863 u117 117),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z480,Z4812,Z7828,Z480⟩,⟨(R u28 Z1398 28),(R Z5241 u114 114),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2281,Z5605,Z2281,Z2281⟩,⟨Z3327,Z6094,Z3327,Z3327⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4904 u20 20),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1700 65),Z5332,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2484,(R (R Z5693 u100 100) u114 114),Z2484,Z2484⟩,⟨Z3635,Z6368,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4069,Z6622,(R u65 Z65 65)⟩,⟨Z935,(R Z5073 u20 20),Z935,Z935⟩,⟨(R u54 Z1934 54),Z5433,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z5809 u124 124),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u71 Z325 71),Z4738,Z7032,(R u71 Z325 71)⟩,⟨(R u7 Z1148 7),(R (R Z5168 u20 20) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2183,(R (R Z5528 u100 100) u117 117),Z2183,Z2183⟩,⟨(R u126 (R u121 Z2997 121) 126),Z5970,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u75 Z535 75),(R Z4838 u100 100),(R u75 Z535 75),(R u75 Z535 75)⟩,⟨(R Z1495 u94 94),(R Z5264 u117 117),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2345,(R Z5628 u117 117),Z2345,Z2345⟩,⟨Z3382,Z6154,Z3382,Z3382⟩⟩,⟨⟨(R Z704 u94 94),(R Z4933 u117 117),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5352 u100 100),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u54 Z2572 54),(R Z5719 u114 114),(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3707,Z6416,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4292 u114 114),Z6666,(R Z166 u20 20)⟩,⟨Z999,(R Z5095 u20 20),Z999,Z999⟩,⟨(R u7 Z1992 7),(R Z5451 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2856,(R Z5827 u114 114),Z2856,Z2856⟩⟩,⟨⟨(R u71 Z362 71),(R Z4765 u20 20),Z7461,(R u71 Z362 71)⟩,⟨(R Z1208 u20 20),(R (R Z5189 u20 20) u117 117),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2226,(R Z5562 u117 117),Z2226,Z2226⟩,⟨(R u121 Z3059 121),Z6008,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u75 Z577 75),Z4859,(R u75 Z577 75),(R u75 Z577 75)⟩,⟨Z1583,(R Z5288 u117 117),Z1583,Z1583⟩,⟨Z2403,(R Z5649 u117 117),Z2403,Z2403⟩,⟨Z3488,Z6268,Z3488,Z3488⟩⟩,⟨⟨Z784,(R Z4975 u117 117),Z784,Z784⟩,⟨(R (R Z1814 u67 67) u100 100),Z5370,(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨Z2646,Z5746,Z2646,Z2646⟩,⟨Z3741,(R Z6452 u88 88),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3830,(R (R Z6514 u88 88) u104 104),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),(R Z5019 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1835,(R Z5393 u117 117),Z1835,Z1835⟩,⟨Z2677,(R (R Z5775 u114 114) u117 117),Z2677,Z2677⟩⟩,⟨⟨Z268,(R Z4447 u114 114),Z6786,Z268⟩,⟨Z1060,(R Z5126 u20 20),Z1060,Z1060⟩,⟨Z2054,Z5487,Z2054,Z2054⟩,⟨(R u54 Z2894 54),Z5851,(R u54 Z2894 54),(R u54 Z2894 54)⟩⟩,⟨⟨Z458,(R Z4795 u117 117),Z7772,Z458⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5218 u117 117),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2255,(R Z5588 u100 100),Z2255,Z2255⟩,⟨(R Z3258 u128 128),(R Z6058 u88 88),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z632,Z4888,Z632,Z632⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5316,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R Z2451 u79 79),(R (R Z5678 u100 100) u124 124),(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3570,Z6328,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3881,Z6592,(R u1 Z36 1)⟩,⟨Z901,(R Z5049 u124 124),Z901,Z901⟩,⟨Z1899,(R Z5412 u117 117),Z1899,Z1899⟩,⟨Z2735,(R Z5796 u114 114),Z2735,Z2735⟩⟩,⟨⟨Z298,(R (R Z4687 u114 114) u124 124),Z6878,Z298⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R Z5151 u20 20) u114 114),(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨Z2136,Z5513,Z2136,Z2136⟩,⟨(R u121 Z2953 121),Z5867,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z484,(R Z4826 u100 100),(R Z7845 u104 104),Z484⟩,⟨(R u28 Z1406 28),(R Z5248 u100 100),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R (R Z2293 u100 100) u124 124),(R Z5611 u114 114),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3337,Z6112,Z3337,Z3337⟩⟩,⟨⟨Z679,(R Z4912 u20 20),Z679,Z679⟩,⟨Z1706,(R Z5340 u100 100),Z1706,Z1706⟩,⟨(R (R Z2504 u104 104) u128 128),(R (R Z5697 u100 100) u114 114),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3651,Z6380,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4116 u124 124),Z6632,(R u65 Z69 65)⟩,⟨Z943,(R Z5080 u20 20),Z943,Z943⟩,⟨Z1959,(R Z5437 u114 114),Z1959,Z1959⟩,⟨Z2827,(R Z5813 u117 117),Z2827,Z2827⟩⟩,⟨⟨Z334,(R Z4749 u124 124),Z7078,Z334⟩,⟨(R u71 Z1171 71),(R (R Z5174 u20 20) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2188,Z5532,Z2188,Z2188⟩,⟨(R u57 Z3020 57),Z5978,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R u75 (R Z545 u67 67) 75) u79 79),(R Z4842 u100 100),(R (R u75 (R Z545 u67 67) 75) u79 79),(R (R u75 (R Z545 u67 67) 75) u79 79)⟩,⟨Z1499,(R Z5271 u114 114),Z1499,Z1499⟩,⟨(R u126 Z2380 126),(R Z5634 u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3388,Z6164,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z720 7),(R Z4948 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1765,(R Z5356 u100 100),Z1765,Z1765⟩,⟨Z2613,Z5731,Z2613,Z2613⟩,⟨Z3713,Z6424,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4319,(R Z6676 u104 104),(R Z188 u67 67)⟩,⟨(R (R Z1017 u88 88) u92 92),(R (R Z5100 u20 20) u124 124),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨(R u7 Z1997 7),(R Z5458 u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2860,(R Z5832 u117 117),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z392 1),Z4773,Z7472,(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),Z5195,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u75 Z2234 75),(R Z5572 u114 114),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6016,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z585,Z4865,Z585,Z585⟩,⟨Z1590,(R Z5296 u124 124),Z1590,Z1590⟩,⟨Z2413,(R Z5654 u100 100),Z2413,Z2413⟩,⟨Z3501,Z6284,Z3501,Z3501⟩⟩,⟨⟨Z798,(R Z4985 u114 114),Z798,Z798⟩,⟨Z1819,Z5375,Z1819,Z1819⟩,⟨Z2655,Z5751,Z2655,Z2655⟩,⟨Z3758,Z6468,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3840,(R Z6522 u88 88),(R u65 Z20 65)⟩,⟨(R u65 Z849 65),Z5024,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1839,(R Z5399 u117 117),Z1839,Z1839⟩,⟨Z2699,Z5780,Z2699,Z2699⟩⟩,⟨⟨Z286,Z4544,(R Z6832 u88 88),Z286⟩,⟨(R Z1074 u117 117),(R (R Z5131 u20 20) u100 100),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u57 Z2089 57),(R Z5494 u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R (R Z2928 u88 88) u104 104) u118 118) u128 128),(R (R Z5855 u114 114) u124 124),(R (R (R (R Z2928 u88 88) u104 104) u118 118) u128 128),(R (R (R (R Z2928 u88 88) u104 104) u118 118) u128 128)⟩⟩,⟨⟨Z469,Z4800,(R Z7808 u104 104),Z469⟩,⟨(R Z1339 u94 94),Z5227,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2259,(R (R Z5594 u100 100) u117 117),Z2259,Z2259⟩,⟨Z3263,Z6074,Z3263,Z3263⟩⟩,⟨⟨(R Z647 u79 79),(R (R Z4892 u114 114) u124 124),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u1 Z1663 1),Z5320,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2459,(R Z5684 u100 100),Z2459,Z2459⟩,⟨Z3591,Z6340,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3885,Z6602,(R u1 Z40 1)⟩,⟨Z911,(R Z5053 u117 117),Z911,Z911⟩,⟨(R Z1921 u117 117),(R Z5417 u124 124),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z5801,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u7 Z311 7),Z4707,Z6895,(R u7 Z311 7)⟩,⟨(R u7 Z1132 7),(R Z5157 u20 20),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5517 u117 117),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2957 121),(R (R Z5871 u117 117) u124 124),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z488,Z4830,Z488,Z488⟩,⟨(R u28 (R Z1415 u20 20) 28),(R (R Z5252 u100 100) u114 114),(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5619 u114 114),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3353,Z6124,Z3353,Z3353⟩⟩,⟨⟨Z685,Z4923,Z685,Z685⟩,⟨Z1726,Z5344,Z1726,Z1726⟩,⟨(R u57 Z2509 57),(R (R (R Z5703 u100 100) u117 117) u124 124),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3665,Z6392,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4201,Z6644,(R u7 (R u1 Z89 1) 7)⟩,⟨Z950,(R Z5085 u20 20),Z950,Z950⟩,⟨(R Z1975 u118 118),(R Z5441 u124 124),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2836,(R Z5819 u117 117),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z338 7),(R Z4755 u20 20),(R Z7147 u104 104),(R u7 Z338 7)⟩,⟨(R Z1177 u88 88),(R (R Z5180 u20 20) u114 114),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2212 u11 11),(R Z5540 u124 124),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R u57 Z3030 57),(R Z5986 u88 88),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u28 Z560 28),(R Z4846 u100 100),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1560,Z5277,Z1560,Z1560⟩,⟨(R u126 Z2388 126),(R Z5640 u114 114),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3451,Z6236,Z3451,Z3451⟩⟩,⟨⟨Z761,Z4953,Z761,Z761⟩,⟨Z1789,(R (R Z5361 u100 100) u124 124),Z1789,Z1789⟩,⟨Z2632,Z5737,Z2632,Z2632⟩,⟨Z3719,Z6434,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),(R Z4353 u117 117),(R Z6686 u104 104),(R (R Z192 u67 67) u100 100)⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z5110 u20 20),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u71 Z2021 71),Z5466,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2873 u117 117),(R Z5837 u124 124),(R Z2873 u117 117),(R Z2873 u117 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4780 u117 117),Z7627,(R u65 Z418 65)⟩,⟨(R u121 Z1268 121),Z5200,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2243,(R Z5576 u114 114),Z2243,Z2243⟩,⟨(R u126 Z3198 126),Z6024,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z602,Z4869,Z602,Z602⟩,⟨(R Z1600 u79 79),(R (R Z5301 u114 114) u124 124),(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨Z2428,(R Z5660 u100 100),Z2428,Z2428⟩,⟨Z3517,Z6296,Z3517,Z3517⟩⟩,⟨⟨Z802,(R Z4992 u100 100),Z802,Z802⟩,⟨Z1823,(R Z5380 u124 124),Z1823,Z1823⟩,⟨Z2661,Z5756,Z2661,Z2661⟩,⟨Z3763,(R Z6476 u104 104),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3860,(R Z6530 u88 88),(R u65 Z28 65)⟩,⟨(R u65 Z856 65),(R Z5036 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1879,(R (R Z5404 u114 114) u117 117),Z1879,Z1879⟩,⟨(R (R (R Z2716 u100 100) u114 114) u124 124),(R Z5785 u117 117),(R (R (R Z2716 u100 100) u114 114) u124 124),(R (R (R Z2716 u100 100) u114 114) u124 124)⟩⟩,⟨⟨Z290,(R Z4633 u117 117),(R Z6858 u104 104),Z290⟩,⟨Z1079,(R (R (R Z5136 u20 20) u100 100) u124 124),Z1079,Z1079⟩,⟨(R u121 Z2117 121),(R Z5498 u114 114),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2941 57),(R (R Z5859 u114 114) u117 117),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z476,Z4806,Z7814,Z476⟩,⟨(R u75 Z1384 75),(R Z5231 u117 117),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨Z2267,Z5599,Z2267,Z2267⟩,⟨Z3320,(R Z6084 u104 104),Z3320,Z3320⟩⟩,⟨⟨Z653,(R (R Z4899 u117 117) u124 124),Z653,Z653⟩,⟨(R u65 Z1692 65),(R Z5325 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z5689 u100 100) u117 117),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3610,Z6352,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4012,Z6614,(R u1 Z44 1)⟩,⟨(R Z915 u114 114),(R Z5062 u20 20),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1925,(R Z5427 u117 117),Z1925,Z1925⟩,⟨(R u62 (R u54 Z2786 54) 62),(R (R Z5805 u114 114) u124 124),(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4716 u117 117) u124 124),Z6937,(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),(R (R Z5163 u20 20) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2171,(R Z5522 u100 100),Z2171,Z2171⟩,⟨(R u121 Z2961 121),Z5958,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z492,(R Z4834 u117 117),Z492,Z492⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5257 u100 100),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2334,(R Z5623 u124 124),Z2334,Z2334⟩,⟨Z3372,Z6142,Z3372,Z3372⟩⟩,⟨⟨(R Z699 u94 94),Z4928,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1743,(R Z5348 u117 117),Z1743,Z1743⟩,⟨(R u121 Z2548 121),(R Z5711 u114 114),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3690,Z6402,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4263,Z6652,(R Z162 u20 20)⟩,⟨(R Z964 u67 67),(R (R Z5090 u20 20) u100 100),(R Z964 u67 67),(R Z964 u67 67)⟩,⟨(R u7 Z1984 7),(R Z5447 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2848,(R Z5823 u114 114),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z342 7),(R Z4759 u20 20),(R Z7296 u88 88),(R u7 Z342 7)⟩,⟨(R Z1204 u20 20),(R Z5184 u20 20),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2220,Z5551,Z2220,Z2220⟩,⟨(R u121 Z3055 121),Z6000,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u28 Z566 28),(R Z4853 u114 114),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1577,Z5284,Z1577,Z1577⟩,⟨(R u126 Z2394 126),Z5644,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3458,(R Z6252 u88 88),Z3458,Z3458⟩⟩,⟨⟨Z777,(R Z4962 u117 117),Z777,Z777⟩,⟨Z1803,Z5365,Z1803,Z1803⟩,⟨Z2642,(R (R Z5741 u114 114) u124 124),Z2642,Z2642⟩,⟨Z3735,Z6444,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4377,Z6696,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1032,(R Z5116 u20 20),Z1032,Z1032⟩,⟨Z2035,Z5474,Z2035,Z2035⟩,⟨Z2878,(R (R Z5841 u114 114) u124 124),Z2878,Z2878⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R Z4787 u100 100),(R Z7701 u88 88),(R u75 (R u65 Z427 65) 75)⟩,⟨(R u121 Z1276 121),Z5205,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2247,Z5580,Z2247,Z2247⟩,⟨Z3231,Z6038,Z3231,Z3231⟩⟩,⟨⟨Z615,Z4875,Z615,Z615⟩,⟨(R Z1605 u79 79),Z5306,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2433,(R (R Z5666 u100 100) u114 114),Z2433,Z2433⟩,⟨Z3546,(R Z6306 u88 88),Z3546,Z3546⟩⟩,⟨⟨(R Z806 u79 79),(R (R Z4998 u100 100) u117 117),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1827,(R Z5384 u114 114),Z1827,Z1827⟩,⟨Z2665,Z5760,Z2665,Z2665⟩,⟨Z3784,Z6492,Z3784,Z3784⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3821,(R Z6508 u88 88),(R u1 Z7 1)⟩,⟨(R u1 Z814 1),(R Z5015 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1832,Z5389,Z1832,Z1832⟩,⟨Z2671,Z5771,Z2671,Z2671⟩⟩,⟨⟨Z247,(R Z4408 u117 117),Z6712,Z247⟩,⟨Z1049,(R (R Z5123 u20 20) u117 117),Z1049,Z1049⟩,⟨Z2048,(R Z5482 u114 114),Z2048,Z2048⟩,⟨Z2885,(R (R Z5848 u117 117) u124 124),Z2885,Z2885⟩⟩,⟨⟨Z452,Z4792,(R Z7727 u88 88),Z452⟩,⟨(R u28 Z1290 28),Z5214,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2252,Z5585,Z2252,Z2252⟩,⟨Z3255,Z6050,Z3255,Z3255⟩⟩,⟨⟨Z624,(R Z4883 u114 114),Z624,Z624⟩,⟨(R u28 Z1623 28),Z5311,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2444,(R (R Z5674 u100 100) u114 114),Z2444,Z2444⟩,⟨Z3563,Z6322,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3868,Z6580,(R u65 Z33 65)⟩,⟨Z891,(R Z5046 u114 114),Z891,Z891⟩,⟨Z1895,Z5409,Z1895,Z1895⟩,⟨(R u54 Z2723 54),Z5793,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨Z295,(R Z4683 u114 114),Z6867,Z295⟩,⟨(R u54 Z1089 54),(R Z5145 u20 20),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u121 Z2126 121),(R Z5506 u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2950 121),(R (R Z5864 u117 117) u124 124),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z481,Z4813,Z7832,Z481⟩,⟨(R u28 Z1400 28),(R Z5243 u117 117),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z5606 u124 124),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3328,Z6098,Z3328,Z3328⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4905 u20 20),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1701 65),(R Z5334 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2487,(R (R (R Z5694 u100 100) u114 114) u117 117),Z2487,Z2487⟩,⟨Z3642,Z6370,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4072,Z6626,(R u65 Z66 65)⟩,⟨(R Z938 u20 20),(R Z5075 u20 20),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u54 Z1936 54),Z5434,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u54 Z2795 54),Z5810,(R u54 Z2795 54),(R u54 Z2795 54)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4745 u114 114),Z7059,(R u71 Z326 71)⟩,⟨(R u7 Z1149 7),(R Z5169 u20 20),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2185,(R Z5529 u100 100),Z2185,Z2185⟩,⟨(R u126 (R u121 Z2998 121) 126),Z5972,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R u75 (R Z540 u67 67) 75) u79 79),(R Z4839 u100 100),(R (R u75 (R Z540 u67 67) 75) u79 79),(R (R u75 (R Z540 u67 67) 75) u79 79)⟩,⟨(R Z1496 u94 94),Z5265,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2346,(R Z5630 u124 124),Z2346,Z2346⟩,⟨Z3384,Z6156,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z707 7),Z4937,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5353 u100 100),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2576,(R Z5723 u124 124),Z2576,Z2576⟩,⟨Z3708,Z6418,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z179,(R Z4297 u117 117),Z6668,Z179⟩,⟨Z1000,(R (R Z5096 u20 20) u114 114),Z1000,Z1000⟩,⟨(R u7 Z1993 7),(R (R Z5452 u100 100) u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2857,(R Z5828 u117 117),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4766 u20 20) u124 124),(R Z7463 u104 104),(R u71 Z365 71)⟩,⟨Z1235,(R (R Z5190 u20 20) u124 124),Z1235,Z1235⟩,⟨(R u75 Z2228 75),Z5563,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R u121 Z3060 121),(R Z6010 u104 104),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u75 Z579 75),Z4861,(R u75 Z579 75),(R u75 Z579 75)⟩,⟨Z1584,(R Z5290 u124 124),Z1584,Z1584⟩,⟨Z2404,(R Z5650 u124 124),Z2404,Z2404⟩,⟨Z3491,Z6272,Z3491,Z3491⟩⟩,⟨⟨Z795,(R Z4979 u100 100),Z795,Z795⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z5371 u124 124),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2649,(R Z5747 u117 117),Z2649,Z2649⟩,⟨Z3754,Z6460,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3833,(R (R Z6516 u88 88) u104 104),(R u1 Z16 1)⟩,⟨(R u65 Z843 65),Z5020,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1836,(R Z5395 u124 124),Z1836,Z1836⟩,⟨Z2678,(R Z5776 u114 114),Z2678,Z2678⟩⟩,⟨⟨Z269,(R Z4448 u114 114),(R Z6788 u104 104),Z269⟩,⟨Z1070,(R (R Z5127 u20 20) u100 100),Z1070,Z1070⟩,⟨Z2055,(R Z5488 u114 114),Z2055,Z2055⟩,⟨Z2897,(R Z5852 u124 124),Z2897,Z2897⟩⟩,⟨⟨Z459,Z4796,(R Z7798 u104 104),Z459⟩,⟨Z1322,(R Z5220 u124 124),Z1322,Z1322⟩,⟨Z2256,(R Z5589 u100 100),Z2256,Z2256⟩,⟨(R Z3259 u128 128),(R Z6060 u88 88),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z635,(R Z4889 u114 114),Z635,Z635⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),Z5317,(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,⟨(R Z2452 u79 79),(R Z5679 u100 100),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3583,(R Z6330 u104 104),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3882,Z6596,(R u1 Z37 1)⟩,⟨Z902,Z5050,Z902,Z902⟩,⟨Z1902,(R (R Z5413 u117 117) u124 124),Z1902,Z1902⟩,⟨Z2738,(R Z5798 u117 117),Z2738,Z2738⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4688 u114 114) u124 124),Z6879,(R u7 Z304 7)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R Z5153 u20 20) u117 117),(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨Z2140,Z5514,Z2140,Z2140⟩,⟨(R u121 Z2954 121),(R Z5868 u124 124),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z485,Z4827,Z7849,Z485⟩,⟨(R u28 Z1407 28),(R Z5249 u100 100),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R Z2294 u100 100) u124 124),(R Z5613 u117 117),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3341,Z6118,Z3341,Z3341⟩⟩,⟨⟨Z680,(R (R Z4915 u20 20) u114 114),Z680,Z680⟩,⟨Z1712,Z5341,Z1712,Z1712⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z5699 u100 100),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3656,(R Z6382 u104 104),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4131 u20 20),(R Z6634 u104 104),(R u65 Z70 65)⟩,⟨Z945,(R Z5081 u20 20),Z945,Z945⟩,⟨(R (R Z1971 u104 104) u118 118),Z5438,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2828,Z5815,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z335 7),Z4750,Z7103,(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),(R (R Z5176 u20 20) u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2189,Z5533,Z2189,Z2189⟩,⟨(R u57 Z3021 57),Z5980,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z546,(R (R Z4843 u100 100) u114 114),Z546,Z546⟩,⟨Z1553,(R Z5273 u117 117),Z1553,Z1553⟩,⟨(R u126 Z2382 126),(R Z5636 u124 124),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3390,Z6166,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z725 7),Z4949,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1773,(R (R Z5357 u100 100) u114 114),Z1773,Z1773⟩,⟨Z2619,(R Z5732 u114 114),Z2619,Z2619⟩,⟨Z3715,Z6428,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z4320,(R Z6680 u104 104),(R (R Z189 u67 67) u100 100)⟩,⟨(R (R Z1018 u88 88) u92 92),(R Z5101 u20 20),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R u71 Z2016 71),(R Z5460 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2868,(R (R Z5833 u117 117) u124 124),Z2868,Z2868⟩⟩,⟨⟨(R u1 Z404 1),Z4774,Z7477,(R u1 Z404 1)⟩,⟨(R u57 Z1253 57),(R Z5196 u100 100),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u75 Z2235 75),(R (R Z5573 u114 114) u117 117),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6018,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z590,(R Z4866 u124 124),Z590,Z590⟩,⟨Z1592,(R Z5298 u114 114),Z1592,Z1592⟩,⟨Z2417,(R Z5656 u100 100),Z2417,Z2417⟩,⟨Z3503,Z6288,Z3503,Z3503⟩⟩,⟨⟨Z799,(R Z4987 u117 117),Z799,Z799⟩,⟨Z1820,(R Z5376 u114 114),Z1820,Z1820⟩,⟨Z2657,(R Z5752 u124 124),Z2657,Z2657⟩,⟨Z3759,Z6470,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R Z6524 u88 88),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),(R Z5027 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,(R Z5401 u124 124),Z1871,Z1871⟩,⟨(R (R (R Z2713 u100 100) u114 114) u124 124),(R Z5781 u124 124),(R (R (R Z2713 u100 100) u114 114) u124 124),(R (R (R Z2713 u100 100) u114 114) u124 124)⟩⟩,⟨⟨Z287,(R Z4548 u124 124),(R (R Z6834 u88 88) u104 104),Z287⟩,⟨(R Z1075 u117 117),(R (R (R Z5132 u20 20) u100 100) u114 114),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u57 Z2095 57),(R (R Z5495 u114 114) u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z2929 u88 88) u104 104) u128 128),(R Z5856 u114 114),(R (R (R Z2929 u88 88) u104 104) u128 128),(R (R (R Z2929 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z470,(R Z4801 u100 100),(R Z7810 u104 104),Z470⟩,⟨(R (R Z1340 u92 92) u94 94),Z5228,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2260,(R Z5595 u100 100),Z2260,Z2260⟩,⟨Z3317,Z6076,Z3317,Z3317⟩⟩,⟨⟨(R Z649 u79 79),(R Z4893 u114 114),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u1 Z1666 1),(R Z5321 u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2461,(R Z5686 u100 100),Z2461,Z2461⟩,⟨Z3593,Z6344,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3976,Z6604,(R u1 Z41 1)⟩,⟨(R Z912 u114 114),(R Z5054 u124 124),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R Z1922 u117 117),Z5418,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z5802 u114 114),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4709 u117 117),(R Z6896 u104 104),(R u7 Z314 7)⟩,⟨(R u7 Z1135 7),(R Z5158 u20 20),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5518,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2958 121),(R Z5872 u124 124),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z489,Z4831,Z489,Z489⟩,⟨Z1461,(R (R Z5254 u100 100) u117 117),Z1461,Z1461⟩,⟨(R (R Z2318 u46 46) u61 61),Z5620,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3355,(R Z6126 u88 88),Z3355,Z3355⟩⟩,⟨⟨Z689,Z4924,Z689,Z689⟩,⟨Z1729,Z5345,Z1729,Z1729⟩,⟨(R u57 Z2512 57),(R (R Z5705 u100 100) u124 124),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3666,Z6394,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4232 u114 114),Z6646,(R u7 (R u1 Z100 1) 7)⟩,⟨Z952,(R (R Z5086 u20 20) u124 124),Z952,Z952⟩,⟨(R (R Z1976 u104 104) u118 118),Z5442,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z2837,Z5820,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4756 u20 20) u100 100),(R Z7158 u104 104),(R u7 Z339 7)⟩,⟨Z1197,(R (R (R Z5181 u20 20) u114 114) u124 124),Z1197,Z1197⟩,⟨(R Z2213 u11 11),Z5541,(R Z2213 u11 11),(R Z2213 u11 11)⟩,⟨(R u57 Z3031 57),(R Z5988 u88 88),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u28 Z562 28),(R (R Z4847 u100 100) u124 124),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1566,Z5278,Z1566,Z1566⟩,⟨(R u126 Z2390 126),(R (R Z5641 u114 114) u124 124),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3452,Z6240,Z3452,Z3452⟩⟩,⟨⟨Z770,(R Z4954 u100 100),Z770,Z770⟩,⟨Z1790,(R Z5362 u100 100),Z1790,Z1790⟩,⟨Z2634,(R Z5738 u114 114),Z2634,Z2634⟩,⟨Z3722,Z6436,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4355 u117 117),(R Z6688 u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1022 u88 88) u92 92),(R (R Z5111 u20 20) u117 117),(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨(R u71 Z2022 71),(R Z5467 u114 114),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2874 u117 117),(R Z5838 u114 114),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4782 u124 124),Z7628,(R u65 Z421 65)⟩,⟨(R u121 Z1270 121),Z5201,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2244,(R Z5577 u117 117),Z2244,Z2244⟩,⟨(R u126 Z3205 126),Z6026,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z603,(R Z4870 u114 114),Z603,Z603⟩,⟨(R Z1602 u79 79),(R Z5302 u114 114),(R Z1602 u79 79),(R Z1602 u79 79)⟩,⟨Z2429,(R (R Z5661 u100 100) u124 124),Z2429,Z2429⟩,⟨Z3519,Z6300,Z3519,Z3519⟩⟩,⟨⟨Z803,(R Z4994 u100 100),Z803,Z803⟩,⟨Z1824,Z5381,Z1824,Z1824⟩,⟨Z2662,(R Z5757 u117 117),Z2662,Z2662⟩,⟨Z3775,Z6480,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3861,(R Z6532 u88 88),(R u65 Z29 65)⟩,⟨Z859,(R Z5038 u117 117),Z859,Z859⟩,⟨Z1885,(R Z5405 u114 114),Z1885,Z1885⟩,⟨(R (R Z2717 u100 100) u124 124),(R Z5786 u124 124),(R (R Z2717 u100 100) u124 124),(R (R Z2717 u100 100) u124 124)⟩⟩,⟨⟨Z291,Z4640,Z6859,Z291⟩,⟨(R u54 Z1080 54),(R (R Z5137 u20 20) u100 100),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u121 Z2119 121),(R Z5499 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2945 57),(R (R Z5860 u114 114) u124 124),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z477,(R Z4807 u114 114),(R Z7823 u104 104),Z477⟩,⟨(R Z1389 u92 92),(R Z5235 u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2269,Z5601,Z2269,Z2269⟩,⟨Z3322,Z6086,Z3322,Z3322⟩⟩,⟨⟨Z654,(R Z4900 u117 117),Z654,Z654⟩,⟨(R u65 Z1694 65),Z5326,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2479 u64 64),(R Z5690 u100 100),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3613,Z6356,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4053,Z6616,(R u65 Z62 65)⟩,⟨(R Z916 u114 114),(R (R Z5067 u20 20) u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u54 Z1927 54),(R Z5429 u124 124),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u62 (R u54 Z2787 54) 62),(R Z5806 u114 114),(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨(R u71 Z318 71),Z4734,(R (R Z6987 u88 88) u104 104),(R u71 Z318 71)⟩,⟨(R u7 Z1143 7),(R Z5164 u20 20),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2175,(R Z5524 u100 100),Z2175,Z2175⟩,⟨(R u121 Z2962 121),Z5960,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u75 Z522 75),Z4835,(R u75 Z522 75),(R u75 Z522 75)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5258,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2336,Z5624,Z2336,Z2336⟩,⟨Z3373,Z6148,Z3373,Z3373⟩⟩,⟨⟨(R Z701 u94 94),Z4929,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1756,Z5349,Z1756,Z1756⟩,⟨(R (R Z2556 u114 114) u117 117),Z5714,(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,⟨Z3691,Z6404,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z163,Z4276,(R Z6654 u104 104),Z163⟩,⟨(R Z966 u67 67),(R Z5091 u20 20),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R u7 Z1986 7),(R (R Z5448 u100 100) u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2849,(R (R Z5824 u114 114) u117 117),Z2849,Z2849⟩⟩,⟨⟨(R u7 Z343 7),(R Z4761 u20 20),Z7298,(R u7 Z343 7)⟩,⟨(R Z1205 u20 20),(R Z5186 u20 20),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u75 Z2222 75),(R Z5553 u114 114),(R u75 Z2222 75),(R u75 Z2222 75)⟩,⟨(R u121 Z3056 121),Z6002,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u75 Z573 75),Z4856,(R u75 Z573 75),(R u75 Z573 75)⟩,⟨Z1579,Z5285,Z1579,Z1579⟩,⟨Z2396,(R Z5645 u124 124),Z2396,Z2396⟩,⟨Z3469,Z6260,Z3469,Z3469⟩⟩,⟨⟨Z779,(R Z4964 u124 124),Z779,Z779⟩,⟨Z1805,Z5366,Z1805,Z1805⟩,⟨Z2643,(R Z5742 u114 114),Z2643,Z2643⟩,⟨Z3737,Z6446,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4389,Z6698,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1038,(R Z5118 u20 20),Z1038,Z1038⟩,⟨Z2041,(R Z5475 u114 114),Z2041,Z2041⟩,⟨(R u54 Z2879 54),(R Z5842 u114 114),(R u54 Z2879 54),(R u54 Z2879 54)⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),Z4788,(R Z7705 u88 88),(R u75 (R u65 Z428 65) 75)⟩,⟨(R u121 Z1277 121),(R Z5206 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2248,(R Z5581 u117 117),Z2248,Z2248⟩,⟨(R (R Z3232 u61 61) u64 64),Z6040,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z618,Z4876,Z618,Z618⟩,⟨Z1606,(R Z5307 u117 117),Z1606,Z1606⟩,⟨Z2435,(R (R Z5668 u100 100) u117 117),Z2435,Z2435⟩,⟨Z3547,(R Z6308 u88 88),Z3547,Z3547⟩⟩,⟨⟨(R Z807 u79 79),(R Z4999 u100 100),(R Z807 u79 79),(R Z807 u79 79)⟩,⟨Z1828,Z5385,Z1828,Z1828⟩,⟨Z2666,(R Z5764 u117 117),Z2666,Z2666⟩,⟨Z3786,(R Z6498 u88 88),Z3786,Z3786⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3823,(R Z6510 u88 88),(R u1 Z11 1)⟩,⟨(R u1 Z817 1),(R Z5017 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1833,Z5390,Z1833,Z1833⟩,⟨Z2672,(R Z5772 u124 124),Z2672,Z2672⟩⟩,⟨⟨Z265,Z4440,(R Z6726 u104 104),Z265⟩,⟨Z1051,(R Z5124 u20 20),Z1051,Z1051⟩,⟨Z2052,(R Z5484 u117 117),Z2052,Z2052⟩,⟨Z2888,(R Z5849 u117 117),Z2888,Z2888⟩⟩,⟨⟨Z453,(R Z4793 u114 114),(R Z7728 u88 88),Z453⟩,⟨(R u28 Z1291 28),Z5215,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2253,(R Z5586 u124 124),Z2253,Z2253⟩,⟨Z3256,Z6052,Z3256,Z3256⟩⟩,⟨⟨Z625,(R Z4885 u117 117),Z625,Z625⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),Z5314,(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,⟨(R Z2449 u79 79),(R Z5675 u100 100),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3564,Z6324,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3875,(R Z6582 u104 104),(R (R u65 Z34 65) u67 67)⟩,⟨Z892,(R Z5047 u117 117),Z892,Z892⟩,⟨Z1897,(R Z5410 u124 124),Z1897,Z1897⟩,⟨(R u54 Z2726 54),(R Z5794 u124 124),(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨Z296,(R Z4684 u114 114),(R Z6874 u104 104),Z296⟩,⟨Z1108,(R Z5148 u20 20),Z1108,Z1108⟩,⟨(R u121 Z2128 121),(R Z5508 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2951 121),(R Z5865 u117 117),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z482,Z4818,(R Z7843 u104 104),Z482⟩,⟨(R u28 Z1401 28),(R Z5245 u124 124),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R Z2291 u124 124),Z5608,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3331,Z6100,Z3331,Z3331⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4907 u20 20),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1703 65),(R Z5336 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2501 u104 104) u128 128),(R (R Z5695 u100 100) u114 114),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3645,Z6374,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4084,Z6628,(R u65 Z67 65)⟩,⟨(R Z940 u20 20),(R Z5078 u20 20),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1937,Z5435,Z1937,Z1937⟩,⟨Z2825,(R Z5811 u117 117),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z332 71),(R Z4747 u117 117),(R Z7071 u88 88),(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),(R (R Z5170 u20 20) u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2186,(R (R Z5530 u100 100) u124 124),Z2186,Z2186⟩,⟨Z3018,Z5974,Z3018,Z3018⟩⟩,⟨⟨(R (R u75 (R Z541 u67 67) 75) u79 79),(R Z4840 u100 100),(R (R u75 (R Z541 u67 67) 75) u79 79),(R (R u75 (R Z541 u67 67) 75) u79 79)⟩,⟨(R Z1497 u94 94),Z5267,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2347,Z5631,Z2347,Z2347⟩,⟨Z3385,Z6160,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z713 7),(R Z4940 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1763 u114 114),(R Z5354 u100 100),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u54 Z2579 54),Z5724,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3710,Z6420,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z181,(R Z4300 u117 117),Z6672,Z181⟩,⟨Z1006,(R (R Z5098 u20 20) u117 117),Z1006,Z1006⟩,⟨(R u7 Z1995 7),Z5456,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2858,Z5829,Z2858,Z2858⟩⟩,⟨⟨(R (R Z386 u88 88) u104 104),(R Z4767 u20 20),Z7466,(R (R Z386 u88 88) u104 104)⟩,⟨(R u57 Z1239 57),(R Z5191 u20 20),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2232,(R Z5564 u124 124),Z2232,Z2232⟩,⟨(R Z3069 u124 124),(R Z6012 u104 104),(R Z3069 u124 124),(R Z3069 u124 124)⟩⟩,⟨⟨(R u75 Z581 75),(R Z4862 u114 114),(R u75 Z581 75),(R u75 Z581 75)⟩,⟨Z1586,(R Z5292 u114 114),Z1586,Z1586⟩,⟨Z2407,Z5651,Z2407,Z2407⟩,⟨Z3498,(R Z6276 u104 104),Z3498,Z3498⟩⟩,⟨⟨Z796,Z4982,Z796,Z796⟩,⟨(R (R Z1816 u67 67) u100 100),Z5372,(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨Z2651,(R (R Z5748 u117 117) u124 124),Z2651,Z2651⟩,⟨Z3756,Z6464,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3835,(R Z6518 u88 88),(R u1 Z17 1)⟩,⟨(R u65 Z845 65),Z5022,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1837,Z5396,Z1837,Z1837⟩,⟨Z2680,(R (R Z5777 u114 114) u124 124),Z2680,Z2680⟩⟩,⟨⟨Z270,(R Z4456 u117 117),Z6791,Z270⟩,⟨(R Z1072 u117 117),(R (R Z5128 u20 20) u100 100),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2083,(R Z5490 u117 117),Z2083,Z2083⟩,⟨(R (R (R Z2925 u104 104) u118 118) u128 128),(R (R Z5853 u114 114) u117 117),(R (R (R Z2925 u104 104) u118 118) u128 128),(R (R (R Z2925 u104 104) u118 118) u128 128)⟩⟩,⟨⟨Z460,(R Z4797 u124 124),Z7799,Z460⟩,⟨(R (R Z1336 u92 92) u94 94),Z5222,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2257,(R Z5591 u100 100),Z2257,Z2257⟩,⟨(R Z3260 u128 128),Z6068,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z644,(R (R Z4890 u114 114) u117 117),Z644,Z644⟩,⟨(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),Z5318,(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128)⟩,⟨(R Z2453 u79 79),(R (R Z5681 u100 100) u114 114),(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3585,(R Z6332 u104 104),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3883,Z6598,(R u1 Z38 1)⟩,⟨Z904,(R Z5051 u117 117),Z904,Z904⟩,⟨(R Z1918 u117 117),(R Z5414 u117 117),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R Z2745 u61 61),Z5799,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4693 u117 117),Z6892,(R u7 Z306 7)⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R Z5155 u20 20) u124 124),(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨Z2145,(R Z5515 u114 114),Z2145,Z2145⟩,⟨(R u121 Z2955 121),(R (R Z5869 u117 117) u124 124),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z486,Z4828,Z7851,Z486⟩,⟨(R u28 Z1410 28),(R Z5250 u100 100),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2295,(R Z5615 u124 124),Z2295,Z2295⟩,⟨Z3351,Z6120,Z3351,Z3351⟩⟩,⟨⟨Z682,(R (R Z4917 u20 20) u117 117),Z682,Z682⟩,⟨Z1723,Z5342,Z1723,Z1723⟩,⟨(R (R Z2506 u104 104) u128 128),(R (R Z5700 u100 100) u124 124),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3661,(R Z6384 u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4139 u20 20),(R Z6636 u104 104),(R u65 Z71 65)⟩,⟨Z947,(R (R Z5082 u20 20) u114 114),Z947,Z947⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5439 u117 117),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z2830,(R Z5816 u124 124),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z336 7),(R Z4752 u20 20),(R Z7124 u88 88),(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),(R (R Z5178 u20 20) u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2194,Z5534,Z2194,Z2194⟩,⟨(R u57 Z3022 57),Z5982,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z557,(R Z4844 u100 100),Z557,Z557⟩,⟨Z1554,(R Z5275 u124 124),Z1554,Z1554⟩,⟨(R u126 Z2384 126),(R Z5638 u114 114),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3443,Z6168,Z3443,Z3443⟩⟩,⟨⟨Z758,(R Z4950 u124 124),Z758,Z758⟩,⟨Z1787,(R (R Z5359 u100 100) u117 117),Z1787,Z1787⟩,⟨Z2620,Z5735,Z2620,Z2620⟩,⟨Z3716,(R Z6430 u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),(R Z4347 u114 114),(R Z6682 u104 104),(R (R Z190 u67 67) u100 100)⟩,⟨(R Z1019 u88 88),(R (R Z5103 u20 20) u100 100),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R u71 Z2018 71),(R Z5462 u124 124),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2869,(R Z5834 u117 117),Z2869,Z2869⟩⟩,⟨⟨(R u1 Z405 1),Z4776,(R Z7479 u104 104),(R u1 Z405 1)⟩,⟨(R u57 Z1254 57),Z5197,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2236,(R Z5574 u114 114),Z2236,Z2236⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6020,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z598 u92 92),Z4867,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1594,(R (R Z5299 u114 114) u117 117),Z1594,Z1594⟩,⟨Z2425,(R (R Z5657 u100 100) u114 114),Z2425,Z2425⟩,⟨Z3505,Z6292,Z3505,Z3505⟩⟩,⟨⟨Z800,(R Z4989 u124 124),Z800,Z800⟩,⟨Z1821,(R Z5378 u117 117),Z1821,Z1821⟩,⟨Z2658,Z5754,Z2658,Z2658⟩,⟨Z3760,Z6472,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,(R Z6526 u88 88),(R u65 Z22 65)⟩,⟨(R u65 Z853 65),Z5028,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1873,Z5402,Z1873,Z1873⟩,⟨(R (R Z2714 u114 114) u124 124),(R Z5783 u117 117),(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩⟩,⟨⟨Z288,(R Z4584 u124 124),Z6852,Z288⟩,⟨Z1076,(R (R (R Z5134 u20 20) u100 100) u117 117),Z1076,Z1076⟩,⟨(R u121 Z2112 121),(R Z5496 u114 114),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R (R Z2930 u88 88) u104 104) u118 118) u128 128),(R (R Z5857 u114 114) u117 117),(R (R (R (R Z2930 u88 88) u104 104) u118 118) u128 128),(R (R (R (R Z2930 u88 88) u104 104) u118 118) u128 128)⟩⟩,⟨⟨Z472,Z4802,Z7812,Z472⟩,⟨Z1341,(R Z5229 u114 114),Z1341,Z1341⟩,⟨Z2261,(R (R Z5596 u100 100) u124 124),Z2261,Z2261⟩,⟨Z3318,Z6080,Z3318,Z3318⟩⟩,⟨⟨(R Z651 u79 79),Z4897,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u1 Z1672 1),(R Z5323 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2463,(R (R Z5687 u100 100) u114 114),Z2463,Z2463⟩,⟨Z3595,Z6348,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3988,(R Z6610 u104 104),(R u1 Z42 1)⟩,⟨(R Z913 u114 114),Z5055,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R Z1923 u117 117),Z5423,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 (R u54 Z2781 54) 62),(R (R Z5803 u114 114) u117 117),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4712 u117 117),Z6923,(R u7 Z315 7)⟩,⟨(R u7 Z1137 7),(R (R Z5159 u20 20) u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5519 u124 124),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2959 121),Z5954,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z490,(R Z4832 u114 114),Z490,Z490⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5255 u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5621 u117 117),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3357,(R Z6128 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z691,Z4926,Z691,Z691⟩,⟨Z1734,(R Z5346 u114 114),Z1734,Z1734⟩,⟨(R u57 Z2518 57),(R Z5706 u100 100),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3668,Z6398,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4240 u117 117),Z6648,(R u7 (R u1 Z101 1) 7)⟩,⟨Z958,(R Z5087 u20 20),Z958,Z958⟩,⟨Z1977,(R Z5444 u100 100),Z1977,Z1977⟩,⟨Z2839,(R Z5821 u124 124),Z2839,Z2839⟩⟩,⟨⟨(R u7 Z340 7),(R Z4757 u20 20),Z7167,(R u7 Z340 7)⟩,⟨Z1198,(R (R Z5182 u20 20) u114 114),Z1198,Z1198⟩,⟨(R Z2214 u11 11),Z5544,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨(R u57 Z3032 57),Z5996,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u28 Z563 28),(R Z4848 u100 100),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1568,(R Z5279 u114 114),Z1568,Z1568⟩,⟨(R u126 Z2391 126),(R Z5642 u114 114),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3454,Z6244,Z3454,Z3454⟩⟩,⟨⟨Z771,Z4957,Z771,Z771⟩,⟨Z1791,Z5363,Z1791,Z1791⟩,⟨Z2635,(R (R Z5739 u114 114) u117 117),Z2635,Z2635⟩,⟨Z3729,Z6440,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4356 u117 117),Z6690,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1023,(R Z5114 u20 20),Z1023,Z1023⟩,⟨(R u71 Z2023 71),(R Z5469 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2875 u117 117),(R (R Z5839 u114 114) u117 117),(R Z2875 u117 117),(R Z2875 u117 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4784,Z7669,(R u65 Z422 65)⟩,⟨(R u121 Z1271 121),(R Z5202 u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2245,Z5578,Z2245,Z2245⟩,⟨(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),Z6028,(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128)⟩⟩,⟨⟨Z609,Z4873,Z609,Z609⟩,⟨(R Z1603 u79 79),(R Z5303 u117 117),(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨Z2430,(R Z5663 u100 100),Z2430,Z2430⟩,⟨Z3521,Z6302,Z3521,Z3521⟩⟩,⟨⟨Z804,(R Z4995 u100 100),Z804,Z804⟩,⟨Z1825,Z5382,Z1825,Z1825⟩,⟨Z2663,Z5758,Z2663,Z2663⟩,⟨Z3776,Z6484,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3862,Z6572,(R u65 Z30 65)⟩,⟨Z864,(R (R Z5043 u114 114) u117 117),Z864,Z864⟩,⟨Z1888,(R (R Z5406 u114 114) u124 124),Z1888,Z1888⟩,⟨(R (R (R Z2718 u100 100) u114 114) u124 124),Z5787,(R (R (R Z2718 u100 100) u114 114) u124 124),(R (R (R Z2718 u100 100) u114 114) u124 124)⟩⟩,⟨⟨Z292,(R Z4675 u114 114),Z6861,Z292⟩,⟨Z1082,(R Z5138 u20 20),Z1082,Z1082⟩,⟨(R u121 Z2121 121),(R Z5503 u117 117),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2947 57),(R Z5861 u114 114),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z478,(R Z4809 u117 117),(R Z7825 u104 104),Z478⟩,⟨(R u28 Z1395 28),Z5239,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2272,(R Z5602 u114 114),Z2272,Z2272⟩,⟨Z3324,Z6088,Z3324,Z3324⟩⟩,⟨⟨Z657,(R Z4901 u124 124),Z657,Z657⟩,⟨(R u65 Z1695 65),Z5327,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z5691 u100 100) u124 124),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3620,(R Z6358 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4055,Z6618,(R u65 Z63 65)⟩,⟨Z917,(R (R Z5069 u20 20) u117 117),Z917,Z917⟩,⟨Z1928,(R Z5431 u100 100),Z1928,Z1928⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z5807 u117 117),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u71 Z321 71),Z4735,Z7014,(R u71 Z321 71)⟩,⟨(R u7 Z1145 7),(R (R Z5166 u20 20) u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2177,(R Z5525 u100 100),Z2177,Z2177⟩,⟨(R u121 Z2963 121),Z5966,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u75 Z523 75),(R Z4836 u124 124),(R u75 Z523 75),(R u75 Z523 75)⟩,⟨Z1484,Z5261,Z1484,Z1484⟩,⟨Z2342,Z5625,Z2342,Z2342⟩,⟨Z3375,(R Z6150 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R Z702 u94 94),Z4930,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5350 u124 124),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u54 Z2561 54),(R Z5715 u124 124),(R u54 Z2561 54),(R u54 Z2561 54)⟩,⟨Z3694,(R Z6406 u88 88),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4280,(R Z6656 u104 104),(R Z164 u20 20)⟩,⟨(R Z968 u67 67),(R Z5093 u20 20),(R Z968 u67 67),(R Z968 u67 67)⟩,⟨(R u7 Z1987 7),(R Z5449 u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2850,(R Z5825 u114 114),Z2850,Z2850⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4762 u20 20) u114 114),(R Z7440 u88 88),(R u7 Z344 7)⟩,⟨Z1206,(R (R Z5187 u20 20) u117 117),Z1206,Z1206⟩,⟨Z2223,Z5559,Z2223,Z2223⟩,⟨(R u121 Z3057 121),Z6004,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u75 Z574 75),(R Z4857 u124 124),(R u75 Z574 75),(R u75 Z574 75)⟩,⟨Z1580,(R Z5286 u114 114),Z1580,Z1580⟩,⟨Z2401,(R Z5647 u117 117),Z2401,Z2401⟩,⟨Z3471,Z6262,Z3471,Z3471⟩⟩,⟨⟨Z782,Z4968,Z782,Z782⟩,⟨Z1808,(R Z5367 u114 114),Z1808,Z1808⟩,⟨Z2644,Z5744,Z2644,Z2644⟩,⟨Z3738,Z6448,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4392,Z6700,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1044,(R Z5119 u20 20),Z1044,Z1044⟩,⟨Z2042,Z5476,Z2042,Z2042⟩,⟨(R u54 Z2881 54),Z5844,(R u54 Z2881 54),(R u54 Z2881 54)⟩⟩,⟨⟨(R u65 Z430 65),Z4789,(R (R Z7707 u88 88) u104 104),(R u65 Z430 65)⟩,⟨(R u121 Z1279 121),Z5209,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2249,(R (R Z5582 u117 117) u124 124),Z2249,Z2249⟩,⟨(R (R Z3233 u61 61) u64 64),Z6042,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z620,(R Z4877 u114 114),Z620,Z620⟩,⟨(R u28 Z1611 28),(R (R Z5308 u117 117) u124 124),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2438,(R Z5669 u100 100),Z2438,Z2438⟩,⟨Z3548,Z6314,Z3548,Z3548⟩⟩,⟨⟨(R Z808 u79 79),(R (R Z5000 u100 100) u124 124),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1829,(R Z5386 u117 117),Z1829,Z1829⟩,⟨Z2667,(R Z5766 u124 124),Z2667,Z2667⟩,⟨Z3789,(R Z6500 u88 88),Z3789,Z3789⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36620 ok36620)
