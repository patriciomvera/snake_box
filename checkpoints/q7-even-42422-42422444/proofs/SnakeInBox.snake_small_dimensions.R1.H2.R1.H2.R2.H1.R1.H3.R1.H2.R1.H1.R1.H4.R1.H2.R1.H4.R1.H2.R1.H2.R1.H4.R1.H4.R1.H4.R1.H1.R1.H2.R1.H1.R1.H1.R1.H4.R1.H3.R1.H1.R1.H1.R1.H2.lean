import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s28967 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3482023) (lf 90117) (lf 90117)) (node (lf 59926672416781) (lf 1008926169741606964) (lf 59926672416781) (lf 59926672416781)) (node (lf 6107619411) (lf 7453367388276404027404) (lf 6107619411) (lf 6107619411)) (lf 13503521126143666995278)) (node (node (lf 1695919) (lf 12483354682) (lf 1695919) (lf 1695919)) (node (lf 94905178124558541550665770) (lf 16107044936) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526426882073) (lf 7453277323980437848090) (lf 66526426882073) (lf 66526426882073)) (lf 16712130791)) (node (node (lf 1677910025) (lf 116558433779736) (lf 1677910025) (lf 1677910025)) (node (lf 98531217821732469624815622) (lf 9150666036628746534988) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 14967070927) (lf 7969903274725300846660) (lf 14967070927) (lf 14967070927)) (lf 3293463)) (node (node (lf 4228128799) (lf 14630469676) (lf 4228128799) (lf 4228128799)) (node (lf 121510062301387) (lf 7453151213295266594824) (lf 121510062301387) (lf 121510062301387)) (lf 135805726941383) (lf 3342663))) (node (node (node (lf 106662426919046) (lf 3375485) (lf 106662426919046) (lf 106662426919046)) (node (lf 62125695672337) (lf 116560447045686) (lf 62125695672337) (lf 62125695672337)) (node (lf 12544308436063486509076) (lf 7453178241490100633620) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 16040911023)) (node (node (lf 5570256915) (lf 15436144742) (lf 5570256915) (lf 5570256915)) (node (lf 4094074909) (lf 123159664394326) (lf 4094074909) (lf 4094074909)) (node (lf 136904298930389) (lf 7674755349754201849888) (lf 136904298930389) (lf 136904298930389)) (lf 16712007896)) (node (node (lf 119307280507017) (lf 8265105198911463276568) (lf 119307280507017) (lf 119307280507017)) (node (lf 44535120453641) (lf 9150639022727563657306) (lf 44535120453641) (lf 44535120453641)) (node (lf 123709890961617) (lf 8560262138778398425162) (lf 123709890961617) (lf 123709890961617)) (lf 3162407)) (node (node (lf 10625756950164750401552) (lf 1117009263874179116) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 5436465227) (lf 7674728314962298044424) (lf 5436465227) (lf 5436465227)) (lf 1621361843598311496) (lf 3244369))) (node (node (node (lf 40133852274697) (lf 954846692946640920) (lf 40133852274697) (lf 40133852274697)) (node (lf 11363716799950764785684) (lf 9150539923744552026166) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 52232641470535) (lf 8560181044298291658772) (lf 52232641470535) (lf 52232641470535)) (lf 132507057660081)) (node (node (lf 83418980732527781374738436) (lf 117656804573256) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 97322144410151951708749891) (lf 131957099724906) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 122610245001371) (lf 7969930279830390702118) (lf 122610245001371) (lf 122610245001371)) (lf 135255903944894)) (node (node (lf 85231410240267290920763402) (lf 136349911810076) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 99135754527527676485861384) (lf 936825696562053132) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 15504007363) (lf 3244337)) (node (node (lf 10847144912192639614982) (lf 12482723892) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14966972619) (lf 5682263784414951669772) (lf 14966972619) (lf 14966972619)) (lf 109412288176133265261609002) (lf 3473755))) (node (node (node (lf 42334217805837) (lf 1105972) (lf 42334217805837) (lf 42334217805837)) (node (lf 855784546461073558) (lf 9150503897146556252218) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9076798002144061571270) (lf 7453277321781414592534) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2023603)) (node (node (lf 84023517546408279848181766) (lf 1117019160754192486) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11953832472922519257092) (lf 1117012562409111624) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1826911) (lf 7969903263730184568880) (lf 1826911) (lf 1826911)) (lf 3195149)) (node (node (lf 15944730714125) (lf 136347495333932) (lf 15944730714125) (lf 15944730714125)) (node (lf 8043708269824413548682) (lf 972881981371777086) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 57731273252903) (lf 3522875)) (node (node (lf 1400875) (lf 119852807815220) (lf 1400875) (lf 1400875)) (node (lf 101553901350691461298487312) (lf 6272586616372495335436) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 7584194667) (lf 3228009)))) (node (node (node (node (lf 155659) (lf 3473779) (lf 155659) (lf 155659)) (node (lf 11879702699) (lf 1053965465221333044) (lf 11879702699) (lf 11879702699)) (node (lf 14295916739) (lf 7674755338759085572108) (lf 14295916739) (lf 14295916739)) (lf 132507192090855)) (node (node (lf 3288473613) (lf 1080966174479351866) (lf 3288473613) (lf 3288473613)) (node (lf 105015911276699) (lf 119860458373196) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426865737) (lf 7674755346455666966554) (lf 66526426865737) (lf 66526426865737)) (lf 2023639)) (node (node (lf 2214797333) (lf 126454038577176) (lf 2214797333) (lf 2214797333)) (node (lf 127008023109831) (lf 9150593983432754987092) (lf 127008023109831) (lf 127008023109831)) (node (lf 53332690018385) (lf 8560262135479863541828) (lf 53332690018385) (lf 53332690018385)) (lf 3244315)) (node (node (lf 6375596059) (lf 16107044908) (lf 6375596059) (lf 6375596059)) (node (lf 130306155323589) (lf 7674521149379438624776) (lf 130306155323589) (lf 130306155323589)) (lf 9076870068535266394310) (lf 3162443))) (node (node (node (lf 1409392645) (lf 3473789) (lf 1409392645) (lf 1409392645)) (node (lf 16174686383) (lf 126456051843126) (lf 16174686383) (lf 16174686383)) (node (lf 119311307415701) (lf 7231844334202947633172) (lf 119311307415701) (lf 119311307415701)) (lf 62129856913457)) (node (node (lf 14161191059) (lf 15704612970) (lf 14161191059) (lf 14161191059)) (node (lf 1432179320012849182) (lf 136353804124246) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 1117015867454570708) (lf 8781559994178788212768) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 892989)) (node (node (lf 119307817394313) (lf 9150593950447406153752) (lf 119307817394313) (lf 119307817394313)) (node (lf 48933703852101) (lf 9150666047623862812768) (lf 48933703852101) (lf 48933703852101)) (lf 1013431976714764496) (lf 3309863)) (node (node (lf 123156108116120) (lf 1053965465221333036) (lf 123156108116120) (lf 123156108116120)) (node (lf 5302214727) (lf 7674737322161552801800) (lf 5302214727) (lf 5302214727)) (lf 16712016103) (lf 3391829))) (node (node (node (lf 9740205143286557491204) (lf 1116976279532273688) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 4228309031) (lf 8265123229802647207990) (lf 4228309031) (lf 4228309031)) (node (lf 103367511405016791359471638) (lf 8560199058696801173524) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 1085498367919390896)) (node (node (lf 117108525703317) (lf 1053954472319729740) (lf 117108525703317) (lf 117108525703317)) (node (lf 15235326147) (lf 981896874993221704) (lf 15235326147) (lf 15235326147)) (node (lf 990912328639266970) (lf 7453376411968333201450) (lf 990912328639266970) (lf 990912328639266970)) (lf 3227907)) (node (node (lf 85232590957989897410068490) (lf 9150503880653881835548) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 58829979639883) (lf 909811794976522266) (lf 58829979639883) (lf 58829979639883)) (lf 1908963) (lf 3375413)) (node (node (lf 1035927981531652230) (lf 13690830900) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040845519) (lf 6493920523659648335884) (lf 16040845519) (lf 16040845519)) (lf 131407546245323) (lf 3277151))) (node (node (node (lf 10470137994) (lf 9328721972) (lf 10470137994) (lf 10470137994)) (node (lf 1107989974220062870) (lf 9150566947541339553850) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9076798002144061472918) (lf 8191264178321450680342) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 135255098540210)) (node (node (lf 118209782161559) (lf 85772107743256) (lf 118209782161559) (lf 118209782161559)) (node (lf 14295867589) (lf 1080992560946430024) (lf 14295867589) (lf 14295867589)) (node (lf 53332690001951) (lf 7453367415764194721854) (lf 53332690001951) (lf 53332690001951)) (lf 3211535)) (node (node (lf 88521223397525) (lf 963870381587218476) (lf 88521223397525) (lf 88521223397525)) (node (lf 8634058124478159274122) (lf 972886379418288198) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 108203214782563847118798918) (lf 3277119)) (node (node (lf 10994736881380117200906) (lf 136347495497780) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 132505178595533) (lf 7453178237092054122508) (lf 132505178595533) (lf 132505178595533)) (lf 7584194605) (lf 3441003)))) (node (node (node (node (lf 548883) (lf 3375481) (lf 548883) (lf 548883)) (node (lf 11745452199) (lf 1080992560946430004) (lf 11745452199) (lf 11745452199)) (node (lf 14430134419) (lf 8781559983183671934988) (lf 14430134419) (lf 14430134419)) (lf 16175194343)) (node (node (lf 5435957257) (lf 13691347020) (lf 5435957257) (lf 5435957257)) (node (lf 104466155454618) (lf 136353133035596) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332287234073) (lf 8781559990880253329434) (lf 53332287234073) (lf 53332287234073)) (lf 16577650871)) (node (node (lf 2214797321) (lf 918817891968155672) (lf 2214797321) (lf 2214797321)) (node (lf 1035945575865442438) (lf 9150666041026793046100) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1585320401457315920) (lf 8781560015069509140550) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3473693)) (node (node (lf 1318945) (lf 136347495497772) (lf 1318945) (lf 1318945)) (node (lf 130305886822541) (lf 7453205256490795139080) (lf 130305886822541) (lf 130305886822541)) (lf 9076870068535266164902) (lf 3342667))) (node (node (node (lf 188423) (lf 9060286475) (lf 188423) (lf 188423)) (node (lf 3959857203) (lf 963870381587365942) (lf 3959857203) (lf 3959857203)) (node (lf 972894631594852500) (lf 7453250299084138692628) (lf 972894631594852500) (lf 972894631594852500)) (lf 13577312605488510795824)) (node (node (lf 12013756563) (lf 16643981319) (lf 12013756563) (lf 12013756563)) (node (lf 12819325111) (lf 136354072559706) (lf 12819325111) (lf 12819325111)) (node (lf 12765696389844703002698) (lf 7453367402570055188518) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 16577847519)) (node (node (lf 972865490711134344) (lf 10469408796) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 48933166948361) (lf 882780302010253320) (lf 48933166948361) (lf 48933166948361)) (lf 1013430876934635680) (lf 3244331)) (node (node (lf 3422871587) (lf 1117021358502264876) (lf 3422871587) (lf 3422871587)) (node (lf 7449731143) (lf 7969903241739952013320) (lf 7449731143) (lf 7449731143)) (lf 16712016103) (lf 3539285))) (node (node (node (lf 221195) (lf 1116978478823964700) (lf 221195) (lf 221195)) (node (lf 7986405399) (lf 9150639002936354357302) (lf 7986405399) (lf 7986405399)) (node (lf 119311441649815) (lf 8191327227616722354196) (lf 119311441649815) (lf 119311441649815)) (lf 974931)) (node (node (lf 116558702772373) (lf 1008922873824018516) (lf 116558702772373) (lf 116558702772373)) (node (lf 14161633475) (lf 1117004865827602504) (lf 14161633475) (lf 14161633475)) (node (lf 14832853197) (lf 8191264189316566958122) (lf 14832853197) (lf 14832853197)) (lf 3482023)) (node (node (lf 120409073868947) (lf 9150593952646429409308) (lf 120409073868947) (lf 120409073868947)) (node (lf 99740291233317385788735498) (lf 909818392046288934) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1941737) (lf 3178809)) (node (node (lf 11879637129) (lf 15033172020) (lf 11879637129) (lf 11879637129)) (node (lf 62127843434569) (lf 7453151215494289850380) (lf 62127843434569) (lf 62127843434569)) (lf 131407411765419) (lf 3440993))) (node (node (node (lf 253969) (lf 136348502523956) (lf 253969) (lf 253969)) (node (lf 8120623129) (lf 9150666026733141884986) (lf 8120623129) (lf 8120623129)) (node (lf 48934106603593) (lf 6125039693076896153626) (lf 48934106603593) (lf 48934106603593)) (lf 2023543)) (node (node (lf 963870386017198214) (lf 1008889885857579032) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 56629748359235) (lf 9150539935839179931724) (lf 56629748359235) (lf 56629748359235)) (node (lf 12913153249393488019486) (lf 8191264200311683235902) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3326223)) (node (node (lf 121506572181645) (lf 1080963973643681836) (lf 121506572181645) (lf 121506572181645)) (node (lf 59928551710789) (lf 999917872787210328) (lf 59928551710789) (lf 59928551710789)) (lf 128108608643271) (lf 3457347)) (node (node (lf 1053944579064422538) (lf 1053954470104891444) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 131955422773452) (lf 7231844329804901122060) (lf 131955422773452) (lf 131955422773452)) (lf 15906726093) (lf 3260783)))) (node (node (node (node (lf 1597575) (lf 3473785) (lf 1597575) (lf 1597575)) (node (lf 16040452263) (lf 8264979114614571089974) (lf 16040452263) (lf 16040452263)) (node (lf 48933972254741) (lf 6272586620770541846548) (lf 48933972254741) (lf 48933972254741)) (lf 16040943847)) (node (node (lf 1204243) (lf 14362435670) (lf 1204243) (lf 1204243)) (node (lf 4094124085) (lf 128657088397396) (lf 4094124085) (lf 4094124085)) (node (lf 136903762043093) (lf 7453340377673756033056) (lf 136903762043093) (lf 136903762043093)) (lf 136905708339416)) (node (node (lf 84122774184073) (lf 1053925882802536472) (lf 84122774184073) (lf 84122774184073)) (node (lf 57729259987013) (lf 9150639020528540401750) (lf 57729259987013) (lf 57729259987013)) (node (lf 123710025212065) (lf 8560262136579375169606) (lf 123710025212065) (lf 123710025212065)) (lf 3211553)) (node (node (lf 10625473221738958618640) (lf 1080976068271767596) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 8707854109071898132620) (lf 7453277314084833198088) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 62129454243913) (lf 3490125))) (node (node (node (lf 1237127) (lf 10201653272) (lf 1237127) (lf 1237127)) (node (lf 12550824083) (lf 8633995060882726027318) (lf 12550824083) (lf 12550824083)) (node (lf 48934106587159) (lf 7674728321559367811092) (lf 48934106587159) (lf 48934106587159)) (lf 132507192074449)) (node (node (lf 46732801155093) (lf 112155286896647) (lf 46732801155093) (lf 46732801155093)) (node (lf 1597507) (lf 136354475212896) (lf 1597507) (lf 1597507)) (node (lf 122610379350171) (lf 7969903258232626429990) (lf 122610379350171) (lf 122610379350171)) (lf 16510730462)) (node (node (lf 32437539397651) (lf 102265050841116) (lf 32437539397651) (lf 32437539397651)) (node (lf 57729796874249) (lf 666609718919331852) (lf 57729796874249) (lf 57729796874249)) (lf 1892579) (lf 3457325)) (node (node (lf 56628540137507) (lf 1008906378532012084) (lf 56628540137507) (lf 56628540137507)) (node (lf 14027448519) (lf 7969930263337716285448) (lf 14027448519) (lf 14027448519)) (lf 1925227) (lf 3490135))) (node (node (node (lf 1269899) (lf 128652189450284) (lf 1269899) (lf 1269899)) (node (lf 105015642742935) (lf 123157785346106) (lf 105015642742935) (lf 105015642742935)) (node (lf 118211661586583) (lf 7453205264187376533526) (lf 118211661586583) (lf 118211661586583)) (lf 811059)) (node (node (lf 47832447000599) (lf 1008923973604081750) (lf 47832447000599) (lf 47832447000599)) (node (lf 46734143692867) (lf 1117009263874179144) (lf 46734143692867) (lf 46734143692867)) (node (lf 15101304989) (lf 7453340386469849055280) (lf 15101304989) (lf 15101304989)) (lf 3227913)) (node (node (lf 981886983751221386) (lf 426028) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 129206375243971) (lf 909820591472197674) (lf 129206375243971) (lf 129206375243971)) (lf 57731273482279) (lf 3359035)) (node (node (lf 1908913) (lf 16643981364) (lf 1908913) (lf 1908913)) (node (lf 62128917192781) (lf 8559955859918876213260) (lf 62128917192781) (lf 62128917192781)) (lf 1071986469458493610) (lf 3408231))) (node (node (node (lf 1433739) (lf 12214255627) (lf 1433739) (lf 1433739)) (node (lf 34638710399003) (lf 14630469704) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526963769431) (lf 7305631313796454940698) (lf 66526963769431) (lf 66526963769431)) (lf 7986798679)) (node (node (lf 1677910037) (lf 8264961083723387158552) (lf 1677910037) (lf 1677910037)) (node (lf 56630151012419) (lf 9150593979034708475980) (lf 56630151012419) (lf 56630151012419)) (node (lf 15101321435) (lf 7674737355146901635140) (lf 15101321435) (lf 15101321435)) (lf 3162391)) (node (node (lf 990878240020267148) (lf 589868) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12249124497688531386380) (lf 7453115184498247565320) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 128108608413863) (lf 3211591)) (node (node (lf 59926672416811) (lf 1117009263874179124) (lf 59926672416811) (lf 59926672416811)) (node (lf 1728595) (lf 7305676342096147333132) (lf 1728595) (lf 1728595)) (lf 1957999) (lf 3375473))))) (node (node (node (node (node (lf 155653) (lf 3359091) (lf 155653) (lf 155653)) (node (lf 11068532865974057410602) (lf 1053962166686400564) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 6107586627) (lf 7969876222341210996748) (lf 6107586627) (lf 6107586627)) (lf 1648379043718709326)) (node (node (lf 113261375733894) (lf 12483387450) (lf 113261375733894) (lf 113261375733894)) (node (lf 94905178124558541550665754) (lf 16643981384) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332287332425) (lf 7453340374375221149722) (lf 53332287332425) (lf 53332287332425)) (lf 16712130775)) (node (node (lf 48929945346057) (lf 117657945423896) (lf 48929945346057) (lf 48929945346057)) (node (lf 98531217821735768226848774) (lf 8265105231896812109908) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 14967038159) (lf 8560199085085080240196) (lf 14967038159) (lf 14967038159)) (lf 3326231)) (node (node (lf 6375612447) (lf 15033172012) (lf 6375612447) (lf 6375612447)) (node (lf 130306155323595) (lf 7969660047360073564168) (lf 130306155323595) (lf 130306155323595)) (lf 135805726941351) (lf 3408201))) (node (node (node (lf 872488965) (lf 3391869) (lf 872488965) (lf 872488965)) (node (lf 167129056116752) (lf 117659958689846) (lf 167129056116752) (lf 167129056116752)) (node (lf 119311307530437) (lf 6125039689778361270292) (lf 119311307530437) (lf 119311307530437)) (lf 8855513644349823500462)) (node (node (lf 10134659219) (lf 15435874315) (lf 10134659219) (lf 10134659219)) (node (lf 4094009373) (lf 126458199326806) (lf 4094009373) (lf 4094009373)) (node (lf 123709622493337) (lf 7969903254934091546656) (lf 123709622493337) (lf 123709622493337)) (lf 1007723)) (node (node (lf 88520954912905) (lf 9150548914451132366872) (lf 88520954912905) (lf 88520954912905)) (node (lf 57730333745223) (lf 9150666044325327929434) (lf 57730333745223) (lf 57730333745223)) (node (lf 123709890961569) (lf 8781695125257353756746) (lf 123709890961569) (lf 123709890961569)) (lf 3211559)) (node (node (lf 123705863938201) (lf 1080981565829988396) (lf 123705863938201) (lf 123705863938201)) (node (lf 5436465223) (lf 7969876220142187741192) (lf 5436465223) (lf 5436465223)) (lf 13282196226605860044872) (lf 3293521))) (node (node (node (lf 9739988966106397196292) (lf 963853892201398296) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1499191) (lf 8265105215404137693238) (lf 1499191) (lf 1499191)) (node (lf 52232641372183) (lf 7674755343157132083220) (lf 52232641372183) (lf 52232641372183)) (lf 132506789224625)) (node (node (lf 86321931657363) (lf 123154362794056) (lf 86321931657363) (lf 86321931657363)) (node (lf 13356277955) (lf 136355146301546) (lf 13356277955) (lf 13356277955)) (node (lf 999920078253867210) (lf 7453277332776530870314) (lf 999920078253867210) (lf 999920078253867210)) (lf 3162371)) (node (node (lf 85232590831888008332066826) (lf 918820090991411228) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1663051) (lf 972854493581082636) (lf 1663051) (lf 1663051)) (lf 15772442819) (lf 3260721)) (node (node (lf 12282355879) (lf 1008908577555300404) (lf 12282355879) (lf 12282355879)) (node (lf 16040714443) (lf 5903624713299868942348) (lf 16040714443) (lf 16040714443)) (lf 109412288176133265261412394) (lf 3490139))) (node (node (node (lf 80999653353768227677749252) (lf 425995) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1107989974220161190) (lf 7896161328929044070458) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8191327264458147414166) (lf 7453340372176197894166) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1859795)) (node (node (lf 84023517546408279781031942) (lf 1080992562758418538) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 117111747289283) (lf 1117015860944044104) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332690034775) (lf 8191264192615101841456) (lf 53332690034775) (lf 53332690034775)) (lf 3244301)) (node (node (lf 18143888187405) (lf 12214255660) (lf 18143888187405) (lf 18143888187405)) (node (lf 8634004080183119200394) (lf 891820486613844036) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 56631493189671) (lf 3162431)) (node (node (lf 58827831877675) (lf 123151745351732) (lf 58827831877675) (lf 58827831877675)) (node (lf 101553901350691461298454544) (lf 7010456379322219577356) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 7315742797) (lf 3309929)))) (node (node (node (node (lf 286731) (lf 3506547) (lf 286731) (lf 286731)) (node (lf 11879702695) (lf 1080987063388209204) (lf 11879702695) (lf 11879702695)) (node (lf 14295916691) (lf 7969903243938975268876) (lf 14295916691) (lf 14295916691)) (lf 16175194347)) (node (node (lf 5435957261) (lf 1116994971498381370) (lf 5435957261) (lf 5435957261)) (node (lf 105015911211163) (lf 123158993305676) (lf 105015911211163) (lf 105015911211163)) (node (lf 48933972287513) (lf 7969903251635556663322) (lf 48933972287513) (lf 48933972287513)) (lf 2023607)) (node (node (lf 1677893641) (lf 128653061865496) (lf 1677893641) (lf 1677893641)) (node (lf 963883583311200390) (lf 9150621005030519259220) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 53332690018337) (lf 7674755370644922777670) (lf 53332690018337) (lf 53332690018337)) (lf 3277083)) (node (node (lf 4228112407) (lf 16643981356) (lf 4228112407) (lf 4228112407)) (node (lf 114912724033677) (lf 7969669054559328321544) (lf 114912724033677) (lf 114912724033677)) (lf 9076870068535266394278) (lf 3195211))) (node (node (node (lf 4630618117) (lf 3506557) (lf 4630618117) (lf 4630618117)) (node (lf 16107577518) (lf 128655075131446) (lf 16107577518) (lf 16107577518)) (node (lf 121510330671253) (lf 7305631310497920057364) (lf 121510330671253) (lf 121510330671253)) (lf 62129856716849)) (node (node (lf 10403111059) (lf 16107044871) (lf 10403111059) (lf 10403111059)) (node (lf 174826577149982) (lf 123159932829786) (lf 174826577149982) (lf 174826577149982)) (node (lf 1117015867454570648) (lf 7453250308979743342630) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 1711434936395595836)) (node (node (lf 720660063086346376) (lf 8855491081263790243864) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 57729796874309) (lf 9150639029324633423974) (lf 57729796874309) (lf 57729796874309)) (lf 1013431976714764448) (lf 3326247)) (node (node (lf 15033704604) (lf 1117015860944044076) (lf 15033704604) (lf 15033704604)) (node (lf 6375989323) (lf 7969885227341442498568) (lf 6375989323) (lf 6375989323)) (lf 1908967) (lf 3424597))) (node (node (node (lf 9740205143287027277830) (lf 10470088732) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 4228309015) (lf 9150566945342316298294) (lf 4228309015) (lf 4228309015)) (node (lf 119311441748119) (lf 8781559987581718446100) (lf 119311441748119) (lf 119311441748119)) (lf 1085498367650955440)) (node (node (lf 85772108734610) (lf 1080976070084001868) (lf 85772108734610) (lf 85772108734610)) (node (lf 13624729795) (lf 1008918473160097864) (lf 13624729795) (lf 13624729795)) (node (lf 999919527894007962) (lf 8560181056392919564330) (lf 999919527894007962) (lf 999919527894007962)) (lf 3252619)) (node (node (lf 102814874558611) (lf 9150539909450900865052) (lf 102814874558611) (lf 102814874558611)) (node (lf 99739700883462732043010058) (lf 909811795379175450) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 15906660549) (lf 3424565)) (node (node (lf 1450151) (lf 14227767348) (lf 1450151) (lf 1450151)) (node (lf 1712209) (lf 7010429357724455305228) (lf 1712209) (lf 1712209)) (lf 131407546245291) (lf 3318163))) (node (node (node (lf 13691363466) (lf 123154362794036) (lf 13691363466) (lf 13691363466)) (node (lf 9076653868811560468630) (lf 9150593969139103825978) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 8560199059796312801302) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 991349)) (node (node (lf 118209782145171) (lf 10200907800) (lf 118209782145171) (lf 118209782145171)) (node (lf 116561924366530) (lf 1117021358502264904) (lf 116561924366530) (lf 116561924366530)) (node (lf 52232909938767) (lf 7453376422963449479230) (lf 52232909938767) (lf 52232909938767)) (lf 3244303)) (node (node (lf 88521223348365) (lf 981884780365135916) (lf 88521223348365) (lf 88521223348365)) (node (lf 1679437) (lf 972888578441543754) (lf 1679437) (lf 1679437)) (lf 108203214782563847118798886) (lf 3309887)) (node (node (lf 129205167055019) (lf 963882476215304244) (lf 129205167055019) (lf 129205167055019)) (node (lf 132506252353743) (lf 6125039685380314759180) (lf 132506252353743) (lf 132506252353743)) (lf 7315497005) (lf 3457387)))) (node (node (node (node (lf 548899) (lf 3408249) (lf 548899) (lf 548899)) (node (lf 12819226795) (lf 1117021358502264884) (lf 12819226795) (lf 12819226795)) (node (lf 14698569923) (lf 7453160227091591118868) (lf 14698569923) (lf 14698569923)) (lf 132507192058031)) (node (node (lf 3288604689) (lf 14228185172) (lf 3288604689) (lf 3288604689)) (node (lf 104466155389082) (lf 117661971955796) (lf 104466155389082) (lf 104466155389082)) (node (lf 66526963769369) (lf 7453232291282698944544) (lf 66526963769369) (lf 66526963769369)) (lf 2039929)) (node (node (lf 5972959257) (lf 954846689523990552) (lf 5972959257) (lf 5972959257)) (node (lf 8486466157489704943750) (lf 9150566962934502342742) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1585320401457250336) (lf 7969930297422576746566) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3490077)) (node (node (lf 53328528777241) (lf 954875276826345516) (lf 53328528777241) (lf 53328528777241)) (node (lf 8707854109071898132676) (lf 7674566185375712411656) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 9076870067985174806694) (lf 3391821))) (node (node (node (lf 319495) (lf 83571943833624) (lf 319495) (lf 319495)) (node (lf 3959873587) (lf 1008906378532159542) (lf 3959873587) (lf 3959873587)) (node (lf 990909030104334484) (lf 7453277320681902964756) (lf 990909030104334484) (lf 990909030104334484)) (lf 13577312604388730732592)) (node (node (lf 14161240211) (lf 16644104312) (lf 14161240211) (lf 14161240211)) (node (lf 12819325103) (lf 126458870415456) (lf 12819325103) (lf 12819325103)) (node (lf 12765696389844703002650) (lf 7453376409769309945894) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 16577847487)) (node (node (lf 972865490711117960) (lf 1116978477548339228) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 57729259970569) (lf 909801899371872264) (lf 57729259970569) (lf 57729259970569)) (lf 1859683) (lf 3260715)) (node (node (lf 6644097059) (lf 1117024657037197356) (lf 6644097059) (lf 6644097059)) (node (lf 7449862223) (lf 8191264170624869285896) (lf 7449862223) (lf 7449862223)) (lf 16712081641) (lf 3359063))) (node (node (node (lf 352267) (lf 1105964) (lf 352267) (lf 352267)) (node (lf 34638307581975) (lf 9150666024534118629430) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804250415255) (lf 8560262109091584475156) (lf 135804250415255) (lf 135804250415255)) (lf 974899)) (node (node (lf 1237015) (lf 1008922874092453972) (lf 1237015) (lf 1237015)) (node (lf 15235375299) (lf 963886874261880904) (lf 15235375299) (lf 15235375299)) (node (lf 14832853149) (lf 8560199070791429079082) (lf 14832853149) (lf 14832853149)) (lf 3514795)) (node (node (lf 837755303000948874) (lf 9150620974244193681436) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 113813212455107) (lf 909818392448942118) (lf 113813212455107) (lf 113813212455107)) (lf 1908933) (lf 3227961)) (node (node (lf 15637815463) (lf 15435874356) (lf 15637815463) (lf 15637815463)) (node (lf 62128917192783) (lf 7674512144379207122956) (lf 62128917192783) (lf 62128917192783)) (lf 129207851638955) (lf 3490145))) (node (node (node (lf 647185) (lf 136348770959412) (lf 647185) (lf 647185)) (node (lf 8120606745) (lf 13690830920) (lf 8120606745) (lf 8120606745)) (node (lf 66526426882133) (lf 6272613645666841002010) (lf 66526426882133) (lf 66526426882133)) (lf 8121147495)) (node (node (lf 963870385950048390) (lf 1080947480969248792) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 47834058006599) (lf 9150548943038434689100) (lf 47834058006599) (lf 47834058006599)) (node (lf 12913148743045081579550) (lf 8560199081786545356862) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3178773)) (node (node (lf 720662262378037388) (lf 1116992771199516716) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 42336231399437) (lf 5460866824533992112136) (lf 42336231399437) (lf 42336231399437)) (lf 131407277777095) (lf 3195205)) (node (node (lf 128655344099466) (lf 1080976068271767604) (lf 128655344099466) (lf 128655344099466)) (node (lf 1080987069898670284) (lf 7305631306099873546252) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 1974509) (lf 3285391)))) (node (node (node (node (lf 1204363) (lf 3506553) (lf 1204363) (lf 1204363)) (node (lf 16040583343) (lf 9150422830154240180278) (lf 16040583343) (lf 16040583343)) (node (lf 12544308436063486623812) (lf 7010456383720266088468) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 16040943823)) (node (node (lf 1543675923) (lf 14630838362) (lf 1543675923) (lf 1543675923)) (node (lf 4094124077) (lf 131955623329876) (lf 4094124077) (lf 4094124077)) (node (lf 119311441764505) (lf 7453367399271520305184) (lf 119311441764505) (lf 119311441764505)) (lf 16712122600)) (node (node (lf 119307280507029) (lf 1116976278525247512) (lf 119307280507029) (lf 119307280507029)) (node (lf 40136939708425) (lf 9150666042126304673878) (lf 40136939708425) (lf 40136939708425)) (node (lf 123710025179345) (lf 7969930299621600002122) (lf 123710025179345) (lf 123710025179345)) (lf 3244321)) (node (node (lf 87046200935750735069642768) (lf 1117004865827602476) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8707854107422429315212) (lf 7453340364479616499720) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 66527500755017) (lf 3408207))) (node (node (node (lf 1368199) (lf 10201686040) (lf 1368199) (lf 1368199)) (node (lf 102266796662930) (lf 8855355989767643299894) (lf 102266796662930) (lf 102266796662930)) (node (lf 52232775721031) (lf 7969876226739257507860) (lf 52232775721031) (lf 52232775721031)) (lf 132507192074417)) (node (node (lf 46732801187861) (lf 112159514787912) (lf 46732801187861) (lf 46732801187861)) (node (lf 4765294659) (lf 128658296356966) (lf 4765294659) (lf 4765294659)) (node (lf 121510733373595) (lf 8191264187117543702566) (lf 121510733373595) (lf 121510733373595)) (lf 16510730430)) (node (node (lf 50031738724379) (lf 9150422815860589019164) (lf 50031738724379) (lf 50031738724379)) (node (lf 57730333745161) (lf 909804098395127820) (lf 57730333745161) (lf 57730333745161)) (lf 1925347) (lf 3522861)) (node (node (lf 1324087979878400006) (lf 1035927976698888244) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 14966989007) (lf 8560226073697495678984) (lf 14966989007) (lf 14966989007)) (lf 59930564976683) (lf 3359067))) (node (node (node (lf 1400971) (lf 131950724382764) (lf 1400971) (lf 1400971)) (node (lf 135802505322663) (lf 126456320278586) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609976533143) (lf 7674566193072293806102) (lf 122609976533143) (lf 122609976533143)) (lf 111830139851395718072385586)) (node (node (lf 84022336846697872777953286) (lf 1117010364661170262) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 46734412128323) (lf 1008923970718318664) (lf 46734412128323) (lf 46734412128323)) (node (lf 14832804045) (lf 7453367408067613327408) (lf 14832804045) (lf 14832804045)) (lf 3260681)) (node (node (lf 1286173) (lf 112155286732844) (lf 1286173) (lf 1286173)) (node (lf 129207314784459) (lf 936842188833816618) (lf 129207314784459) (lf 129207314784459)) (lf 61029942616135) (lf 3391803)) (node (node (lf 1908873) (lf 112155286896692) (lf 1908873) (lf 1908873)) (node (lf 62128917192777) (lf 8781316788803793485836) (lf 62128917192777) (lf 62128917192777)) (lf 1062978719843958954) (lf 3424615))) (node (node (node (lf 1695883) (lf 12214951990) (lf 1695883) (lf 1695883)) (node (lf 33539064422427) (lf 15033172040) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332287348761) (lf 7453205266386399789082) (lf 53332287348761) (lf 53332287348761)) (lf 7986798647)) (node (node (lf 18143619768329) (lf 8633895965198249279512) (lf 18143619768329) (lf 18143619768329)) (node (lf 56630687948871) (lf 9150621000632472748108) (lf 56630687948871) (lf 56630687948871)) (node (lf 15101321431) (lf 7969885260326791331908) (lf 15101321431) (lf 15101321431)) (lf 3211543)) (node (node (lf 990879889489035404) (lf 13690830892) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12249124496039062568972) (lf 5534689829625983565832) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 131407143526599) (lf 3227975)) (node (node (lf 33538124898317) (lf 1008923970718318644) (lf 33538124898317) (lf 33538124898317)) (node (lf 5839167571) (lf 7453250294686092181516) (lf 5839167571) (lf 5839167571)) (lf 62129856929895) (lf 3408241))))) (node (node (node (node (node (lf 286725) (lf 3391859) (lf 286725) (lf 286725)) (node (lf 11068532865973856059404) (lf 1080983764853276724) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14430150867) (lf 7453376395475658784780) (lf 14430150867) (lf 14430150867)) (lf 1648379043718676558)) (node (node (lf 1140957193) (lf 981886982677020730) (lf 1140957193) (lf 1140957193)) (node (lf 94905178115550791936065562) (lf 116561923440716) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66526963769429) (lf 7453367395972985421850) (lf 66526963769429) (lf 66526963769429)) (lf 16712130743)) (node (node (lf 5972893719) (lf 119856968712216) (lf 5972893719) (lf 5972893719)) (node (lf 98531217821735768159698950) (lf 9150548947436481200212) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1008928926708973774) (lf 7969930296323065118788) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3162395)) (node (node (lf 2080595991) (lf 15435874348) (lf 2080595991) (lf 2080595991)) (node (lf 112713566560397) (lf 8559955857719852957704) (lf 112713566560397) (lf 112713566560397)) (lf 131407143297191) (lf 3457353))) (node (node (node (lf 1409359877) (lf 3416479) (lf 1409359877) (lf 1409359877)) (node (lf 1369155862660481040) (lf 119858981978166) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 119311307530389) (lf 6272613642368306118676) (lf 119311307530389) (lf 119311307530389)) (lf 1974385)) (node (node (lf 10403094675) (lf 15436177510) (lf 10403094675) (lf 10403094675)) (node (lf 1564735) (lf 128657222615126) (lf 1564735) (lf 1564735)) (node (lf 136903762026649) (lf 8191264183819008819232) (lf 136903762026649) (lf 136903762026649)) (lf 1007707)) (node (node (lf 119307817394325) (lf 8634058094784834912280) (lf 119307817394325) (lf 119307817394325)) (node (lf 48933166964745) (lf 9150621011627589025888) (lf 48933166964745) (lf 48933166964745)) (node (lf 123709890896033) (lf 8560262142076933308496) (lf 123709890896033) (lf 123709890896033)) (lf 3227943)) (node (node (lf 10805805208) (lf 1117010363385823276) (lf 10805805208) (lf 10805805208)) (node (lf 6376005711) (lf 8560172030501967134728) (lf 6376005711) (lf 6376005711)) (lf 1621361844068098120) (lf 3342673))) (node (node (node (lf 79791760533807327459983364) (lf 1008889888475185176) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3691405351) (lf 8486466144289054965814) (lf 3691405351) (lf 3691405351)) (node (lf 103367511432038939215151174) (lf 7969903248337021779988) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1085498367919587536)) (node (node (lf 117108257235091) (lf 126452897726536) (lf 117108257235091) (lf 117108257235091)) (node (lf 13624713411) (lf 136355548954736) (lf 13624713411) (lf 13624713411)) (node (lf 999920078253867162) (lf 7453340383171314171946) (lf 999920078253867162) (lf 999920078253867162)) (lf 3187075)) (node (node (lf 85232590957989897477251082) (lf 1053928081825792028) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 58829174317131) (lf 972858891627593748) (lf 58829174317131) (lf 58829174317131)) (lf 15906709731) (lf 3309873)) (node (node (lf 15503581351) (lf 1116994970222805044) (lf 15503581351) (lf 15503581351)) (node (lf 14966972615) (lf 6124985642184786214924) (lf 14966972615) (lf 14966972615)) (lf 109412288167125515646877738) (lf 3211615))) (node (node (node (lf 81000833945388945089052676) (lf 1138740) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1107989974220161174) (lf 9150539925943575281722) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9076798002144061571222) (lf 7674755344256643710998) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1859763)) (node (node (lf 100615582834835) (lf 1117021359777448042) (lf 100615582834835) (lf 100615582834835)) (node (lf 13758931139) (lf 1053968763756265544) (lf 13758931139) (lf 13758931139)) (node (lf 53332690034767) (lf 8560199074089963962416) (lf 53332690034767) (lf 53332690034767)) (lf 3293453)) (node (node (lf 10478020865789331144716) (lf 100060390408236) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8634058124478226456714) (lf 936856482887630916) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 61029808136231) (lf 3211583)) (node (node (lf 10994736873683535806474) (lf 128649974579252) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 101553901350691461164236816) (lf 7231817308207136849932) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 7315742765) (lf 3342697)))) (node (node (node (node (lf 548875) (lf 3539315) (lf 548875) (lf 548875)) (node (lf 12819243183) (lf 1117015860944044084) (lf 12819243183) (lf 12819243183)) (node (lf 14698602707) (lf 8191264172823892541452) (lf 14698602707) (lf 14698602707)) (lf 132507192090831)) (node (node (lf 2214731785) (lf 1105992) (lf 2214731785) (lf 2214731785)) (node (lf 102816351084699) (lf 128656551526476) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526426865689) (lf 8191264180520473935898) (lf 66526426865689) (lf 66526426865689)) (lf 16577781975)) (node (node (lf 48929945329673) (lf 131951596797976) (lf 48929945329673) (lf 48929945329673)) (node (lf 1035941177349128326) (lf 8855491114249139077204) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 53332689952801) (lf 8191264204709729747014) (lf 53332689952801) (lf 53332689952801)) (lf 3293467)) (node (node (lf 6375596055) (lf 128649974579244) (lf 6375596055) (lf 6375596055)) (node (lf 121510062301325) (lf 5903651732698609958920) (lf 121510062301325) (lf 121510062301325)) (lf 8781695141208057757862) (lf 3244363))) (node (node (node (lf 4630683653) (lf 3539325) (lf 4630683653) (lf 4630683653)) (node (lf 1466419) (lf 131953610063926) (lf 1466419) (lf 1466419)) (node (lf 990910679573217476) (lf 7453205263087864905748) (lf 990910679573217476) (lf 990910679573217476)) (lf 62129454063665)) (node (node (lf 12013723795) (lf 16107233392) (lf 12013723795) (lf 12013723795)) (node (lf 174826577117214) (lf 128657491050586) (lf 174826577117214) (lf 174826577117214)) (node (lf 1794139) (lf 7453277330577507614758) (lf 1794139) (lf 1794139)) (lf 1941725)) (node (node (lf 972865490711134356) (lf 9150638986443679940632) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 44535120437257) (lf 9150666050922397696102) (lf 44535120437257) (lf 44535120437257)) (lf 1013431976714698912) (lf 3162411)) (node (node (lf 15033704600) (lf 1117019159478976556) (lf 15033704600) (lf 15033704600)) (node (lf 7449731147) (lf 8560181037701221892104) (lf 7449731147) (lf 7449731147)) (lf 136905372803303) (lf 3473749))) (node (node (node (lf 10201669766) (lf 85771235688476) (lf 10201669766) (lf 10201669766)) (node (lf 3691307031) (lf 8634085132875273601078) (lf 3691307031) (lf 3691307031)) (node (lf 122610110881991) (lf 7969930269934786052116) (lf 122610110881991) (lf 122610110881991)) (lf 1085497268139327664)) (node (node (lf 116558434312338) (lf 1117004867103031372) (lf 116558434312338) (lf 116558434312338)) (node (lf 14161600707) (lf 1053954470104891464) (lf 14161600707) (lf 14161600707)) (node (lf 15101305051) (lf 7674755355251759988778) (lf 15101305051) (lf 15101305051)) (lf 3293443)) (node (node (lf 120407060603027) (lf 9150548916650155622428) (lf 120407060603027) (lf 120407060603027)) (node (lf 99740291179273090748661770) (lf 909815093511405600) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1859781) (lf 3473717)) (node (node (lf 1368201) (lf 14362001460) (lf 1368201) (lf 1368201)) (node (lf 53331750412365) (lf 7231790286609372577804) (lf 53331750412365) (lf 53331750412365)) (lf 131407411962059) (lf 3375457))) (node (node (node (lf 112160656171146) (lf 123154631229492) (lf 112160656171146) (lf 112160656171146)) (node (lf 3691421721) (lf 9150620990736868098106) (lf 3691421721) (lf 3691421721)) (node (lf 1777753) (lf 8781559988681230073878) (lf 1777753) (lf 1777753)) (lf 958549)) (node (node (lf 819738705199775878) (lf 10200973336) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1630279) (lf 1117024657037197384) (lf 1630279) (lf 1630279)) (node (lf 105784551419033653416149022) (lf 7674755366246876266558) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3260687)) (node (node (lf 121506840682645) (lf 1008906378532012076) (lf 121506840682645) (lf 121506840682645)) (node (lf 44535388921925) (lf 972891876976427088) (lf 44535388921925) (lf 44535388921925)) (lf 108203214755541699262988326) (lf 3350935)) (node (node (lf 102266259726474) (lf 981896874993221684) (lf 102266259726474) (lf 102266259726474)) (node (lf 132506252353741) (lf 6272613637970259607564) (lf 132506252353741) (lf 132506252353741)) (lf 16175177963) (lf 3162479)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424633) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16040452267) (lf 1117024657037197364) (lf 16040452267) (lf 16040452267)) (node (lf 14698569875) (lf 7969669061156398088212) (lf 14698569875) (lf 14698569875)) (lf 16175194319)) (node (node (lf 5436088337) (lf 14228217940) (lf 5436088337) (lf 5436088337)) (node (lf 102816283967642) (lf 119860995244116) (lf 102816283967642) (lf 102816283967642)) (node (lf 66526426767385) (lf 7453250305681208459296) (lf 66526426767385) (lf 66526426767385)) (lf 8121032793)) (node (node (lf 5972893705) (lf 963853888912949272) (lf 5972893705) (lf 5972893705)) (node (lf 44535120453701) (lf 9150593984532266614870) (lf 44535120453701) (lf 44535120453701)) (node (lf 1585320401054597152) (lf 8560226107782356140102) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3522845)) (node (node (lf 53328528777233) (lf 1008918473160097836) (lf 53328528777233) (lf 53328528777233)) (node (lf 8117504253868195217548) (lf 7453232278088559411208) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1908841) (lf 3440973))) (node (node (node (lf 581639) (lf 819738704125280280) (lf 581639) (lf 581639)) (node (lf 12550856883) (lf 1116992771199664182) (lf 12550856883) (lf 12550856883)) (node (lf 990910679573102740) (lf 7453340371076686266388) (lf 990910679573102740) (lf 990910679573102740)) (lf 132507192107217)) (node (node (lf 7748434236364146507923) (lf 16643981323) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819292335) (lf 128657893703776) (lf 12819292335) (lf 12819292335)) (node (lf 12765696388194831515674) (lf 7969885243834116915238) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 16577716415)) (node (node (lf 1269787) (lf 100066027552796) (lf 1269787) (lf 1269787)) (node (lf 57730333810761) (lf 909801899774525448) (lf 57730333810761) (lf 57730333810761)) (lf 7181492323) (lf 3309867)) (node (node (lf 6644129827) (lf 12214255668) (lf 6644129827) (lf 6644129827)) (node (lf 100949364644900102929465414) (lf 8560199052099731406856) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1974505) (lf 3408215))) (node (node (node (lf 614411) (lf 1138732) (lf 614411) (lf 614411)) (node (lf 105015642841239) (lf 12482838586) (lf 105015642841239) (lf 105015642841239)) (node (lf 122609976631495) (lf 8781695095570539806740) (lf 122609976631495) (lf 122609976631495)) (lf 1007715)) (node (node (lf 30238650343447) (lf 1117009265149542484) (lf 30238650343447) (lf 30238650343447)) (node (lf 8338874188302428700867) (lf 1008922871206674504) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101305045) (lf 8781559999676346351658) (lf 15101305045) (lf 15101305045)) (lf 3178761)) (node (node (lf 981870491076804746) (lf 9150638988642703196188) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 120410416455883) (lf 972868787232243750) (lf 120410416455883) (lf 120410416455883)) (lf 129757943185604) (lf 3277113)) (node (node (lf 15637733513) (lf 15704342580) (lf 15637733513) (lf 15637733513)) (node (lf 53331750395977) (lf 7969660049559096819724) (lf 53331750395977) (lf 53331750395977)) (lf 1071986469458690250) (lf 3514795))) (node (node (node (lf 647199) (lf 12214255623) (lf 647199) (lf 647199)) (node (lf 171531867439128) (lf 14227767368) (lf 171531867439128) (lf 171531867439128)) (node (lf 48934106603545) (lf 7010483408616565243930) (lf 48934106603545) (lf 48934106603545)) (lf 8121147479)) (node (node (lf 1253401) (lf 1116976278525083672) (lf 1253401) (lf 1253401)) (node (lf 56630151028807) (lf 9150566957436944203852) (lf 56630151028807) (lf 56630151028807)) (node (lf 123710025195735) (lf 8781560010671462629438) (lf 123710025195735) (lf 123710025195735)) (lf 3195157)) (node (node (lf 990879889489084564) (lf 12482723884) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 44535388872717) (lf 5682227753418909384712) (lf 44535388872717) (lf 44535388872717)) (lf 131407277777063) (lf 3227973)) (node (node (lf 33538393350187) (lf 1117004865827602484) (lf 33538393350187) (lf 33538393350187)) (node (lf 131956429430990) (lf 7453205258689818394636) (lf 131956429430990) (lf 131956429430990)) (lf 16175177933) (lf 3309935)))) (node (node (node (node (lf 1597579) (lf 3187075) (lf 1597579) (lf 1597579)) (node (lf 8781505959783715651750) (lf 12214403126) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12544308436063486623764) (lf 7231817312605183361044) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 16040943791)) (node (node (lf 1812111379) (lf 15033491552) (lf 1812111379) (lf 1812111379)) (node (lf 4094124061) (lf 136353669906516) (lf 4094124061) (lf 4094124061)) (node (lf 123709622509721) (lf 7453376406470775062560) (lf 123709622509721) (lf 123709622509721)) (lf 16712122584)) (node (node (lf 88520954929289) (lf 8265096191712208519192) (lf 88520954929289) (lf 88520954929289)) (node (lf 48933703852103) (lf 8634085152666482901082) (lf 48933703852103) (lf 48933703852103)) (node (lf 123710025179297) (lf 8191291228506517274698) (lf 123710025179297) (lf 123710025179297)) (lf 3277089)) (node (node (lf 10625756950164884652048) (lf 963886874261880876) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8707854109071898083468) (lf 7305793433487435923464) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 66528037642313) (lf 3178833))) (node (node (node (lf 1630343) (lf 83571943997464) (lf 1630343) (lf 1630343)) (node (lf 3557187605) (lf 9150503894947532996662) (lf 3557187605) (lf 3557187605)) (node (lf 52232775720983) (lf 8560172037099036901396) (lf 52232775720983) (lf 52232775720983)) (lf 132507191877809)) (node (node (lf 46732801122309) (lf 116557292929096) (lf 46732801122309) (lf 46732801122309)) (node (lf 5033730115) (lf 131956831289446) (lf 5033730115) (lf 5033730115)) (node (lf 122610245066955) (lf 8560199068592405823526) (lf 122610245066955) (lf 122610245066955)) (lf 16510599358)) (node (node (lf 32437673615379) (lf 112160655638556) (lf 32437673615379) (lf 32437673615379)) (node (lf 99135754527527676485877828) (lf 909804098797781004) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1859779) (lf 3178801)) (node (node (lf 1324114368157466630) (lf 1080963973643681844) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 16040730831) (lf 8560262102494514708488) (lf 16040730831) (lf 16040730831)) (lf 61030076604459) (lf 3391835))) (node (node (node (lf 1663115) (lf 136348770959404) (lf 1663115) (lf 1663115)) (node (lf 135802505322647) (lf 128655343566906) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804653068439) (lf 7453232285785140805654) (lf 135804653068439) (lf 135804653068439)) (lf 2023651)) (node (node (lf 84023517438318590189256710) (lf 1117012563684425818) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 46734412161093) (lf 1117010363385823304) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832803997) (lf 7453376415266868084784) (lf 14832803997) (lf 14832803997)) (lf 3293449)) (node (node (lf 18143888236565) (lf 128649974415404) (lf 18143888236565) (lf 18143888236565)) (node (lf 129206509461699) (lf 909831586185822270) (lf 129206509461699) (lf 129206509461699)) (lf 61029942616103) (lf 3473723)) (node (node (lf 15637815433) (lf 116553870278708) (lf 15637815433) (lf 15637815433)) (node (lf 101553310987325458780586000) (lf 7453160222693544607756) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1071985919098699946) (lf 3457383))) (node (node (node (lf 1433735) (lf 100064618414134) (lf 1433735) (lf 1433735)) (node (lf 34638576050203) (lf 15435874376) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426882121) (lf 7453232287984164061210) (lf 66526426882121) (lf 66526426882121)) (lf 7986667575)) (node (node (lf 2214797335) (lf 10201137176) (lf 2214797335) (lf 2214797335)) (node (lf 98530627489893313900199942) (lf 8855491109851092566092) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15101321423) (lf 8560181070686570725444) (lf 15101321423) (lf 15101321423)) (lf 3227927)) (node (node (lf 2214846491) (lf 14227767340) (lf 2214846491) (lf 2214846491)) (node (lf 12249124497688531337228) (lf 5682263782215928414216) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 131407143526567) (lf 3260743)) (node (node (lf 59926403964941) (lf 1080981565829988404) (lf 59926403964941) (lf 59926403964941)) (node (lf 6107603027) (lf 7453277316283856453644) (lf 6107603027) (lf 6107603027)) (lf 62129856897103) (lf 3441009))))) (node (node (node (node (node (lf 548869) (lf 3424627) (lf 548869) (lf 548869)) (node (lf 11068532865974057410572) (lf 1117012562409111604) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 14698586323) (lf 7674737324360576057356) (lf 14698586323) (lf 14698586323)) (lf 1648378493627318350)) (node (node (lf 2214731789) (lf 1053944576715079738) (lf 2214731789) (lf 2214731789)) (node (lf 105015911276715) (lf 117661435084876) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332287332377) (lf 7453376403172240179226) (lf 53332287332377) (lf 53332287332377)) (lf 2023655)) (node (node (lf 18143619751945) (lf 123155503644696) (lf 18143619751945) (lf 18143619751945)) (node (lf 127008023044291) (lf 9150566961834990714964) (lf 127008023044291) (lf 127008023044291)) (node (lf 1843297) (lf 8560226106682844512324) (lf 1843297) (lf 1843297)) (lf 3195163)) (node (node (lf 4228112411) (lf 15704342572) (lf 4228112411) (lf 4228112411)) (node (lf 121510062301381) (lf 7453160220494521352200) (lf 121510062301381) (lf 121510062301381)) (lf 135805189808295) (lf 3490121))) (node (node (node (lf 4630585349) (lf 3441021) (lf 4630585349) (lf 4630585349)) (node (lf 167133284016144) (lf 123157516910646) (lf 167133284016144) (lf 167133284016144)) (node (lf 121510599237781) (lf 7010483405318030360596) (lf 121510599237781) (lf 121510599237781)) (lf 62129856913489)) (node (node (lf 12013707411) (lf 15704580202) (lf 12013707411) (lf 12013707411)) (node (lf 34638576148511) (lf 131955757547606) (lf 34638576148511) (lf 34638576148511)) (node (lf 136904298930329) (lf 8560199065293870940192) (lf 136904298930329) (lf 136904298930329)) (lf 1007675)) (node (node (lf 119307280490633) (lf 8634085116382599184408) (lf 119307280490633) (lf 119307280490633)) (node (lf 57729259986953) (lf 9150639026026098540640) (lf 57729259986953) (lf 57729259986953)) (node (lf 123709622460577) (lf 8560289168072744091736) (lf 123709622460577) (lf 123709622460577)) (lf 3260711)) (node (node (lf 123156108116120) (lf 1117012562409111596) (lf 123156108116120) (lf 123156108116120)) (node (lf 7449747535) (lf 7453376393276635529224) (lf 7449747535) (lf 7449747535)) (lf 16175145191) (lf 3375445))) (node (node (node (lf 9740205138888510980100) (lf 1053925885017407512) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3691405335) (lf 9150548930943806783542) (lf 3691405335) (lf 3691405335)) (node (lf 103367511432038939215151126) (lf 8191264177221939052564) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1085498367919587504)) (node (node (lf 117108525670547) (lf 136348770959432) (lf 117108525670547) (lf 117108525670547)) (node (lf 14161584323) (lf 954875276826345544) (lf 14161584323) (lf 14161584323)) (node (lf 999920078253801626) (lf 7453367404769078444074) (lf 999920078253801626) (lf 999920078253801626)) (lf 3195139)) (node (node (lf 85232590957988797898440714) (lf 1116978477548503068) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 58829979623499) (lf 972859991139221526) (lf 58829979623499) (lf 58829979623499)) (lf 15638225093) (lf 3326257)) (node (node (lf 15503646887) (lf 589876) (lf 15503646887) (lf 15503646887)) (node (lf 16040714439) (lf 6272559594774731063308) (lf 16040714439) (lf 16040714439)) (lf 131407546245347) (lf 3244383))) (node (node (node (lf 81000834017446539126980612) (lf 9060286516) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1107986125593821334) (lf 9150548933142830039098) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076770979996205891734) (lf 7969903249436533407766) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1728691)) (node (node (lf 118207768879251) (lf 1117024658312331376) (lf 118207768879251) (lf 118207768879251)) (node (lf 14295802051) (lf 1117019159478976584) (lf 14295802051) (lf 14295802051)) (node (lf 53332690001999) (lf 8781560002974881234992) (lf 53332690001999) (lf 53332690001999)) (lf 3162383)) (node (node (lf 10478020867438799912972) (lf 918834384642424876) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 8634058123378647646346) (lf 972885279906660420) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 65427854647335) (lf 3244351)) (node (node (lf 10994736881380184383498) (lf 131948912115764) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 123709085573325) (lf 7305604284502109274124) (lf 123709085573325) (lf 123709085573325)) (lf 7584194637) (lf 3359083)))) (node (node (node (node (lf 286739) (lf 3252619) (lf 286739) (lf 286739)) (node (lf 16040468655) (lf 1117019159478976564) (lf 16040468655) (lf 16040468655)) (node (lf 14430134467) (lf 8560199054298754662412) (lf 14430134467) (lf 14430134467)) (lf 132507192090799)) (node (node (lf 3288473609) (lf 1138760) (lf 3288473609) (lf 3288473609)) (node (lf 104466155454634) (lf 131955086458956) (lf 104466155454634) (lf 104466155454634)) (node (lf 66526963769417) (lf 8560199061995336056858) (lf 66526963769417) (lf 66526963769417)) (lf 16577781943)) (node (node (lf 5972893717) (lf 136349643374616) (lf 5972893717) (lf 5972893717)) (node (lf 1035945575395639430) (lf 9150639019429028773972) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 53332287299617) (lf 8560199086184591867974) (lf 53332287299617) (lf 53332287299617)) (lf 3440925)) (node (node (lf 6375858207) (lf 131948912115756) (lf 6375858207) (lf 6375858207)) (node (lf 130306155323533) (lf 7453178234893030866952) (lf 130306155323533) (lf 130306155323533)) (lf 9076843046387410583718) (lf 3260747))) (node (node (node (lf 73735) (lf 3383707) (lf 73735) (lf 73735)) (node (lf 3691421747) (lf 136351656640566) (lf 3691421747) (lf 3691421747)) (node (lf 990910679573217428) (lf 7453232284685629177876) (lf 990910679573217428) (lf 990910679573217428)) (lf 13577312605488510992464)) (node (node (lf 14161207443) (lf 16107266160) (lf 14161207443) (lf 14161207443)) (node (lf 1432179320012849182) (lf 131956025983066) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 52232909840411) (lf 7453340380972290916390) (lf 52232909840411) (lf 52232909840411)) (lf 1933532)) (node (node (lf 972861642219094152) (lf 10469343260) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 57730333745221) (lf 9150666053121420951658) (lf 57730333745221) (lf 57730333745221)) (lf 1013431976446263456) (lf 3195179)) (node (node (lf 2886000675) (lf 1080992560946429996) (lf 2886000675) (lf 2886000675)) (node (lf 6375989319) (lf 7674755336560062316552) (lf 6375989319) (lf 6375989319)) (lf 16175145191) (lf 3490133))) (node (node (node (lf 106507) (lf 1080949681804935196) (lf 106507) (lf 106507)) (node (lf 7986405415) (lf 9150593966940080570422) (lf 7986405415) (lf 7986405415)) (node (lf 122610110881943) (lf 8560226080294565445652) (lf 122610110881943) (lf 122610110881943)) (lf 1007735)) (node (node (lf 116558702747794) (lf 963886877818667092) (lf 116558702747794) (lf 116558702747794)) (node (lf 15235342531) (lf 1080976068271767624) (lf 15235342531) (lf 15235342531)) (node (lf 14832853205) (lf 7969903260431649685546) (lf 14832853205) (lf 14832853205)) (lf 3318163)) (node (node (lf 120409073885339) (lf 9150566931048665137180) (lf 120409073885339) (lf 120409073885339)) (node (lf 99740291233317385855918090) (lf 909815093914058784) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 15906709701) (lf 3522869)) (node (node (lf 1908903) (lf 14630469684) (lf 1908903) (lf 1908903)) (node (lf 62127843434573) (lf 7305577262904345001996) (lf 62127843434573) (lf 62127843434573)) (lf 131407411962027) (lf 3408225))) (node (node (node (lf 139275) (lf 131950455947316) (lf 139275) (lf 139275)) (node (lf 8120623157) (lf 9150639005135377612858) (lf 8120623157) (lf 8120623157)) (node (lf 53332287348821) (lf 8560262110191096102934) (lf 53332287348821) (lf 53332287348821)) (lf 958517)) (node (node (lf 963853893275631750) (lf 963853888912785432) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 43435608825923) (lf 8855392030659290234956) (lf 43435608825923) (lf 43435608825923)) (node (lf 12913153249393756454942) (lf 7969903271426765963326) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3293455)) (node (node (lf 121506840682637) (lf 1053942375476805676) (lf 121506840682637) (lf 121506840682637)) (node (lf 44535388921869) (lf 1044949471014486096) (lf 44535388921869) (lf 44535388921869)) (lf 108203214782563847118569510) (lf 3547567)) (node (node (lf 128654538793098) (lf 1008918473160097844) (lf 128654538793098) (lf 128654538793098)) (node (lf 123159329751244) (lf 7010483400919983849484) (lf 123159329751244) (lf 123159329751244)) (lf 1941739) (lf 3244399)))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (node (lf 12819226791) (lf 102266795671606) (lf 12819226791) (lf 12819226791)) (node (lf 1744981) (lf 6125012668180596998164) (lf 1744981) (lf 1744981)) (lf 16175194287)) (node (node (lf 5436219409) (lf 14362402902) (lf 5436219409) (lf 5436219409)) (node (lf 855786745484361882) (lf 123159530176596) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123709622509781) (lf 7453277327278972731424) (lf 123709622509781) (lf 123709622509781)) (lf 13872496543863466164312)) (node (node (lf 88520954929301) (lf 1008889885857742872) (lf 88520954929301) (lf 88520954929301)) (node (lf 48933166964805) (lf 9150621006130030886998) (lf 48933166964805) (lf 48933166964805)) (node (lf 123710025212121) (lf 8191327255104513048646) (lf 123710025212121) (lf 123710025212121)) (lf 3178785)) (node (node (lf 53328528744465) (lf 1053954470104891436) (lf 53328528744465) (lf 53328528744465)) (node (lf 8707800064226900869260) (lf 7453250292487068925960) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 66528037642343) (lf 3457357))) (node (node (node (lf 1122439) (lf 837753102903230488) (lf 1122439) (lf 1122439)) (node (lf 12282388627) (lf 8265060179407863906358) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 7453367392674450538516) (lf 1761367) (lf 1761367)) (lf 132507192107185)) (node (node (lf 1220629) (lf 16644137080) (lf 1220629) (lf 1220629)) (node (lf 105015844192430) (lf 131956428636256) (lf 105015844192430) (lf 105015844192430)) (node (lf 122610379350219) (lf 7674755353052736733222) (lf 122610379350219) (lf 122610379350219)) (lf 16040845503)) (node (node (lf 32437673631771) (lf 9150404801462079504412) (lf 32437673631771) (lf 32437673631771)) (node (lf 48933703852041) (lf 666609718516678668) (lf 48933703852041) (lf 48933703852041)) (lf 6913024067) (lf 3375405)) (node (node (lf 1368103) (lf 963870381587218484) (lf 1368103) (lf 1368103)) (node (lf 14027448523) (lf 8781559980984648679432) (lf 14027448523) (lf 14027448523)) (lf 2040041) (lf 3424599))) (node (node (node (lf 1155211) (lf 112159514787884) (lf 1155211) (lf 1155211)) (node (lf 100617327796375) (lf 119859250413626) (lf 100617327796375) (lf 100617327796375)) (node (lf 122609976631447) (lf 7453178242589612261398) (lf 122609976631447) (lf 122609976631447)) (lf 1007699)) (node (node (lf 47830836387863) (lf 1008923973335646294) (lf 47830836387863) (lf 47830836387863)) (node (lf 1613893) (lf 1053958868151468104) (lf 1613893) (lf 1613893)) (node (lf 15101305037) (lf 8560262121186212380714) (lf 15101305037) (lf 15101305037)) (lf 3211529)) (node (node (lf 981886983818403978) (lf 9150666010240467468316) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 129206509478091) (lf 909820591069544490) (lf 129206509478091) (lf 129206509478091)) (lf 1892455) (lf 3309881)) (node (node (lf 1450121) (lf 16107044916) (lf 1450121) (lf 1450121)) (node (lf 62127843418185) (lf 8191020978444014092300) (lf 62127843418185) (lf 62127843418185)) (lf 1071986469458690218) (lf 3359079))) (node (node (node (lf 9961593097067841011718) (lf 12214919222) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 1531963) (lf 14362001480) (lf 1531963) (lf 1531963)) (node (lf 53332287348809) (lf 7231844337501482516506) (lf 53332287348809) (lf 53332287348809)) (lf 8121147447)) (node (node (lf 13745439023113) (lf 100065759117336) (lf 13745439023113) (lf 13745439023113)) (node (lf 56630687899719) (lf 8634085144969901506636) (lf 56630687899719) (lf 56630687899719)) (node (lf 123710025195727) (lf 7453376426261984362564) (lf 123710025195727) (lf 123710025195727)) (lf 3227925)) (node (node (lf 990879889489084556) (lf 1116994970222805036) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12249124497688531386436) (lf 5903588682303826657288) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 135805324288199) (lf 3162439)) (node (node (lf 26941055131661) (lf 1008922871206674484) (lf 26941055131661) (lf 26941055131661)) (node (lf 131956429430988) (lf 7453232280287582666764) (lf 131956429430988) (lf 131956429430988)) (lf 1941709) (lf 3342703)))) (node (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (node (lf 1450033) (lf 112162400469046) (lf 1450033) (lf 1450033)) (node (lf 12544308434414017740820) (lf 7305604288900155785236) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 16040911055)) (node (node (lf 1812127763) (lf 15033524320) (lf 1812127763) (lf 1812127763)) (node (lf 4094074925) (lf 119861129461846) (lf 4094074925) (lf 4094074925)) (node (lf 136903762043033) (lf 7969885240535582031904) (lf 136903762043033) (lf 136903762043033)) (lf 136905708339416)) (node (node (lf 119307817394327) (lf 9150539907251877609496) (lf 119307817394327) (lf 119307817394327)) (node (lf 57729796874311) (lf 9150593986731289870426) (lf 57729796874311) (lf 57729796874311)) (node (lf 123710025113761) (lf 8560226109981379395658) (lf 123710025113761) (lf 123710025113761)) (lf 3293473)) (node (node (lf 10625756950164884619280) (lf 1080980466318344236) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1695823) (lf 7453367386077380771848) (lf 1695823) (lf 1695823)) (lf 1621357445551800392) (lf 3211601))) (node (node (node (lf 1122313) (lf 83572212432920) (lf 1122313) (lf 1122313)) (node (lf 4094074901) (lf 8265096208204882935862) (lf 4094074901) (lf 4094074901)) (node (lf 48934106488855) (lf 7453376399873705295892) (lf 48934106488855) (lf 48934106488855)) (lf 132507057856721)) (node (node (lf 83417800140907063963435012) (lf 116557561364552) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 5033746499) (lf 136354877866086) (lf 5033746499) (lf 5033746499)) (node (lf 122610245066907) (lf 8781559997477323096102) (lf 122610245066907) (lf 122610245066907)) (lf 15973728446)) (node (node (lf 50031738740763) (lf 117658213859356) (lf 50031738740763) (lf 50031738740763)) (node (lf 99135754527527676485877768) (lf 936825696159399948) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 15772475619) (lf 3211569)) (node (node (lf 1324114369164140550) (lf 1116992771199516724) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 13893198023) (lf 5534689831825006821388) (lf 13893198023) (lf 13893198023)) (lf 109412288176133265261609034) (lf 3440987))) (node (node (node (lf 1155085) (lf 100064618266676) (lf 1155085) (lf 1155085)) (node (lf 135801968320663) (lf 136351925076026) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 7453250300183650320406) (lf 135804116066455) (lf 135804116066455)) (lf 2023635)) (node (node (lf 84023517546404981246148614) (lf 1117015862219309152) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 97926090784102505085681668) (lf 1035947767908483144) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14832738461) (lf 7674755358550294872112) (lf 14832738461) (lf 14832738461)) (lf 3326217)) (node (node (lf 18143888236557) (lf 131948911951916) (lf 18143888236557) (lf 18143888236557)) (node (lf 129207314768067) (lf 909831586588475454) (lf 129207314768067) (lf 129207314768067)) (lf 65427989127207) (lf 3506491)) (node (node (lf 127555161342088) (lf 117653516124212) (lf 127555161342088) (lf 127555161342088)) (node (lf 101553901283135817486237712) (lf 6125012663782550487052) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1941613) (lf 3178857))) (node (node (node (lf 1695879) (lf 1116992772206690358) (lf 1695879) (lf 1695879)) (node (lf 32439015923739) (lf 15704342600) (lf 32439015923739) (lf 32439015923739)) (node (lf 48934106505241) (lf 7453250302382673575962) (lf 48934106505241) (lf 48934106505241)) (lf 2040055)) (node (node (lf 48930482233367) (lf 112160387203096) (lf 48930482233367) (lf 48930482233367)) (node (lf 98531217785703672605851654) (lf 9150639015030982262860) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 14967070935) (lf 7674755369545411149892) (lf 14967070935) (lf 14967070935)) (lf 3277079)) (node (node (lf 2214846487) (lf 14362001452) (lf 2214846487) (lf 2214846487)) (node (lf 114912724082885) (lf 5903624711100845686792) (lf 114912724082885) (lf 114912724082885)) (lf 127008828350631) (lf 3293511)) (node (node (lf 33538393350157) (lf 1117010363385823284) (lf 33538393350157) (lf 33538393350157)) (node (lf 5704933443) (lf 7453340366678639755276) (lf 5704933443) (lf 5704933443)) (lf 1648379043718709350) (lf 3457393))))))
set_option maxRecDepth 524288 in
private def p28967 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x61475bc24d1bbd3ad60c3827d1b9e0abc392880f0ecd3ace124824b18b93ac663e8c83171e320462b8253011e04040c58dde8f231db43c84eaf903a1c12756c0591d453aae11882991a913aa607280b49bdb37b40f44d4780b6351a748c0331d213a9e04b83a500ed1bb637680769cb300cc72c4ea58772020a751c3bb0105375e01c8dd69d4300bc6fc4e9f8c560f7a74ec0531c551dde3bb86d49d37056c0d24e77857e39da74bc02f1d2d3a6600280429d2f044402180050375380e70180769d2b1de43c5c81f0f153a4e02d820901050d9602e83649d2309240e04e8f805e01dc373881d0daa011c0028dd29c0b01dc70280dc86d301741b44e8d8076082c0414e8b865a0f72744c04b1c5e067a743c2491b9d3a161298dde9d07094c7154e8183d2003c0a04e7f9c5a1cc273dc3a1005e0afc73d4e7d805e39ee19082fe9ce3023c1d785611ce11bae37580769cf31e741ef46eb8dd638b402346f18de201da73bc5bd06a139d616285549c9b14347264e739c5a1e82738c3270d9700bc3654e6f83f23522736c6e700ed39ae03b86e7103a1cf41134dd39ba606f2734c1011bbd397672e8076900b2094402865a9ccf09f41544e6585860c2a731c0fb011a377a730c50d07c5377e0178e0f0f961ca40dd800f000a377a707c02f0dba1c047074e039c0606fa72fc077055a397637687698fe61da272dc50d00ee37966f2819e9cb3027c0c2805304fa094c0a08e471c0e1c2272bc7cb0e69395601c844f01dd394e0c380511ca51dd640787748f031db43c04e53855205043b58e518f961c32727c6e900ed358603b8d6107b9393603b83e31ac335843734e4b841e1912724ce2f0331391e04f80da9c8b100427184b28eb720943ad4e439c0e1c6a720c7f30e6538fe0f28e3d80c61cd43e586e49c771aac409882510451b4e36987ae8f7b20943de4815902e2052377c6ef00ed1ea641287a89b1f1cb46c782229c7300dc70a482190421aaa71bc3bd010537b603b8ded0e5d38d640e872c9c6706bc2b281c09c63203c3924e2f8e3638b640786d89c4f00cc7134e2b806201dc70280e28eb320bc3ac4e298a4e06b2713c0250085389640f86e09a93196c3558d491005388e373872d00ee04fc0f44827904e1aaa710c053006606bc70b81e50e46387e40f872e9c07380c3924dff8066385a367c05700d11b1639087290d8a1b3c36a877f1bfd1dee37580768d9701dc37386eb0d8a1b2c36a877b1bff37fc0234e1d901e1dea70dc7211c2d386639487cb0efd385e0d781bc9c2b03d40264e13857e110c1824e118062008c04281011bf1383e021800301b5383603182230dc2207c39f4e0b80ba38261db80829c03380403b4e07901e1bf26e6c0931b99381637e8e03901e1baa700c6ed1b06036a3a2c6cf0e8937fe00382fe9bfb015c0b580689bf7207437c4df98086372603b8dc90da937de3f9870a9bb7376c3904df5830a036a6f9c81d0e4137c640f87068eef20743bb4def80ee1c1c6f6c81f0dd137ae0298de78126379a6f4c03303760664390881d0e2d379e0cc80771bcb372438b415780b2055a6f1c0a301d9378637f87f30e4d377e06d80431bbb1be46edc81d0da9376640f86f49ba3016c6e84dd7823a01326bdc05d1af5375636787289ba71ca403b86cf0ddd374610981f09b9f06bc0dd4dcd8446372e03b873d1b93207437347ff8b6e1a6a368c6d10ffd056602c81589b8f184435d4dc5891e0f6c2ce8da69b87136c2164dc189321a72369c6d3103536fe07482669b7b19e417b84449b6f1aac2898db7104536ee342869c893f1a0c24f869c9b7314443d48db7904a1f3a6dac405093636ce26e80c9085d201e26886ae8f77201c32d470f8e1e1eae40b87aa8d3320bc3dd45ad8b5a1a626d8c4450f4e1ece41787b28e97205c3a54daf842a07ba6d6c21303d936ae10881ee9b5317c4268835b0725369e34b85111b4b205440b87d09b4719b423883fb0835368600f82ea9b3f0a4414a8d9d80b6084c0f74d97878a365a6cdc45b08aa02d26ccc0a7019511a616584689b2f11342824d9580ba0efc16583689b27028c0654d919b222ee418f8baa9b23362c5dd83231751363e40e873c9b1b0f1422d85049b170cd418e8bac9b1300f4186868d0615361e01b8123009936163be8d838fe61bfa2bbc30d0ae315c42bb86689b031a242824d7f80f601fc0104d7d807a0efc1854d7b87820da26bcc03d0d321a0434183129aef04740d24d758c8a19341078d738792020a6b8c4d7073135be32e866308c935b61dd85049ad71a0434f4d698d122c526b3c037025201321cec4d70739359628f8d6387760fd26b0c81d0f3911a602e83bf06c1118e234865f08c5149629286ae9aab01741628d549abf0ee46aec03d05860c326adc3b907e9356601b83b90619355e01b804c9aab0dfc1db83609aa70ee41854d5189be1aba6a7c6a5068e178c6a6c4b11a971aac3dd8d49905e20826a3c21503e1170e35285e3068e170a6a2c6a50bd6080c6a1c6ab0e7220044144d4189ae1aba69fc6670cbe071c1334d3d8d4a0d1c25a4d3b815202cc0ba4d398166055269bc4090816008269ac211039134ce35284e3080212c2698c5e706ed34be697847908fa29ea697ca77091e2a82696caa9157211dc54146978cd61a5a695c3d707b62be2694c2f70679) (ReplayFast.packedGroup 6 0x3b1c63f8bfb172e378c618810b02c232ac5cb808f0066061c02880251c4e1b5436b86d9103a207c40786e70dc21d0403b8065044e0dac1cf8625079e0fc466646e9875e01dc6e986e70dd2207440f86d50d8e011c17880149d8f014c7638c7d171e2fa40d7808f1dcf07dc6c7cd8f03c93b1e0298de3030e09f477381af1d8e07a2774cb8102c22de2773c05317ee30bc0fb809d02c2079c38581409bc700e408b8de28e531ca474d475180a202740ae81408e531c3407b80390e5231fc6558b97030e1d4464a8ed31862028c1248ee714553a2628783371d113b9e02b806b0be2176c2a180209dcb028c771c03901d93b861c583f09da7023c083815d1c92389a3a8ccab011e061c3a880f5022e30c41248e270ec71b5440e8763055923ee2f886ae8ea332ac01c80ed014630c401280f10066061c0288751199e043412488f68ea3023c02b8451089e332466883af00ee1b9c40e806b0daa011c190831b199a0e2c663473990021ce2394c70d01ee23ec76980f51dc200cc7678b8f18f6023c0c08ee31842046c64582491d621ca439087cb103a1b7438f87510096067c24782749dc303d45ca8c7d011e061c13e802f00a61cbc0f4800500861b5440e876305551cbe397881f1dc13b4e7698ecf171e31ec124811111ed3b8e0c0808f00ae041c7138ed58db2203c38d8ed503313b4e01c8b9518fa324c047818704fa3b4c6f18c2e9dc31d941554ed3820e0574762c707033123ee029870d01ee3b4c0d788fb01ea045c762880f0e6207a413e8b8f18423b5c76fcddb1d613b5e0478e2691f706bc02b803901da02640518ed7171e3084124810b00d623ec76ec5f11db714ec2ed4ed9871e149276bc0571c863b560ad80689da7014c38680f7172a31f4017808f030e09f476980f5022e30bc012809d00861b5440e87051cce0502769c27d030e00e407680f10132028c6178025011e00bc02981a5035a056c0a08709101e1b640218047021a32e4228852719660c8465b470d8e1a3a6e64087251959385601c811d01d91c967678cc28e1b03dc3868e151bae32540498c7f030e00cc124804d01ea04646188a1d02ba066438d871d101e1fcc0ed87250e86334c0df8599044d013601c804c9c2b014c0d78dd71c2a3b3c5f48c7b03ee1cfe0f2872f103e1cfc74d4ed19da2057c0ae8bd09da32fd40b08c2c8e6b014c13e81e90e6a1f2c3728e430006018a70ac03300723b3c63d8181012609246e78725101e38547534ecf835e3a1e029803304fa07a4398880f0e4a3a1a763c731101e3b163928eb180663a1a74dc09304453a060f287350f961b9474d80629cbb092475a4e4380a6061c13e8eb102811c366558c7d00a6061c13e8dd71926024c7218bf703ee057c0f387350f961b943868ed29c87024c13e818700721b3c0ad87071c2a0662383c0530e3a1c643f9881f0e661c1c7404e3d9c7a079a07bc0f71c8632bc66c8c83198a318c0c281af0dfe32640498e5d17fe057c12680fd1bd1397664186ff1932024c0d78185049a03f47338de88dff06bc04f818500a200cc37f8bff03ee0794398880f0e4a09346e746ff806609346e787270fe61bfc06d80f91bfa30d2721ce43190232b46618ed118c1390e7078ecf1cba31fc62f8bfb01123b1464a815f01fa061c70d8e4303313b1601b8e1504a6386c37c881d0ea23b1272ec053035e3b1c72e8c569da7018c00181409d8f06bc029803304a63b1c768c2531d9306bc029803304fa3b22763cbe903ee3b1c0f24ecf995631f462e8bf700a6061c13e809f03ee079c39a87cb0e1a05040af81611926361c6174e0f9c1e399463f8c5f1d9e3b4407e8c949da304146b38cce9d9f094c0c38e1b0df2207438b87511d8a32540498e989d8b09d46b381db199e1a546694ebb844e165c0ed8cd29ccb399462b818b04a63b1404d8ebb012631ea762c0fd01f23b2c63d4ebb84a6062c019809b18f63b14753c71b1d330664733c15b0d9d026e0198dcf0e521f2c38080db01363b2a732c1af00a6397613e81e90e62203c3928e4780663acc6e74e1b830e00cc1298e469c1f383c63e4d6d8a3e35b2707cc5d013e32ac13e86cf02b63acc72940f781ee3aec6414de5811e010c0138ce90096015c035838b19da3794190833719e233ac677803d078a113470743138066383c18986d50aae207470d4e0f8086009c7328ce89bcb3a9c2868de49bbf005c00f830c81ef399c6ef8cad19562e5463e8c5d1d66027c0c3808f005e09f402980f7029205040ad8e5d1976383c07d8ecf1925383e0c3808f005e09f472386f9103a1b5401780531c1e1f2c39a8e9903d13b3e07a81031d8632e272ece5d01c61c043b582ae9cbb13ac37ece5d055d03de0178709101e1bf472380fb01ee324c766cdfd185d377e7338eb31bbd3af629383f49bbf3af45c78c8118ae023c0c58e631bbe31ec07b8ecb9bfa308275ec03300a23af413e81af1d9307a4763c7311d8b203c3928dce9d7b3af46614ec38a3a06a2760c03d06253af60c38ebc9d7f381c3b34eb18e1607a2720c60b0d7d1c2e720870a9ccf3ac475d81871d663afc6568cab172a317404781011cce383c3b5c7cb0ed53afe0c38ebf173231845fe8101010a377a75fc1871d6a3af662f8b971cd3023c7344eb580663ad2728ce510e513aee6578cd91736318c04781011d73)) (q (ReplayFast.packedGroup 6 0x1cdc11382230bd2081270bc39f16ae2d6434c86cd0962157c1d28cd3199a18e4709c3f51db20fc2177cdfd18620094047803303761c8c6ea86dd0dde0e7c6e0810d008e1b1c66782b905de384c6644dc19dae37f461846ff8eca03dc026824300a61bfc70b8b9b190632640be8dad1baa1b740888dc09c2f06bc1218dad0e461c9c70f876903d209f463d8181055938360518d9901de1a4413146ff848638345cd8dad1baa1b746fe86ff1869384e228830a9c1b090c0d78dad0e46375470f86dd03d209f45c78dfd18421bfe0858ed681ef1d9402682431bea1bfc3b2804d048603dc7068c95012631fc0be8d5701ea0464618815d03321c6c38f8e310ea61d14708c1bf1d7609d2706ce0d190631ec0c080931b5a38c471c8ea69c1f02747214e0d835e36b43918e1f03d209f464c86cf02fa056c701cd5701ea364237fc765009a090c37f8df599b232047648cc29bd31cc4134ce3103750986130866104d11bfe37f8cc51bae383a37fcdd70dfd37960878dd38d2a09d237fc7651cca318c37f8c828ecb01341218c7d195e32ac656827d0eca2fdc0fb81e70e66373e3b48dae8ecb31f46578187195609f4026824305521d9470f81e9001e399c7294dc1805e37926c8c0931bd1362e0178e889a63013c7064d2d8066374a417c0331c0515de01e8576905b023474b46c5806a1b12415c04f1c2120a60488e8a904b0e94730482380aa39da40fc3b309e5207601a8e32902f0eac709480f8b2a3642406cd2f1a59202601e8ea4900305fc73147f7874639f23fac3371b15011e0178046808700bc0214049805e0122022c02f0089012e017804a8b8b1a8c2e245c18d4617022dfc6a30b7d12c635284b0828301440a041bb806606ea033c04f00cd079602981e4828701440a1414980a20522180c03506010bfe01a82fe80c7013c031434d80aa0d3217ec03505f90c1601a8304860700d4181414580a205120e0c033038106f601981bc837f00cc0df40e38062038a06ec03101b9037e01880de81c300c407040db8062036a1a5c05506950d3e02a834e80cb013c03247f387b234c2120c66f048110863368420883f19b420f441d8cda10720f4c05303d10d4602a835085031a9c14044b58d4a12d2259c6a509650a16353828485071a9c141441b8cda106a0f3c05303cd051e02881468f77205c3dd47db902e1f6a3dbc8170f6d1fb641288088f2720943c946c9901e1b223f0c80f0fc11d4e40787528def203c37b47d5903a39b2361c81d0d851e2640e87ec8edf20743c447618ede1d823a7c76f0e9d1cee3b7873a8e2b1dbc38a47d38faa1f4a3e1c7d50f851ee63ea87b88f5f1f543d747998faa1e623c3c7d50f0d1c4e3ea87128583200416047eb90021faa3eec8010fb91e5e40087968f0b20043c246cd905e1b323f3c82f0fcd1f5e41787d68edb1db43fb47e58eda1f923d2c76d0f491f2e3e587f48fc71f2c3f147578f961d5a3e4c7f30f911d563f987548e3b1fcc38e46c7903e1b1a3b9c81f0ee51aae41686aa901720ac355480990461aaa401c8290d55196e406865a8f37202c32d47719012196a366c8030cb50ed63cd83b485831dc416040158d9a0052364c6c900291b1e36380148d871b0c00a46e7811a00bc3734daf84fa061c1544107805e05f40478107004a05743734dad8066373a6d5c09f006237d23a8c17d0ea1365e3528e449afb1a0c6e04d5380b636ba69cc05b1b5534d602d8dac924b14746cb473f807a354a1b0c05d06c101ae02b806a86c701741b1436780ba0d9a0e4c03b039107be02d81ee83e3016c0f841ed80b607b20f9c05b03e50c3601e830c81e300e407840f3807203ca036c05700d903be01c80ee8d03016469c415580b205520a9c05902a50c3e01e830e862300f4188430b807a0c2a2d6c6810b591cb61658d7c8e5300ec69a46f9809a355c02b8cad0d9e05bc0d186f88e430e3c35746f9825232e407a803718fa027c0c280310e42037437c881d0e7a1c341134721886e10f421f8cbb19660f1428284c908260c2a386c07703b632f203bc6290c5a32fc65b8069843638da026c0f700ee32bc66c8c83198a01440d780691932024c0268ee717fd013666c80691932024c641817d00a200cc02b804d17361bd461a8ee501ea3b546f246f582fa3b4a026c05700d2013408c86cf00d603b626f817480d333140d78c8300a233646f18c3500d22ffc04481f70052058471f40699906378c61a809d198a06bc0288cd900662d7c5ae80571bae2e6c047802501da03d471386d50dae207440f86c30e421cb437a80151c2e373c0f285370cf609140fa81f900d21c160ad86e9818211761ff8d4881db378c61a8c831bae2e6c66c808f198a06bc0288033007203b407880af015a1b3c0ad816f09921ba403a818919e2113c22e8cef0cd2043471386d5103a388c29d89248dd30094047809d035e01440198705021a33bc228844f19d61ba46784705804a023c04e81af00a200cc5af8b5d1c4e1b5440e86c30e0a1c8439680150282050c70b8dcf03ca14dc201827f04f619ec73746d98bee1aba03bc0f70e1a1ca474d80770db231f45f48c7f18f6013c0fb81af0e7d1b660c386d900663b3c5cb8bfb192a023c011815f02221b9e72480428dc3302c2288c048db301446558b9519262fdc13e808f02be008c0fb8e3c80ef) (ReplayFast.packedGroup 6 0x37a2177c015012e01cc033804d00ae0bbc5c88ca1006e31ac7108dff04421cac3b6860100d232a2635c1db194e00dc2b0855d193a32a41dc86e285df025c1778b9f975e1b9637286ce961b05bc39042fb8c062eda177c09700ce355c08e82ef05f61b960b7838f8d5e0e3c03542fb823a0bbc036838d0e1a2d42177c70d18c9005603381af05de00545fa8b9103ee07943988e571c621b940dd824305f631ac3868ee518b10bee5fa8ed1161a30b200ac1af0066014c6f28b7903ee38840f285570e62395c7038e310dca06ec1218e031bc62e1c0c2809f01ba1bbc21b82fb073e2e9c76082b9058600540158b9e9c072de47748b0d170137966c38d57023a37a40fb8de49bd31c345ee4de5835e079472b86e50e1a304c5ee802902c2018a6eec21b1b930f1c0414d61835a352e26c8178961b00a403142ef80ce0bbc5868b911aae31ae08c8a98961b05ac0d28123022e1c345c342ef85de03b254cc70d18b10bbe033804d18d61c345c386cf00d605bc54c82ef023e1abc5d88b81072217c42fa8b9f086a106458642ef85de1aba54ccb810e1a2e1c035836b0d9e05bc01c80570066372408f8bb11a962ebc1c7838b173e10d420c8a9900d217626a5c0530c562edc10d8083073e0f241e38bb3174e0624284831d1ac131ae026805700ce1b3c035816f1aae0474094870d1a96076c6338c6b0d2a1abc2f885f50d422cba6a5c0371a96076c6354d4b8c5a18a4632806918d934c60c48b53875e1bba5a8c72118c91c361268dad1bc236aa371c21b010513ae10d82b68873014c6c742478f721e6a0dac277056d01de34c84e50961019e0338c93012601dc5ca81b502fa044471e80271962399c088802f012637ac0cc839f0e361c7c3a282270c4a091c716804a848f09441234275871601aa128c33909d5091e7708cb6844b079473f804280ef019c6498093009a01dc0dacbf702be07dc0298d31000a363a03bcc93012605f402b8d5701ea1b3c0ad81990e3e1d1403b822681db1b3c076806a80ef00dc386406780ee2fdc04481f700ce30bc0b080291a61019e5fb808903ee2d4c5a88d87172a008c37180f5022e04940218c5d19721b5436b86dd030a027c13a8dfb1c6a38943a2824704a203740f381e500ce089421c827b036a179c6a446e3811207dc371482b830a20ac3abc3a5074e32ec35b8cbe8dc7008c0d281ad02b6018c3718e2d0086011c08a81011972317429380a301de32dc2288321196501de03b8243009a37f46178ddd01ea352c0478b951ace076c08e8cb9197a31746d587010eae37926a5c0f5013a090c02b80531bd22e5401280430daa1b5c6fd8dd91b56317408f8cb91a9605bc03684d70355352e07a86cf02b6352c0604df585920b1c3344391872201aa6f4c0f5048600dc08e8c5d006206146d58d830dda0e7c15a80829bbb37f461786cf02de355c5ca810b1b93242c357492b83120e943bd490b80d617c448542ef80d617d42f8892a84eb010c6ee8daa80ef01dc5ca804d1d9a023c04e80250216010c36b8dd904ea1b3c0ad816f01820bbc62e811f1972352e20c8cb10ecb01ac1c886ae8df318ac1d383de89d7154c65e42758d9e056c1778c5d1dc603c4056829504ea06b2177c0250216023c02186d71bb2027405f823f01821b743a286d51d5e37ec0178b5316a2014c0c280dd0faa050c1fd84eb044e088c25885e91a9509d615b821b01ef1a2427d86b880ef01346fe8c2f013a00dc02b86cf02b605bc6eb8c5d030a03e437c8073012e32dc6b381db197232f403b80f701ba10dc21e843f197632cc6b6873f0826132207bc6fb0e0237c43e5814104ee0adc10d8603197d013602682430eca03dc6fa410d82c2383a07bc0f70eca0134121810d05de31fc6628bfb192a061c0af826104ea2e5c01181110dcd09d65fd8c9518fe057c044818716ae2d64701827502be02240028d310402003c7298279030e01440df882f0e461c9c6f98e251be21c7439e8065028606740cc822709ca0f640898d9990161f4c28842758aae09d40898ccf03b6334c2ae856119aa33241e38e1684eb066438d871f03b61d4c3a28cd304ea165c113410d809a1d941778c7f01ee2fec1308089198a061c02880331bae2e5c011810d0e4637546f98e250dba1bbc39e804700860e7c1138cd9022a0f440328ccf199a0dac71383ee821b33145fd8261172e090c0df810d1862045c05180ef0d22098c6cc816d03be1544357410d8112061c0288033021604346e48ed699b3056c0b08c31022e38323b1c79910151c961fe82dd083504360118089030e1d8c02380431c46043466742ef8eca03dc0268243035e0bbc5f481f71bd20792177c1af1bd20bba37fce311b590bbe0f481e504fa07dc5ff40f78eca03dc66c87251901087607d8daa81ef03dc3b2804d04861bfc63f8cc5172e061c10e8c95020e30c417780f51c66001471ece670dcd38ce7338d9085df0444121880118be38cc0dd800505de1b9a719c2431002317c04787270e3a0664177c15b1c1908761308039198a061c02882431bfa30c404e82ef036606c4367815b02160872713c51d0a4e33441d28ccc9c470e7c2ab82f51992385e2288310843b009404e808f198a061c028805700be00cc76b86d50dae1b747578df30faa37643a28141028606fc1cf80c104f2020c1fe821d1c2e))) (q (q (ReplayFast.packedGroup 6 0x5bc5868de48137026c09c8075049a06346d68c8d0e561db4367806b02de1c8464486b719220ed63158602813737f41da808f01362e3a1dacc2100ae014c019809b171e3b5c36a8df30faa36b46ff839f049a155c62b80390106086c64883b30762323464381f988b60c4204dc09b0273375c62b409b849a026a00ac05300ce00cc0268015012605f41f0813901ea044c07e810918162f745e880a31dc603bc72a824308a230346d68705180904e60498053167a2cec0be80331bd233fc5bc86f517a230fc0ad8d930236302c09c8027180207e402586d50db61b746f987d50e3a1d146ff819f044e142c2fe8c0d0d6e30420fcc33b03eb154c6074139812605f46c581af00a6363c0fc81f50066010c36a86d70db61b746f98e350faa1c743a28dff03d2067c11381390a1617f436387ed05f20ed267fcde902fa064461f815b1da231b608c8d92987f024c0198deb03321c6c38f87171c621d146ff82270bfa304410d824e87c30054033804d187e31b4088817d07c20f4604980330d9e01ac0ad81711bd60664373839f0e361c7c0138e2d1c621d140258dff044e0bd42ab83d10e4233fc6ae8d0a9d2f0f1418543e182fa00cc3868107182600e402b86cf00d6056c6f586e707c2009c1c58c3698db05f40498053006631b407a811301fa04245d88b8717023a2e0518ee301de39541218451176636b43828ba698db05f43868b870072399c02b8093006637ac0cc839f0e361c7c71887451bfe089c2fe86e3176d30fe71c801500ce01347338c3f1d1605f404980331aae04640358deb1d4e06641cf8e310e3e37fc3a28557044e18942fe8c6d04363b743114e8b8e1a019a744c24d1b553a0604e8751017e39fe11882809cfb17dc6b8406798fa019c6554e7988b60c2a73bc02704ea336a732c02502fa01447324e6d9cda384a737c3b907dd39b631f86ae9c47388c1d1803d19b93996048803300861b5412787d500fa388a731c7c309610e360b8838d00d939863ac88209ca70b0c226830a9c930b0c1754e338faa1bc436a87811c65391600a8c7a9c7f0cdc0254e33808e001c17e4e278886038a711c39f074e3886041821b19cd38362ae856119ce377466e4d318faa39e2625c7610cb530fe00a8b4f832203b21f0c39f18860e9c3718c4a85df0f8415b422585863b0200ac067035e005404782ef044a2fd40fb802303ca1cc47168e03008524ae718892a8dc3010c02580231bd23024051833706421b8407746f98daa093e0d78b4e844b0bbc00a808f00ce06bc026824f0df203d408b8de903ee008c11246f9811e06bc01980531c1a1be408a810118162f746f180a3048603bc72a8dad08a230346ea8d3118091be60d78e0d011e37a46f180a304ba095412180ef1b5a375436e80430096009c6008df50df2302c225854d0cd11be619d8337064a303c6048c05077211642bb46e986760ce460585271811093e1778015011e019c0d7803300a61be407a870d187e07d40fc81f716762cf45e8809d004a3b5c36a86d71c5a37cc71a86c31bb206ec6ff81e90a6e093c12286e90aae0ae41cf82f9061a3012374c77b026e1ba270bc45b1d8130fe07a81af1c4207942ab87311c5a30fa37cc2ef0df13836047805303ee008c7404d4b82162f4237cc1ad1a960692177c015011e019c17786f91c07014c0858c2d01ea00cc08a8101194631640518ee301de39541218451194a36b464e81890e0b37545a946f985de0054033804d0df21c125a7cdf31c6a24b60dd81e9036b090c0da46f98e1a3164051808f169e046c65186cf00d605c437c82431b5a375436e80430096009c19b892c8df301ac1b581af0df21c8465046f9811e0cdc02586d50dbe38d43d281e90df209dc2758ca8969f00e402b8ee30486097412a8dad1baa1b74021802719362d366fa8020925b32841c58c9a8e17050438581e88e0b0bbc00a8b4f169a019c0d7803300a630b404e8ed7004a1b5436b8df31c6a1b0c6ec81bb1bfe07940f485370cf607d40fc827f0e0920a60ef85b70aa215242ed892c85df0054033804d05de37f408580f5011e00cc0298115188a1b3c0b781ad0a0e149c28e8c43188e1abc0c483a507221f540358c370f3a0dac414490b9c5a011a22ec3c71ab90bbe6fe890b011e11746ea86dd1dae012c701806b0e1a0e2c6098c43023e0bba22ec90b035e00cc02981bb1bfe090c33d85570e1a091461f86d50dae1b7c71a8dd90f4a07940f481f503f209dc35386cf00d60adc0ad816f0436383404e8025017e1b0c060866f08b938361b58c131896047c62286f90e42310a37cc08f066e1be261fced7187e047c6094c3f811e3b5c0258e03188a0cdc1928c431abe30fa382c7050d9d380e0478ed70086009c61b445d8a6e11726f2c5f70726329e2a981de9217242c0d281ad173f136435742ef866e311200ac067002a0bbc07a8b9f0112355c5bc4b9f835e014c71c8ee716f10bbe00a80f505de114e6ab8b9085df005417780971c722e7a1f0c21b0d710bbe0268057002a03d40338e391bfa2e04367816f00d603e40878b8717621c8401c836b0066014c5d78453048636b43958dd50f4a329c5db862b074e0bbc1f04ca78436020c1cf83c90dde31ae0c48bb288a73b8c07880af015a114c2fb86690a9a0e4a177c50703590056033801501120bbc5fa8b791bae) (ReplayFast.packedGroup 6 0x15c08c8ce7044633741e7c5651bfe1cac3b68606848b1b443b8422380ae04646738cc30772088c2ab8dff0e561db430086251c25088e1dc8d5f061a0c4466d82cf059a117c22885dd0cd2338412a83311bc630cc218841915ad08060d78051006608045fe802300861b5436b8df31c4a37646d682431bc630cc04e81610d86030403282b9082e0dac16d82eb19b5080601c803300ae08042ab822319c620a40fc8ce70aca3372111c05700a20624111839f07663882111c7d50daa010c0128dfd186508066ff8dd51bfa1b746198025008506e61d98e7719c6010c0fc86d50aae37cc6ff4119807201a2033c01500ce325c6568cc3190201343868c610232021c0768bfc8247155c1864119995a32043868c61192e05f40d780511aae04640908c3319c202740ae870b04ee048c0b9811918660484670812317fa00a401b81af03b6339410081b919ba0c8c4268106840300cc72787d51a5a376438b8e0d0182066c241884c837333846728695073e06e400e8d7910a1048e01b81af0066015c0918cdd03721f5469687170aae066c0fc850b19c506e60d78033073e388c0418cdf0436339c1d98ce303f2116c2ab873f1bfe0ae416187230d8e00b466d4123835e00cc08386ef1a5a37542b28dad19ce090c2754107873e0ec4710408981de007c1854067802a330c6568c810e1a375c6304015809a019c00a8c7f00a2022407a8e39172e044408a8101021632546678c5f1862378c051825d04aa03bc72a844b08a233443348cc9031239c42a48cd28113019c00a8c7f009a022464a817d02462e5c0838bfb0237008c0af86e6820f00cc028809302fa3ae462f81071862046c0dc8ccc8237028c6c58ccf0236395466883a51cb506e6367815b0dce009c13a8cc68247325463f817d01260a940dc815f03321c6c38f8e310ea61d147088c7f192a024c0918e8918be05f40af81990e361bdc38c8e251be200cc02887170faa1c7c3a28227044608040ff83cf0486091421c43cf82be04640908c31199e02740148e8100ca03043ae83cf08321e5c1bb443998fe32540af817d16ae2d64771809902820f8673082808373048c7448c5f02fa024c028803317f6015c0dc8d57023230c40ae81990e361c5c71887d5087206fa0dcc1231d12317c0be8093054a09146ab8119186205740cc87190e3e37c43a287510446089c14d82810bd21d7439c8204824705f40498dfb0e2e06640ad815f01371b3c5fd408980ce005463f804d024602240478bfb172e015c04d80370e42076c669855d0ac233546ee8cc882470134033801518fe048c5cb8eb918be06e45fd802300861b5c6ec83e1031233442a8811f022e333c618809d02c2030420c8ca7198d1d7e0de801305fd1bd6161830a8aa32e5c0ef85b50aa2154c6b28edb198e3334196891887c32e5c01180430dae376471286d51d5e3ae462f805100660a943ea83e1023e045c6678c31013a05840a18141017e0304032806307fa0a6411e84190bd60a043ae875f0f2e1f0c1bb83a509610f860198051172e008c02186d50faa0e7c6f98eaf1d72317c1f081bb037e003c2ab86f501de007c0518ec1186233240b083a3075e050c6668cd1095a35b237ac557073e00e45cb86f519a20e941d983af199a33546648d5f043611446638ccf066220fc04146f588b633241d886b719a90f865cb802300861b5c6ec82431dc6378c04c8c3102c21bd405f41b9802a019c63f8123172e3ae462f8039009a015c1f08075031233444148cd5161a045c61880251dae1b5436b8df30f1206e40df85570aca33241e2845b1d82007c16782cd01e6097412a8668837331fc04e80510c0e00cc2ab81b90aca1b1c66482b9169f0f1470b4b3d8aba18a43004b3b85821dc2586cb971d72317c01c805707c20624668882919aa37046fe86cf0daa1b5c618815b1be6376404e8025017e1bd40df85570aca07e46644829843635ca0fcc3c503f11bd6137882887c3015c75c8c5f0072014401982a51b8237f436786d50dae30c40ad8eaf0faa376404e8025028605041cf80bf01820ff414c8083047a086c1408cd50ebe0ecc7314123802a31fc37a8122834338641814123802a06845fd806718fe01341528d57023a048c62f83e118611c861268dab0e0b37840df43e18052058404e8b5716b209346d586fb0e0238946ec8df11baa076c03180bf0182050c0a081bb037e334c0ff823d07fa0a040d9855f189506860268067002a31fc0d083e10deb061404d43e19bfa30c404e805700a22d5c5ac8033054a0f840dd81bf000a06cc0d884391c9e37646f886cf03b6056c6698143028202fc060855f05320a041fe8c4a887300dc1cf80830436076c66a855d19a50f863938d8301b6026a0d0c24d0137375c62f401580ce06bc00a81f7011210e200ac01517d2026c07a81a11c8a044409c41a181ea37f4610810b0273355c5c7409b80ce00545f4804d01360644049813902fe060c62b8c8d01da2e3c5a786cf00d6056c0b881a10e4232220d0c0a307c2046c645850f066e0684717804a87c33b8c72a8243191636b428787270e3a0682076c0ed07a304646ab413982722e3c1f083d118410f860128e3c8273024c02b8033006e1b3c753815b1c6237ac0cc8dff073e1c7c3a28227010617f410d8c90813700545f48c7b00ce013404d86cf00d6)) (q (ReplayFast.packedGroup 6 0x14c01987311c3e38b47188e4f0086012c6ff839f004e008c17a85571802357460242f9802a06d403b871901da0be464c86cf02b6014c01981990dce1c6c38b80271c5a38c43ea8ce9009637fc1cf82f50aae357467543138be2176a17cc057007206bc02980331bfa30d404e802500861b546f987d50d8637fc1cf82b905f2020c675820f062633d422d83b319e11c667338718880702740b086c302860194060853705f2100c16d8b3a8a9317c46a840ed835e3ae4631827d0e3207a40ad87311c5a010c01180ec80ef06d400a80770a920282397c61b0d711c1e1268dac8a93075c2a481d9176915260eb854903122ecc10680670c4a08aa033c6b7176e15742ff80671bfd152610681d70e1a2e1c01c810d073e152404145a5841a045c0d681a5108e136435785ed04551526106822b0be63b6c45444e5841a015c041839f021a06245d98829078a2edc5d385651bfe1cac115876d07cb189430043d18a761552100c60b0bb107ee041839f0219079e0be818518b1051615b8e15015a0a52086c1af00a600cc3bd86ef1c62395c49640ed8d9e2f7203bc01500ee02860eb8b8e80ef06d40d7805300660054076810d04a2079c0eb8b33166a2e6c5c8827d1c861cd438381e9014207ec0fe819b0e66387c6fb8e4f104201dc0a241e782be075c5c8410d835e079c0eb8b9b04fa061c0868e5903d22e045c387331bc61da412182ae83cf017c0d7815b03ce2e6c774827d03d21cc47038e1b170e045c0d241e783ce1c346bb8c6283cf06bc13e81e90e6238c46bb8e4681db06d40d78053006600540f383d104a203b45cd8b79172209f472c80570e0e07a45c3819b0e66387c01c85071bee393c0a2839f095a13945d98d8d01062e9c10783b1176d03b60768bff04022fd2076c1b501da3b3c3868c6287a3079c0da81af009a2e6c5bc8e43013a37f45c041e7836a06bc0f3825107a22e6c13e872f03d10aae3b482aa83cf079c0ad81b5035e014c01983e517362de413e818700ae07a43988e1f1c0e393c70d839f170e10f601c808287cb06d40d78053006600dc3678bff04fa061c0f487311c3e381c7278e1b073e2f7408e8083052620da0f3c15b036a079c1e88e6716f10f460d78e6717fe3b4413e81e90e62381c70d83d117b909460c3817d1931079e0d7803303ce005410781ab0a3e1afa0f3c015041e079c367805317fe304413e8187074e37b20f3c6cf181106d663e804d172a06d45fb81e707ca02141288c9302fa008c01780510a921b5436b86db0faa389438e839f00ca066c1b58507079a0fbc65b4251802a01340da8bf703ce169463e8b95041a0214011843d02da010c36f87a5045618941288cb70def19043574251810a31f4415825118ba028c08b80ef035a141c1f184fb074a32ea2d2cc7d172a30bc04e83e5041a021401185490daa1b5c36e86df0f1237643f187a5018208ac0ec8625197a169465b863d197e1bdc03a86028def3abc617809d172a00bc02887d502860ecc1d884ad197632cc28f8925035a363409745a5810a00bc415833918ba1bdc03a83e30a0e06b408f8cb9090a169237bc0510eae1f522a4c0850046010a21ec1ab07ca0834042802300861b7c3d2822b03b2189465e843d196e149c65c86a106761a544a3443d997a06ac28381a5010a20ac19c8c5d07c600e408f839f010632e4350854887cb0214011802f00a2056c0af8161192630bc0d581a5024a045c65c8c5d030a027c02186d51c5a37ec06e843d19761adc28f8cbf196e0e9c3bd41e7809a2e540da8bf7010a32ac63e8caf03ce1c621c8c08107dd094619682511961079e63e8cab009a2e540da8bf7010a008c00a804302be324c0ad8caf030e09f4042802f00a21b5436f8eaf1c6a1f543d281e903ce003c0308149095a0e4411581d90c4a32f41f28cb70c7a32fc1d98cbb0a3e06aa1f2c33907ca141c0d54391873e083c65f83a7076632dc65d851f043b360435d41b5802a015c0268b9518fa32ac37b8c93011a399c38c8caf041a06d40138025196230bc367839102e21aba0dac08d02fa00bc02880430daa38b46fd8eaf0e42317404f821d036a0502390c03901060e7c3bd471f89b61aba38cc7190daa010c00180051c851c6613e8eaf1c6a154400781e88def00540268cab18fa399c37b8caf020f083408386ce8def2e54367816b185e027401285510e1238b4021804900d6024465b838b03b232c41998cbc8aa309f40c381408a931a54428420184fa0802275c20d1d4510e62fa8d5088330e7c04144178a7e176a100c17d1d8906e63068082820f01ac115816f0bea1aba026c1d7002b00546568c81198600cc028804d01ea38e45cc8111022a04040858c9719c231846198dfd1bc6028c5fe82431caa03bc0428dad19c611446ea818916a63372033c76d0e55013600a8c8100a2330c6568033009a019c5cc870d18c2080464b817d011a041c5fe802302be010c36a86d70db61f54712871d073e01940cd836b0a0e0f341f78cde820f015c046817d0072014401981b919ba041c3ea86d50086012c73b832119bd06e602b808d02fa0144019841719be39dc08c804319ce1b540dc87d4882f02340be8051006639947118c330dde1f540518dd50daa36b40258243066e03cc2288ce08447028c079420199861c34630820100e602440428cdf17fa) (ReplayFast.packedGroup 6 0x6bc03280f5009a2e3c5c080f9170e00e40d2815b01da13946b041f583ae2eba037c065009a2e540378111192506d616782cd0cd101be0268b9500ca01bc0428bf702163b32037c015009a2e5403280f5021630bc08a81011972317405180ef08a232cc037832106360c9c65b8cb1197a149c32181a707ee05b40b7c3890d5d01be03280f5009a2e5408a8cb9020231740858c2f0146395465d80ef08a232cc1d78c7d0312112c6f18691086e00bc0378caf04aa06b40d2866909b21abc35c85c714fd01be029806f0de2004c08dc78105f901be029827d1bd90196032806f009a2e5c0468091010a325466686e517f503066ed81bc80df019403981b5002a046c0468091010a01bc63d8c8917d203041018c208183015c01280c1041a20241278c870daa0124193831b064a323c6428c8b0c860e2c29383f68183320c1248dad0e561db4367816f01821bdc11540c18102083c7098e6d19221894647855d0c0101be032811b010a0244046806f00e601c40da801503ea2fd460480c11bd2028c6f1811701de090c0d684371b5a141c28f8727181a09463e484f081832f4404e8ecf17fe083401281af0066093c36a86f3009237a4134815b0e16030413b82b7048636b439186c705b2300412881d9181d09a610681ab0dd2303c321822a83eb019408d8091011a07d46fe8203194107d6032811b036a00540fa820d00ae024404681af00de00cc0838c2d194202740128a99023220246548c9d0aca37fc39186c7057609d464d423f9bea0baa0fac0650236024404681b5035e01bc01981f5193230b4650827d013a00940f487311c5a38c436482b9009237fc178855703f632720fac065023602440da86e503e907f60d78e87186907ee1dc830c83eb06bc7438cec823700540508065036a005408d81fd03ea075c5bc80871722022c5d7820d0e1a2e1c0fd8de2847b033426e8176840f10142164203871a0e3a0fec20d035e01c40fa81d717023ba45bc809d01161c2c5d78277056e07ee12186ff036507d6106807300ae075c0838b91012a2ebc3868b87023220245db83cf174d06ce03987ef0456189431e82fa83631eec3df84b082e3097427e86b90c2a08aa0a3cdad0486378a08dc1b501360052076cb9b1c1e2e0204dc1d700ef06bc7438b9a80cb06d400a807718fe03b40d880651862026c5fd802300861b546fd8e8918be051c64a817d0235051e051820d022e378c11585a501de06b412e843d09f602fe30a86b881370194618820d18fe015c367816b02e2325404d8043004e1d94663409b82fa014401986d51c5a37ec744872118bd01961528c7f043e027401280430daa1b5c7578e251bb2026c05f80c1047e08f40d98bfb00c601942f582030e6e1d6434c82810282051c0c481e787fa12c20d9cc7f004a010c36a8dfb1d12317c716820d00a200cc02b8107087a32541cf817d0ef5026e0ad8161013506c6076807718fe06d400a81b103b2334a0d8ccc504923ae462f818716ae087c0d88c3103662fec01180430daa1b5c7578df31c4a06ec00781e700c605040a1806504f235120f3c15f192a33646f141b384921b3c6fe815b192a1b9c0cc800504d21c6a0d8c2491d72317c0c3805116ae2d64019821f013a009402186d50dae3abc6f987d51c4a37640dd81bf073e06cc0d8855d0abe335410781e717f6058403281410286018c06085eb04f20ff4101873b0cb5079e01c8057010507961e3830c827b137c36c40ed80ee00540eb8b9680ef06d400a807701da04f40f38be900462d2c5a482a5035e010c36a8df31c6a36b40f481e5053608cc14181fd1cc1079e09e82070daa010c025802700d632141c58c8906720764647413d83ea06240be81af00a600cc0fd82a703ce2fd4652802300861b546f98e351bfe07a42ab813d0d861adc15c8ca90aca2d3c64e42c1878a3b02153c1fb03ea0624106824f0daa010c01180251bd230345e880390b4a045c27586e083f707d40838057031205f403a820d03ce329401c843d105213ac1e28ca9194232742b283210d8a37fa0fac1fb041a1be4021804b004e008c6008de903ea0946193833b067230146058c090586114439f41fb83f61b54103c1af1c6a07a413b8df31b5a090c10682b683f7010c0258027041a1b3c0ec806b09be07ec3b28d0283f7015c19c81fb1d722d420fdc03903f503b603b80ed036a081c6418be900463b7c0214207990609440c08c7b054e1b5410342a7835e37cc71a8dad054e07a2128cc8304a231ec1248dad0e4e1c7474c4251990609246d68dd50dba081e02180251d95066e34484fb0d7904de36f87a507c503b603b81b5035e014c019801501da066c0c3825116ba2d7c1038bff0046010c36a86d71be638d47128dd91b5a37fc0f482430cf609fc09b813d1bc601943618c350a6e03041ff82db0ee233a416085610aa633ca103c18716be2d7412881af00a600cc10f805f1bfa30d404e802500861b5436b8df31c6a1b0c6ec8dad1bfe07a40f285370cf609fc13d813701820ffc3668737040e1b3c2ef816f0d5d066e00a81b500ee03b40d7805300660be417a81e90d4e09f413f8b5d17fe008c02186d50dae1b6c6f987d51c4a376438e8dad1bfe0e7c121867b080630d46f18c9902be01940cd836b0a0e0f3467683f30c7a190c67a855d19e5100e757840285eb)))) (q (q (q (ReplayFast.packedGroup 6 0x68c0bb4b4b90f609bc4324b498da610721c6c38d104d2cee2e3841a966b306c0b18be2966705740af8bca961b03a4202842d08ca119c1e28d5c87c317940f183e09533014c377492d87520afc1828e9506a124ae1d682bf0aca0c12492c5650605246604f8732908f0d8c1b484d10d8d20fe0c7877a8207040c07048378a1213c2415c28b02a5205e1e383108eef08240f6476586de0db45e6475d8da220623abcbd502062efa3a9c5dd0be20d823a8c3c70d711cee3e9880a8e6f16f4301473580b6084c041473380623812398c5410e431a3c334471b8762156c17f47198c56089a388c0ab01e51c36226870b878a0c4232dc3bf0cb51be61458213056d1bce1458d3482df05bc0b246e987e214b2373c4a70d411b961fd846f08391b8626a86ae8daf135421646c98d0a07d2363c40d09891b0e05281528d03134c142465b85960c32321c8030da218ca320c2c505d517262d986a08b8f1ebc40545a58d061a722c0c4cf080e10ba2afc4070865151e17484328a6f03a4272c69108d5114e34882648897101421844039a860812163c6630aaa0b1c17543ff880a10ba1f9c69101d209921f5c53b0ba90f3e268835b09850e3e269838e879b1f3c288439d8d2203a424d8464871f053c262438d8f5610721c5c7730f3d0e261ec85e706f10bee3f3882085f3101c26142f58cbe130a178c4cd0d5d0b6e26b88fa85b3135c14242a78c2e185404142858be61aba134c21b0c45094631181fd8b921aba0fac5b30d3506ce41082310eb20a120d0ce3b0d2d065e1188284809f015402783d906f105c635a829081430284759824d195d05be3cb871082db00cc3bf8e1d1baa1dec0b5c00b0379051e3ee8770828b0d941b482c5073904e617f8777008d04360188443102e36140714109804e023c1998046820f14fc2ea40db841e18f4066c3bd0c4502867598c62813b12fc340409b8496036a042c53d004101de20684cd09ea130a037cee301e6113c0994067814a05a40a940658bde3b6a020c15302ae02cc2614015802a01940208cab1c722e5c03381111929019e71c8b9718fe014407a81150202042c6678c5f1862028c0778e5508a233446648189075e37f45fd802300de0214033406f86420c9c18d8ccd19a6331c321852707ee069c26f816e80cf00cc375404d8a8e19a2020c06501ea0054037806700e60134020808d0122021403b8c7b19422fd402b810d02023b3c62c8c990146083408c843d19520ee477180ef193a090c21b8565034236b203bc07701362fa46fe810b1841026e07a809b1bfa04547148c0a813703d41538d4b04d2015c106843d035a0fac1154077981237f416c404d80ca03d409c809b00ce01cc038806f00ca03d400a809d014201345c88077010e065c07e8b79170e015c01c80a309d63b8c0778bb3048610dc6d682510e4d02860eb8108813b026c033806501ea355c5c88095175d026e04d809d1b0e2e3a04ec09b00ce01bc03280f5002a0b6c10681ad013a361c2938bb1036604147188147170d02760338065013603d40d2816b1b0e2de40458bae81370054050806f00ca03d400a809b020e033404e81a5035a13640bc814503fa2e0204ec10700ee03340d78d7702b60272083c0f51c51026e0338065002a05b40fa808b013605c40838b7882e303d40d281ad09b205e40a2c1ad041a015c21e81710289026e00a809b00dd05b6033806502da025407e8c6482db019407a845305f20bd4033807100de06bc03280f5002a0b6c10681a5035a056c0b5816d0a3a0bc404f870b04ee0adc34586b90d5e18dc11542f985ea019417c8c5901f230b217cc065002a0be40eb8b8685f303e46b38b8085eb019c03280cd05ea31640828ca285eb03d40d2816b05e2041468d808b18150bc6632808b17b90b6e6c38076819b033462280f918cd033608781051825019e0328067019a0b6c0888c7a85b70334033806f00ca044470142cf859e0e941d78d0a859f34741d18d0c84f315ec2c08668821b042c0888c2c819b019c037806501ea0054066810d191206b42938115191504360858c2101ea0434641820d034a06b40b6811502021abc6458c570a3a378c115825d05b50436019805301ea06b408a82491b5a322c6ea851d191a0e940c786ee819b0054033806f00ca03d413c80cd059e08340d685270a3e04040868de304ba1ae431e822a859f01940378067019a03d4134c1ad0a4e3b3c08a8cee821b045463340cd802a0194037806704f203d4167820d034a06b40b68101021a028c07784fb0a52125c066410d822a319c28e826918d2062408642db8c6e1ae2167c03300a603d40d68ecf19da04540808cef18c614746f1824319e224ac6d6427981ea09e40d281ad09b20b3c0bc42d98216310a167c2a7041a015c21e839f09fa0b3c0c4810b188d0b3e106810c854f04040858c1284f33b3c0858c3484d331941d28c6880cf01bc019805300ca03d4033804d171e2e440be8109022603f45d88e8b170d080e26e86ae82132e440848b8080cf01bc03280f5002a019c1018d87171e06b4292864100ee093e106822a840703d471c8b81035a149c0fec10f176103b634586b8813b07f404e8e43021e33ba033c01500de019407a80ed1b0e2e3c5d781a502da01dc10686af045607643128637176a2edc1d3810d00ce31aa076c01500de) (ReplayFast.packedGroup 6 0x2892681c2b10d161b0267fc6870b2533d61698e74994317e46504cf38b2e3082678c59d0d2d33a629c8ce899df0994676c0ab02a933ae1378a2c99d316ac2c44ce78542250266ac67b19a92b4e23c848f15a533960108239082219a2407c67f017d1fd640787f499c7104407584e499c319841484cdf83b6193266ec0971a61336e1e18648832f0a640cb47e985ee15a22e2c7bb0fd21712223c0d3088d33664ab80bb162133563dd87e899a719ac33689f899a308440f84ccf8cfe1af2664c483090a11bc56e41b385321a9c0d94cc784de28aa649c483090a27a2485c09112151c6604b8718907f00cc41f4837874a20da586c49b161904360c6810c98f319d46494b7d87962df241ec46d10792dde1938b7698eb31d463c4c35831230d2608c4d1182124961d88924998b0834041409b8316026a027c5e7009d209604a882490470ea4411481f831e207a652c4cf19490d2e1d0834a892f1a2424b4c018bc230021f5c5ef07d521662f588589987173c6a94cbb842207b20d3c11f034d32e62b28138996308540414caf878a394a656c3d90a2132ae1e186b8995319bc35382991005329e330828e8f2b1a5c40a8794994b053c6484ca3846a098a605cc0b1bc532861528c3e993b19942c747538ea6175a64dc6d51be606fa64cc1bf1bb6010a43ec24d10f9325e33382668d8b0f0c10a85d10c4504e609c86c4992b06bc0e044618d12103427f84608d8f13fc3634c9388e60fec2244c7385420a8c4b04b7b89aa10ba087c10f16f52df61908c82901f2df440748fd938e09cc47e47f596fa2eec3fa8bbc96fb31cc5be44bf816612fa648c4070989323e161873e86970af41b6834a98b315cc0f24c15849220ba3b9c111011a010a076c0ed056d0e2e2f8854306b2175216fcb8302023052045c32906ea00ac04583a305760e2c62c87791c3a1dcc3d082df090e0f721c5c32906ea00ac045847508f60b7c1c583dc991b15940de4c8b87fa106a39dc73b0a29322628d84ad0a09321e26081548a4314843574c85831a110c06e4c8399060cb41998d14990733e419c8cfc99031554331843298ff05b41828c7d801a004c6964b77863e2dda400c25310011b4e36986968f0f1e1c19e4c7b86460cbc5ce4c7998f233ec19d8cfc98f30cc41998d1898eb0c6c19383251a1131ce1928321064e349262dc1af1a592c363488b0c97e72eb418b8ba497cf38c40de4b8d8cfe1a7a5bfc68b18b52df65be8337067234625becd13067634525bbc31917412dd6331865d08cd1e1e3c3881a8b231e2c391458d8b2219742c6491989b60ffa46bcbc302fe2efa468c8d118f205845f948d182c605745f3438589820e140b94547880a136c2a348c386b61752460c185123122f645e8b7f16e6057c5be48bd917a2ddc0b08b8c917b058c0ae8b74908b17d42f683628273004c0028138908717cc2aa471f8bea1c7a34dc67f0d3521061fd841a907b20f442188d1117920f64228843107a234424188409087210c46188d709222302461c47b08fe230a421c845107a11dc42148d1807a00e42028466917b22f42458487118522f64688491117931ae0e08de101c531a6342869a98cf134c3574c5b807600e4158823504d52e4e33f87fe971300e401b8c5b171203f45c94c5b8222040462d4c65807a00ec631c5390b1d091e33c82471b791f361fd8dbd0a221ecc3e64c6183020aa262fc1011d6d1b1636281bc98bb114409080ee98b30aec18b82fc92170f74218c90b0f41006600c801d1a6e10c23bac7750f19315e6bf830c989714fc2ee4c47858a0d8261fc68b0d7512fe25f8158986b12bc0a442af831e0aba04fc185013e038a619c031031a1bba618c18b01c530be30d808297c72af430c8ac08af70f0c2e682d306c5125e27d80f70336125c5d98b5117c614a46f18255080a11842168d5f0af619a23e0c7eb0f8130b600d80828e1f0184151870e984f1844612c6870d7130863398696983717ac1bb4c1989b214b2235c40d0986196c2354c138d5a05de035817698230d6c1cd46418c821552606c8030f2e0df2605c69108c130163b187f2980317ec29a85be8e1f059c387841e8b03128c2c0441780ba016c20b4bff894a1a72060c0c1008d2ff602e80571cf91b6626d86d897f719ec29a8d4897ef1a1c6e34bf58cfe07d25f7c3d70c5d2fb61ec8d9897d3171c3724baf89ae2eba5f1c40509f62f863448464840317b41004bdd8f361ebc20d48c98bd623225dbc05d00b601925dac5f9054a1aea5d3c4cd174d2ebe2fa8bae90b3017402d85e300ca21625d9c4d5092e0ffa5d8c3ad0c0a1f2c3774baf80ba015c1f68398974f017402c84f9098d2d7e02d8b5f174e057c0b08c24974f2d7c02b805b178e05745f648c980ba016c2f288c897370d1c2df4b99868e12c25cbc3fd08392e4602e8059099e2e425cac74f0f6108f602b801b00b208f40b94b91880e13225c7c4e10d792e1e27084b28b6716cc34f4b4b9696006c77180f31703127c45b4b7990061b443174b5f80ae016c02c8be118e6058c60c4b5d8a7219a217dc2fb0b810f86353829b07c12d6602e805b0bc2179c464c0651191080602e805b04012d5e5ab88e30bd221625abc5e10bca216a59ac40d09fe132a599cb351666309c0b08bee966b2cd463a4b538bce202a5a8c4fb0a552d3e02b805909b2)) (q (ReplayFast.packedGroup 6 0x1a5c40989d50f7a27344e78d33068e2722478ca0d137209c447848ef89ba11b421a80c911de28344ff847b11e923e626e8285047204f413588f913a127c629a85fb0b8123e64f88a13140e27a450a89f511f227fa4f8c9b713ae27544de89f11b89289635286a3140526de33b8675136d27c64e684e3139d27962168e6d086527862ce8599141d26f64ed89df1a3a2782479c8f304e226f2477c8ef11e212044fd48ef892611e4477469f942216744f2454b93c61674505428f8bd627c211cc4dd051e08e4214c407194a053c2808ebb099108e614782e709ba0a14512867f0d5e153c2a58b8d0d3e19a42148499047210946bf8d6b0a0a2a2c6fa4a25851e0b9c5128aab047a35aa555cb7f1a852a2e03e8c650c45289626e8285051e0ba44cb82d70cde36d4483880d151628947338ab115862b146098a90944b0a147438a249517265c3378e71120e2ad45558a8b156e260c53d880b068e0f5c3cc8c1a9b2f1abc2a7869a922b124c23c848f122908f60d6823c9ad7249c010814b1b3d24864908481092a2b6a490c91708fa24823b1c763163d304e1a38c04924f08e4010442580b2015c0bc428f89ba0a3c203814f086603245c98e8915590a3e26e826b051e36d474c8aac851f2e4c493813d04d6109426e8285086603241474927827a249c270826b084a137414283f9182634bc512c26f1449304e3378e6715862ac46a78a90924f137414289270866031c064813d1ad619fc6678df50d5e0acc7108669051206b46094d6b89ba249c21980c904d62ab2147c42d08da396c1478a24955b396c1478a2e924f2e4c556813d080a0fe413584250cde35ac733828f124d35ae1358aad1cb528965128a1f144628b45158d1d87b21512556c409027a0d9c26e8285132e101433383f904d610943378d6b07ee367c09a8d1d1cce29344108699155934761378cc7143a289450f8a23145a0f6c1a38d1c955b2b0c5588d3d1b2e2bca526c6a50d462c82493ca4b148e28f452884e31a9d241e35286a3155923e61ed8545868e0f32147c26d121d09ae26e823505620a3c0f782b1046a0a3c1358081042a340c6fd8505089e10b2212c4dd084a101c0a784331d1203244838a26884b23e426e8545084a10b421980c701923954135813d124d290e10481ee924f39c4270866f124e09b45c98928924f29345248a4f146e12646a784011485109626e813d0cbe23e455c8d6b0d3a06b421285a980d605ea2a2c8f909ba249c21980c701923b2c2a28ccf1d6d1516142842d05662ae46fa84990d361abc2d485450c46205c1e182d51afd388629e85391afe188a493c13d09ba0a144cb865f1ce238841fc88f90cde2ae46b5869d084a06b40ba8135124e3b1c483c26d120d37ee2028ecc91f313747648dfb085a10cc06380c91caa23e4135c23505621a2c730826a9bf737ec7454ecd8cbe14141e486ba9bf7199c32f82b11bf53b2626e8ec90866032447c8ecb846a340c158868b19870a3c66186689d933a2c710c2b11c413b1e3518a49146e3b1641086991a793aee1748eb9858a0d8a75bc92904da293a47cc26f11f11d8e3378b2915f226ac5718347053e0f5c3b18c1a9a3b138c68e4d6b89ba35aa1e6c4e3079a34ca4cbc9971333178c2f285e1133126be4d785e50bc226ca759ceb30bc617944cd4eb3936217ac57f4eaf8bca17844b84ea78d1e071c29c85ab0b151a7e32f84230d3d3a6e1de83f49d33101424c842c9d2b2ae4745c26f144d39de2c7858b078e0c2a47cc27311f135ae2528e7680bf017c0bc45b18b6235aa744c23505620a4271ac6a51c693a1e11a82b10d1637ea740c3d900c20de257ec2d30aa926be59785e91361265e4cb8afd0bd626ba73ec2c506cd265e2f385e9132d1efe22287b70f7d39de0648434924f293413689269ceb0a7c4c24e71853e260a736c0c9095537ee6fd828e9ccf0a7c4c54e6589ba0a12731cdab06cd398669c828e9cb709bc13988f6834319ac0d04e59866a0cbc1918cf89caf17cc29c85a70aa9394e26782849c9709c44da4e478d1e2d32722c46d085d36ae2f98daa9c8717944d04ded87f62c4a6f2cded0be637926ebcdd7126138f6150829f125d38ee05c841c9c6b0ff459d496d84de25b24b5c26f12d5371e0e38dc69c5f01840b34e2387861912702c4d71c0937966d58de506d137b62f988071bd9388632f86bc8d9b09bc4b1467b845e19ec36649bb8ce626ea4eec48f13b9386e725864c9c2f16d43264e13846a2fa634782668d0719b45158a230bca2fa22d9c6830b652cee3368b3a9c231034707c69101d21192706c3ed0a5938161f685289c070fb43224dfd8452020a6fdcd39194537d633f86b89bdb36ac6f283629bd70fec20e4de984de259a6f2c3b70786378e2da86449bb317942f1895a86f701841bd4dd7854625624bec29f12f9371e3478ca2880701842014dc18f320dea6d5c2d3058a36962da85549b272a7451089ca9b1f09bc50f4cdb876e336a6c6c3b706c5362e1588d878d161af22e3c5c708411cc611a87309b0b0b2c1df8362994f329c35e4c0b9816118a6c0c6890cd135e61db83f49aef1a342c94d6d876e14a26b0c273120d24fe33a893e9aa703147544d4b9b4a1a5a6a2c8611a8722cc1378876879b1ef41e64d318532297a68dc273120128861378a20920b09cc4824d0d84de) (ReplayFast.packedGroup 6 0x14b6266852c999f19fc35c821b199d33ae080844899b7309c3088bf70b4e13ac3234b7b89462dea48fc597123d334e1aa84c28a5b13e42964cc9877a1ae2663ccc7165e179c57f4cc78bc2178c5804ca580ae01741cd4c9380b201742644a4998ea2e8c5248bbc98cb1a3c0e380eb04cd306e13989d2982703941334c03916e09bc43d4b8b8cbe198405a4b518a722c9634781c71ced2ab629e82e70aa929de53b8a9c936f3a544e8426b936e2ab41354b1d8cca19741324b09914a166c4474b038b0619a220fc3fd083d1096347858e847b137421280c904792bde1f08b1894ef2a0c2388aa88367078c0d94a11942211cc2448a7695b717cc5cf4ad585ce102421946098c12175a546c5eb0bca2a32510c05900b60a52506c05d15a90de60a68a2085bf28341bc410b9b560d8a07cc2df021603e45c54ad5858a0082569c2dd15c50b3e1d582ce95570a6473f4917922e2582168c2d106c12a7e69b8432940b199c3328a04951719bc6694a89878a0c3253ac35f07d5292618c8baa937b26f46f68b069427336c1b240a1868e0282490c23107c1245648a892092bb099c0578668922f27140f18a129227039c09546cd846e0082328c3bb07dd124e328891309262b52328c48d090a245a243c651083510a624384290d9a2c2223ac5e312b90d4e23a8352947f1a4420882370cd1031e26e8d370042031c2174a3981d2383c231840f061928de0748260946719bc0d94a258f2a2a0c54e848315711e563ca8489090a29ea053c0a7015219a2131c23704c5288620a84c4923f179c0d0447588ea11cc23a848d120524062098362890311f44e3447595261204480435386a6247a0a2c1451ae10d4e5548475121d05160a283531af5284653a847d15252836346858a923f2c1448f847f15b1282e14f89789413396c135c6931c9609aa502c2d5124d2806161830e93fb331c4ea49fb87fa0fec54f49f7893a27be0d18b5093cf17ec3f4469d894e1a724f1c2b30c2e1aea4eec2a70d7126f61fe840116091f063e08d3c93731a8c76249b7955a27623b1c4e10ec526ae3488dbe89672e3c25949a99a1a273a3cdc5030d7119f633e822f0f3525be73889d08f7708bc33e87ba8e770f6439d44a581921294217496d8f8216fa4b5c03d1b9125961a383768ff30b746828d0106de300a3ebc3d706ed1b362488ad88d8f0bdc68c46a9881e3602340c3c106c915ae16e83d5090636e4645428f85ba2cea0bacb9302e907fe2b581778fae1fe20bac17513b207fc147814f027a1a040ba84d302ee1b1c4e584850d5213844eb89c907b214444e687cf07f61ea420e80b702f11aa60a784d3098a199c6cf417793a205d633781ff027a0a3c340814f09a605d47598e670d521b1c54e8ac515862a4455486a307b211bc0a784d30e7606440bb46a982ea2ae2341c3c106c505d6147814f09a604f40ff86c7050a3a243548a2102ea0a7c3664175890a265c3378ceb1b1e0f641378cc70d461cec0c8817512c602dc34146a9851e053c35448f38cea1b4c6d1486d85ba368a3b1c5f90d711aa67448e8a8d3f198435d428f8d3e04f40ff89d1107a1aa44e7828f1392271c1fe886d068e2752354c69f03fe272a34fce87027a07fc4d5869f0ec61aa414f88f3134e26c44cd899112bb0ff41a3848310db0b741ea886c91e70a7c4b58485053e1aa46f4826f07fa25944b782dd07aa0d1c436c41b06ee21ae3cb87ac8ec707fc4d5869f0ec62ac47598a9110d6120c541486b9c6a0b7454147639a1a363c4b684851c6a09bc16e8a1c8d3f25744d488f30cde1a7c57c8ae310d62c7c593886d05ba353c3b184e1184d1a7e4d488f30d3d26ae0ff8a21153925b6137896d0bd6178c4b7496d947217944b3495d853e25b44d5469f8d3e19bc40587af04de28dc519872514910a3e6ec828f12b905e6035817893531a943518b1c88af115c334499594f20b7454448f98ca22cea390c5390e4123ce47985e30bca2652479caf70bd626a2478ce6713b1121e243842891df1214244848d122d23b62f481a090db29343378a4f13562c944358b27045e0a7c5fd4487890e122c571469f84de121434f47958f2a2a5a435cb1f07fa2c2241ec83d13d2283424189f8907b20f464989dc907b278c24489f68f2b123c53a469f947e1224519454591fa2a0a214c9291236120c48f426b955a23b211cc26b19922b4c11c426b8a8a10a4135454b82ea1c44096454596062c2423e8ad4885311cc2448ada86f30c2c2c6426b95c611c458a4239960a11dc56c41ff89ba07fc6cb826a83ff09ac21482e705d208e426e828506f21a246da823d03fe20f46b541ff8a8a08f46b58b7f03fe21c22a2c86d10d635aa1bcc26b05d21374214828504720b5c4cb854b11de27241bc88f10d3e284c503854513fd1a7e1bc8e87136e1a7c4dc454b940227ec4f78a09141a282c4f1854b068e19d423e83d70f2a0dda214c4dd08511a7e34f859d137923c61ec83db13b523be477848f08ee27fa477c9e908f2277a135cb9304d50de64fe89f3140a28444f3834707aa0f32135c4dd04d6101c65284ff13c909ae26e8285047209ac09e88ef080a36d4216846d11e227640ffc1ff11e6167447e41ff944a265c4eb89b50cee273c34b81a1102620644ea87930da227241ec83470c660de40ff895891df08e447788f89373))) (q (q (ReplayFast.packedGroup 6 0x167a285c73d0f121812278cbc90c56025c19084f117b2142c2d6c77f0dba1c6c00380468a17156c3f1859e89e3025c1908c55039e2f12026c04d01e2113c5ea832509db355c5b9404d809a2dcc0908bd5064601be0ed8bd8809b00fc192831b064e2f545e68bd9023e01bc05680af0d6a013222cc3a706160c3421b845b08a2155c5eb8bd5031e181441b87c90fe110a65ed873f0772356421b845b08a2155c5eb8bd5076611645e5818f0c0a1fc43e484f10a0e142c1fa83ef178616b448c811d085111665ed873f08b62f5c1d9845117aa35642ab8459086e0ee401c8735178e24742568ec50af215dc5e28255015a06bc70a8bc30306142c2768be70f8d3b165ed83b900721cd45e3873f08b62f5c1d98d590aae2f644578083042e2f1416f81af0a7e06f4395876d0c0216f45e888470156008248ecbdb077200e439a8bc70e7e116c5eb83b31ab2155c0ed8bd9115e020c10b820d178a0b7c5e481af0a7e0da40de8bd10e5616f43b68b3c91df159415d83b1060904de1d380910c5604dc025464981060a9c05f83bb0c91124e2498ba306423412249c31506362ee2214c429092623bc24a848f123923fe47f89c904e62a424e0cc390536270275cca9d128202ec4ec445f88be19a2621c69108c930e614f829912e90e4e26f839297131d9461c43739712310c1b98bd297130dd41b68bd0886302442188b889d3313f405f4b8986da2e22739c091066e0f8c7398044897312e40ab4ca58cd20a1c2ed4b878162054a584c321062a2e924dcc32b1a250e1e5af838691b3178c4dc48af915e165458488d916bf14e430886871d721622584c8af0b2a23641c3c5390c221a1c1c38588915321542f288a891b32c2474c48d388022e1a457ce99115e167444748878d4e1a8c44348cf919e11cc24288d8919f233c23c88d292db0f6428a485b87f611cc20e484f8bee25b20b9c05700b205cc427885b16bd25b626d82e91949221635286a7110920ee41d827310c91bde1a385e312da12c21c3ce570be619143238e6f070e1bda75dc4d505093ae603d801d0c2203dc1854c4b80ba016c6254eb78cc219942c44e9f838e077a641c06106f9307e2ca832719052fae0b08bea91a3234460f4e998b2a1a6c45b4c9d8cc2327274ac4cd0991222611a8a2090b7216c47181e3111136c6343853f1b6108ee00f823a89ef17dc2aa435586aa13dc2614e8b85461fb22c9c5930e5a175273fc4c10a0939c636a80429cdb0a9c07b4e698a0602fa733c6170c8d1c6604b87189cc311343964dc78562371a6f1c5f916f136c630c85889b4f136c174842c99b718442d385f319b619126a9c5f31bc5348e34386190b15344620682d093cf16644f34abb930a2aec0f18a5a9a1f101c11a81511aa532fe202869101d2119a65ec67509c6369a3bac4cd09b20552170c2bd069a1dd4170439d880a0e7265cc84107f636c25ccc4011731182629f8608814b029405484c497bf09240df415d82c605745ef4cb3849228ba63bc56102d931561d88cb886230ee41884c23984632f468785651a45308e6118cb30ab632fa611c5610aba34425f8c5610aca31525f2cbe502c205745f84be597ca058c63b4c1f983e2f3a60bcc171789307e615815f183d305e60b815f18451d0e38e87429cb7313c1908c409c9702bc0794dcb876e3ae238ccdcb0e3138f605580ee98fb0efc1658ec082db05b463e82fe9c4f0b143414e2187660e9c28848358bde20d22b6c5970ad938661d986069c13133427c84c49adb13dc6b684c29bd3287c13789c8992315a436689aa97130e841ef458f838a020a2b4c541060e163a0a3c1470ad11e1e3c3869690ff01647044877812e3a7a375c02f0dd521c601b8ea290df016c108808290cf0ea415f82fc90bf063471348498a36194241ac53b0bad1e0e305864680ff01fc5c988b280ff218444b889d007600e423c867504de21dc5bf82611b562204152888d00fe22b42ce8cf107b6204c40c875b0da22aac0f088ad10a617a40f1862f114e17e42f785d680ff1e0c732807e84db182c2eb407f9bda01fc430878304de00ec01c887704ce199c1368037035604ac21382849067133c64847839726218403f8ded113a00ec01c8037095204bc05b8d4516fe099c1168897112622043728299180909c63d4878284db00e401b81311b6606aa03fc89d00fe09b4419827110be06b46f488710d9221bc1fa8b8910cd09c6136883304e22e4c438426d9c3220d443f826d109121fe5c9887e9c3306b470c883890932e4c4244e19913a01fc13988b30d9222b41fa8b891119383e0478046980b1ec43a7824097130f6c5c4438f8bce30120b8c6610cbe053c0b8838e9bdb37b4700c67f116537ee6f488389bdb2184137868b10ed37a613988609bb30d0c2ea483584de09cc41a428384620a641414dd78bde1aba6e4c31b1a0d07f60fe84c29b7f133c3574db9817610826d5c03b0072365e332865d04cd31a62db8c6896932d2434b4d8f8c160faa6bdcce713b135c61268e68859f138416746098bda1822252c4dd094935ae71e8dd6982317c4608437989a60de224bc4d5092d1a76342869c97f71a8c5fd4bb180aa2ec237ec0311c010e5e0c086fc872b0e5c35683949a7b1d141134d1d8aca24ac70c81be9a1b0cb401380449a031c9c36d8043000a06f2460c0511181) (ReplayFast.packedGroup 6 0x375464a4091812202546194d67875e2f3c1d983ab17b62f441658c589ab31ab43264d3d8126023c619cbc301ba2dca5efc62507e92d365e68d5f179d2cf60808b7293571f243be482b82022efa3efc3b107660eb45e787c797ae39845e8430388860c0a382c3b303aa07445ec8bc90c52024c69e8c32885318a411343df8dea2f320e0c03d115e020c39a8217041a2f1c5e28bc900a606bc0e081bd011e34b439583df0eda0ce459e8bd30b7a10a45e846a1873e18122ffc3c71d81168e0e98bc885bf07440ea8bc90b3e2f6208ec24b177d03760e6882b03b62f646ab8695178a04745df824d08da1a8406e8bcf0ac20c8c21f8ae7146a2b7464e89aa81bb03746ab8bc50f8e1c145e340dd978a076c5ec88af006e2f6c2ae85ff1ace2f546ab80f5023a2efc12685a301ba0cd4191872717a62f3c6c18d5f191e0ee4161868d05be10dc33280df01322d322d1cd6717aa076c5ec8bc517b615740eb8bc90c52168a2ffc1db17b22f145ed855d179a374c6b38bd5065e075c5e485a38d2a168c3ef8df30f122f7c0de8bcb1ab216e42ff4dd383b62f643148eca8eab1a542d04705835e076c5ec80f5023a2efc12681bb0e4e1d546e940e18e0a03826cac65b17a133761998c6b861a0b0c5e647c7878e116601b805b1961070645785610aba2f3c6ee8bda812f2f6c31583a7012e155c040843708b22efc018818b001e2f141088bc70f8e2a62007c18b0062094c004877b1c5638c400781c0801300240058c6a8fdf085c7428bc488b30c1c22c4753841608345e28bcb035e094c04fc1c11bc2027a276c62b19b9119e5ed8081074e0ec41d983ad17a62f3c5eb8bd1060e119c29f86090ea613d41fa446789fe3652081cbbf031a2f5c0c28bc100ea155c21b81af17aa040c5e5820d1792086c5ed868d010201f403c8467060e0084058857717b21fbc1ef833b16e5040e0c5825303821c9c6c180e1020603d42764ee9977e09645e54ed588863b3e35b8bd69cab3b8c5df4e4d886e110c76a4ddb88b62f5a686c3a51c99326e62f8bc4993316e40f840dd849a06fa008c011002603746f081bc905b1df43bf8d831baa037400781bc8ecf0c841928bd30a362f522d8c1810fa90976029877a84af04845b98073073e03a407a824304ae2f4c1d183a1074e2f3c5e88bdb0dea31f45e685570b0a343464d8bc484af04845b98073073e03a401c80f504ae2f3c1d783a907622f5c5e88bdb0b620174767425784861bd4188830b179a155c34781b5004e095c64c8bc48243048412e45b180ea039407a82430b622f2c6ed8bc3055a1d9c7168e311059376e01c8e551bb62f522d8c3af07623b745eb425d81d204747748bd30b622f2c12a825d1dd62f3c1d88d859b0a086c5ed4eeb836a1cfa774c0e907460e845e7872d17a1376e039839f064a0ea41d88bd117b601740418215178e06bc0dd8ddb009516c65e180e901ca00e407a824300ea0e7c5ea8019179e0ea41d783b117a22f5c5ed805d0106086410a820f178a2f1c5e481af1b223ad40ad8c871781006639f8c8f0622006450885b114ed395608f8e549dcf05fc0be8bbf178204842278e3c9dcb2f540908e549dc318ac76ec6b717b53b6635b8bca80df0c7c0374ed782422f5276ac0f3177d36161d78d8517ad3b4e01b80829da302440234ecf978a3b3610c80829d97075c5e44ec9812e18b41f14c5b86420c745b9882b9ace2f523b9c55b057e16f4411892d0f1a110c21d8e1d177e2f5438d832716e604846ab46b580a6316a0ccc183030205fc0be8bd717962efc5e0844f0072016405587110d6a09545a641118222340438e8c5f03322efc0ad8e7104922f2c3b9805300a22f1c5e080ab10551dce3ea8d2d0daa00143b94ec780a601545e38bd1076e1cd2738c1bf105e37cc0008e708dbb15941d885f9036e0bb40ed8bd90b1a228c36e83231aae2f546b3812117862efc049817f049a20ba36ec1db17b218a41d885650dba15941d88e1d1c620bfc762c01319193a162cf8bd91b9638560ed8b729b97025c1908c549b3b0dfc6e54d8587520e8c5e88bd300ba21c26b8c37f17991fbe2fc8595043e0f146b88877012e024c5e98bc30a3e1fbc1f785f50c8d35c61e286290aba35c45e0817d030a2f0c5df845b023a02226b8cd71178e37fc395876d0c0216e42de8bd1098236526b8c3c5006e1cd21efc0710aba37fc395876d0bfe16f41ef8bd09ab306bc6ce8bc68bff18a42ae85fe90ef18a42ae887700a601440058bc7178206f414582130e5607c43b685b90c0121de0198d2d0dde06bc3e58bc70c021bcc69a85b90f470a1c6cf43df80ea0f7c214c2cb077e00f4314855d0bf222bc39a8bc71bfe1c9c3958df31b061db436a86010b7236141bf8bcd02122dcc39f8d57085210dc07a8bbf0042093404c80de87bf18a42ae807517a6167c5e7803d077e0b2c1ef87a317961cd45e38dff0e561e943b688770c020dac2dc83628f47063c0c38bd709822f021efc2cb077e18a4234836906d616e41ef8b3d0f961e8a060c0010016030248cc3c5007a15cc5ec88af1232020a5f3c05507423a3a48ecd71177d24662b98bd90b0a2f142ab82150c262f1c6ff8e310e8235945e9862d044d1fbe04b8d6517a51f865df87571d091f1e3e586048b3f18ac2ad83a30b3e1b763f786048b3f18ac2ad831f0fc2)) (q (ReplayFast.packedGroup 6 0x16dc501826f1641050e0a18bd303a22f140ca804d178e06bc1cf803301562f040288099166e2ce412c8bdb07920f0c5eb8bd1031212bc03782bf0dda1dec3788d2d1bee38743c885630ace30d4433835104f609fc22085bb1a9109660d7839f01562f0464685650e561ad43c0818904b22f5c15f83c117a1050e0ca804d178e0e7c0a18bcb03a22f140558bc100360ee408c83bb179e2f6c5eb856503121ad20cac1d1178a02ac5e080af0122069c5e98bdb07720eec1db8bcf17ae132c5e88565095e06545b9808f011a2f245e181dd17aa0c942c78ade832b03745e180931d9501361cf81d1178a02ac5e0804d031205f45eb8bc307920f141dd80dd17b62f3c5e98b730aca316c09c404d873e07445e2803301562f0402886ed0dde1dec3788df71baa38743c8819517b601341df83b7179e2f4c2b28ec504b30e7c17f87f7063a2dcc76b8d56809b02ac5e08051073e07445e280330dda37dc3788791032a2f6c3bd8e1d02862f2c04c8bd107d607c413b8c3517ae0f141dd8bcf17a6159415f8e7b05fe2dcc02680e51aad06561cf8099078e0f241e18bcf17ae2f442578c35057e2f7a0a1c1d1178a00cc0558bc100a202b404c82a5030e050c0d382591bee2fc41cf83c707920f0c3788bcf17ae2f443c884af186a0afc13e819506a11e3e0c38099003e06bc13e86b51bfe05241d48723095a2f4470f83690b7207a22bfc36906c61344262445f8bfe211c22f44ef88b617fa12cc143034e02ac5e0818703a22f140198051015e02b400f86ed04b22f5c27783a307422f3c5e8845b04f231f2277c01f015a02bc0a180ab1782061c02881d1178a00cc0d386ed0036005c12c8bd705533a8c5e9425f8b9a1ac43344259875e2f3c13c81e4834f005c00d809101060ef45e9414381562f040c382a503a22f140568099002e006c5ed82590122020c5e983b907760edc5e78bd717a2159425782a908762f540a187f10f1e386441181958b72097c5e3414381222f4c1dd8bd7076e2f4425780731bee1f240a184ef02b6141c0ca81a717850aa649589ab103d09665ed80ab1782061c0e88bc500660144154857f0dde1bb43bd8dd50f92387412c8437106e2f3c2b2830500263a4241bc43701562f040c3801f08b611445eb8bd5106e07ec5e9425981562f04028818703a22f14019857f0dde1f2c00f8b5d17ae09642b2830f179d096670c85b904b12d760e88bc501562f0402881870afe007c16086cb979e159460a457f815a02ac1d983b1075a2f5c5e78bd11b3631f2154c687055109660558bc1054a07445e280ad04be2f1c1248258855302bc0568b5c84bf0a440f84259992a373c39341d183a2096412f801700360aa4048808317a60ef41dd86c0855315fc5e7803501562f040e882591796061c05680af04be19a412180510d962f6c64c8bd307461bbc3b581871b5e0aa45e382770b9e351a64cc0ab178207441218259179615fc5e786cb17b61dce00b801b1c6d1b2e01a818700a20ec4377876b030e0ab2278c3b105be2dcc278832103a61b2c2ad8bd88aff074412c80ad015e097c33480eb003e15fc2ff8ec1078a1b020e8c0af015a07240e88bcf03ab15fc2c3866883a302bc05681c90afa2f6c2ab80ab17822fc40e88b730ee607540c48bd707762f4c3bcc1cb09e11dce1d880990122023c5e98bc9076e0eec0e98bd117ae2f6415f84af064e0bfc3b98779178e37c43c58c3517bf0d4413b8c9883ab15f40e88b7317b60ec42ab805117bd07465ed83b1006a0bb402880dd03a207545e18bc917b205f404986ef185b1d142144bf1802e30b25efc6cb16070c9c3cf4acf802e006c7524acb8bf20faa037c32100de2dca2bec57d160522e635985cf0cd1212635c865d0ba9211e1e185cd108d1a862ae81bd0e561db4350409f8886159404f479f839e2f623cecbc71dbe2f2a386c20f1c6d163e2fc82ed03b216321a5c72b1be61e0436a82ff000e01220eec11f1c5107460ee81d10b190c8e0ed83bb06462f5428d83f5006e2f644578083069608a45e4434b97b20d2c1dd832317aa146c1fa88490bea087c323434b806e0eec457832317aa146c15383f486470eec00c8bcf01ba2f0c01b81db17b222bc191808306962f24049858f0d6e086410a8bcb178a2f1c0c085611bfe1c9c718871d0e82067c113850717bd163e0e68bcf17b62f2436e8bc4869700dc1dd8bd9115e020c5e78e8d041e2f145f8858d14f9006606e858f05860b2c5658bd90696355c6ad812d00322f521a5c1dd179203745e1809305962f4402a82c3179a0b3400f8bd3072a0dcc1d0870d17aa143c19483dd11721e7c3ce878b0faa0d2c0bf817d095a2efc5e081f908b603cc39881588e1b03745e180930e1a3b9c2b9857917b62f1431580331cd52b2e2c782cb17a201541618bcd003a0f1406e8bc3006e374c5e9839506e602441d0832b15961c347738557159e3a347498bc50d6a2f1a567c8b917a602445e4862d1cd52b2e5e9832b0b2a03745e18bd50a1e2b2c0eb8bc90c5a2b3c6ac85309ba7163c16582c31ab62f546e98bbf0033116c00c4dd38b1e0b0c1658d5b1aae0374069812c9ab70f14226851b109214146ad85f509a20e6a2c7c3c5006e2a246e98bc50af22f64457858e9ba703745e183c50616116c5df817f086e2a242ab824d01c130ce12980e0812b) (ReplayFast.packedGroup 6 0xea42568bd10c3a0da204fc0f1178a004c5df818501be2f3c2b283b1032a027c5e48d3d0282094c0de8bca813f065404080df179e03c45e2856500262efc0c28099041208345e38bcb035e1d4c13e8253013e10dc21f881d02822f5c5ea8723012237c45e98c890291065606f8bcf01e22f142b28013177e0654126810c832b004c5df80f1178a09340a0c0df179e0ec40098bbf030a01440788bc50aca20ba086c0df179e004c5df8099002e006c048808317a60eec1db8bd7021a2f42078c0df179e004c5df8099002e006c0788141012234f45e98bc904163a343868ea303920edc5ed8bd70486074c5e88bd90ab604320a0c14100262efc0ca8211042e2f1c5e5824b04f106560ca8bdb00a2004c5df8185006204d407881410dda360c06f8bcf01320724121823709e238ac42f80b517a610dc21f8bd7082a2f541dd851b0a0906560288013177e0614018813501e205043768d831716037c5e7809904320724121823710be2f5c35b82648283037c5e7801700360e7c1d88ecd17b503c609a801301be05040e780f0828306545e98141042e1dca0cac1350282085c0ca855700262efc0c2805101be2f3c01883a309e21bc45ed87810aea2f6418f83031d9d065606f80131a7a069c5e481d301e105060ea8bd9028234f42d1414180262efc2ab8bcb03aa2f642ba8bdb015600c406f8bcf0762061402886ef0f9609e45e3814104ee0654668414181be2f3c0098bbf00a2061404c8e2b087e2f542218bd70dfa03d40188e4f1be20e5c0a08bc302b63b0a13cc0df179e004c5df8051030a0264715843f17aa110c5eb86fd01ea00c47278df10aa209f40ad83971d862f0a0eacbcb026a037c00980170036165407882190832004c06f81350b2a03c410c81a7177e06140288bcf0062026400b801b0dda360c055885f1ae62f5a078cb8b1d6e162433180b481bf03c406f8bc50b0a07142c3801700361ae41e2808283a3004c1268bbe837b08341098bc9178e34f435a40df80262efc12680de830f2f2c39a8bc682fb004c5df8017003605f2078c01f01e20c320bec4eb17963a341298bc481e3037c1218013177e02040e480e1849a2f1206fc0df078a2f5c0098bbf073e06341dc8bd3012202641df8bd100aa1bf407a8d571679037e0098bbf003e0c2c18684370aae05f45e980df16e603745678bc31aae05fc0e280f501c22f1206fc0f11792007c1858411086e0c340098bbf0132037c2268bd7031a038c6c181011a7a155c0098bbf1a022f140ea858501622f6c5e083b31181037e0788bc91a7a007c1868557061610446c4801317aa11943ab80df1b061b6c6808bc50af22f6419d804a82fb007c1858013177e061c5eb844d17aa03fc5b9817d01e22f2207fc0dd003203fc5e1417d803e0c2c0c38bd7089a2f5400980df1b061d5c19b86db02f9061e048801f061a155c1858411086e004c5df8099031a0e94715805100122f045e280b103a905f669e804a823b047402341239c1e047600281ba81bf004c5df8099086e11343ab80de8183030441740f180262efc04c801f17e2082c1068209178a2f2c5e3830b061a10dc2ab8c31015f378464a40ab80260472026c7091c6206bc12981ba8027026400f80ab015a02bc5e08051009a05f40098bdb041e086c10a821917922f2c5e38bc51a7a09f4019812301e22f3c2778bd708be2f4461a83ab1bdd03c6026801317b608645e2821b179608545e38eb1009a004c5ed8219178a00cc0558bc104362f2c10a8bc704fa06bc1078bc91a7a05f404080510132007c3918e311c3e37c43bd81e902920ea42dc80f0824701340098bdb04322f1410a8bc7035e083c5e48d3d04362f2c04080ab178202bc056855704f22f3c3c78e510379004e026801317920834104820b17962f1c5e281230e46061c2ab82491929061e0918723009a004c5e4820b178a08345e58209178e061c5e782491039061e02680811bbd048e0558bc1009a004c5e4820d179608245e3827d04162f140d7817d0102026400f8e1f1be207a40a485b90b7a03c6256836917a1004e0788bcf00262f140268081003e071418640f181562f040268013178a085c5e58211178e09f40be8d3d00a203c45b9802f07620aac37640f1802602260e68bc4802734f40be804d010202ac5e08051003e061c5eb83b300262dcc36e8bcf024634f435a8bc7042630545e5401382fa00cc0558bc100a21dec70e86ef1baa02245e78565191a20bc009800504860c146fc843701ea03c2044c17d01562f04028804d010202bc056801f03a209ec2bb808917b2114419d8bd484f73a3c375855704b3009c63541d1803e039c1854187803e061c1d383b117a607445e74187806634f40be804d01562f0402880af015a007c3778dd5030e2f2c0be80ab178201440268081003e39e436541879a7a02041098877178e2f640d781db191a2dcc12c8bce82fb013404080ab178202bc056801f002e006c0388075031205f40c38bd717862f2c41480dd198a085c5ed8b7317922f1412c8bcf18aa372c1928bd303ba2f5212cc1c108b62f642b88ec083a3116c39f41958b72181a0a1cc5b18aa2dca026c01b002e020c0e88bc5032a01345e381af073e00cc0558bc100a202bc0a18bcf078a0efc1e38bd709962f445ed8189095e16f43778d2d07d637542ae8dad17b2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f6c31483ad0e6d00365b9807300ea004c00680178002007402e88af17a22f641d48bcf0ae6315a009c03b193500365e18b730832002610c821b178a20045e54001803e037c5e7804d178202c40598001073e0ec41d783a917b62f5c5e884c104be0da2000c017003600245eb8045000235cc5ed4001808a00245eb8017009a2f047568bd301be2f3c0008bc50aca00340188013177e31fc0bf8bc301ba050a022c03100022f1406f8bcf00262efc022809500a22f6c2b2800f179608341098bc9178e1fbc6ff8bd30e561e0449588ef17a235545e64095810200c40008bc500122f5c06f8bcf00262efc04c8071012234f45e98bc902fa083c10480e317b62f1c3808565012901460188001178a004c5df8099043608545e58bc70316094c74e4045806200045e2800917ae01345e08013177e02642608bd100aa01140288bdb04362f2c0c58e8280a301140268bc100122f5c2608bd1095a00c40008bc501be2f3c0098bbf0aca003c4968bcb0b7a084c5e34045810200c40048bd700262efc04c8071012234f45e98bc902fa083c10480e317b62f1c37d878b00a100c60008bc500122f5c06f8bcf00262efc21b843f17aa00c40488d3d001a2f4c5e480810a3605f410782090a0a2f6c5e38565192a1644028403181be2f3c0098bbf087e2f5421b8001178a00245eb804d1782005c00d803102fe062c5e18bcb01ba1adc5b98bdb008a3a8c5e98c5b18a9011628e80810a0a05340d5403180262efc0008bc5049a00c45e5800917ae02ac76e403181be2f3c0098bbf00022f140188253008a02ac5ed809f0ef638b471880af0ac20bdc5ec80f1823a3852057c001105e2f12055c001178a037c5e78565105e037c5e78001178a15942fc800917ae01345e0801f00a601544518bc717a20f0426083690ba633fa022c001178a00245eb804d1782037c5e7801f010201140298055178e2f4410a84c106d22f6c2e9856519fe228a022c001178a004c5df80310ef638c40228bdb042a36b45e3404581be2f3c2b281be800300245eb800104222f1c10c8bdb00a6082c5e48d3d00262efc01882171796062c378879100a21f5438b86ef0ed6020404c8045178603f40c584370a0a141c0cf80d9055901460268bc101be2f3c25684c110462f42022c00104222f1c029820b179234f40098bbf0062085c5e5818b0de21e4410c8bdb010200245eb804d1782037c5e78051086e10fc5ea851d008a14145e884ad1045014606e8b730002082c5e48d3d00262efc10b8bcb031608445e38053043202040048bd7009a2f0404c873301ea1d5c761851d029a0872000c00917ae01345e080b30162004c5df8099001a00040288bdb0afa027c0e482431c56062c76c4051815602bc0788b72800302ac0048bd7001a01345e080df179e004c5df8437087e2f5400080d700a22f6c0578b7301f62f0c28e804517a201542784051802600245eb804d178202cc058857d03921adc0284001815600245eb800d009a2f0405980b100262efc04c800116e603745e1817f015e2f6c2be809f0392090c37e40af81be0b7c5e7400181be2f3c0098bbf086e02ac0048bd7001a026400080af03162f2c35b8bdb015603c606f8779179d01161e08e7e8003037c5e7832100122f5c0268bc1003e01540008bd1008a0f0426083610dbe14141b587a50a0e0f72057c0310dfa1bc475082430f02001c0e485570fed02ae0048bd7002e006c154400d802e006c04882a8801301345e084e1015600341218009178a085c0e480b3016215f4612400d80122f14055821700262efc0c680df179e110c0268bc1016602c404c885f0e061e040578e2b00a601540068bc717a20c14145855719a207242e9825b0cd102be06f8bcf1a7a069c0868bc901e22f6a055c009178a037c5e7801700362f2c05580af012234f45e98bc90e1a082c5ed810d01e3156c0e98bd8815f2f2c06f8bcf0132004c5df80ab10be1c0c3c08e0700122f140c68443009a2f0405880311c5609740068bc7060a08442ab81c900a31a2c132400983a201445e480df179e03c45ed8565015e004c5df818d0886026408680091c5502be06f8bcf00262efc04c8209041a2f1c5e58253015e217a078c0511792004c5df818d01be2f3c221804d1782026410781a7013e1ccc71580f101ea090c1298bc317960adc0a581a4813f01345e0801f00a601545e3809f17a103c60288bc9041e069c0098bbf031a037c5e78443013203f2028c013177e063406f8bcf0886026469e805116e603745e1814917b603c407ec0fd0e6503c60298055178e2f4407885d11a8d052669e8013177e063406f8bcf088605062b28c7e81e301345e080df179e004c5df809904ee0a2c5e5825310be3afc63040519a7a014204fc3c30ba207c40a8836880a3004c5df818d18bd0136026809f17b603c45e28013177e061400d820f034e01447698c5f16e5014604f8bdb00262efc0c2805101be2f3c018839f07860f241de86f117a22f5c5e98781057e110c03782fc809b004c5df80f1178a09345e4804d002e006c20c8bc902822f2c69e809f17b6004c5df818500a2037c5e780991daa38aa0a0c04d1a7a004c5df818500a200c472f801700361062026cd3d013e2f6c0788bc500262efc0c280df179e026400f8081043608545e58bc704a609f402682790292) (ReplayFast.packedGroup 6 0x1bc00188af0aba15845ed8bcf041e25aa001c00300322dcc01e8bcf064e2314001803d007600e42ca8c9d17d2000c01e803b00322dcc5e78327178a00e443e8bbe800700d45ed88af0b2a00645b9804703962f142c680031d26020c5e38031041a014c6ff8bcb0e4e38c46f987690f921b54048804b01ea02645df87570316094c3ef80c0812300645b9833306762f345ea8caf0fbe20fc5eb408981ea3b8a023c04700df072c5e24047806a2f6c457801916e6000c7498083178e00c46ff8df30daa011c5e783b1007d011e00c8b7319ba00645b98259008d000e457801916e602041cf8003007e2f3c40483c5077e2f4c5eb8bd10c4e0ce45f386a10312063c0d78bc117962f1c1458776807f0c9c09c400380322dcc01f8002806b22bc00c8b730e1a083c5e9808301220e7c1e383c307922f3c5e88bd71cf601543bf8e1d1baa072c5e2883f1bfe2f2c5e3861b0eee0a2c3d140339bb62efa00ccecb03b62f6469e806f17a600d40448bdb039a355c5e280f50066157404f801908522f5c3a08745076638c40b586ee811303745e181db17b222bc01b806f17a600d41dc808304362f2c0c08219178a08545e381af0002355c07a82491cba06ec6c88bc10e4e056c3b480af02a500d60378bd31a7a076c5ec88af01ba2f0c01b8001179e022401a80f117b60ef40418219042a086c5e28bc71796014c0d78dff030234b439383a9075e1c745e88bd7033a056c6438e5d178103c601a806f17a6076c5ec80dd178618a46ab80f506462f5c0c181010e8603c201ac06f17a62f3c04485071c7200d2044c1db17b222bc01b85610ab62f145ed82191c6d00d65e78089177e01bc5e981db17b222bc01b80fd006a014c02a88a3178e2f441db808310de08542c640fd875e0c8c5eb403581ba2f0c07e8bcb006a34f40ed8bd90b621cf408084290c4a3a6c5ed40fd83b62f64457811917b6156c31483b10a160402044cd3d011207345e5824b01ba2f0c0bf80d303b62f645e282610ac221e460a8c3305e62872044c0dd178605fc0378bd31a7a076c5ec80371d8e02245e28561049a1b746c2882e811300dc76381db17b222bc06e8bc3042e21c40418bd7077a1c145ed406f8112076c5ec862d01ba2f0c00080fd177e01bc07f8bcf02021d1c3d28c5d17aa0cd4764882517ae116c079812101dd040669e822681ff0e8c18f85611d921e8470e8e310ebd03f669e81db17b203745e1817f01fa2f3c1d1831f18ed03f606e8bc302fe00cc0ed8bd90c5a34f407e80ff17aa39ac1d083a50f8d03fe07e80dd178605fc01981db17b218b469e83351a1a03fc5eb40fd80aa2f4416581db17b222bc01b8001004103c669e819e813f03745e1818317ae3b9c191811317a901be06e8bc3000214342878ee517ad00465e78bc5006a02441cf80011d0a2f6c1e183c917a22f5c02a82bf00de00440b686ef0faa1dec2b08dd50daa38745ec82fd1c9a090c07840118002060c0c68bc3177e03740088b7310ce1dfc3c08dd50dbe012c08e80f5013d038e0c18bc281bf2f241e58595078e192c1df8bd100aa0f145eb83c717b618b41cf81c9016622ac38c40b1867202c2059c18d031e3ba2058c02f00aa0e7c2768765058635fa057c27718c102ae69e80011c5a38c4025812301ea1d5c04fc2431dc5026e1618d3d1d920f8c5ec862b18b22f6a04acbcd004e0cdc77084311b2902365df818b0fc101ce1928331169901466af8bcc809301345ec8bc90c720ef40288bd5011a0124041805b178e01cc5e28575176e188a039cbd5011a18e41de80731bfe36b42ab824d0c462efc5db843c80e734f4039408d9a7a086c10a821917962f1c5e282491b5a01ce6f986d503b62dcc08a804b06620c945e68bcf05863162028c639077a0fd45e48d3d0a36149c5eb8bc31ace060c0e78bc5006601442ab8073011a086c10a8bcb178e092437f825c811b188c5db808280e700dc01c8071923a2dca028cd3d00661ad40888bc708b22dca026c1d917b1012601b803916e604bc3ab8838807f00e401f8d3d179202445e988af00621c34404804d17b62f3c3bf855b064e1f8c024875517a901260468bc3012207745e94011800210dc21d80ef023e2f52001c8af01222f4c01f803110122f3c1938073177e20ac001844317ae3a8c01d8bc50ac209341a581be800720ac5df88af01222f4c01f803110122f3c193807300e2000c5eb8ea300762f142b08011105a0bfa001c82b177e22bc0488bd3007e00c44048bcf064e01cc001804d060600ec2b08bc480070c9c3be87811b061b7c6428003009100c65b9808d178634f45e4809117a601cc0008081041e082c1048bdb178a2f1c2ae8dff0e561e040288bcf064e00c4492834b057e0aec21b80f517a22f34077837f0eae149c1f7405196e634f45e4820b178a083c5ed855d04122f1c6ff872b0fca1c9c3e48769041a2f2c0468bc3012a026408f8050813300040778ee3086e116c1218bd7055e207c75a8277095a011204acbbf1a7a2f241058bc5041e2f6c2ae8209178e37fc6f986d50e4e360c1068bcb01222f4c03881011866026c21b800300920ccc6478bcc80a32f5434a833b0b4101360488bd3115e34f45e4870d17b620240418bcf076e00c415f8bd0808b05645e04031864e1c6a009c03b10de2f1c36a8789115e020c74682191792)) (q (ReplayFast.packedGroup 6 0x3c5e682c30cb607945e88bdb0b7a0ed2007c027065a3b42006c009000e2f3c01e800300262f1400c8b731a7a00bc1dc800d009222bc0418215178e014c007877b0d6a38b42ab810900a1003e0068007179e00f41dc8049115e020c10d800e801b001c5e783b9007a00645b9800300262f1469e8017001e1cd45e380450aae357c5e68027001a1e347168e31008600fc6d6400d800e2f3c1dc80450aae0c3415c8311001a2f445ed803d002e003c39a8bc70b7a00445ec8009069a0dac1f88e6f0c7e011c5eb81830a4a2f0a023c45b0a3e235a022c00d17a22f6c0038bcf077200f400b800f0e6a2f1c2de8013178a06bc00480011bfe1c8c3958e1f0f161db40f4860104ee18941f8836b069e12b409f8044802f00345e88055000e2f3c1dc8009007a000c0098bc51a7a011c35a8017030d011e0018013178a34f40068bd100aa00645b9802f0012001c5e783b904f6155c6af831100e62f345ea802708a237e45df80f501f638a45e140178012000c0098bc500322dcc69e802f000234b441780050486094c6fc8089177d00460068bd117b6001c5e783b90012000c0098bc500322dcc69e802f0c5215740e08bb1001f2f2c0c5818f03022efc5eb8bc303f22fdc6b2400d800e2f3c32d85570026001c5e78003001a2f2c16583b900122f1469e872d1b1210dc0078bbf08b61b02006c007179e0b2c1dc8009007a00645b9800300262f1469e8735178e1cfc32d8557009a37fc35a8bcd1be6009c36a8e0f06622f542288e61177e06345eb4009800e2f3c0048bd3002e011c5ed83ad1b2900260068bd70006004c5e28d3d00322dcc0088009011a2f2c0038bcf007a0e9c1d08bdb17a201744144047800e2f3c01e801717b60eb45e88e0b073e000c0098bc51a7a00645b98011001202345e5873508ce1cb200bc00d17ae000c0098bc51a7a00645b98011001202345e58007179e00f400b8828801b000c0098bc51a7a00645b98011001202345e58007179e00f41d283b307562f4c5ed8bd10436382a004c011177e0e7c0038bcf007a00645b987df17b600345eb83a507562f4c5e88e0b0cb600243098ebd178500363ef8bdb00222efc0038bcf000634f400c844d001a246440b4011800e2f3c01e801916e6000c0098bc50002004477180ef0486116c5eb83a507660eac5e98bdb17a2012400b82cb1c1608545e38dad1be61b540848bcd0d9a391c6af4011800e2f3c01e801916e6000c0098bc51a7a000407a825701e6114422d8bd517ae0e941d983ab17a62f6c5e88049002e382c19d804b023208543ce40078002001c03a804700e210dc077825701e5001e0098bc500222f4c03c800300322dcc69e800102720c945ea8091000e090c0378bbf01e63b8c227811f01c62f5a037c0070026038201fc243000203d406a8e54800f02440088bd300322dcc0018d3d00262f1403c803f00922f6c09c831b179a06fc395876d000e01bc68e8bd1076e367401a85b907c901be07a8001086e035c037400780262f140088bd300f200645b98003037e37cc36a872b0eda1e040488d3d007e01245ed813906362f341928bd50002010c0038199060a2f0c21b8099177e06345eb8d650c4a181204cc11f01dd02460098bc500222f4c03c800300322dcc69e8001008e01c421b80f301de090c07a8e7080f3159403c4071808e00e404883a9075e2f440388bd6812300445e9800300262f1469e8c7f028201e62b0804917b501c60088bd3077600645b98e0b00e20c6c3b38d7107dd01c60088bd30006004c5e2801916e634f462a8bdb009208542b08bc71bfe1cac6f987810daa0c040038e0e808f000c0098bc5003201c2008c2ed0006004c5e2801916e634f46e5801106420e8c5ed8047178e016c10a808300722efc03c8831005e1f543bd86eb1c661b547188005009603640dd4079831602445e5404780262f1400c8b730006372c5ed82ed0022011c5e5821b00f202445df843d00b22f040c48ece81230634767407980262f140d78053074600645b98321000634f401780010faa1dec71986d51c6210dc02581bb01ea0364037404780262f140d78053074600645b98321000634f40178001008e1f543bd8e330daa38c421b804b037603d4129806f81de2efa023c3a300322dcc190800300262f1469e800103162efc02381bb0e5637cc36a8e0f0096001c07a80ef086e046a023c01304922f12009c003008e073c5ec801300322dcc10c8bdb1a7a071432d8bcf08520c9c3a285ac8027000c00c8b73008e08445e3821917b6020403c803b00022f442de801302122f3401082c305922f3c2ee83270ab60714572404d806a18246ce4047808e01345e74047808e2f4c01d83b9010600744578bd90af207ea026c01916e62c0c0238bd300761e7c0018d3d00322dcc4578083077a2f6c61685ac808f00ec0018d3d043e00645b9802f039e2f64457862d01060e7c02380df179e167c5ed83c9078607245eb8bd101660154735404780322dcc5ec8003000201345e78585078a0efc1848bdb17ae2f440e380f3008e02c2026c557073e00645b98339000618b469e859f17b60f241e18bd717a239ec70e87810f421b7c76488250096141c5e180f50359011e0c68bbe8007000c5e4403586fe0fc2001c003009900c61e5832d06e610c415e8ed10bf61b543b7834c8007) (ReplayFast.packedGroup 6 0x250a129c23909522dc45b08b5516d22d1c2218253146109b63538a5484cf076c095425f89f214aa12ec4d111f501ce34380730d720a942fc82810cb2170212dc6a51a9909661718dc284af33c42ce875d0445093629a89e6849713e435c41238bee3502081c5e3173501fe267855e80fb12b41b0403d8bf6275201dc6a5104d00e62f28bfa806f01f401d8037024600e411581de80732184446803b007200dc2ca85b71166350c6fd826102060a9403f803d112e19d423e869710261d6c3d48b7f11020a0c09a8e09113604ec42581a301e204ac44980b7172d00f601c803b020600f427d853680ff21846a18dab007200ec0818261116637ec4468123115a00f444e807f0a6e138435b8dc51aee19cc45041f589aa14a2091c12303ea1a4c6a241239bda07d401d803904ce09846d5822d046a220412588a71a6a048a125c03900760984152866b07c2214a124c3fb022507d64598e0103e9091e2f085fb0c5d08a629f861919fd05660ac8bbb1b92345210ac5d50bb608540f6415996fa05645d642278bee0ba426d8c8084270a84109422589ba10d2111c5e717dd087e0308000843b0c644dc42179a12346418a8d24842736e405d8c04842312f41e082d082af055c05a420d88022a52105c669041310542098020815302a406741f18a6a17ec37b40698d7a01a429441e98d0a2ffa0eec90d04e6275a047c289170d00be047802f076237e20ecc0810dd107566f28120833f067c6b741d3886e2454571847b1235070626b83ed0381074648a892315ba124458a41c5897e1b0c25c842e83831b3c1cc41bf88e2368c138833c837b14d408941bb8786311a0dcc5e7104106d634584f90d7906ce2708d4e835f11dc20084e3048d06b611b8ea8820f186408341ab920a273a0d3c01f019d067e5448b74833b36840674199926223a41398940832b0fb4326418f89ea38120c6c5a5031737a454841898e52072410c8834830f15ec261418588422e5406040f38a061d42056c0ad01e5060620087bf173105fe2ce878682fb0314010416d8be6385a0b5c5a7070d056e2d38b5e82b30c7c5844151899a35b20a4c4cd06a9050e14d8854828314fc6914139893632fa09bc68d0ad1048e2f6826c8243133c17c411f8bde0f4208ec6891cd1046e26a8a9e822b19cc48f41138cda2f72088c23712b9043e33787ba821b20ec45b41098baa176c1e38cb0820b26a45584035876e00d2081c65f192d003e0078493064a0c7418b8ba0801f003c081833106522ea2081ccf9066e2e72007c00f19f5015632e866500a901be1fe880b1c6a1f0c03784b0820323e402640ff87960d0c1c940fd8fda0f6c3e78b790ec6144205fc501017d005e1fc8447002d012e2f3804a81f719b41c640f99c96088c21740f1894636ca071c68b1d1208d41588cee81c3122439240df854617a441340dd893a118a06cc4d71c19035e23e81a0801f003c68940d593ae032e516826f158903061188299048102ce10b81c881630d1c3e085be815f13fc70840ab89fe027e20683ce813725a44d286c9134502660f18196812f18dc357409588ee138c6cc40918d9e3042046c68709fa187c35c4089925e0a6c49c40798cda171a03ac217056d01ce34386bc80e30bbc35e406f86da0dc46cc400783c6001a02ac1b5061d014e2f888c280a307b40f982150715013624281a080970f6431740498eea1aba023c2d306cd011630586ba808710142048b24807f08a473340338c1e06e2018c5e7051d009e00f80ca803301741e08082802f197c333826480270bdc2b740118cde06ca007c493065a2eaa006c4051b4d002e24d83fe80130a8c2f58402800f17844f8400589ba2792001c0f9020a0454087400180322dcc0008003000e2f3c0068bd3001600141e283c717ae2f6c0c1818d17862efc004800f01322f5419b8509026d003e0058007179e00141e28bd7031a2efc18480168013002c0038bcf000a0f145eb818d177e00645b9800101ea0454077845117a900160038bcf00262f140058005177e062c5e5803d0e6a2f1c00786d51be61c1a002c011001a2f4c0048007179e00f40098bc500322dcc00080f30486003c36a8df31b5a06ec0df8bc7000a155c02d8c7d044a020c5e88bcd042a00c45ed400f802200345e98007179e00645b9800f07bd00460068bd3000e2f3c01e801916e6000c0098bc51a7a00445e58735178e009c2ab8dff1be61b54019845117aa045471f403380262f140038bcf007a00445e58735178e009c0058bbf030a06345e08bd700b2115422681030105009e0088bcb001600345e98007179e00645b98003002e2efc0c68bd7089a2f546ae8094802f00345e98009000e2f3c0098bc5000634f400c8b7308a2116c5ea8bd7066e142432d80ab17a21e841ee809b0ec900460058007179e062c0c78032801700345e98009000e2f3c01e800300262f1400c8b731a7a00445e38017179a009c196800f0dd61b5402a800b1be62f440dd83bf0e6a09245e54017800e2f3c1618011178e016c0068bd3000e2f3c01e8003002e0c3439a808306162f2c10a8096802f000c69e801916e600bc0048007179e0efc5e880550de21db40068bd3078e2f6c315808100222f1c30185b903dd00460068bd30012001c5e7800300262f1400c8b731a7a00bc02986b515321dec2ab87cb1c5a))) (q (q (ReplayFast.packedGroup 6 0x6821f1c40109250de60478668832b065413789cc832b108c1bc819509da35ac35186770d26035e06b834a873f213c1c2c2d11b4d07062f985b5155a0efa0cac38506f21a8c33b842304de273443281951ad613ac24081a0832b17cc2da81c1073e06541e18322841b27ec106438586f219dc211866b1a5e09bc49886971026256435184b686f309bc50483e3034619dc2118693139a21944e3847d0a1a14246c9850f01aa33c440988190f521f7425885390b5613dc12a802105ae030c64589a9029a08241bc83851d29143e2fb85b501b20fb4169450d84de273433b89c708fa1a4c6f485091b26142e369886c8a1313640d180c90946152a1f1c6a30cee108c34983e304de13d422d85039b2601342f2895889eb1a4c4db43e39a5e09bc2118a090cee116c26e80c90d261a5c4098ad510ca13d417483e301e113d6351866b0fda39944cc44f18be616d41f68baf03820e7c70d84ef8786020a276c5e50bc22622275c5e50983178c4bd424787b6091a139c8eb04e6256225fc5e50bc6259a25cc535092512de2f28e8a896327344e9824d13ad12be17b8cca88b7116c6b54459974e11620cfc539033d0e5e344839687bb11e465e408f8cc2023a079c68901e505ae0b5830282b7056c18142558a7a0f72056c25501590bee35182fa8203121408040958d4a025218cc691063102c62f180b0892b19cc2b644938cde19ea23dc447157d11ae2f58e80849b19e41264467853e258a151c9350546258a231c49508c5023e333808f1c11118e23e8902841b083454944619cea274a22fc97d1395116e0ba843e88b313e4205c08d081630921ddc4e3030109a61dd8cc88337066c13480f688ab04cc051813088a307240ef415d982e05745f58c70889f19dc4dd44298ce610a2223ca2904de274a220ca170536258a21fcc3913822562214c6750cee2912073c0e7033d061e266865d030d108e211859b0852274c214859b04fa09bc514443d807e07220b2c13502c910de4c4829f13ad023e27c808f0d7901ce0f184e100e510d660f8b77173a0cac5d44429884610a413e86930b3a0352218c43115d217944c744318bc217a44c643698cae106a008c5e500210a861508368885322bc181442384fa0c9a1dac54d0769061e33184f9030e092a20cc34d1d32020a160c5ff05821ae21eec2e509ed09f620c83dd0be609f430a834d084322bc0414419915e10561b88ea6881718840414361906a019430d8360880714e463182c31ced09f645785950c8a09f432343ff8d4e1a8c52e43f389fe133c23540dd81d203721f4c11d01060d3615a834c87cb0ba427b43e388160082078c0f100090f7e54785eb13110f761ee85970b3a29f21eeca810b362af21dfc2d1077d0f4668d89ca877f05f45bd43b98a7628fa1dac4230cd1003624d800c833f14f40cf43b387d2020a1d8cc1b12110ebe3538b3a851322bc2ca85ed05110eb615080bb01f50a26305828887570474041408981120a741518974875307b42ec43a7880e19a21d0c2b501050af611a82bc873f17d470143998b1616342a08e96872f13ec0344283899a0a0a1c6c23718250e1e2f3803a86e3188430f808286db179c39d436987f602ec602841c86ab282c4e341958bea06521a8c5f5100d0d3e3058644869b185c61f406980d21ae21a5c327150509d62818082844b138c6db417b819213740d184a302f614c413a8224867b19fc0348df4864f09fc50e43258c32351a021c663008500de01b8a9e841700dc1054209806e0822034c03700d105f601b817c821300dc0844323806e37f200cc03700310c6601b8c90806700dc0194315806e382a185c0370dc50c2601b8648810b00dc0424305806e3392181c03719b50c0601b8e6c85ff00dc43f42fd806e283208dc0370235031e01b80c685f300dc4ee42f3806e1b32177c037124d0a9e01b82a685bf00dc75142d3806e35d2041c0370105008601b802085a300dc69b42c98562066a15fc5430d510af67448e3d04c90aee11a82b107e50ae627c8e091202131a15bc2f504950aae02084c68517071c0a0428984f209f43224201806e17b4305864504f2080442485d509d61974022427d806e1a2c61f84eb0d7109c62fc84e11849084632f82d104221cba136c53f0c321772129c4731691074e5c982890a7617bc15581d304a6182c1f580530b6a1902129c1d304a61a1c30c83eb057213fc3968ce884a70aec0e9826d04a613fc385828b0d6209f42a98270851700dc13681d304a614045db883503d6020a13ec037176e14ec105892706be2812129c2b70a76074c1368253081a11846c0865b0516132a129c2bb055609b413e8d8b0d7a1afc653872919c2205c3888252856f0aec15581d309521a2427f82b6857700dc5db81d309f209f435f861d185d0ae6343861904fa1b0215bc27d0d790abe26684f90cc6197426185cd04950ab626685ed0d5d0aae14481d3099e375a154c67f099e1284141428b851a0192144c6a314fd0a0e01b84f9174e01a4125427d84da0ac413e86b3143a09fc3ff8a8284fb09b41588a1d04fa2a0c13fc26f138d09f63518a7f1bea0fac3518a7f03a612dc6eb427b8c3a1aea0e9c6a514f107460e981d084f317b43c142718bde047c3578dbf09a6134425b823909520fdc03682eb16d62db45a181a706de2d144ed8ac70176) (ReplayFast.packedGroup 6 0x2724543820d0176094a2c6cd6113a10e8634585510d7230fc27e83a08ab71a2c30c81c70ab50de6203818706f1161e25684688b0b27341378a228aff01841a38c0e881319ac1b6896d0c9e352a084cbb7021103c66da80f086bb150c1ae425988120962252c5e717d90fce02c808283631a940d841af8d4a06ba194c68907e5039e29c80e681e3129407842a385463632136c107065209b22bec48911e513be24482dd03350e362b28988856b19741c6808483870ad40e18a36819b1ae40668c18829713645c8840704fe06d427c84c3056a13ba05ac2350296030c0728d3b016915962f485e712f50c7e5478989063e2aba111c2230fae17e46ec40e3920e0684071808889832d6446543c98d1608d444482b11b1630fc1e485051a1e159215ec68b05620af21b4ca8d0982261a0cdc66b01e6204c34b864f11f103ce3d4836881bb066c27d80f301b9084610885d488af029c06744538d22115c229413b8afa04ea2b7c8190da2204c3c9856e8aef15dc4af85eb13e515f62f485e712cd15e630588348aef179c2f4895a86f721ac1bd45758d1a0c122b8c5ef0dc10da61b487ec8adf1fcc0258343159515b626684c48ad32bc403089a086370c6c31c800e8acf0b7465c4565810a082a0f9c27b03e5157e5db85508897126c225455d9c862c3a2adc53f0b25155e5488ac3068e2ac22a8c61d0c36020a2a6c1e305f70f845da82fa8a97152c57785eb133d152e2f485e7132515060f0834300c904ee4b885eb147502c609d8401016114c64d2806115e5019e12f80670505142e285899b0bce26ca0a0c383034101d603a8140894312846dd424f849e1afa291cccf0c45146e5828b0b05ee2b62190cb3116ca0c845b14209841200821b0c361058a0192287c6a70d4629ba286cd471ba21aea13dc1ed1a6a09ea194c5cb0651142e2f585e916010d761ae861b0ba90aae1e182aa8a0713ec24e8a388413082428145098396073c323444184e206821cbc49d072d0b861ed82e080cf197c0338e0880eb186434380750d750e0e35286a714ad0ca669a86ba863f17ac01d4193921e064c4a0431d95d62b441a38ae0862f148428d838309850c4640b83110c890c4e26c8dd68457053c269841306be132210ecb0f08822992028c54300a20c4a107c20f0455085e00781db042e396418b8d07063a33f210bc217043a341418f8cfa862f0ca418b8d148a070d7c16a44f59192216442b44f190ba078c44544eb94ce2bdc4d244b79a5612da1c0c4c509961ab41c08e230afd064e0c98ab889031a2430d879a86e71a943538a688677290c69c81de8673233c46a88df08de236a189c35906250cd61ec8642866717940d043318a7a0792197c7f51c920cb6198832d06760cbc19a8ba0821314ec2f781088637292463a8c7b0901057e46888bd06362f94000833302be307219bc373171230da199cc29063630aa198c32d06660cc41948bba86672e9419b8d06865b0ce4199832b065a2ef2199cbb90666349225bcaed15a20f6457144798e5a205c1f541d183a2245423c43399a12341419c8ba28963148c142438187023632248c81705a9121e21481a0828f14d42fd8146886b0094011800082b310d40ac448198ea2fca1e2c3c50de911e623c849108ee248a23cc92908fe2c52233c3f7001d0ae626682b8888f0b744b2444183c6268214ec3d5160103ee353829d01f510e63cb83ed87ae0b74641434b87ae0d2a1ccc59907ae06fe16e81be86970b7417b81be8547007c0a9427f8d16092a138c6730cea2a8a0c7c68b038e309c30885af0731051633a84790341035e0c78a2b031e051415180d7084609fc33586a3073e3abc41387ab0d26364c0c5834b09120b7424381a0828b1a4c50482710546144424e80d7084605142a08e631b2606344d485b5068e13d469042a381ae09c4351818f08461a4c1f68a231b2619d42398439054613c4220443981ae1a4c6c9818f144611cc33a827114120fb4351842303460e7c21c84419d5e068221ccbaf0a1d0fb606b818f08461a4c5118d93031619d4239850b06950e7e23389b481af09c424b818f0d26282413884a3073e12fc1f682a30d46108c511867501ad0fb66da850884ff09c4504849d09ae063c43d839684e309c40c786a308461a4c1f689b70962364c22d827f0342040433982d7088e14e42d584f687db09c40c786a31412108c349800d08b626dc511867508f2068413fc5e512c509c6211827f0d461a4c4db8de90bc612dc3358827102a200c36886931842111c0b580d5009609c45f6427f831e0a8c0ba844084bf133412f41c185ba074a0c7c18f13f906561ec85e7009625b465686331c42060c6f341458bea05120c7c1c1032a1a8c33b8a0908461a4c0c784ed07da35ac006827e87db07040ca8a0909be27dc50481951b6a063c27686a30cee108c349845b136e01346c9418f838206545048423001a063c2788d6b0d4619dc349826f0a0626da0c7c4390381051624e83ed031e38143678144838314c40e089970846120428641c18a62108c0e084eb0a1b35ac35186770d2609fe28681a08383282413f826f10ca07022a0cde500ed14c613f81951412144624e84d913dd14366c984f589120d2a240c27f092e065213fc48109ea123c13f44b7891e0d2a258c693136e12146c9448189d619dc211845b0d46)) (q (ReplayFast.packedGroup 6 0x4c55b80451d0e026c00b8aa10b1a004c55b816b0be616d41318d2f008a0d340f7827d18d201442548d1919ae00de17b8aba802f005c1a683ab002e01147438017060617cc2da8263013609c41a6804503de116c247827d18d20ffc01b80510952346466b8abb05ee03fc552804d14c6078c4ce40518be616d43458e53155a055c26e8094806f005c18185f30b6a098c04d804508b6123c13e8c69076212ac68c82f701fe110200bc09b091e09f400981dd086e005c06482bb006e0ffc12c813715360144026413784b20774074827d1b6a0ca407180518ce62af201bc2bb038607b429d83b90bde019441a84810cb604e40288d110c8214dc0e786b7146d005e09b8e870d1604dc158823504ca034c009809b1b8e09f42478aa70cea1a5c40887b3102a16e429d80370cd22a6c00b8c7909c20bdc5f18d02826f026c0098aa7086e09f409b83ff04b2051209bc09b04fa123c0098aa70cea1a5c40a8c69032614ec2f78479006e12a454d857d05ae08546bc8216806f10dc0ee866b01ca00dc18f40ff954a17944bf409b813604fa05fc1c7026e0bcc63280208137026c0f0834d0d1602fc04140458d1601142bc82b11a6903ae1fb8d1281cb1a2c2f7853b0ab60e9c23c8237046a0bcc10482c50429031e29d84b68137004c634809b142a16d42f98303018e20f423b8aad13fe008417980ea818f0d3418185f30b6a281c06389f901ca0474191816d04f20ecc4ea847513e903964fc8a0f13fe12a413184e303fd031e1818a0f0d1617cc2da8a07155a0b4401082f30cd203ac29d89ff13aa138c33c82f7030227d40bb80c6813731a40f0809b01fe039455840ff869a0eac11c409b98d22ac4634801303c223c4072822707d217cc2da83030d1619bc12189bd0952098c1368221013603fc2708d871b161ae41528a670c1608a207fc56b15e6119407f85e516310886271856b03fe26b457d8465044203fa136c6a516162c1433c82f709c6111468c87b5051215743f642278b6a0d341d586a50be60c0c12189bd0952098c54e8227129a026c1d685eb0bca2bcc2328b18844f1a94271856b03fe26b44a98afb075a1194110c5e5165507fe33c82f70f9a32e41958d1881cb17cc2da83030d162ab4168802105e619a429980eb03fe0f2473280e483ff19bc55f8aa9057a06bc1188a5e81d71a2c08e80eb06460c3413286470d6e338a0f0cc6900262b120dbc50b051e2c0207fc3fd0d4a38d46cc825b05ae03fa0cbc5ab16a105de12a817d044d02be29d80af0b560f92057c00d006d004e009817713a216340cb80e912de09f44c180c90bd22acc33982bb14b21a9c65481a10fd611b43ca8007070a067c0578b0d02722ad435684690429065e4b78d2f04fa260c55085e90cea068467886550d4e206452c87dd1b8e0ea455981b705ee125201bc53b05d2136c168803705c605f20bbc013027f31a455c40c98b56071c18c409581920b4456a8037085e0bcc1da40738b3205da009c073012a004c31285e904b20ee42b2819704e5004e31282590bd2177c2ad8271130a09f4247869710321f743c285e907b615944bf81e1027e0ea42fc81b7002507862f4848f07b618942b2897f07ba34a44c082d70532024204ac68b091e09f433583db012a193c329867302220ec423082710d562de46cc82bb03861d842fc84e114b607b43608835054a2aec14041119b8e3a9c21f8de2812b123c13e83db1b8a1a5c27088190da218bc2fc8d03087e06841ff84eb070501ce1ed862518d223c434580951b8e16ac29c8ea7038e0a2c212832502220084183825507ee01cc337891716b501ce2878625135e0f6c35588210ec21f9c4c58a5f101a2b0c0398d98812b31a404a85e91315065e15d805180a2008209fc53b07d6014c1a183cd1301025663489d918d202542cc8abe812b31a455f866f18d20f6c4788095027e08d415883a9036e07fc2fc85fb1a062b0c29d8452827f19bc47883db027e143c1e08b78827f19bc47883db131604fc1368b78827f090c2fc85fd106a0784275866f06e61aac32187610442297c45888b51562065c555813f1cbd025663488f1012a3a1c27683c18bf62b0a04acc6907b61a2c478853b012a08d41d48669036e07fc2fc8d0307d612f41e041ff96f218bc32a864f03fd0f0668183eb0782141204ac4ed0bf213ac04a44ed87b62de431786550d4e193c3fe8a670fb61fa2275c53b0d1620d453a8cbb02220082136c6a714bd02561ed8aa9012a2ac2131c0551402155212cc4ed130e17a45604229846213aa0e8c5ed006619120d4c2c90579064e0e3868b04521cb413640ef84c603bc13040c795522afc2a282f709560744063825903520c3c0c98c9e818f096406344fb88e213ea14dcd3112c20a6c4e2417782ee091a14cc29907ea36a227dc3fb0cf2044a25bc35b042905de0bb824c87531a2c280429d896e2ca414e8aec86af0d5c1d440dd87420372248c4d5034603242d44395872a2242232c34d07660d3a0abc02105a2039611b80e5018a055a1c5c691093a03a469f84fb08c90b8e171838b06b212420a4c4d71926052404145018562328a14cc5f101020d5c14c83a8890f140466942998be20d5c1de83928033006465541958d4e0a643f6404f90361f4c40c86d110261e4c027819484a71a9424342118cc60842106c93d150a) (ReplayFast.packedGroup 6 0x2a0a08dc9df0223004c518826f17262b72080c43b088631ba03fc05d06be05f403f40fd80ba17cc07e8cf5020207441b34101820212ec142410d84c2035a080c1010be633d4331853b0d060e02080c5f31b7e190207fc93712e638bc51e40fd8be603f408f83b70a76311c729864081fb36346ce8afc81df17cc6d240e9802609aa072c01301ad038e0f281fb0c890256009847a81130bd414140518ae6205a01bc51d02a615b200ec1551b3d004e0778037003a004c1c5807b0a05007604a816b012a004c24f80e90112004c5db845b0b6a17cc457801d0036315c0288795111e225445484ef0336224416b84f70cc62c746cb84e50d6e1422028ca8b00262edc22d887311ca238442e86a30a6a179440187eb1112014444140958026127c5db80e90d2222bc04a81c70b563a9c69f8e13146e083c22d8b57110e1adc74f839d1886049c0948a8b08da05cc44f80fd111d02560098089176e01ec1fa8889110e025444f888f112a220c0a18259115e017402b810109de0b5c1ca40959702004a044c01d073a2a2409c40378112063c00980ef006e1a7404485b5176e038c444809500f6007476088af00b6238446d88c7021a12ba071c0371d760226009801d032e004c07780370d3a022445b8095915e017402b8a1104e2223c44c88950d2e204c40c87a90f0a21b444884d70bee2ff41cd83cb05ae34a4452408980261a745db88af1722213c5a780e511120224138888f113211f4071408991ce239447088db11ba23344288095111500de044818f00261b245db85b501fe222419c807b003a3b04457805b0952346466b888f006e2262086c4f111c903fe00986c9176e116c457884f09ea222444388b7101a110207dc66f124102260778013003a065c0448013176e31a4457807b00ba015c1fa80fb111e226444a857d05ae0b741ca4089802600740cb8013172222bc5db884f01ca07a44448885047a022407d8d2f088103ee47088e511b6239c46f8073118d03be0098c69021903965ac84c10bc6238a06ec94b0a3608742b48bf8809b2a0c54e8a9112822aa44c585570099032656c815f129503062918df4817f138425240b587b61f32058c5e10759023e27187cc80931a94112404389c61bda009c04300260c040098043016a0e2c06e404585ee159a021c013008a02c4021856507bd010e0588013016a023c0d1804304fe14b41de83f0808710540218013016a023c0bd8a1104fa012421f82710281023e05a804304fa004c05880b90d16023c05f85df06d2156c138838d0bd6083205fca111ad609f405f80c10192068433a89eb09de277a064c6a503a613bc4f640c1833627ec4ca86a503420eb449f40bf952a1a940d086751525023e0c3808f041502e626a84a3077e0b44173842c816b010c13e8693002609cc02281dd0bd202d424b82c907a2270409188ff09de23f205ac013008602d41398693008a07742f4827d0cd6151405888ff07ae0af44e080b90c9e044413840b984fa19ac34b8257102a17e401d827f035502d623188fc8163048c009404d8bd621b416e837a8087010c02685ab017d0136021801318d2125c164804501ba297c54e812311fe151416e89d9121e02e424581848087004c02180458d161062021c415008631a44ec4043808a010c0098c6911e2013458d8aed16220fec23880b1009229c4353813d036d02c66348b2d16360bdc58884710cf20fec4ab8cd90246142c58082dd1972138407d8d8b14e101360228043002631a4478804d027a142c54e804901622b9c58b8afb14da0fec23882dd075d02c663480b08093068c26c823505623a1c14880b50bde0122026c043002631a454e81230a160134058c09b1551013657389ad009a2bec4a984390f59026e5418a9105ee0e62034c70b18fa0c3c16684c2808b31a44ec801318d2010c5628aa9153a0fec55f854506a6243c71d87ad0fba09341d08ac28087004c2508043031e16d42f98263155a0efc5548545157e0bdc4c585b50d163a64022834d03521434561842114be078c6654043802612844ec8013094223c4034868f038e16ac29c8403008639dc390811f02361b5c398822d016e128c52f824113162b0c3a481e30eb20a0415280ee80d3004c25084d50d16026c251817b070a01a403684fd0e162a0c4c58abf158a2aa44a08a9105ee01841eb83f1180d026e00984a1158a151455f8599155219e417b868b131619bc487809b057a297c118812311fe0f5c060853b0bde039413d80b106c21552060c6a709422afc33c8ac50bd2052c5618557156214d40f184010b8902c600984a10a8a2aa423f80e50aa6046c55880b7080203043a687490f0a1ecc675833e8137004c2508abf15521a2c0cc812311fe0de4558857103522b0c52f80958bf614d4058404d95ce2c5c585886d15f5005e35284e30949004e00b801314f5005e026834d07560134022845b002e0c0c138827d0026074c6978979066629fa026c017002602540268c6914fa19cc54089790bd215140e1835503a609f40d0879504ea0e7204ac68b002e09f43358013012a371c0e385ab0a72064c1ff8e7708622a0412a8a7307b2044204ac013002e09c413e81d3150234bc1aa88ed12f101462f2866f0462078c1f08ca10b8101360098c690192151200bc01318d22a0a009c01700262adc1a683ab002e)))) (q (q (q (ReplayFast.packedGroup 6 0x2e9c27c84cd008200dc0b48e09098e197c0808019021900de26684f90082029403b808900e2019c32f80368113133427c80ad0cbe130c70480890a520bfc15986bf02861b1465340898082022409280e8815b010414181250349022626684f9174e0cf415484a701a101de27c80411b1601dc361883301a101de0da827f09f2362c5d384cd03460aac1854041802613e400d8041041e093a020c01b09f21334020812100ee022426384c30a4e197c209807102020b040a782f1024606942538129012a035409b818b01fe04e422882dd07ae0bdc2a78cf88083006c5d384f9099a02b46fa80f704961afc63e865f1c121be441a80d7019216040d18d7b0082033c0a4808305fe331c0a886af08da11442a78137031603fc09c82dd07f60c8459d40cf834602041598153003e048c1b14041834604a429482ff0566048c02040c989f202b46fa80e8815b006c26683c304a20f0c080865f1c1213e4667861d0436006c362812306c6007c6538153034603a201ec03d1429025e08b88f50d36045c2db88f480d7179c1f6404787ee2d02020c2a30081006e2f982f10035008e57582f7163100760428554803716d40a280130be6011c00d801d0396142410c858308a10076023801b03be1a1c2f980470cba0b6403580ad02c2039c24e84a30aaa368417580d7094e3acc478801b067626f452682c305ae1984236809700461afc06d8c19003a2cec06e40ad82c2039c25182d90be6011c32e855505d60b0c32084a702b600fc35981c9012a015e611805581ae155a023c0e7093a0b642f984a3058e011c00d80230aaa36841758adb019e04ac6768161067619a40568013052608ea023c5f3173e006c01180550232011a02ac0e705b21994251823f0a72127402a81610a66039407380b709460b6424e84a708da006c0b08095137a015c0938159079603fc526841d0f5a1e9c3cb8493002604140c58a51097e111a02bc0e7094e27a4073801b0be614840ac404781ce128c16c85f30cca08fc29c849d00aa0584023853d0a660b1c253801b0046015c01081ad01ae293404a812d13d201b40af80c912aa253c4a4810f068e0b7467b412d950601b40af80c9129224dc4a682dd045e13ea02bc53900aa039402b88c702be214208ccced0255039e04b80230a56136426a801b08aa033c099404d89aa128c295401b8be616d40eb864d02c20b640358d570dce191c50981cd00462b6c0b6801b025a33b400980d702f604644a0801302ba32cc599401b8b6a355c3738097004605b429584d515b60b640b081cd019e067400d80ef01ce0ad406b804c82db17cc2da81d70a42193204bc5f30b6a058416c8681012e2b6c01f8b8d00da05dc0b6818105bd05de16c81610d02025c56d85b500da13f45c681810645025e2f985170d5d008e2da84b10be6008c28f85190c9a025c32240238be605dc011418181ca05ee457885d10a22394466857f11b905de2f985248047008c32241738026062a0b0c2d90b6a363c2f9853b0dc219020abc69f052d055611982fa829709745254111845e0a8410982dd0221051634d80e8828739046f241418d2604fa048c549012104fe00980d4822f1a4c074410f929a0bdc4a3410d8106040627c824b04361af2045c2550041017609b859901a901462db80e88067336450a402b8802043a014c66f0329008e29484d90d5a3814283813f00da01440a08145020200040118c51187631345c1802b074a0dd448540238a52008c01986ad00b6017476d40238202022c011863b028a01440a08e050a521364014806d099a1ab40fa8a13066e2b1c45d848d08e6244408d80d70106184c51c4101811614bc29484d9005207d406880cf022e006c041830b00660864086408b805218340724023828a01440a0852f1c0a14a426c802900da1ab409f81f50a0e386c011808b0296020c1e384230286349c68c80d10152045c60581010235052e00d88af019e314a045c57b1085008e29484cd1c0a008c02e83c300660d92011c0290116108c011408b8a521ab40a28e5706621552011c145023e38140fa852909b21334356813f00da01440a081450c4a141c01180cf00360a9a011c001187a0cdc6248c4f170a008c6208ac9159a0d240458e72828b01440a08e050a521364014806d0d5a04fc26681f50c4a141c0ce81bb05d600042a982c30286108c6208c49189e2e1401183a306de39cc2468ac6828700046288c4d17063114167843506de242a028c5290d5a381409f81f500a2154c19740519c0a14a435684d9005204fc0fa832d06360144266846902861a4c07f414380da12243fc80130319050629484d903ea050443488bf017621320a0c1f50a52136401481410b720392014c5c9005105060a0803313a905060a0803315ad050605d8033128904fe0eb8cde805314a426684d903ea38142978191005224cc50389f513f227a41fe82dd027e1c3c4b0413f9c0a27d40fa89f913d20b7429484cd140e0ff435284d9126621cc54580331af627542f1834711b2202c0b08dc0805307d407f8029118e0a9a014ce0500520b7446682a6805314a426684d91af62ac40fa852909b238142978eb909b200a43d8841f01ff004c6c9402983221c543a78241002608bc07f4023804600a45c241398026161455440438802010a09bc9c71726049e0098a1d04de) (ReplayFast.packedGroup 6 0x19fc3458a2e808b19fc0228af9016a2ca42f38689162a2a5c1fd8133045e00fc3438095023a2a2c08080d1164e17bc633812081a308bc5fd40b58cfe1a240228b15152e1a1c04a865d01de03f416b8b270a6a0342022c67f153a02d4022867f0d0e025432e80ef01fa0b5c0688535158503461fd8133045e047433f867102261a8c56140b5808a19fc3438095016a2c440688073961e01cc56c40d18cfe02d45788b1107b2047434386890952146c23c80ea816b00fc0808045016a034406c811d07f604cc117867f0d0e025434586890ce203740898a0109520fdc14e8d130312158c66040dd823a1a2433f84a907ee0a745b640d981a2047402280b507f604cc117867f0d0e1a24338809509520fdc14e8a011a262db40de802281a3047402280b507f619fc344850b167612a45b340b5808a0fec099822f007e19fc343809515161a2416b850b0202023c5fd8aff02162b4423c8128811f0b7409b40458d1219fc554403f8cfe1a1c04a811d0d1219744de808f007e35a45828b1315e6046c16e847508362c643d685ef01fa1e5c3688b1b0bce1664111403f811e19fc3438095023a1a2c338803f1482293c5258a3d09c6011451a403f816a023c33f8689137a047401f8b0715e2138c33f8687012a1a243388ad90a3603cc6de83bb06861edc5878d8f0fa232b4588403f816a023c33f8687012a034409b8af507aa0bdc0df8599164603f42f9803e81a319fc09980b509c608bc0478689137a1a1c04a811d151619c406880d90a6a2bfc57580230acd036627181af063a06c2068c0b50bde19fc3438095023a1a242548479020604da05ac133011e19fc34489bd0d0e025408e8671152e2c7c57c80b50a6a2c9c07e84a908f22b8c1fb829d01b102d6352822f15a6044a047c0b50bee04dc01fc67f0d1212a452689bd02661a1c04a811d15161a2c338865d011e050c2da80ef007e0c4407f82d70392106c3d387af0f66034406e8a4709722c6206ec2f71b7a346465a84e30ab219f452540d1962a293c58f80dd164d023e52689bd0b32023c58a8a4f164e0bdc1178146811f29344de808f148e2c6411780d0811f0f6c0398b0f011e2c820a1cb2f1652294c58d8b230a6a08bc0d740b58cfe1a1c04a811d0d1217c405a84a908f203f458d8b2315022ca4081c2f70cba138c07983430206345a05ac67f0d121a1c08e80b5152e2c1458384e30c4a12a456c851b08f20f6c68b8d631a2502d633f8689027219fc08e8687012a04cc34489bd095211e4095813d016a04dc4d3894f05ee17a45b483ac816b138c05a813680a7197432f80530d620f3a099c67f13b104b60a58a508163291c528893707f602c2095c67f00e10476344867f0471042e0ed811e81bb14d406e406580ca05d2071c2df05a5015e5c980fe808717cc6df80fd0036010c00980d70e3e038c08e810b00ae22bc46388dd11ca237c46683ef068e0f542da8d1e81c712642d94057808617cc2da803f0755010e2da85f31b7e17cc38f801b00ae038c1f786450c222fd407e80e5012a17e402180130259038e30a812a80af16d4343867f01fa1a2c04a865d0be60f94556855501c6394c73e803f0392015c343867f0d16035c04a8689003617e4021812d80e204e402a80f30151010e08d8aeb0a6a010a095c2690c8903f63058d8f0a7616d40778d5306fe03f2094c4a908cd03d62478a96805f03d4017412781ea1bba092c0f51b9904864e88b15152e0a844a84119824628f2086c3ef0ca2203a082c5e504621532081c6b10ba9040633f829b02e235ea07bc9f5126601844b0404395a22b84575804315c503d643180f5002609bc43c40f5972622d2079c4e31a66100433c82f708ee1efa076c013064d034629a824501a1014607a80510289039e09389e881bb1a941f140db88e237aa06cc2f71a250356009858481a3166412340cf802637a2066c013135103262f6834e8183134424340ad82822852054c0130209029633680f2813b179c19a408986860e3a03bc535020501c600989b680830ac411a8cc3013a3a2201bc66f053e17a4405403584760afa013c035004e29aa01ac0130b6e00d2013c013004d00d650c89c304de1a6c5354027938609bc50c401988b22e9c27c80190a5a01c4013867f199e00d431a863d061100d6013801909f214b426680371bae0302013c071174e0a9c5d380190a5a13340748397004e00dc27c804100ee197c34584c31c121c44133803480ef2e9c00c852d006e0432020c0190a5a00dc32e82af008100d6374803509ed01c627c84cd003214b401b8071003604f43744071803213e435f824b0cbe382403880ed02a6007c26684f90cbe130c296803704be0c5c357884503b101c627c80190d7e092c32f84cd098614b4159831480cf14c44a6403789f213341db83bd056d009e01b8027080e02a2013c4cd00ce009c27c81fc80cf13e4013827f04961afc32f8e090df220d2013c0190a5a097c27c84cd004e03641f380410cbe0c5a020c1010c46092a013c037003214b4013824b077a010415c40278a5a097c27c84cd0cbe130c0138d8c808304041f94027804e128c0d340378032097c29684f9099a00dc32f84c3076e0c5c00d83f0806f13e401b814f002601c201bc4cd09f2131c1258019020214b41de8037019a0d6c374403789f20ab406c82b88033)) (q (ReplayFast.packedGroup 6 0x130c019403b906600ca017c49b040d003e0078136804b2e4c09c4019803200ca011c4d10065000e01f80d7176e008c0018693017203a2011cbb700a2008c1378097004a02bc00140258006108c0118677026e09bc4e8848f0d2e2064368814107b615dc31785f907d618cc1fb881b0fa61e140288097176e0b446e28515030600ec02782d705ce154c0bf834102fa0bb401780251cb5013e0788d6a80771a5c40a866b034200ec5b780330aa601fa011c693026e008c24780708047000c5db8693004602bc0744023976e0b440a085b908461a4c09b83f7027603a4038839f019e0f6c01186a50c9e2dbc0198dc50aa6133c270807f0985008e20483db0cd61fb419a84a5022a2de43e780930306386471088750045011663380328073166409b403587ae04da019cb93015100c6035813680471f2c09340038a76000c349802301fa00c40008457176e011403880ff022e04fc04a84850b2e33cc409881b0f521f4c01982d7021603b401c83db006a14540108191122500ce40987a9090a03f4349813f191615bc42080cd02e602ac06a40038006157c41a40038d26008c0228003085208e401985950d2e204c3d4803981fa008c349807101fe04fc076813907b621b46d183dd02e60b5c04880cc80670114001847900461a4c25480fd01fe04fc04a80ed0272165c0194003976e14ec000804501fa0c14011800306b20d7c01c4003857e0a1c146804501fa00c4011853b0002115c59a804f0072103c29d82e505aa042c35e81f9089a09bc097800311ed013e15f828701fa1a4c4e8844f015a03b45c78dc4808b0004072861907d6312c29c801319d216ac165872d0aea01d2018c13d0026008c01f803101ae00045db853b008a014c0278553058636c401c404f8002004c06b853b004600fc0188bb7008a047c2d5803981da00e4349866b01fe033409f80cf012a0b741fe804f19e5014e000801301ae00c45db853b008a17bc17786690aa20842027c813102a1ea420d845f0a9600ea022c22b05de082a018c0310026035c2f780c70002004c01880d70bde2edc29d84d3042a0d7c010814d014e05e2018c0450d26008c01f801301ae01c407f80cd027e0e0c1fe84850d262edc21f80ed006205cc01e8082808b004c06b80010c3a07cc41a403f802603f406b403d8be2186c1ab4039891203d2011c02300260c4c06b4023824635ac00c86930cd603fc06680cf003604fc1c387ab01c203b2000c03d005a0064000803f0046015c34586870d1219fc00d85ef015a15dc04a859700722e7c6b5403d8cfe00043438057005a00fc04a868913fe27d400d80ad13d227841a540398272033423982528003008c01682db004600b42f78b9f000200b400d80570cfe1a2c3438d6b04de04ec50f8a29143a01742774001805a006c01f867f004617bc3448687012a015c3458001007a2e7c01c403d827204fc073817308e204440684001805a006c01f867f004617bc3448687012a015c08f8b9f033a01b401c80bb0002019c04d813e807325344ab8949021e0e644a3403388e21b1a011c68b01ae00b400d8057003219fc34586870d1202544de8a4d00462cbc0568a53163614d424987a700662c044368a80806719fc016801b00321a2458d80ad00ae1a1c04a89bd0d16294c24987a701d22a2c33e87b9045e19c432e8a8108e20bdc27d80db08920b5c05b803301a613dc0d18266804700b400c867f149a008c01c8961005a19fc3448019137a1a1c04a868b12e614d45458671045e20143ec89a5049a264201cc67f1361008e01680190cfe2934343809500362a2c0118a07007a275409189f500ee1f9c47881b8804700b400c867f149a1a1c04a8a8b0d160a7c0118a2b149604642fd80770fce06e2011c29f005a006433f8689137a1a1c04a8057151608bc01f803915fe2c645758023073100fe091802d8cfe03fc33f8687023a00fc0298045102600b43458a8b009e274403480cf0bce02940e087ec80d3035c0398069139101ce2cb846080d315bc16e89c6809f00b401f867f0d0e0474029804510261ea43448069083a38ec05d84230cfe1a1c022868b04de033c43a804f144d01a61fd80d480a700fc3458052805b00fc345802d00a7035c33f80fd027d01166798094805b04ac345803f01ae014c1b585b9023a1a2433884230d2e204c3d487bd01aa216c420802d008a0f7469983d305c10116066803f823a19fc54586870d1219c432f8095026600fc02280c100a602c411780b500e601a4351853501b22c541fd877115c61f7412640d98cfe1a1c04a85fb0bc21a8c34480d902360f6c2cc810116f1036633f8687012a08bc1fd810117f501a631284d1012a2c9c2548aeb00d2008c1ed83f51a2501ce05a803f008a014c33f8687012a1a2454b8073160902d633f80ff007e011406c80530cfe037459786a3020202d206ec03f06a2011206cc0530cfe1a1c04a853506a22cba05ac133016208bc01f804500a6047433f86890ce2197406c8b19016a2cba06cc133016200fc022867f0d0e0254545868901b217941a889b281b308bc5fd83fb06a22c6a05ac24905ae03ba058c03f008a014c25681330cfe0474545868b148204b4058835114a502c633f8687012a14d435186890d16291c1fd86710bc202c40b88eab1435011602280b481a316541a58a34816b) (ReplayFast.packedGroup 6 0x200c3f580e900f613f401a86b900b605ca01ac0d50046009c337880b0e26197c0008b7b009a02dc0c8809302ce01840b94033856600cc2a8821901a20284029403385661afc0ab84e103d607c4029402f8d0e02341b8808305661aea004c00901ee11aa013c6a50d46014c01380551bad009e036803300ce01d400d807300fe1a9400c802f004d00ce352801900e21a9400c801d00d2024c0b980610d4a006400e801b00da04fc017c3d9008d0036017800c8063006c09f402f90161e6405b8051008603cc219846d05ae0394606837702c60d0c05480bf007d00361ec896d00920032011c01b01c1003602880431c89002e005801502ea1444074400b803604fc009809b01260294117800d001601a2007c6a50d4603bc02780528017000c07f85e90016035c00786a5016228941d6400f8bd201c400180ff017619bc01e80ef006600fc09a8343001e05cc02780530d46209c010c74b0481003e030816f08d50036052800b0006024c2f4805700e201a4312800d004605cc03e80530d4600c2006c6a5016201941d6400b8c4a000c006800b01350036060839701d1002e26b8040800735f40068003001603a2001c00d09ba151c036800d1afa2ecc2a3801b09ba03a422582d700861a94001400d9afa03a42028d7d001e36d400680c5005e0b9c00d802105fa35fc036809100b22edc06980cf019a0fc4064805300c200d41a38c08800705cc09f803501c2035c1fb8003181a01a40308092801f03f4051842b0d5a004c007855516960212007c0fd09ba010c213842b09b613546be859500da035c63685b50b5603941fb80e1012a000c0078587027e042408385fb00a503f66be8427033e006c26d80e109ba01b402186ad085613541fb80e50aaa1a9420280d701d2000c03881db101604c43e981910a2613845f040e780ae039c047841a81671a1c04a406f881605d200ac5ef0029010605280410d4a2a2c000822f00fa014c0b98057068e0ff4059806f012902ce29a8cd5180101be02580dd02e601a429c806d08ae01ba03ec0e10096035c057806902e60294038813f0cde01f4004809280fb1a94021807c8013200c3cb846b0a820022057c4d500fb14ec025800108ae01a406e817300da01be10f80928097137c0b9801b0096179c09f404b80de012c02a807d012f023c07e407d89ba03fa037c4d900e1016e2fc83710aa2025403b805280971ab400a80ec808b006418982b11b0e06cc029401d802a17bc0ba4015808a006c00a8d5101c1005600d8b9f040605d400a8343003a19942ed80db0baa01c402d861b0002199c652804b05de0b94085404b8d4a006c072804a80cb038c07f404b9516000435e84e1144a366200ecb9f02ea012c51080db002a0d0c101801d05220fac45c85cf1aa201c403284e3004a1044354802080cb2a2c352805702e62894037401d8d4a036c1018a8b10161f0c00e804b802a0d0c5cf8064803b02c400081350de612ca00ac0db003a080c05886a5015e2e7c545801302ea16e400d880310161b443e184b5026a0a4c14a80b30cca00542eb85f90c36354403e8cf50b2a01c409f804b02e5007606d801c803f006c04b829f0159007600980af0e52016c10180b1173e2a2c0ba801b04b613840808103003e150c1ae85d50bf2041400e8595020e042e1fa8392820f1a940728b79027d041604a82e50aa611741fb80e51a3e342c2b08cb682072e7c10180b10d4a2a2c40587c304b61384000817500b61ae42e7830500e234cc012410184060004057801b0d8a1ae2058c3fd01fd02be5cf81750c32041c101800119d20b2c0ba853f082e0c14396402b816200ac05740d18786034207ec0e31c6903de1a3805280eb01d4030807e81eb010c01f40f380a2010c21740f1808601442708cad08da07142168e27019100ce01e80ef006503ae23b813681c7120c09b40d1895a0d92019c4c5006503262648032813f132c019408186b600ca02ac4d30065010e267803280831334019403d881a00ca01bc081007900b624880e8800719bc0018b3e803716d400d8013006d006e00d802d13c601042f980d101c60be2020c01b008603240ba868b0562362c0208c3e8087004c0788054805b010c016405580360154040861713c60acc34486bf0a0a0d441c8405580aa0c5410040558036027c1d9816b054e0c543288e6f021a1ae46c58095005a308c0ea8054813f222434d809e81a32fd404fcc0301a100de5fa803701fa014a01bc0370bca024a01bc0b502d6025429a85b901da010c0008a8b01e6027c01b80eb02a903ce021809302d6025454580010a6a0412078c16b0be616d421e40ef89fe00ca001c00301ed03b6001829a81d7000c48b40e7800629da072c00305390386001850a81bb000c75c40db800623c206cc00319cd035e0018d7a81ab000c63940d380062332068c00310e5033e0018850819b000c47340c7800622c2060c003116d02e60018b1a816b000c52f40b1800628f2057c00315e502ae0018b008153000c4a840a78006255a052c00313b1027e00189be8137000c5174097800626ca049c00313150246001885c80ff000c5304075800625da039c00314e101ae0018a5280d3000c4a04067800624ea02ec003134900de0018960806300dc3cc803080a7000c5614051880e00ca027c09f0065000e0098002807f))) (q (q (ReplayFast.packedGroup 4 0x209c3d588030f2e025c071808f06da129403c8db9071e0df44208b3b0306021c27080bd06860d1427983f90f8a027c71281350132018a006c1731516002c018800904ee03b435385ef0a7603fc04780890429002e00d813f001601c404980a500a6006400481e3004632a407d87eb054a00342e18172801b17e42fd80b30d75002e03880af1bad0026004801900e200c40138009003202d4011801d01ae00cc40587af0f321c4c0b9800b0036024c09c806900c211ac1a180150086014400681650191005607f80dd0dc9003640587d3016e0032004c0a5001201a400f84e1016a00540298093053e007433781731a9e00b4058401f816a005400f8095018201ba00fc0b51b1600540298093053e19bc00f800b004e008c2fd85351006209c3f580770055007e00480b50016008c00d80cd003e02ac05680b9014e19bc2008015003a0114029806b1a9e08bc2708bfb00de0252004c01301aa009c011802f006600c4049880b0f3200240b940338cde0292017c0a5013601c40b9803d006a035401180270cde202c3e180b5001603a400d803f09aa128c07c813f02721004060802f0106025415980330d7e04d4469403f804e19bc01180d510161ebc05880b50016039a01ec023004e0354337817310061fac060805a806b009c337802301aa) (ReplayFast.packedGroup 3 0x20843f380030096024c008800703c604d404a85ab0116030c02f8204801304f4004400b803604fc2f48092800b003c001c0a50016141c00d83f7006205cc1ec800d0006002413b80ed0d4e008c337802916a61f3c3fd87c3002a02743188595007217e404a86870a7216242c5872d07d6014c6688005068e34cc66681e300b90016001872d0a0e014407a83c5000a03c200ac023001209dc076800b0d4e05cc3378ca90f2e00340018031027203ac00b836d094a014427084e909ce031c07a803b068604d41c48a3303ee0492006c0a500122a2c011827701da002c283803100360394006805302e603fc35388210eb2)) (q (ReplayFast.packedGroup 2 0x15c03480dd012619bc009809b045e001401080de800b1a940028019004a01c423782a08003004c000827700110006052801b019603fc00580a5016a03a40038053014a19bc06d800b016a1a9c001853b0182208434c8001006e17c410a83430102079c27086bd06161ae2003c0c10cde036c35388030e72) (ReplayFast.packedGroup 0 0xb9300021b640014001803604fc00080a501b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28967 : (runProg 6 (evenMask 217) (s28967,get4 s28967 0) p28967).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h23 h28 h32 h46 h64 h72 h79 h82 h84 h94 h96 h100 h114 h127 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u81 := (R u114 (R u84 (R u82 Z894 82) 84) 114)
  have u86 := (R u114 (R u84 (R u82 Z903 82) 84) 114)
  have u90 := (R u114 (R u84 (R u82 Z905 82) 84) 114)
  have u66 := (R u114 (R u84 (R u82 Z906 82) 84) 114)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s28967 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3830,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1092,(R Z5390 u90 90),Z1092,Z1092⟩,⟨(R u57 Z2095 57),Z7010,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z2848 u23 23)⟩,⟨⟨(R u71 Z332 71),(R (R Z4370 u32 32) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1469,(R (R (R Z5595 u32 32) u96 96) u100 100),Z1469,Z1469⟩,⟨Z2252,Z7347,Z2252,Z2252⟩,(R u121 Z3046 121)⟩,⟨⟨(R u28 Z554 28),(R (R Z4828 u32 32) u96 96),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1789,Z5750,Z1789,Z1789⟩,⟨(R u127 Z2441 127),Z7804,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3428⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5239 u32 32) u86 86) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1952,Z6742,Z1952,Z1952⟩,Z2656,Z3651⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3873,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z1198,(R (R Z5433 u32 32) u96 96),Z1198,Z1198⟩,⟨(R Z2162 u46 46),Z7062,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u127 Z2869 127)⟩,⟨⟨(R u1 Z405 1),(R (R Z4450 u32 32) u96 96),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u62 Z1519 62),(R (R Z5618 u32 32) u96 96),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2280,Z7474,Z2280,Z2280⟩,(R (R (R Z3123 u92 92) u122 122) u128 128)⟩,⟨⟨Z581,Z4869,Z581,Z581⟩,⟨Z1825,Z5833,Z1825,Z1825⟩,⟨Z2491,Z7838,Z2491,Z2491⟩,Z3498⟩,⟨⟨(R Z784 u32 32),(R Z5275 u86 86),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u7 Z1981 7),Z6858,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z2690 u20 20) u50 50),Z3691⟩⟩,⟨⟨⟨Z159,Z4010,Z159,Z159⟩,⟨(R Z1313 u18 18),Z5471,(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨Z2200,Z7156,Z2200,Z2200⟩,Z2920⟩,⟨⟨Z462,(R Z4478 u100 100),Z462,Z462⟩,⟨Z1680,(R (R Z5647 u32 32) u96 96),Z1680,Z1680⟩,⟨Z2336,Z7623,Z2336,Z2336⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z620,(R (R Z4989 u32 32) u96 96),Z620,Z620⟩,⟨Z1844,Z6083,Z1844,Z1844⟩,(R u121 Z2547 121),Z3547⟩,⟨⟨(R Z943 u23 23),(R (R (R Z5327 u32 32) u90 90) u96 96),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u71 Z2018 71),Z6885,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2741,Z3738⟩⟩,⟨⟨⟨Z267,(R (R (R Z4262 u32 32) u90 90) u96 96),Z267,Z267⟩,⟨(R Z1388 u92 92),Z5540,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2236,Z7242,Z2236,Z2236⟩,(R u121 Z2957 121)⟩,⟨⟨Z518,Z4704,Z518,Z518⟩,⟨(R Z1735 u50 50),(R Z5685 u100 100),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2401,Z7719,Z2401,Z2401⟩,Z3373⟩,⟨⟨Z657,(R (R Z5206 u86 86) u90 90),Z657,Z657⟩,⟨Z1919,Z6587,Z1919,Z1919⟩,Z2623,Z3596⟩,⟨⟨Z1023,(R (R Z5355 u90 90) u100 100),Z1023,Z1023⟩,⟨Z2054,Z6920,Z2054,Z2054⟩,(R u62 Z2774 62),Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3839,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z1158 71),(R Z5399 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2117 121),Z7022,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z2852⟩,⟨⟨(R u7 Z337 7),Z4412,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1485,(R (R Z5600 u32 32) u96 96),Z1485,Z1485⟩,⟨Z2256,Z7383,Z2256,Z2256⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R u28 Z558 28),(R (R Z4833 u32 32) u96 96),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1808,Z5772,Z1808,Z1808⟩,⟨Z2459,Z7813,Z2459,Z2459⟩,Z3445⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5244 u32 32) u86 86) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1962,Z6759,Z1962,Z1962⟩,Z2660,Z3661⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3877,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1215 84),(R (R Z5438 u32 32) u96 96),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2177,Z7074,Z2177,Z2177⟩,Z2885⟩,⟨⟨(R u65 Z422 65),(R (R Z4456 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1574 u23 23) u32 32),(R (R Z5623 u32 32) u96 96),(R (R Z1574 u23 23) u32 32),(R (R Z1574 u23 23) u32 32)⟩,⟨(R Z2289 u100 100),Z7478,(R Z2289 u100 100),(R Z2289 u100 100)⟩,(R u62 Z3192 62)⟩,⟨⟨Z590,Z4887,Z590,Z590⟩,⟨Z1829,Z5850,Z1829,Z1829⟩,(R Z2501 u128 128),Z3505⟩,⟨⟨(R (R Z807 u79 79) u96 96),(R Z5294 u86 86),(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨(R u7 Z1990 7),Z6864,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u114 Z2694 114),Z3708⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4042,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u28 Z1346 28),Z5481,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2213,Z7161,Z2213,Z2213⟩,(R Z2928 u128 128)⟩,⟨⟨Z479,Z4540,Z479,Z479⟩,⟨(R u65 Z1695 65),(R Z5655 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2346 u125 125),Z7667,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3321⟩,⟨⟨Z625,Z5010,Z625,Z625⟩,⟨Z1885,Z6269,Z1885,Z1885⟩,(R u114 (R u82 Z2590 82) 114),Z3563⟩,⟨⟨(R Z969 u81 81),(R (R (R Z5341 u32 32) u90 90) u96 96),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u71 Z2023 71),Z6890,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2748,Z3754⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u72 72) u86 86),(R (R Z4268 u90 90) u100 100),(R (R (R Z294 u66 66) u72 72) u86 86),(R (R (R Z294 u66 66) u72 72) u86 86)⟩,⟨(R Z1392 u92 92),Z5564,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2240,Z7280,Z2240,Z2240⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z529,(R (R Z4738 u32 32) u96 96),Z529,Z529⟩,⟨(R u114 Z1755 114),(R Z5702 u100 100),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2408,Z7770,Z2408,Z2408⟩,Z3384⟩,⟨⟨Z679,(R Z5213 u86 86),Z679,Z679⟩,⟨Z1923,Z6639,Z1923,Z1923⟩,Z2634,Z3610⟩,⟨⟨(R Z1049 u23 23),(R (R Z5361 u90 90) u100 100),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2059,Z6926,Z2059,Z2059⟩,(R u62 Z2787 62),Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3858,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1167 71),(R Z5412 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2125 121),Z7026,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u127 Z2856 127)⟩,⟨⟨(R u7 Z341 7),(R (R Z4428 u32 32) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5606 u32 32) u96 96),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2260,Z7387,Z2260,Z2260⟩,(R u121 Z3060 121)⟩,⟨⟨(R u28 Z563 28),(R Z4838 u100 100),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R Z1816 u100 100),Z5786,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7822,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3455⟩,⟨⟨Z758,(R (R Z5256 u86 86) u100 100),Z758,Z758⟩,⟨Z1969,Z6787,Z1969,Z1969⟩,Z2664,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3927 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 Z1242 57),(R Z5445 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2186 u122 122),Z7112,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R Z2902 u64 64)⟩,⟨⟨(R u65 Z430 65),(R (R Z4461 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u127 Z1592 127),(R (R Z5630 u32 32) u96 96),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R Z2316 u46 46),Z7606,(R Z2316 u46 46),(R Z2316 u46 46)⟩,(R u127 Z3254 127)⟩,⟨⟨(R Z597 u92 92),(R (R (R Z4939 u32 32) u90 90) u96 96),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1833,Z5999,Z1833,Z1833⟩,(R Z2506 u128 128),Z3521⟩,⟨⟨(R u1 Z825 1),(R Z5308 u86 86),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1996 7),Z6870,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u84 Z2701 84),Z3715⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4116,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z1351 28),Z5504,(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2224,Z7167,Z2224,Z2224⟩,(R u57 Z2940 57)⟩,⟨⟨(R (R Z492 u66 66) u90 90),Z4562,(R (R Z492 u66 66) u90 90),(R (R Z492 u66 66) u90 90)⟩,⟨(R u65 Z1703 65),(R Z5661 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2382 126),Z7675,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3335⟩,⟨⟨Z644,Z5040,Z644,Z644⟩,⟨Z1897,Z6425,Z1897,Z1897⟩,(R u114 (R u82 Z2599 82) 114),Z3581⟩,⟨⟨(R u84 Z1002 84),(R (R (R Z5345 u32 32) u90 90) u96 96),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2036,Z6895,Z2036,Z2036⟩,Z2761,Z3760⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4306 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u28 Z1404 28),Z5584,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2244,Z7294,Z2244,Z2244⟩,Z3018⟩,⟨⟨(R Z544 u79 79),(R Z4792 u90 90),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1768,Z5715,Z1768,Z1768⟩,⟨(R Z2426 u63 63),Z7784,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3390⟩,⟨⟨Z696,(R Z5219 u86 86),Z696,Z696⟩,⟨Z1930,Z6691,Z1930,Z1930⟩,Z2642,Z3627⟩,⟨⟨(R Z1073 u86 86),(R Z5369 u90 90),(R Z1073 u86 86),(R Z1073 u86 86)⟩,⟨(R (R Z2079 u72 72) u100 100),Z6938,(R (R Z2079 u72 72) u100 100),(R (R Z2079 u72 72) u100 100)⟩,(R u126 Z2806 126),Z3822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3862,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1174 71),Z5424,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2151,Z7056,Z2151,Z2151⟩,(R u127 Z2862 127)⟩,⟨⟨Z387,(R (R Z4436 u32 32) u96 96),Z387,Z387⟩,⟨(R u62 Z1507 62),(R (R Z5613 u32 32) u96 96),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2271,Z7455,Z2271,Z2271⟩,(R (R Z3118 u122 122) u128 128)⟩,⟨⟨Z574,(R Z4845 u100 100),Z574,Z574⟩,⟨Z1821,Z5812,Z1821,Z1821⟩,⟨Z2484,Z7828,Z2484,Z2484⟩,Z3470⟩,⟨⟨(R Z779 u32 32),(R Z5265 u86 86),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1974,Z6833,Z1974,Z1974⟩,Z2672,Z3677⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3998 u32 32) u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 Z1280 121),Z5460,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2193,Z7147,Z2193,Z2193⟩,Z2910⟩,⟨⟨Z456,(R Z4469 u100 100),Z456,Z456⟩,⟨Z1659,(R (R Z5636 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2325,Z7619,Z2325,Z2325⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨Z605,(R (R Z4966 u32 32) u96 96),Z605,Z605⟩,⟨Z1837,Z6031,Z1837,Z1837⟩,(R u121 (R u114 Z2535 114) 121),Z3531⟩,⟨⟨Z932,(R Z5320 u90 90),Z932,Z932⟩,⟨(R u71 Z2010 71),Z6874,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2719,Z3722⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4240 u86 86),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1384,(R (R Z5514 u32 32) u96 96),Z1384,Z1384⟩,⟨Z2230,Z7196,Z2230,Z2230⟩,(R u57 Z2946 57)⟩,⟨⟨Z503,Z4596,Z503,Z503⟩,⟨Z1714,(R Z5670 u100 100),Z1714,Z1714⟩,⟨(R u126 Z2390 126),Z7699,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3353⟩,⟨⟨(R Z651 u79 79),(R (R (R (R Z5195 u32 32) u86 86) u90 90) u96 96),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1903,Z6471,Z1903,Z1903⟩,Z2617,Z3589⟩,⟨⟨(R u84 (R u82 Z1009 82) 84),(R (R (R Z5350 u32 32) u90 90) u96 96),(R u84 (R u82 Z1009 82) 84),(R u84 (R u82 Z1009 82) 84)⟩,⟨Z2044,Z6899,Z2044,Z2044⟩,(R Z2769 u125 125),Z3786⟩⟩,⟨⟨⟨(R u71 Z325 71),(R (R Z4319 u32 32) u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1450,(R (R (R Z5590 u32 32) u96 96) u100 100),Z1450,Z1450⟩,⟨Z2248,Z7300,Z2248,Z2248⟩,(R u57 Z3032 57)⟩,⟨⟨(R u28 Z549 28),Z4806,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1777,Z5736,Z1777,Z1777⟩,⟨(R u127 Z2430 127),Z7798,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3422⟩,⟨⟨(R Z703 u94 94),(R (R (R (R Z5235 u32 32) u86 86) u96 96) u100 100),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1948 u46 46),Z6725,(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z2649,Z3644⟩,⟨⟨Z1080,(R Z5380 u90 90),Z1080,Z1080⟩,⟨Z2083,Z6975,Z2083,Z2083⟩,Z2825,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3833,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1098 u18 18),(R Z5393 u90 90),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u57 Z2100 57),Z7012,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R (R Z2849 u23 23) u63 63)⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u79 79),(R (R Z4372 u32 32) u96 96),(R (R (R u71 Z333 71) u72 72) u79 79),(R (R (R u71 Z333 71) u72 72) u79 79)⟩,⟨Z1470,(R (R (R Z5596 u32 32) u96 96) u100 100),Z1470,Z1470⟩,⟨Z2253,Z7364,Z2253,Z2253⟩,(R u121 Z3047 121)⟩,⟨⟨Z555,(R (R Z4829 u32 32) u96 96),Z555,Z555⟩,⟨Z1790,Z5754,Z1790,Z1790⟩,⟨(R u127 Z2444 127),Z7806,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3430⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5240 u32 32) u86 86) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1953,Z6744,Z1953,Z1953⟩,Z2657,Z3653⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3874,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1203 u20 20) u23 23) u32 32),(R (R Z5434 u32 32) u96 96),(R (R (R Z1203 u20 20) u23 23) u32 32),(R (R (R Z1203 u20 20) u23 23) u32 32)⟩,⟨Z2164,Z7069,Z2164,Z2164⟩,Z2874⟩,⟨⟨(R u65 Z415 65),(R (R Z4451 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u62 Z1520 62),(R (R Z5620 u32 32) u96 96),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2281,Z7475,Z2281,Z2281⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z583,Z4874,Z583,Z583⟩,⟨Z1826,Z5835,Z1826,Z1826⟩,⟨Z2493,Z7842,Z2493,Z2493⟩,Z3500⟩,⟨⟨Z797,(R Z5282 u86 86),Z797,Z797⟩,⟨(R u7 Z1984 7),Z6859,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R Z2691 u20 20),Z3694⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4014,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1341,Z5474,Z1341,Z1341⟩,⟨Z2207,Z7158,Z2207,Z2207⟩,Z2923⟩,⟨⟨Z467,(R Z4486 u100 100),Z467,Z467⟩,⟨(R u65 Z1689 65),(R (R Z5648 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2342 u125 125),Z7637,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3317⟩,⟨⟨Z621,(R Z4991 u100 100),Z621,Z621⟩,⟨Z1871,Z6087,Z1871,Z1871⟩,(R u121 Z2550 121),Z3548⟩,⟨⟨(R u84 Z948 84),(R Z5333 u90 90),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u71 Z2019 71),Z6886,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2743,Z3739⟩⟩,⟨⟨⟨Z268,(R (R (R Z4263 u32 32) u90 90) u96 96),Z268,Z268⟩,⟨(R Z1389 u92 92),Z5542,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2237,Z7259,Z2237,Z2237⟩,(R u121 Z2961 121)⟩,⟨⟨Z519,Z4712,Z519,Z519⟩,⟨Z1743,(R Z5691 u100 100),Z1743,Z1743⟩,⟨Z2402,Z7720,Z2402,Z2402⟩,Z3375⟩,⟨⟨Z663,(R (R (R Z5209 u32 32) u86 86) u96 96),Z663,Z663⟩,⟨Z1920,Z6603,Z1920,Z1920⟩,Z2629,Z3606⟩,⟨⟨Z1032,(R (R Z5356 u90 90) u100 100),Z1032,Z1032⟩,⟨Z2055,Z6923,Z2055,Z2055⟩,(R u62 Z2780 62),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3840,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z1161 71),(R Z5400 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2119 121),Z7023,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u127 Z2853 127)⟩,⟨⟨(R u7 Z338 7),Z4416,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1487,(R (R Z5601 u32 32) u96 96),Z1487,Z1487⟩,⟨Z2257,Z7384,Z2257,Z2257⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u28 Z560 28),(R (R Z4834 u32 32) u96 96),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1813 u100 100),Z5781,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2461,Z7818,Z2461,Z2461⟩,Z3446⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5245 u32 32) u86 86) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1963,Z6760,Z1963,Z1963⟩,Z2661,Z3663⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3878,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1232 u72 72) u86 86) u96 96),(R (R Z5439 u32 32) u96 96),(R (R (R Z1232 u72 72) u86 86) u96 96),(R (R (R Z1232 u72 72) u86 86) u96 96)⟩,⟨Z2180,Z7075,Z2180,Z2180⟩,Z2888⟩,⟨⟨(R u65 Z424 65),(R (R Z4457 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1577 u23 23) u32 32) u63 63),(R (R Z5625 u32 32) u96 96),(R (R (R Z1577 u23 23) u32 32) u63 63),(R (R (R Z1577 u23 23) u32 32) u63 63)⟩,⟨(R Z2293 u100 100),Z7572,(R Z2293 u100 100),(R Z2293 u100 100)⟩,(R (R u62 (R Z3194 u46 46) 62) u64 64)⟩,⟨⟨(R Z593 u92 92),Z4898,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1830,Z5864,Z1830,Z1830⟩,(R Z2503 u128 128),Z3506⟩,⟨⟨(R (R (R Z808 u72 72) u79 79) u96 96),(R Z5296 u86 86),(R (R (R Z808 u72 72) u79 79) u96 96),(R (R (R Z808 u72 72) u79 79) u96 96)⟩,⟨(R u7 Z1992 7),Z6865,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u114 (R u84 Z2696 84) 114),Z3710⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4070 u32 32) u96 96),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u28 Z1347 28),Z5486,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2219,Z7162,Z2219,Z2219⟩,(R Z2929 u128 128)⟩,⟨⟨(R (R Z487 u66 66) u90 90),Z4544,(R (R Z487 u66 66) u90 90),(R (R Z487 u66 66) u90 90)⟩,⟨(R u65 Z1698 65),(R Z5656 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2347 u125 125),Z7671,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3322⟩,⟨⟨Z631,Z5019,Z631,Z631⟩,⟨Z1893,Z6271,Z1893,Z1893⟩,(R u114 Z2592 114),Z3566⟩,⟨⟨(R u84 (R u82 Z997 82) 84),(R (R (R Z5342 u32 32) u90 90) u96 96),(R u84 (R u82 Z997 82) 84),(R u84 (R u82 Z997 82) 84)⟩,⟨Z2030,Z6892,Z2030,Z2030⟩,Z2749,Z3756⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u72 72) u86 86),(R Z4286 u90 90),(R (R (R Z296 u66 66) u72 72) u86 86),(R (R (R Z296 u66 66) u72 72) u86 86)⟩,⟨Z1393,Z5570,Z1393,Z1393⟩,⟨Z2241,Z7281,Z2241,Z2241⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z535,(R (R (R Z4771 u32 32) u86 86) u96 96),Z535,Z535⟩,⟨(R (R Z1760 u66 66) u100 100),(R Z5703 u100 100),(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,⟨Z2412,Z7776,Z2412,Z2412⟩,Z3385⟩,⟨⟨Z689,(R Z5214 u86 86),Z689,Z689⟩,⟨Z1924,Z6659,Z1924,Z1924⟩,Z2635,Z3611⟩,⟨⟨Z1064,(R Z5364 u90 90),Z1064,Z1064⟩,⟨Z2064,Z6933,Z2064,Z2064⟩,(R u62 Z2792 62),Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3859,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1169 71),(R Z5413 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2126 121),Z7047,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z2858⟩,⟨⟨(R u7 Z342 7),(R (R Z4430 u32 32) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5608 u32 32) u96 96),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2261,Z7417,Z2261,Z2261⟩,Z3071⟩,⟨⟨(R u28 Z565 28),(R Z4839 u100 100),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1817,Z5794,Z1817,Z1817⟩,⟨(R (R Z2478 u46 46) u64 64),Z7823,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3456⟩,⟨⟨Z771,(R Z5258 u86 86),Z771,Z771⟩,⟨Z1971,Z6788,Z1971,Z1971⟩,Z2665,Z3672⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3986 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z1248 57),(R Z5447 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2187 u122 122),Z7122,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R Z2904 u64 64)⟩,⟨⟨(R u65 Z431 65),(R (R Z4462 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u127 Z1594 127),(R (R Z5633 u32 32) u96 96),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2318 u46 46),Z7612,(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R u127 Z3255 127)⟩,⟨⟨(R Z598 u92 92),(R Z4950 u90 90),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1834,Z6005,Z1834,Z1834⟩,Z2507,Z3522⟩,⟨⟨(R u1 Z827 1),(R Z5310 u86 86),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1997 7),Z6871,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u114 Z2703 114),Z3716⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4202 u32 32) u86 86) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1358,Z5506,Z1358,Z1358⟩,⟨Z2225,Z7168,Z2225,Z2225⟩,(R u57 Z2941 57)⟩,⟨⟨Z493,Z4564,Z493,Z493⟩,⟨(R u65 Z1704 65),(R Z5663 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2384 126),Z7676,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3337⟩,⟨⟨(R Z646 u79 79),Z5049,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1898,Z6427,Z1898,Z1898⟩,(R u114 (R u82 Z2602 82) 114),Z3583⟩,⟨⟨(R u84 Z1003 84),(R (R (R Z5347 u32 32) u90 90) u96 96),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z2038,Z6896,Z2038,Z2038⟩,Z2764,Z3762⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4308 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u28 Z1410 28),(R (R (R Z5587 u32 32) u96 96) u100 100),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2245,Z7295,Z2245,Z2245⟩,(R u57 Z3020 57)⟩,⟨⟨(R Z545 u79 79),(R Z4796 u90 90),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1770,Z5723,Z1770,Z1770⟩,⟨(R Z2427 u63 63),Z7785,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3412⟩,⟨⟨(R Z699 u94 94),(R Z5220 u86 86),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1931,Z6713,Z1931,Z1931⟩,Z2645,Z3633⟩,⟨⟨(R (R Z1074 u81 81) u86 86),(R Z5370 u90 90),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R Z2080 u72 72),Z6939,(R Z2080 u72 72),(R Z2080 u72 72)⟩,(R u126 (R u114 Z2809 114) 126),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3863,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1175 71),Z5429,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2157 u46 46),Z7059,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u127 Z2865 127)⟩,⟨⟨(R u1 Z389 1),(R (R Z4438 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u62 Z1509 62),(R (R Z5614 u32 32) u96 96),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2272,Z7462,Z2272,Z2272⟩,(R (R (R Z3119 u92 92) u122 122) u128 128)⟩,⟨⟨Z576,(R Z4847 u100 100),Z576,Z576⟩,⟨Z1822,Z5814,Z1822,Z1822⟩,⟨Z2485,Z7833,Z2485,Z2485⟩,Z3471⟩,⟨⟨Z780,(R Z5266 u86 86),Z780,Z780⟩,⟨Z1975,Z6850,Z1975,Z1975⟩,Z2674,Z3682⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4000 u32 32) u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5461,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2194,Z7148,Z2194,Z2194⟩,Z2911⟩,⟨⟨Z459,(R Z4472 u100 100),Z459,Z459⟩,⟨(R u1 Z1663 1),(R (R Z5643 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2330,Z7620,Z2330,Z2330⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨Z609,Z4977,Z609,Z609⟩,⟨Z1838,Z6077,Z1838,Z1838⟩,(R u121 (R u114 Z2538 114) 121),Z3534⟩,⟨⟨(R (R Z938 u20 20) u23 23),(R Z5322 u90 90),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨(R u71 Z2012 71),Z6876,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2729,Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4244 u86 86),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1385,(R (R Z5516 u32 32) u96 96),Z1385,Z1385⟩,⟨Z2233,Z7197,Z2233,Z2233⟩,(R u57 Z2948 57)⟩,⟨⟨Z514,Z4616,Z514,Z514⟩,⟨Z1717,(R Z5673 u100 100),Z1717,Z1717⟩,⟨(R u126 Z2391 126),Z7706,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3355⟩,⟨⟨Z652,(R (R Z5197 u86 86) u90 90),Z652,Z652⟩,⟨Z1905,Z6473,Z1905,Z1905⟩,Z2619,Z3591⟩,⟨⟨(R u84 (R u82 Z1012 82) 84),(R (R Z5352 u90 90) u100 100),(R u84 (R u82 Z1012 82) 84),(R u84 (R u82 Z1012 82) 84)⟩,⟨Z2047,Z6900,Z2047,Z2047⟩,(R Z2770 u125 125),Z3787⟩⟩,⟨⟨⟨(R u71 Z326 71),(R (R Z4320 u32 32) u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1455,(R (R (R Z5591 u32 32) u96 96) u100 100),Z1455,Z1455⟩,⟨Z2249,Z7301,Z2249,Z2249⟩,(R u57 Z3033 57)⟩,⟨⟨Z551,Z4809,Z551,Z551⟩,⟨Z1782,Z5745,Z1782,Z1782⟩,⟨(R u127 Z2433 127),Z7799,(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3424⟩,⟨⟨(R Z704 u94 94),(R (R (R Z5236 u32 32) u86 86) u96 96),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1949 u46 46),Z6731,(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z2651,Z3645⟩,⟨⟨Z1084,(R Z5383 u90 90),Z1084,Z1084⟩,⟨(R u57 Z2086 57),Z6976,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z2826,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3835,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1101 u18 18),(R Z5394 u90 90),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u121 Z2112 121),Z7016,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R Z2850 u23 23) u63 63)⟩,⟨⟨(R u7 Z335 7),Z4392,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1472,(R (R Z5598 u32 32) u96 96),Z1472,Z1472⟩,⟨Z2254,Z7371,Z2254,Z2254⟩,(R u121 Z3048 121)⟩,⟨⟨(R u28 Z556 28),(R (R Z4830 u32 32) u96 96),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1791,Z5759,Z1791,Z1791⟩,⟨(R Z2449 u79 79),Z7808,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3441⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5242 u32 32) u86 86) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1957,Z6746,Z1957,Z1957⟩,Z2658,Z3656⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1205 u20 20) u23 23),(R (R Z5435 u32 32) u96 96),(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨Z2166,Z7070,Z2166,Z2166⟩,Z2878⟩,⟨⟨(R u65 Z418 65),(R (R Z4452 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1553,(R (R Z5621 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2284,Z7476,Z2284,Z2284⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z585,Z4879,Z585,Z585⟩,⟨Z1827,Z5845,Z1827,Z1827⟩,⟨Z2495,Z7844,Z2495,Z2495⟩,Z3501⟩,⟨⟨(R (R (R Z805 u72 72) u79 79) u96 96),(R Z5283 u86 86),(R (R (R Z805 u72 72) u79 79) u96 96),(R (R (R Z805 u72 72) u79 79) u96 96)⟩,⟨(R u7 Z1986 7),Z6861,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z2692 u20 20) u50 50),Z3696⟩⟩,⟨⟨⟨Z163,Z4022,Z163,Z163⟩,⟨(R u28 Z1343 28),Z5476,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2210,Z7159,Z2210,Z2210⟩,(R Z2925 u128 128)⟩,⟨⟨Z470,(R Z4494 u100 100),Z470,Z470⟩,⟨(R u65 Z1692 65),(R (R Z5650 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2344 u125 125),Z7654,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3318⟩,⟨⟨Z623,(R Z4998 u100 100),Z623,Z623⟩,⟨Z1874,Z6155,Z1874,Z1874⟩,(R u114 Z2587 114),Z3550⟩,⟨⟨(R u84 Z950 84),(R Z5338 u90 90),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u71 Z2021 71),Z6888,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2744,Z3752⟩⟩,⟨⟨⟨Z269,(R (R (R Z4264 u32 32) u90 90) u96 96),Z269,Z269⟩,⟨(R Z1390 u92 92),Z5549,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2238,Z7278,Z2238,Z2238⟩,(R u121 Z2962 121)⟩,⟨⟨Z522,Z4716,Z522,Z522⟩,⟨(R u114 Z1744 114),(R Z5698 u100 100),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2403,Z7721,Z2403,Z2403⟩,Z3378⟩,⟨⟨(R Z677 u46 46),(R (R Z5210 u86 86) u100 100),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1921,Z6611,Z1921,Z1921⟩,Z2632,Z3608⟩,⟨⟨(R Z1046 u23 23),(R (R Z5359 u90 90) u100 100),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2056,Z6924,Z2056,Z2056⟩,(R u62 Z2781 62),Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3841,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z1163 71),(R Z5401 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2121 121),Z7024,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z2854⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4422 u32 32) u96 96) u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1490,(R (R Z5604 u32 32) u96 96),Z1490,Z1490⟩,⟨Z2258,Z7385,Z2258,Z2258⟩,(R u121 Z3058 121)⟩,⟨⟨Z561,(R (R Z4835 u32 32) u96 96),Z561,Z561⟩,⟨(R Z1814 u100 100),Z5783,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2463,Z7820,Z2463,Z2463⟩,Z3447⟩,⟨⟨(R u7 Z723 7),(R (R Z5254 u86 86) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1965,Z6764,Z1965,Z1965⟩,Z2662,Z3665⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1235,(R (R Z5440 u32 32) u96 96),Z1235,Z1235⟩,⟨(R Z2183 u122 122),Z7076,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z2897⟩,⟨⟨(R u65 Z427 65),(R (R Z4458 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1578 u23 23) u32 32) u63 63),(R (R Z5628 u32 32) u96 96),(R (R (R Z1578 u23 23) u32 32) u63 63),(R (R (R Z1578 u23 23) u32 32) u63 63)⟩,⟨Z2295,Z7582,Z2295,Z2295⟩,(R u126 Z3207 126)⟩,⟨⟨(R Z595 u92 92),Z4899,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1831,Z5866,Z1831,Z1831⟩,(R Z2504 u128 128),Z3517⟩,⟨⟨(R (R (R Z809 u72 72) u79 79) u96 96),(R Z5305 u86 86),(R (R (R Z809 u72 72) u79 79) u96 96),(R (R (R Z809 u72 72) u79 79) u96 96)⟩,⟨(R u7 Z1993 7),Z6867,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2697,Z3712⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u72 72) u100 100),(R Z4076 u100 100),(R (R (R Z189 u66 66) u72 72) u100 100),(R (R (R Z189 u66 66) u72 72) u100 100)⟩,⟨(R u28 Z1349 28),Z5490,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2220,Z7163,Z2220,Z2220⟩,(R Z2930 u128 128)⟩,⟨⟨(R (R Z490 u66 66) u90 90),Z4548,(R (R Z490 u66 66) u90 90),(R (R Z490 u66 66) u90 90)⟩,⟨(R u65 Z1700 65),(R Z5659 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2377 126),Z7673,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3325⟩,⟨⟨Z632,Z5027,Z632,Z632⟩,⟨Z1894,Z6325,Z1894,Z1894⟩,(R u114 (R u82 Z2596 82) 114),Z3568⟩,⟨⟨(R u84 (R u82 Z999 82) 84),(R (R (R Z5343 u32 32) u90 90) u96 96),(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨Z2032,Z6893,Z2032,Z2032⟩,Z2757,Z3758⟩⟩,⟨⟨⟨(R (R Z297 u72 72) u86 86),(R Z4288 u90 90),(R (R Z297 u72 72) u86 86),(R (R Z297 u72 72) u86 86)⟩,⟨(R u28 Z1397 28),Z5579,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2242,Z7282,Z2242,Z2242⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R Z540 u79 79),(R (R (R Z4786 u32 32) u90 90) u96 96),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1765,(R Z5705 u100 100),Z1765,Z1765⟩,⟨Z2423,Z7782,Z2423,Z2423⟩,Z3386⟩,⟨⟨Z691,(R Z5215 u86 86),Z691,Z691⟩,⟨Z1925,Z6675,Z1925,Z1925⟩,Z2637,Z3613⟩,⟨⟨(R (R Z1070 u81 81) u86 86),(R Z5365 u90 90),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2070,Z6934,Z2070,Z2070⟩,(R u126 Z2800 126),Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3860,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z1171 71),(R Z5415 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2128 121),Z7049,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u127 Z2859 127)⟩,⟨⟨(R u7 Z343 7),(R (R Z4432 u32 32) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5609 u32 32) u96 96),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2262,Z7428,Z2262,Z2262⟩,(R u28 Z3091 28)⟩,⟨⟨(R u28 Z566 28),(R Z4840 u100 100),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1819,Z5800,Z1819,Z1819⟩,⟨(R (R Z2480 u46 46) u64 64),Z7825,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3458⟩,⟨⟨Z773,(R Z5261 u86 86),Z773,Z773⟩,⟨Z1972,Z6812,Z1972,Z1972⟩,Z2666,Z3674⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3990,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1274 121),(R Z5452 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2188 u122 122),Z7139,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z2907⟩,⟨⟨Z436,(R (R Z4463 u32 32) u96 96),Z436,Z436⟩,⟨(R u127 Z1597 127),(R (R Z5634 u32 32) u96 96),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R Z2320 u46 46),Z7614,(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R u127 Z3256 127)⟩,⟨⟨Z599,(R (R Z4953 u32 32) u96 96),Z599,Z599⟩,⟨Z1835,Z6007,Z1835,Z1835⟩,(R u57 Z2518 57),Z3524⟩,⟨⟨(R u1 Z830 1),(R (R (R Z5314 u32 32) u90 90) u96 96),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1998,Z6872,Z1998,Z1998⟩,(R u114 (R u84 Z2705 84) 114),Z3718⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4204 u32 32) u86 86) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1379,(R (R (R Z5509 u32 32) u96 96) u100 100),Z1379,Z1379⟩,⟨Z2226,Z7172,Z2226,Z2226⟩,(R u57 Z2942 57)⟩,⟨⟨Z499,Z4584,Z499,Z499⟩,⟨Z1706,(R Z5665 u100 100),Z1706,Z1706⟩,⟨(R u126 Z2386 126),Z7677,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3351⟩,⟨⟨(R Z647 u79 79),Z5052,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1899,Z6435,Z1899,Z1899⟩,(R (R u114 Z2607 114) u122 122),Z3585⟩,⟨⟨(R u84 Z1006 84),(R (R (R Z5348 u32 32) u90 90) u96 96),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2041,Z6897,Z2041,Z2041⟩,(R Z2766 u125 125),Z3763⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z4317 u32 32) u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R (R Z5588 u32 32) u96 96) u100 100),(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,⟨Z2246,Z7298,Z2246,Z2246⟩,(R u57 Z3021 57)⟩,⟨⟨Z546,(R Z4797 u90 90),Z546,Z546⟩,⟨Z1771,Z5730,Z1771,Z1771⟩,⟨Z2428,Z7786,Z2428,Z2428⟩,Z3413⟩,⟨⟨(R Z701 u94 94),(R (R (R Z5222 u32 32) u86 86) u96 96),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1937,Z6715,Z1937,Z1937⟩,Z2646,Z3635⟩,⟨⟨Z1078,(R Z5371 u90 90),Z1078,Z1078⟩,⟨(R (R Z2081 u72 72) u100 100),Z6940,(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,(R u126 Z2812 126),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3866,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1177,(R (R (R Z5431 u32 32) u96 96) u100 100),Z1177,Z1177⟩,⟨(R Z2159 u46 46),Z7060,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u127 Z2866 127)⟩,⟨⟨(R u1 Z392 1),(R (R Z4442 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u62 Z1510 62),(R (R Z5615 u32 32) u96 96),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2275,Z7468,Z2275,Z2275⟩,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨Z577,Z4861,Z577,Z577⟩,⟨Z1823,Z5819,Z1823,Z1823⟩,⟨Z2487,Z7834,Z2487,Z2487⟩,Z3472⟩,⟨⟨(R Z782 u32 32),(R Z5268 u86 86),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1976,Z6856,Z1976,Z1976⟩,Z2683,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4002 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 Z1291 28),Z5462,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2196,Z7150,Z2196,Z2196⟩,Z2914⟩,⟨⟨Z460,(R Z4474 u100 100),Z460,Z460⟩,⟨(R u1 Z1666 1),(R (R Z5644 u32 32) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2332,Z7621,Z2332,Z2332⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨Z611,(R (R Z4980 u32 32) u96 96),Z611,Z611⟩,⟨Z1839,Z6079,Z1839,Z1839⟩,(R u121 (R u114 Z2541 114) 121),Z3545⟩,⟨⟨(R (R Z940 u20 20) u23 23),(R Z5324 u90 90),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨(R u71 Z2013 71),Z6879,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2735,Z3735⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4248 u86 86),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1386,(R (R Z5517 u32 32) u96 96),Z1386,Z1386⟩,⟨Z2234,Z7221,Z2234,Z2234⟩,(R u121 Z2955 121)⟩,⟨⟨Z515,Z4644,Z515,Z515⟩,⟨Z1723,(R Z5678 u100 100),Z1723,Z1723⟩,⟨(R u126 Z2393 126),Z7712,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3357⟩,⟨⟨Z653,(R (R Z5204 u86 86) u90 90),Z653,Z653⟩,⟨Z1909,Z6577,Z1909,Z1909⟩,Z2620,Z3594⟩,⟨⟨(R u84 Z1015 84),(R (R Z5353 u90 90) u100 100),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z2052,Z6911,Z2052,Z2052⟩,(R Z2771 u125 125),Z3789⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z4322 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1461,(R (R (R Z5593 u32 32) u96 96) u100 100),Z1461,Z1461⟩,⟨Z2250,Z7326,Z2250,Z2250⟩,(R u57 Z3034 57)⟩,⟨⟨(R u28 Z552 28),(R (R (R Z4826 u32 32) u96 96) u100 100),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1787,Z5747,Z1787,Z1787⟩,⟨(R u127 Z2435 127),Z7801,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3425⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5237 u32 32) u86 86) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1950 u46 46),Z6732,(R Z1950 u46 46),(R Z1950 u46 46)⟩,Z2652,Z3647⟩,⟨⟨Z1086,(R Z5387 u90 90),Z1086,Z1086⟩,⟨(R u57 Z2089 57),Z6986,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z2831,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3837,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1102 u18 18),(R Z5395 u90 90),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u121 Z2115 121),Z7017,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R Z2851 u23 23) u63 63)⟩,⟨⟨(R u7 Z336 7),Z4408,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1484,(R (R Z5599 u32 32) u96 96),Z1484,Z1484⟩,⟨Z2255,Z7377,Z2255,Z2255⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨Z557,(R (R Z4831 u32 32) u96 96),Z557,Z557⟩,⟨Z1805,Z5766,Z1805,Z1805⟩,⟨Z2454,Z7810,Z2454,Z2454⟩,Z3443⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5243 u32 32) u86 86) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1961,Z6758,Z1961,Z1961⟩,Z2659,Z3658⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3876,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1207 u20 20) u23 23) u32 32),(R (R Z5436 u32 32) u96 96),(R (R (R Z1207 u20 20) u23 23) u32 32),(R (R (R Z1207 u20 20) u23 23) u32 32)⟩,⟨Z2175,Z7073,Z2175,Z2175⟩,Z2884⟩,⟨⟨(R u65 Z421 65),(R (R Z4454 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1565,(R (R Z5622 u32 32) u96 96),Z1565,Z1565⟩,⟨Z2287,Z7477,Z2287,Z2287⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z587,Z4885,Z587,Z587⟩,⟨Z1828,Z5848,Z1828,Z1828⟩,⟨Z2498,Z7849,Z2498,Z2498⟩,Z3503⟩,⟨⟨(R (R Z806 u72 72) u79 79),(R Z5290 u86 86),(R (R Z806 u72 72) u79 79),(R (R Z806 u72 72) u79 79)⟩,⟨(R u7 Z1987 7),Z6863,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u114 Z2693 114),Z3707⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4036,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u28 Z1344 28),Z5479,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2212,Z7160,Z2212,Z2212⟩,(R Z2926 u128 128)⟩,⟨⟨Z473,(R Z4508 u100 100),Z473,Z473⟩,⟨(R u65 Z1694 65),(R Z5653 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2345 u125 125),Z7661,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3319⟩,⟨⟨Z624,(R Z5000 u100 100),Z624,Z624⟩,⟨Z1879,Z6219,Z1879,Z1879⟩,(R u114 Z2589 114),Z3551⟩,⟨⟨(R u84 Z952 84),(R (R (R (R Z5340 u32 32) u90 90) u96 96) u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u71 Z2022 71),Z6889,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2746,Z3753⟩⟩,⟨⟨⟨Z270,(R (R Z4266 u90 90) u100 100),Z270,Z270⟩,⟨(R Z1391 u92 92),Z5557,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2239,Z7279,Z2239,Z2239⟩,(R u121 Z2963 121)⟩,⟨⟨Z523,Z4724,Z523,Z523⟩,⟨(R u114 Z1746 114),(R Z5700 u100 100),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2406,Z7722,Z2406,Z2406⟩,Z3382⟩,⟨⟨(R Z678 u46 46),(R Z5211 u86 86),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1922,Z6615,Z1922,Z1922⟩,Z2633,Z3609⟩,⟨⟨(R Z1047 u23 23),(R (R Z5360 u90 90) u100 100),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z2058,Z6925,Z2058,Z2058⟩,(R u62 Z2786 62),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3854,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1165 71),(R Z5410 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2123 121),Z7025,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z2855⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4424 u32 32) u96 96) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5605 u32 32) u96 96),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2259,Z7386,Z2259,Z2259⟩,(R u121 Z3059 121)⟩,⟨⟨(R u28 Z562 28),(R (R Z4836 u32 32) u96 96),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R Z1815 u100 100),Z5784,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2472,Z7821,Z2472,Z2472⟩,Z3454⟩,⟨⟨(R u7 Z725 7),(R (R Z5255 u86 86) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1966,Z6773,Z1966,Z1966⟩,Z2663,Z3666⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3881,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u57 Z1239 57),(R (R Z5441 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2185 u122 122),Z7101,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R Z2899 u64 64)⟩,⟨⟨(R u65 Z428 65),(R (R Z4460 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1579 u23 23) u63 63),(R (R Z5629 u32 32) u96 96),(R (R Z1579 u23 23) u63 63),(R (R Z1579 u23 23) u63 63)⟩,⟨Z2310,Z7599,Z2310,Z2310⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨⟨(R Z596 u92 92),(R (R (R Z4924 u32 32) u86 86) u96 96),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1832,Z5869,Z1832,Z1832⟩,(R Z2505 u128 128),Z3519⟩,⟨⟨(R u1 Z823 1),(R Z5307 u86 86),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1995 7),Z6869,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u84 Z2699 84),Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4112,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z1350 28),Z5492,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2222,Z7165,Z2222,Z2222⟩,(R u57 Z2938 57)⟩,⟨⟨(R (R Z491 u66 66) u90 90),Z4556,(R (R Z491 u66 66) u90 90),(R (R Z491 u66 66) u90 90)⟩,⟨(R u65 Z1701 65),(R Z5660 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2380 126),Z7674,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3326⟩,⟨⟨Z635,Z5034,Z635,Z635⟩,⟨Z1895,Z6327,Z1895,Z1895⟩,(R u114 Z2598 114),Z3570⟩,⟨⟨(R u84 (R u82 Z1000 82) 84),(R (R (R Z5344 u32 32) u90 90) u96 96),(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨Z2033,Z6894,Z2033,Z2033⟩,Z2758,Z3759⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z4302 u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u28 Z1398 28),Z5582,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2243,Z7288,Z2243,Z2243⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R Z541 u79 79),(R Z4790 u90 90),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1766,Z5714,Z1766,Z1766⟩,⟨(R Z2425 u63 63),Z7783,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3388⟩,⟨⟨Z693,(R Z5218 u86 86),Z693,Z693⟩,⟨Z1928,Z6683,Z1928,Z1928⟩,Z2638,Z3620⟩,⟨⟨(R (R Z1072 u81 81) u86 86),(R Z5366 u90 90),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R (R Z2078 u72 72) u100 100),Z6937,(R (R Z2078 u72 72) u100 100),(R (R Z2078 u72 72) u100 100)⟩,(R u126 (R u114 Z2803 114) 126),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1172 71),(R (R Z5418 u32 32) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2136,Z7055,Z2136,Z2136⟩,(R u127 Z2860 127)⟩,⟨⟨(R u7 Z344 7),(R (R Z4434 u32 32) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1499 u125 125),(R (R Z5610 u32 32) u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2269,Z7438,Z2269,Z2269⟩,(R Z3092 u64 64)⟩,⟨⟨Z573,(R Z4842 u100 100),Z573,Z573⟩,⟨Z1820,Z5809,Z1820,Z1820⟩,⟨Z2481,Z7827,Z2481,Z2481⟩,Z3469⟩,⟨⟨Z776,(R Z5264 u86 86),Z776,Z776⟩,⟨Z1973,Z6823,Z1973,Z1973⟩,Z2671,Z3675⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3996,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 Z1277 121),Z5457,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2189,Z7146,Z2189,Z2189⟩,Z2908⟩,⟨⟨Z440,(R (R Z4464 u32 32) u96 96),Z440,Z440⟩,⟨(R (R Z1600 u79 79) u96 96),(R (R Z5635 u32 32) u96 96),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2323,Z7618,Z2323,Z2323⟩,(R u127 Z3257 127)⟩,⟨⟨Z602,Z4964,Z602,Z602⟩,⟨Z1836,Z6029,Z1836,Z1836⟩,(R u57 Z2521 57),Z3527⟩,⟨⟨Z917,(R Z5318 u90 90),Z917,Z917⟩,⟨(R u71 Z2007 71),Z6873,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u114 (R u84 Z2707 84) 114),Z3719⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4212 u86 86),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1381,(R (R Z5513 u32 32) u96 96),Z1381,Z1381⟩,⟨Z2228,Z7182,Z2228,Z2228⟩,(R u57 Z2943 57)⟩,⟨⟨Z500,Z4594,Z500,Z500⟩,⟨Z1712,(R Z5668 u100 100),Z1712,Z1712⟩,⟨(R u126 Z2388 126),Z7683,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3352⟩,⟨⟨(R Z649 u79 79),Z5054,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1900,Z6469,Z1900,Z1900⟩,Z2613,Z3586⟩,⟨⟨(R u84 (R u82 Z1008 82) 84),(R (R (R Z5349 u32 32) u90 90) u96 96),(R u84 (R u82 Z1008 82) 84),(R u84 (R u82 Z1008 82) 84)⟩,⟨Z2042,Z6898,Z2042,Z2042⟩,(R Z2767 u125 125),Z3784⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u23 23),(R (R Z4318 u32 32) u96 96),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1447,(R (R (R Z5589 u32 32) u96 96) u100 100),Z1447,Z1447⟩,⟨Z2247,Z7299,Z2247,Z2247⟩,(R u57 Z3022 57)⟩,⟨⟨Z548,(R (R Z4800 u32 32) u96 96),Z548,Z548⟩,⟨Z1773,Z5734,Z1773,Z1773⟩,⟨Z2429,Z7797,Z2429,Z2429⟩,Z3415⟩,⟨⟨(R Z702 u94 94),(R Z5233 u86 86),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1945 u46 46),Z6716,(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z2647,Z3642⟩,⟨⟨Z1079,(R Z5375 u90 90),Z1079,Z1079⟩,⟨(R (R Z2082 u72 72) u100 100),Z6965,(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,(R u126 (R u114 Z2815 114) 126),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1182,(R (R Z5432 u32 32) u96 96),Z1182,Z1182⟩,⟨(R Z2161 u46 46),Z7061,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u127 Z2868 127)⟩,⟨⟨(R u1 Z398 1),(R (R Z4444 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 Z1518 62),(R (R Z5617 u32 32) u96 96),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2278,Z7470,Z2278,Z2278⟩,(R (R Z3121 u92 92) u122 122)⟩,⟨⟨Z579,Z4866,Z579,Z579⟩,⟨Z1824,Z5821,Z1824,Z1824⟩,⟨Z2489,Z7835,Z2489,Z2489⟩,Z3473⟩,⟨⟨(R Z783 u32 32),(R Z5274 u86 86),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1977,Z6857,Z1977,Z1977⟩,(R (R Z2689 u20 20) u50 50),Z3690⟩⟩,⟨⟨⟨Z141,(R Z4004 u100 100),Z141,Z141⟩,⟨(R u28 Z1300 28),Z5466,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2198,Z7152,Z2198,Z2198⟩,Z2916⟩,⟨⟨Z461,(R Z4476 u100 100),Z461,Z461⟩,⟨(R u1 Z1672 1),(R (R Z5645 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2334,Z7622,Z2334,Z2334⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨Z615,(R (R Z4982 u32 32) u96 96),Z615,Z615⟩,⟨Z1843,Z6081,Z1843,Z1843⟩,(R u121 Z2544 121),Z3546⟩,⟨⟨(R (R Z942 u20 20) u23 23),(R Z5325 u90 90),(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨(R u71 Z2016 71),Z6884,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2740,Z3737⟩⟩,⟨⟨⟨Z247,(R Z4254 u90 90),Z247,Z247⟩,⟨Z1387,(R (R Z5519 u32 32) u96 96),Z1387,Z1387⟩,⟨Z2235,Z7232,Z2235,Z2235⟩,(R u121 Z2956 121)⟩,⟨⟨Z517,Z4668,Z517,Z517⟩,⟨Z1734,(R Z5682 u100 100),Z1734,Z1734⟩,⟨(R u126 Z2394 126),Z7718,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3359⟩,⟨⟨Z654,(R (R Z5205 u86 86) u90 90),Z654,Z654⟩,⟨Z1914,Z6579,Z1914,Z1914⟩,Z2622,Z3595⟩,⟨⟨(R (R u84 Z1021 84) u92 92),(R (R Z5354 u90 90) u100 100),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z2053,Z6919,Z2053,Z2053⟩,Z2772,Z3793⟩⟩,⟨⟨⟨(R u71 Z329 71),Z4362,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1464,(R (R (R Z5594 u32 32) u96 96) u100 100),Z1464,Z1464⟩,⟨Z2251,Z7337,Z2251,Z2251⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨Z553,(R (R Z4827 u32 32) u96 96),Z553,Z553⟩,⟨Z1788,Z5748,Z1788,Z1788⟩,⟨(R u127 Z2439 127),Z7803,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3427⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5238 u32 32) u86 86) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1951,Z6733,Z1951,Z1951⟩,Z2655,Z3649⟩,⟨⟨Z1090,(R Z5388 u90 90),Z1090,Z1090⟩,⟨(R u57 Z2091 57),Z7003,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R (R Z2847 u23 23) u63 63),Z3829⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28967 ok28967)
