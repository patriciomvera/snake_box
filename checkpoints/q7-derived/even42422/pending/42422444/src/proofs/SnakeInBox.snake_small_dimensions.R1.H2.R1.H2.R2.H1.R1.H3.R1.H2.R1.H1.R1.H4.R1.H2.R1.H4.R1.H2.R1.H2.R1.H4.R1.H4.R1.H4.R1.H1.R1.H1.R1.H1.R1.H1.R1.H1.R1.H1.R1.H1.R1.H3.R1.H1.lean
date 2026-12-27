import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s36141 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3309887) (lf 8412724216084984234060) (lf 155653)) (node (lf 15235080355) (lf 125353654517814) (lf 5534689831825006821388) (lf 15235080355)) (node (lf 57729259987013) (lf 10469310492) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 128654404042796) (lf 1892455) (lf 1892455))) (node (node (lf 7527046286980976582794) (lf 3178861) (lf 139653278580836) (lf 7527046286980976582794)) (node (lf 59926403964965) (lf 119856096297046) (lf 7969687075554907602964) (lf 59926403964965)) (node (lf 14966972615) (lf 7822338307344378200092) (lf 14966972615) (lf 14966972615)) (node (lf 130857656139946) (lf 1144034160575987764) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 85771907383428) (lf 123154362794008) (lf 87970862596116) (lf 85771907383428)) (node (lf 30239992635415) (lf 1035913683047514136) (lf 7453232287984164061210) (lf 30239992635415)) (node (lf 53332287348761) (lf 136347495333928) (lf 53332287348761) (lf 53332287348761)) (node (lf 17114800375) (lf 1035951066443415606) (lf 17114800375) (lf 17114800375))) (node (node (lf 86322065875085) (lf 136348502523944) (lf 127554355527716) (lf 86322065875085)) (node (lf 175926223028256) (lf 1144019866924613656) (lf 855785096081817648) (lf 175926223028256)) (node (lf 123710025195727) (lf 954857684640104492) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227925) (lf 9371864829330008408128) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335443) (lf 3457353) (lf 119860995244116) (lf 1335443)) (node (lf 125355869642914) (lf 12483354682) (lf 828747003226963980) (lf 125355869642914)) (node (lf 113813212455107) (lf 85765531271196) (lf 113813212455107) (lf 113813212455107)) (node (lf 135805726957799) (lf 918836583665713204) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1433735) (lf 3506553) (lf 738667312957390860) (lf 1433735)) (node (lf 11879686285) (lf 1026940568519524363) (lf 7969759133148945661972) (lf 11879686285)) (node (lf 123159329734800) (lf 1008892084881113116) (lf 123159329734800) (lf 123159329734800)) (node (lf 110621361574202983892762670) (lf 102260353220662) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 86871553228934) (lf 85770967089180) (lf 90170020102166) (lf 86871553228934)) (node (lf 34638576050203) (lf 139646432772120) (lf 999900282681540634) (lf 34638576050203)) (node (lf 136354476007636) (lf 1053944574500093992) (lf 136354476007636) (lf 136354476007636)) (node (lf 136904768684216) (lf 7822284280641524072506) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 4228112407) (lf 1053936880133685292) (lf 108863060230186) (lf 4228112407)) (node (lf 5570601027) (lf 1117004865827602456) (lf 1044943977549987910) (lf 5570601027)) (node (lf 12986944728738600517712) (lf 11543167020) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326235) (lf 9371981922920320254016) (lf 3326235) (lf 3326235)))) (node (node (node (lf 13221798021) (lf 3539285) (lf 1026940568519524438) (lf 13221798021)) (node (lf 1035923583015338118) (lf 116557561364552) (lf 7969741114352389636108) (lf 1035923583015338118)) (node (lf 42336231399437) (lf 864776894657511452) (lf 42336231399437) (lf 42336231399437)) (node (lf 66527500755045) (lf 116553870278708) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11879587985) (lf 3506559) (lf 792723702625468452) (lf 11879587985)) (node (lf 12819226795) (lf 1144037459110920203) (lf 8191048005539336503318) (lf 12819226795)) (node (lf 51132995625029) (lf 125354795368476) (lf 51132995625029) (lf 51132995625029)) (node (lf 974947) (lf 112155286896694) (lf 974947) (lf 974947))) (node (node (lf 50031738724379) (lf 981870486713761803) (lf 96767358402586) (lf 50031738724379)) (node (lf 1532061) (lf 5771788312) (lf 8191327234213792120864) (lf 1532061)) (node (lf 122610245066955) (lf 1008918473160097832) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204310388927) (lf 954865381355978810) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 53328528777241) (lf 116557561364532) (lf 14497022040) (lf 53328528777241)) (node (lf 55530505183301) (lf 139646433148952) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181492323) (lf 1008900880974020652) (lf 7181492323) (lf 7181492323)) (node (lf 3408169) (lf 125351037157448) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1663115) (lf 3408225) (lf 9371972930014716657754) (lf 1663115)) (node (lf 90068884478223274941366282) (lf 116557292945492) (lf 8191264172823892541452) (lf 90068884478223274941366282)) (node (lf 5436465227) (lf 7527136358968959959068) (lf 5436465227) (lf 5436465227)) (node (lf 1925227) (lf 981901273039798324) (lf 1925227) (lf 1925227))) (node (node (lf 10403111059) (lf 9328558104) (lf 84671790792716) (lf 10403111059)) (node (lf 105564995944592) (lf 1144042957541720170) (lf 7674728322658879438870) (lf 105564995944592)) (node (lf 52232775721031) (lf 1026915279751708712) (lf 52232775721031) (lf 52232775721031)) (node (lf 135255098540210) (lf 981901273039798326) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 8043618172539877081226) (lf 3489988619) (lf 111061412429856) (lf 8043618172539877081226)) (node (lf 96114251527134608856825886) (lf 126450682740760) (lf 8781695104366632828964) (lf 96114251527134608856825886)) (node (lf 6241820749) (lf 14630469672) (lf 6241820749) (lf 6241820749)) (node (lf 3514795) (lf 126456320278586) (lf 3514795) (lf 3514795))) (node (node (lf 1008911880453079196) (lf 139646432870411) (lf 118760544075846) (lf 1008911880453079196)) (node (lf 47833655337027) (lf 15704342552) (lf 47833655337027) (lf 47833655337027)) (node (lf 59930430971973) (lf 9371900847131911159852) (lf 59930430971973) (lf 59930430971973)) (node (lf 3424565) (lf 15301640264) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440961) (lf 125358016593996) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 442379) (lf 7010429357724455305228) (lf 1351717)) (node (lf 48933703852101) (lf 774704901438930972) (lf 48933703852101) (lf 48933703852101)) (node (lf 61029808365607) (lf 105557411676212) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 385041) (lf 3482023) (lf 139654620758136) (lf 385041)) (node (lf 59926403915789) (lf 125353654517846) (lf 6272613642368306118676) (lf 59926403915789)) (node (lf 53331750412365) (lf 8486421093999130017820) (lf 53331750412365) (lf 53331750412365)) (node (lf 7315742821) (lf 1144037459110920244) (lf 7315742821) (lf 7315742821))) (node (node (lf 954848892909928580) (lf 126452897726488) (lf 12349243412) (lf 954848892909928580)) (node (lf 11437260579116744491030) (lf 1144000075715018776) (lf 828755800259641370) (lf 11437260579116744491030)) (node (lf 53332287332425) (lf 5771804712) (lf 53332287332425) (lf 53332287332425)) (node (lf 2039929) (lf 1035953265466703926) (lf 2039929) (lf 2039929))) (node (node (lf 10805813397) (lf 94561624227851) (lf 104464745218086) (lf 10805813397)) (node (lf 12953575601) (lf 119852807815192) (lf 1071957878195994672) (lf 12953575601)) (node (lf 140202833862815) (lf 1116987273641361452) (lf 140202833862815) (lf 140202833862815)) (node (lf 3277079) (lf 1026926274868330560) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1089541) (lf 3260747) (lf 123159530176596) (lf 1089541)) (node (lf 125355869642884) (lf 1144016568389681163) (lf 7969687071156861091852) (lf 125355869642884)) (node (lf 129206375243971) (lf 918820090991247388) (lf 129206375243971) (lf 129206375243971)) (node (lf 135805324288167) (lf 1035930175722176564) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1695919) (lf 3375485) (lf 738671711003901972) (lf 1695919)) (node (lf 3288719399) (lf 1117012563684425818) (lf 972878684514615316) (lf 3288719399)) (node (lf 6107619411) (lf 1116978477548617756) (lf 6107619411) (lf 6107619411)) (node (lf 140203773485263) (lf 1035930175722176566) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 48929945346069) (lf 85771235541020) (lf 12349259798) (lf 48929945346069)) (node (lf 11585104751532957843482) (lf 94562832187416) (lf 7969903251635556663322) (lf 11585104751532957843482)) (node (lf 16644833497) (lf 1008911876090232872) (lf 16644833497) (lf 16644833497)) (node (lf 1007675) (lf 105565599039546) (lf 1007675) (lf 1007675))) (node (node (lf 10805829783) (lf 1116987274916986924) (lf 12349472816) (lf 10805829783)) (node (lf 13356277955) (lf 1026937269984591896) (lf 999917876880851032) (lf 13356277955)) (node (lf 123710025179345) (lf 837764094462738476) (lf 123710025179345) (lf 123710025179345)) (node (lf 3490077) (lf 9372062987713613070400) (lf 3490077) (lf 3490077)))) (node (node (node (lf 581639) (lf 3342681) (lf 1035951066443415638) (lf 581639)) (node (lf 57727649128485) (lf 125353386082376) (lf 7969759128750899150860) (lf 57727649128485)) (node (lf 100344827939109294114947140) (lf 981870486713974812) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66527500754985) (lf 125351037042740) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1204243) (lf 94567060045835) (lf 1044925281758674980) (lf 1204243)) (node (lf 16040583343) (lf 15301640203) (lf 7969714098252183502870) (lf 16040583343)) (node (lf 102762974708232082422267924) (lf 128653330300956) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1007699) (lf 128649974579254) (lf 1007699) (lf 1007699))) (node (node (lf 85232590957989897410068490) (lf 1008892087766876188) (lf 108861986488346) (lf 85232590957989897410068490)) (node (lf 105565599924380) (lf 128649974415384) (lf 7969759141945038684196) (lf 105565599924380)) (node (lf 122060489244874) (lf 1144026463994478632) (lf 122060489244874) (lf 122060489244874)) (node (lf 140204243271870) (lf 9371900854828492554298) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 53330676293657) (lf 119852807651339) (lf 108864402407486) (lf 53330676293657)) (node (lf 117111747289283) (lf 1117012562409111576) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789603) (lf 918828887755554860) (lf 15369789603) (lf 15369789603)) (node (lf 3195179) (lf 139646433149000) (lf 3195179) (lf 3195179)))) (node (node (node (lf 42333143932933) (lf 3539297) (lf 139652607492186) (lf 42333143932933)) (node (lf 129205167038635) (lf 981901276328181844) (lf 6051207677487115059220) (lf 129205167038635)) (node (lf 5302214727) (lf 8633941003393546321948) (lf 5302214727) (lf 5302214727)) (node (lf 59930565173291) (lf 1053958868151468084) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 14161240211) (lf 102263909990424) (lf 93467883945996) (lf 14161240211)) (node (lf 3557187603) (lf 17046757502) (lf 6125039693076896153626) (lf 3557187603)) (node (lf 52232641372183) (lf 1116987273641295912) (lf 52232641372183) (lf 52232641372183)) (node (lf 958517) (lf 1117009263874179126) (lf 958517) (lf 958517))) (node (node (lf 51129505521691) (lf 116553870016523) (lf 127554087092256) (lf 51129505521691)) (node (lf 140200686117023) (lf 864793387331960856) (lf 909828290939273254) (lf 140200686117023)) (node (lf 53332690034775) (lf 1117015860944044072) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195149) (lf 136351925076026) (lf 3195149) (lf 3195149))) (node (node (lf 1335331) (lf 9060286518) (lf 114362765934666) (lf 1335331)) (node (lf 56630687899719) (lf 85765396955164) (lf 56630687899719) (lf 56630687899719)) (node (lf 107598678076773038304280612) (lf 1144008871808516140) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3359031) (lf 1117021358502264904) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 9372062994310682837068) (lf 1335429)) (node (lf 55528894308389) (lf 864793387331960843) (lf 8781316788803793485836) (lf 55528894308389)) (node (lf 99135754527527676485877828) (lf 7822194192156302082076) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108203214782563847118798918) (lf 5771804724) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1187975) (lf 3506547) (lf 11141029926) (lf 1187975)) (node (lf 11068532859376786243596) (lf 1106006) (lf 7453205263087864905748) (lf 11068532859376786243596)) (node (lf 12396644407632502292496) (lf 8043735265026314502172) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7315693613) (lf 15435874356) (lf 7315693613) (lf 7315693613))) (node (node (lf 30238650343447) (lf 196619) (lf 111060607123476) (lf 30238650343447)) (node (lf 11437512784544503480342) (lf 4832165912) (lf 7674611231267590848538) (lf 11437512784544503480342)) (node (lf 48933972287513) (lf 442408) (lf 48933972287513) (lf 48933972287513)) (node (lf 1693419988130267224) (lf 1117019159478976566) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1302559) (lf 954857688331354156) (lf 114360350015526) (lf 1302559)) (node (lf 106115691323553) (lf 589848) (lf 972881985465417790) (lf 106115691323553)) (node (lf 1008928926708908190) (lf 94562832269356) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3424537) (lf 8412724209487914467392) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483200005) (lf 3490125) (lf 126458065109076) (lf 2483200005)) (node (lf 30239724199971) (lf 105562176667712) (lf 7010483400919983849484) (lf 30239724199971)) (node (lf 8043708269824413548682) (lf 1008892084880834588) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407143297191) (lf 1144016568389681204) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3288473613) (lf 3473789) (lf 101165137092630) (lf 3288473613)) (node (lf 4228243499) (lf 1026943869671735392) (lf 8560181044298291658772) (lf 4228243499)) (node (lf 102157552558725185994768402) (lf 119857237147676) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1144045712696983758) (lf 918839882200645686) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10330573015638421454868) (lf 85771235688476) (lf 111060741341206) (lf 10330573015638421454868)) (node (lf 12550758555) (lf 1026915279751708696) (lf 828755800662294560) (lf 12550758555)) (node (lf 52232909905995) (lf 112155286896680) (lf 52232909905995) (lf 52232909905995)) (node (lf 893021) (lf 981886979388538938) (lf 893021) (lf 893021))) (node (node (lf 12819095707) (lf 9328574516) (lf 111062486171696) (lf 12819095707)) (node (lf 13624729795) (lf 1117009263874179096) (lf 7969885257028256448574) (lf 13624729795)) (node (lf 123709958062288) (lf 864785691287486508) (lf 123709958062288) (lf 123709958062288)) (node (lf 3244321) (lf 13690830920) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1138699) (lf 3490139) (lf 1144039658134208598) (lf 1138699)) (node (lf 1333122667527872548) (lf 954875280517398604) (lf 855785093665898508) (lf 1333122667527872548)) (node (lf 112713566560397) (lf 10469425180) (lf 112713566560397) (lf 112713566560397)) (node (lf 57731139051561) (lf 139646433034292) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1812127763) (lf 119856096296967) (lf 114361558327376) (lf 1812127763)) (node (lf 91880723694654925561987088) (lf 15435874315) (lf 891813891356016662) (lf 91880723694654925561987088)) (node (lf 119311307530389) (lf 94561490010152) (lf 119311307530389) (lf 119311307530389)) (node (lf 679987) (lf 954875276826345526) (lf 679987) (lf 679987))) (node (node (lf 120407060603027) (lf 1053928084040663068) (lf 127553684439066) (lf 120407060603027)) (node (lf 35738356211743) (lf 102258474139672) (lf 7969786163542802956324) (lf 35738356211743)) (node (lf 999919527894007962) (lf 1035944469373550632) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162371) (lf 8634058113476532584506) (lf 3162371) (lf 3162371))) (node (node (lf 87046201075363972919787536) (lf 125351036878859) (lf 108864805060676) (lf 87046201075363972919787536)) (node (lf 117111747289221) (lf 1053965465221333016) (lf 117111747289221) (lf 117111747289221)) (node (lf 15772442819) (lf 8633995055385167888428) (lf 15772442819) (lf 15772442819)) (node (lf 3391789) (lf 1144034160575987784) (lf 3391789) (lf 3391789)))) (node (node (node (lf 81000834017446539126980612) (lf 3457381) (lf 126458870415456) (lf 81000834017446539126980612)) (node (lf 8633859947400709554314) (lf 1053958870366240852) (lf 7231799298206673846292) (lf 8633859947400709554314)) (node (lf 7449862223) (lf 954848888547246108) (lf 7449862223) (lf 7449862223)) (node (lf 109412288176133265261609002) (lf 119852807929908) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 29139004497941) (lf 112159514787864) (lf 107761535320076) (lf 29139004497941)) (node (lf 12550824083) (lf 774704900767711256) (lf 7305631313796454940698) (lf 12550824083)) (node (lf 103367511405016791359471638) (lf 105557411659816) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8121147479) (lf 125351037157430) (lf 8121147479) (lf 8121147479))) (node (node (lf 51129505521685) (lf 123154362794024) (lf 12349374500) (lf 51129505521685)) (node (lf 1144019871287689390) (lf 12482723864) (lf 7969930279830390702118) (lf 1144019871287689390)) (node (lf 69825498701911) (lf 15435874344) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326221) (lf 105558888218688) (lf 3326221) (lf 3326221))) (node (node (lf 3422871587) (lf 9328836662) (lf 130855440597066) (lf 3422871587)) (node (lf 98531217821735768159698950) (lf 85766739132444) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108474425541) (lf 123156845821996) (lf 128108474425541) (lf 128108474425541)) (node (lf 3359035) (lf 8412670172889455689804) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597575) (lf 3260743) (lf 14227783764) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 102260353220619) (lf 7453160222693544607756) (lf 88255274378863047984037892)) (node (lf 58829979623499) (lf 8412490002516081475612) (lf 58829979623499) (lf 58829979623499)) (node (lf 108203214782563297027211302) (lf 442420) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1302667) (lf 3408249) (lf 13556949066) (lf 1302667)) (node (lf 95119232770189) (lf 139646433148939) (lf 7305649324896429572116) (lf 95119232770189)) (node (lf 1008921229322190992) (lf 116558702215196) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 69826438324327) (lf 17046683700) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 84022336846697872777953286) (lf 139647305891864) (lf 127553281785876) (lf 84022336846697872777953286)) (node (lf 2031801) (lf 126450682626072) (lf 7453277323980437848090) (lf 2031801)) (node (lf 66526963769369) (lf 918836583665713192) (lf 66526963769369) (lf 66526963769369)) (node (lf 136904835801273) (lf 17046683702) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 6375612447) (lf 981879282806915083) (lf 130853024677926) (lf 6375612447)) (node (lf 106115288670369) (lf 112155958018072) (lf 909834889216999492) (lf 106115288670369)) (node (lf 1843297) (lf 981879282806997036) (lf 1843297) (lf 1843297)) (node (lf 3195163) (lf 9371954901322555981888) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11074117765) (lf 3391829) (lf 9371999948313946046548) (lf 11074117765)) (node (lf 95668720124038) (lf 12886007872) (lf 828752500785184780) (lf 95668720124038)) (node (lf 8634058124478159274122) (lf 10469408796) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9076843046387410583718) (lf 1026926274868150324) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5436219409) (lf 3383707) (lf 738678308073668640) (lf 5436219409)) (node (lf 11879702695) (lf 15033491552) (lf 5903651740395191353366) (lf 11879702695)) (node (lf 14698569923) (lf 8486511165991677591580) (lf 14698569923) (lf 14698569923)) (node (lf 1144045712428351662) (lf 1026926274868150326) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1269787) (lf 954848892238331932) (lf 127553416003606) (lf 1269787)) (node (lf 102816351084699) (lf 3624304664) (lf 1044936279357980704) (lf 102816351084699)) (node (lf 104576584825608357357961242) (lf 589864) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14093884496544902529118) (lf 1144016568389795898) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14966841503) (lf 105557411659787) (lf 13154844740) (lf 14966841503)) (node (lf 15235375299) (lf 125351037157400) (lf 8781695123058330501190) (lf 15235375299)) (node (lf 123709555343520) (lf 918828887084433452) (lf 123709555343520) (lf 123709555343520)) (node (lf 3162407) (lf 14227767368) (lf 3162407) (lf 3162407)))) (node (node (node (lf 614411) (lf 3277151) (lf 1144050653250650198) (lf 614411)) (node (lf 58827831877675) (lf 1008918475777507404) (lf 972878683977744396) (lf 58827831877675)) (node (lf 114362968260748) (lf 8412553052910864777244) (lf 114362968260748) (lf 114362968260748)) (node (lf 136355080093924) (lf 1026932871938015284) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 10134659219) (lf 9060024344) (lf 1044949471014486096) (lf 10134659219)) (node (lf 105564995961004) (lf 15704580202) (lf 1044936278686892054) (lf 105564995961004)) (node (lf 118761551708308) (lf 918828887084204072) (lf 118761551708308) (lf 118761551708308)) (node (lf 2023603) (lf 13690830902) (lf 2023603) (lf 2023603))) (node (node (lf 6862900449933387776138) (lf 1116978478555529244) (lf 12349341728) (lf 6862900449933387776138)) (node (lf 69823216705591) (lf 5771804696) (lf 972878685588357156) (lf 69823216705591)) (node (lf 6241869853) (lf 123151745466408) (lf 6241869853) (lf 6241869853)) (node (lf 3318163) (lf 9371954898024021098554) (lf 3318163) (lf 3318163))) (node (node (lf 123708011454621) (lf 425995) (lf 122058944790596) (lf 123708011454621)) (node (lf 954875284410613892) (lf 1053967664244621336) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 57731139264581) (lf 8265096202707324796972) (lf 57731139264581) (lf 57731139264581)) (node (lf 3211569) (lf 15033172040) (lf 3211569) (lf 3211569)))) (node (node (node (lf 112711552966797) (lf 3359083) (lf 9372063005305799114848) (lf 112711552966797)) (node (lf 1417261) (lf 14228217940) (lf 6272586620770541846548) (lf 1417261)) (node (lf 16040730831) (lf 1026906483658915868) (lf 16040730831) (lf 16040730831)) (node (lf 131407411962027) (lf 136347495612468) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 46732801122309) (lf 9328836632) (lf 118756651761676) (lf 46732801122309)) (node (lf 1387172460461703188) (lf 918820090991050776) (lf 7453223280784909303834) (lf 1387172460461703188)) (node (lf 66526426882133) (lf 5771788328) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523800631) (lf 1008926169741606966) (lf 8523800631) (lf 8523800631))) (node (node (lf 10478164982626875768844) (lf 126453166161960) (lf 111061680865316) (lf 10478164982626875768844)) (node (lf 1144019321196232862) (lf 1026926274868150296) (lf 7969786166841337839658) (lf 1144019321196232862)) (node (lf 69825364418639) (lf 94561624293420) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260687) (lf 12885491776) (lf 3260687) (lf 3260687))) (node (node (lf 12013838499) (lf 123154362794038) (lf 122060286967896) (lf 12013838499)) (node (lf 126457663250566) (lf 981870486713860124) (lf 126457663250566) (lf 126457663250566)) (node (lf 127558718603428) (lf 125355869110316) (lf 127558718603428) (lf 127558718603428)) (node (lf 3506491) (lf 9371900864724097204300) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 286731) (lf 3350935) (lf 8486511192379956658252) (lf 286731)) (node (lf 12013887651) (lf 126453166161974) (lf 6124985642184786214924) (lf 12013887651)) (node (lf 48933703852103) (lf 1116978477548240924) (lf 48933703852103) (lf 48933703852103)) (node (lf 61029942616135) (lf 136350985551916) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 7527046286980775231620) (lf 3285391) (lf 136354877866086) (lf 7527046286980775231620)) (node (lf 59926403964941) (lf 123154362794070) (lf 8781343814799604269076) (lf 59926403964941)) (node (lf 16040714439) (lf 918820091662532636) (lf 16040714439) (lf 16040714439)) (node (lf 130857655943338) (lf 1026943867054456884) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 954848892909928580) (lf 123151744958475) (lf 90169885884436) (lf 954848892909928580)) (node (lf 34638307581975) (lf 1053928081825431576) (lf 7969741122048971030554) (lf 34638307581975)) (node (lf 66526426882121) (lf 139646432870440) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712130791) (lf 15033172022) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537361557) (lf 94567060111404) (lf 93469628776486) (lf 10537361557)) (node (lf 1441187619047604256) (lf 112155286896664) (lf 891813893100847152) (lf 1441187619047604256)) (node (lf 140202833862875) (lf 94563771777068) (lf 140202833862875) (lf 140202833862875)) (node (lf 3277077) (lf 116561118134336) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597587) (lf 3490121) (lf 9150566961834990714964) (lf 1597587)) (node (lf 1026915284114751620) (lf 12482723851) (lf 7010456379322219577356) (lf 1026915284114751620)) (node (lf 120410416455883) (lf 837755296490618908) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407277777095) (lf 954865381221548084) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1695879) (lf 3539321) (lf 792710508485935116) (lf 1695879)) (node (lf 11611185293) (lf 1053962168901124186) (lf 828759098391920660) (lf 11611185293)) (node (lf 1728595) (lf 1026906483659030556) (lf 1728595) (lf 1728595)) (node (lf 140203773485287) (lf 981886979388424246) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10134634630) (lf 85765396856843) (lf 91269531746326) (lf 10134634630)) (node (lf 32439015923739) (lf 94561490010136) (lf 7453340374375221149722) (lf 32439015923739)) (node (lf 15034163412) (lf 12482723880) (lf 15034163412) (lf 15034163412)) (node (lf 1040507) (lf 8265006138411358617658) (lf 1040507) (lf 1040507))) (node (node (lf 6375596055) (lf 11543830572) (lf 111062083518506) (lf 6375596055)) (node (lf 5033746499) (lf 116554004594712) (lf 1071965575314260038) (lf 5033746499)) (node (lf 12986944728738600517664) (lf 1144008871808253996) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3375389) (lf 128655746220096) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1105927) (lf 3359063) (lf 14630469718) (lf 1105927)) (node (lf 26940786663461) (lf 9060401224) (lf 828755799320117260) (lf 26940786663461)) (node (lf 59928820162629) (lf 918820090991263772) (lf 59928820162629) (lf 59928820162629)) (node (lf 57731273498697) (lf 5771952180) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14027071633) (lf 3539327) (lf 891802894427799588) (lf 14027071633)) (node (lf 16040452267) (lf 1035953267681312868) (lf 6272613643467817746454) (lf 16040452267)) (node (lf 48933972254741) (lf 9371972895929856196636) (lf 48933972254741) (lf 48933972254741)) (node (lf 974931) (lf 5771952182) (lf 974931) (lf 974931))) (node (node (lf 85231410240267290920763402) (lf 981870490002604060) (lf 12349292570) (lf 85231410240267290920763402)) (node (lf 1581229) (lf 119852807651352) (lf 8560262115688654241824) (lf 1581229)) (node (lf 122610245066907) (lf 1026932871938015272) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204310257855) (lf 8412670162993851039802) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 35736342732817) (lf 9060401204) (lf 14899675230) (lf 35736342732817)) (node (lf 55531042054213) (lf 1008926169741606936) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504023779) (lf 1053936877918814252) (lf 15504023779) (lf 15504023779)) (node (lf 3457321) (lf 128649974693960) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1155085) (lf 3440993) (lf 126458467762266) (lf 1155085)) (node (lf 90068884532267569981440010) (lf 116554004594699) (lf 8560199054298754662412) (lf 90068884532267569981440010)) (node (lf 5436465223) (lf 7822284264148849655836) (lf 5436465223) (lf 5436465223)) (node (lf 61030211084363) (lf 1008922871206674484) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 12013723795) (lf 9060139032) (lf 87970325725196) (lf 12013723795)) (node (lf 1466419) (lf 16644104312) (lf 7969876227838769135638) (lf 1466419)) (node (lf 52232775720983) (lf 1035922479140667432) (lf 52232775720983) (lf 52232775720983)) (node (lf 991349) (lf 1026937269984591926) (lf 991349) (lf 991349))) (node (node (lf 1286173) (lf 9060139048) (lf 114359947362336) (lf 1286173)) (node (lf 96114251522628260181950494) (lf 128649974431768) (lf 7453277330577507614758) (lf 96114251522628260181950494)) (node (lf 6241820701) (lf 1144034160575987752) (lf 6241820701) (lf 6241820701)) (node (lf 3547567) (lf 9371981919621785370682) (lf 3547567) (lf 3547567))) (node (node (lf 8265006124671624773776) (lf 102258474139659) (lf 122059079008326) (lf 8265006124671624773776)) (node (lf 56629748359235) (lf 1117021358502264856) (lf 56629748359235) (lf 56629748359235)) (node (lf 57731139018789) (lf 1026915279752052780) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473717) (lf 1117018059967332424) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1106053) (lf 3473729) (lf 126457528238156) (lf 1106053)) (node (lf 55528894275619) (lf 1138742) (lf 7305577262904345001996) (lf 55528894275619)) (node (lf 57729796874309) (lf 6862963500321660567580) (lf 57729796874309) (lf 57729796874309)) (node (lf 56631493189671) (lf 4832280628) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 385035) (lf 3359091) (lf 9933070356) (lf 385035)) (node (lf 11068262641749675245580) (lf 126452897726550) (lf 828750302298767380) (lf 11068262641749675245580)) (node (lf 53331750412361) (lf 112160655638556) (lf 53331750412361) (lf 53331750412361)) (node (lf 7315742797) (lf 15301640244) (lf 7315742797) (lf 7315742797))) (node (node (lf 116558702747780) (lf 126453166161944) (lf 104463537258516) (lf 116558702747780)) (node (lf 11437512784544503578662) (lf 94560953106456) (lf 7010528444612839030810) (lf 11437512784544503578662)) (node (lf 66526963769429) (lf 119852807667752) (lf 66526963769429) (lf 66526963769429)) (node (lf 13872496543863466164312) (lf 15301640246) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10805813389) (lf 837764097751072812) (lf 107763280150566) (lf 10805813389)) (node (lf 12953575585) (lf 123151745351704) (lf 8781623053369664536624) (lf 12953575585)) (node (lf 140202699612367) (lf 1144008871808237612) (lf 140202699612367) (lf 140202699612367)) (node (lf 3293463) (lf 12885606464) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1409392645) (lf 3342667) (lf 9150593983432754987092) (lf 1409392645)) (node (lf 1368103) (lf 105562176553024) (lf 6125039685380314759180) (lf 1368103)) (node (lf 129207314784459) (lf 954848888547082268) (lf 129207314784459) (lf 129207314784459)) (node (lf 128108608413863) (lf 1053944574500094004) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7600842271574581133446) (lf 3391869) (lf 972858891627593748) (lf 7600842271574581133446)) (node (lf 4228259887) (lf 1144034160575987723) (lf 999900282278887444) (lf 4228259887)) (node (lf 5839151171) (lf 8265123215508996046876) (lf 5839151171) (lf 5839151171)) (node (lf 140203773485231) (lf 12482723894) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 48930482233367) (lf 837755296490422283) (lf 104463671476246) (lf 48930482233367)) (node (lf 11585104749883086422042) (lf 954857684640038936) (lf 8191264180520473935898) (lf 11585104749883086422042)) (node (lf 136354476007636) (lf 1026926274868150312) (lf 136354476007636) (lf 136354476007636)) (node (lf 1007725) (lf 9150449853951027707962) (lf 1007725) (lf 1007725))) (node (node (lf 12819112095) (lf 1144008871808172043) (lf 104465416306736) (lf 12819112095)) (node (lf 13624713411) (lf 1035944469373550616) (lf 1044953873154637912) (lf 13624713411)) (node (lf 123710025179297) (lf 8043618180232095678508) (lf 123710025179297) (lf 123710025179297)) (node (lf 3522845) (lf 112155958018120) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1237127) (lf 3359067) (lf 15033172054) (lf 1237127)) (node (lf 10920940892388331929636) (lf 126452897726536) (lf 828759097855049740) (lf 10920940892388331929636)) (node (lf 100344827939109294114897932) (lf 1008892084880850972) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 57731273269289) (lf 126450682888244) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1543675923) (lf 9060139019) (lf 101166479269930) (lf 1543675923)) (node (lf 1450033) (lf 15301959780) (lf 828755799991205910) (lf 1450033)) (node (lf 102762974726246480931749908) (lf 136349911810076) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1007667) (lf 589878) (lf 1007667) (lf 1007667))) (node (node (lf 87421711769747) (lf 1026906486007955484) (lf 111061009776666) (lf 87421711769747)) (node (lf 1564735) (lf 426008) (lf 8560054952304818077732) (lf 1564735)) (node (lf 122060489244826) (lf 116554004594728) (lf 122060489244826) (lf 122060489244826)) (node (lf 140204243140798) (lf 1026922976333447226) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 87045020344130017658339344) (lf 119856096297012) (lf 111063425695806) (lf 87045020344130017658339344)) (node (lf 125907840311491) (lf 1144034160575987736) (lf 125907840311491) (lf 125907840311491)) (node (lf 15772475619) (lf 8043699245025388494892) (lf 15772475619) (lf 15772475619)) (node (lf 3244331) (lf 1008926169741606984) (lf 3244331) (lf 3244331)))) (node (node (node (lf 42334217805837) (lf 3375461) (lf 8486529217773582450784) (lf 42334217805837)) (node (lf 129204361715875) (lf 1008922874092453972) (lf 6272568606372032331796) (lf 129204361715875)) (node (lf 6375989323) (lf 105563585773596) (lf 6375989323) (lf 6375989323)) (node (lf 61030076801099) (lf 14227767348) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 7748434236364146507923) (lf 105557411430411) (lf 96766418878476) (lf 7748434236364146507923)) (node (lf 3959873587) (lf 17046683659) (lf 6272613645666841002010) (lf 3959873587)) (node (lf 65426780905495) (lf 1144008871808172072) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023543) (lf 1144030862041055286) (lf 2023543) (lf 2023543))) (node (node (lf 15944730714125) (lf 9060401192) (lf 91270471270436) (lf 15944730714125)) (node (lf 140200551866543) (lf 102259413696536) (lf 972878685722574886) (lf 140200551866543)) (node (lf 53332690034767) (lf 15301640232) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244301) (lf 139650460008506) (lf 3244301) (lf 3244301))) (node (node (lf 2617548835) (lf 112155286749195) (lf 118760812511306) (lf 2617548835)) (node (lf 56630687883331) (lf 85765531172892) (lf 56630687883331) (lf 56630687883331)) (node (lf 107598678058756990325784612) (lf 8265123224305089069100) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3408183) (lf 16643981384) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 1008922871206690900) (lf 1597573)) (node (lf 29140078338053) (lf 954865381221548043) (lf 5682272791614206427148) (lf 29140078338053)) (node (lf 12101532535098123534404) (lf 774704903586414620) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 108203214782563847118798886) (lf 119852807667764) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1302673) (lf 3539315) (lf 1507451) (lf 1302673)) (node (lf 11879686315) (lf 704523) (lf 7969714097152671875092) (lf 11879686315)) (node (lf 123709085573325) (lf 8412670146501176623132) (lf 123709085573325) (lf 123709085573325)) (node (lf 7315497005) (lf 15704342580) (lf 7315497005) (lf 7315497005))) (node (node (lf 47830836387863) (lf 136348502523928) (lf 114359142055956) (lf 47830836387863)) (node (lf 1573049) (lf 116553870016536) (lf 8191120065332397817882) (lf 1573049)) (node (lf 66526426865689) (lf 136347495350312) (lf 66526426865689) (lf 66526426865689)) (node (lf 136905775456473) (lf 1144040757645852726) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 2214846491) (lf 94567060389932) (lf 118758396592166) (lf 2214846491)) (node (lf 12953526449) (lf 136347495497752) (lf 999903583229689918) (lf 12953526449)) (node (lf 1144037465621479582) (lf 918828887084285996) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3490073) (lf 8486511185782886891584) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630683653) (lf 3342673) (lf 9371981933915436531796) (lf 4630683653)) (node (lf 88858040197222780681601030) (lf 981890277923356683) (lf 7305631306099873546252) (lf 88858040197222780681601030)) (node (lf 8634004080183119200394) (lf 1026906483658752028) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9076870068535266394310) (lf 105557948629044) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5435957261) (lf 3506557) (lf 936831194120192022) (lf 5435957261)) (node (lf 4228243495) (lf 1035951068658057312) (lf 8191327227616722354196) (lf 4228243495)) (node (lf 14698586323) (lf 9150566931048665137180) (lf 14698586323) (lf 14698586323)) (node (lf 1144045712696983726) (lf 954868679756480566) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1261056275853262868) (lf 918820094950866972) (lf 114359276273686) (lf 1261056275853262868)) (node (lf 105015911276715) (lf 11543085080) (lf 828759099197227040) (lf 105015911276715)) (node (lf 52232909840411) (lf 116553870278696) (lf 52232909840411) (lf 52232909840411)) (node (lf 1711434936395595868) (lf 1008908577555415098) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 14966579355) (lf 102263641554996) (lf 118759067680816) (lf 14966579355)) (node (lf 14161600707) (lf 1144030862041055256) (lf 8191246185913173721150) (lf 14161600707)) (node (lf 1013431976446263456) (lf 8412580083304722071596) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3277089) (lf 1008922871206674504) (lf 3277089) (lf 3277089)))) (node (node (node (lf 106507) (lf 3539291) (lf 15435874390) (lf 106507)) (node (lf 1400875) (lf 112159246434380) (lf 882806691430170636) (lf 1400875)) (node (lf 114912724033677) (lf 1144000075715231772) (lf 114912724033677) (lf 114912724033677)) (node (lf 66527500509225) (lf 954875276826345524) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 3422740499) (lf 136348770959367) (lf 118759604838488) (lf 3422740499)) (node (lf 11215841098488869093392) (lf 15436177510) (lf 909828289865531414) (lf 11215841098488869093392)) (node (lf 117112149942421) (lf 94561624227880) (lf 117112149942421) (lf 117112149942421)) (node (lf 111830139851395718072385586) (lf 981896874993221686) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 120409073885339) (lf 10470088732) (lf 90170691190816) (lf 120409073885339)) (node (lf 69823350956087) (lf 105557411676184) (lf 855785095276511268) (lf 69823350956087)) (node (lf 6510321755) (lf 14227767336) (lf 6510321755) (lf 6510321755)) (node (lf 3195139) (lf 119859250413626) (lf 3195139) (lf 3195139))) (node (node (lf 123705863954589) (lf 126452897726516) (lf 111063828348996) (lf 123705863954589)) (node (lf 125907840311429) (lf 15033171992) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772442787) (lf 112161729380396) (lf 15772442787) (lf 15772442787)) (node (lf 3440941) (lf 1026943867054456904) (lf 3440941) (lf 3440941)))) (node (node (node (lf 81000834017453136398098442) (lf 3506533) (lf 128657893703776) (lf 81000834017453136398098442)) (node (lf 8633913991695816810634) (lf 14227767303) (lf 7453160227091591118868) (lf 8633913991695816810634)) (node (lf 14027448523) (lf 85767678918684) (lf 14027448523) (lf 14027448523)) (node (lf 109412288167125515646877738) (lf 123151745466420) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 46731190542357) (lf 116557292929048) (lf 108861046964236) (lf 46731190542357)) (node (lf 102266595197074) (lf 85765396856856) (lf 7453205266386399789082) (lf 102266595197074)) (node (lf 1777753) (lf 4832264232) (lf 1777753) (lf 1777753)) (node (lf 8121147447) (lf 126450683002934) (lf 8121147447) (lf 8121147447))) (node (node (lf 10478164982626875818004) (lf 123151745089547) (lf 104464611000356) (lf 10478164982626875818004)) (node (lf 1144019871287689374) (lf 1116994970222805016) (lf 8560262118987189125158) (lf 1144019871287689374)) (node (lf 52232909938767) (lf 15704342568) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162383) (lf 1008911876090298432) (lf 3162383) (lf 3162383))) (node (node (lf 6644097059) (lf 119855827861558) (lf 118761215164496) (lf 6644097059)) (node (lf 113263053914246) (lf 918820090991149084) (lf 113263053914246) (lf 113263053914246)) (node (lf 128108474425509) (lf 9150593961442522431532) (lf 128108474425509) (lf 128108474425509)) (node (lf 3391803) (lf 8486457149184428113996) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204363) (lf 3293511) (lf 1117009263874195540) (lf 1204363)) (node (lf 125905692565667) (lf 102263910219834) (lf 7674521151578461880332) (lf 125905692565667)) (node (lf 99739700883462732043010058) (lf 8633850931400998748188) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407277777123) (lf 139646432886836) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1433739) (lf 3424633) (lf 13556998218) (lf 1433739)) (node (lf 11611234445) (lf 139647305891926) (lf 7969732111551181389844) (lf 11611234445)) (node (lf 114912791199888) (lf 9150539909450900865052) (lf 114912791199888) (lf 114912791199888)) (node (lf 69826438291535) (lf 102259413696566) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 84023517438318590189256710) (lf 774704906874748956) (lf 130851816718356) (lf 84023517438318590189256710)) (node (lf 16644571321) (lf 128649974317080) (lf 855785094605422618) (lf 16644571321)) (node (lf 66526426767385) (lf 954865381221548072) (lf 66526426767385) (lf 66526426767385)) (node (lf 136905708339416) (lf 1144050653250650166) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 2080595991) (lf 981879286095626284) (lf 96768432144426) (lf 2080595991)) (node (lf 869299194036617376) (lf 1026932871938015256) (lf 936856486981271620) (lf 869299194036617376)) (node (lf 53332690018337) (lf 1008900880973873196) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244315) (lf 125357211287616) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221601413) (lf 3424597) (lf 136353669906516) (lf 13221601413)) (node (lf 1035923583015338118) (lf 12885426187) (lf 7969732107153134878732) (lf 1035923583015338118)) (node (lf 1679437) (lf 1116978477548339228) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266164902) (lf 12885426228) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10805715085) (lf 3408255) (lf 101165808181280) (lf 10805715085)) (node (lf 12819243183) (lf 15033171979) (lf 6272586621870053474326) (lf 12819243183)) (node (lf 14698569875) (lf 8634085118581622439964) (lf 14698569875) (lf 14698569875)) (node (lf 9372022478413690945710) (lf 1035933474257109046) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 32437673631771) (lf 85770967367708) (lf 130851950936086) (lf 32437673631771)) (node (lf 855786745484361882) (lf 102258474123288) (lf 7453340377673756033056) (lf 855786745484361882)) (node (lf 104576584825608357357895706) (lf 136347495497768) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14093884496544902529086) (lf 8412634134196832010298) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1318945) (lf 9060286516) (lf 13289062470) (lf 1318945)) (node (lf 8338874188302428700867) (lf 128649974693912) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859683) (lf 954857684640268332) (lf 1859683) (lf 1859683)) (node (lf 3211559) (lf 1144030862041055304) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1155211) (lf 3318163) (lf 8412724223781565628506) (lf 1155211)) (node (lf 58827831894059) (lf 1026932874555457612) (lf 1071957875780075532) (lf 58827831894059)) (node (lf 112713499443340) (lf 102265050841116) (lf 112713499443340) (lf 112713499443340)) (node (lf 15638249700) (lf 13690830900) (lf 15638249700) (lf 15638249700))) (node (node (lf 10403094675) (lf 94567060045848) (lf 1044953869060997208) (lf 10403094675)) (node (lf 97318457409680) (lf 15704342539) (lf 7305766419586253045782) (lf 97318457409680)) (node (lf 972894631594852500) (lf 954857684640038952) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1859795) (lf 1117004865827602486) (lf 1859795) (lf 1859795))) (node (node (lf 8043492070650799079562) (lf 1116978478823964700) (lf 104464342564896) (lf 8043492070650799079562)) (node (lf 69823216672815) (lf 119852807667736) (lf 1044936279626416164) (lf 69823216672815)) (node (lf 6510321749) (lf 125351037157416) (lf 6510321749) (lf 6510321749)) (node (lf 3326211) (lf 8634103149472806371386) (lf 3326211) (lf 3326211))) (node (node (lf 123708011454609) (lf 1138740) (lf 127556503011396) (lf 123708011454609)) (node (lf 1026932878448541828) (lf 15301640216) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 59930162520133) (lf 8412670155297269645356) (lf 59930162520133) (lf 59930162520133)) (node (lf 3309873) (lf 1117015860944044104) (lf 3309873) (lf 3309873)))) (node (node (node (lf 6346382602072256233604) (lf 3391851) (lf 126459138850916) (lf 6346382602072256233604)) (node (lf 26941055131685) (lf 1144030862041055243) (lf 828747003763834900) (lf 26941055131685)) (node (lf 13893198023) (lf 1053928081825792028) (lf 13893198023) (lf 13893198023)) (node (lf 131407411765419) (lf 139646433148980) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 83418980732527781374738436) (lf 119855827861528) (lf 127552744914956) (lf 83418980732527781374738436)) (node (lf 11363716796102272647188) (lf 954848888546885656) (lf 6272640667264605274138) (lf 11363716796102272647188)) (node (lf 48934106603545) (lf 119852807651368) (lf 48934106603545) (lf 48934106603545)) (node (lf 7986798679) (lf 14630469686) (lf 7986798679) (lf 7986798679))) (node (node (lf 88521223397525) (lf 1105960) (lf 114360215797796) (lf 88521223397525)) (node (lf 1581121) (lf 1035933474257109016) (lf 855785095679164458) (lf 1581121)) (node (lf 105784551419033653416149022) (lf 864785690750517292) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293455) (lf 1116998268757803072) (lf 3293455) (lf 3293455))) (node (node (lf 15235063971) (lf 123151745204235) (lf 127557845188696) (lf 15235063971)) (node (lf 1035941177349128326) (lf 1008892084880736284) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1044961022799544484) (lf 9150611975841031946284) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3522875) (lf 1008918473160179788) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 286739) (lf 3375425) (lf 123158993305676) (lf 286739)) (node (lf 15235113123) (lf 128652189450294) (lf 6272559594774731063308) (lf 15235113123)) (node (lf 57729796874311) (lf 1144000075715117084) (lf 57729796874311) (lf 57729796874311)) (node (lf 61029942616103) (lf 139649520484396) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 139275) (lf 3309935) (lf 139653412798566) (lf 139275)) (node (lf 26941055082509) (lf 123154631229526) (lf 6051252713483388846100) (lf 26941055082509)) (node (lf 16040845519) (lf 8043699236229295472668) (lf 16040845519) (lf 16040845519)) (node (lf 129207784521898) (lf 15033172020) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 116558702747794) (lf 123154631229464) (lf 91269397528596) (lf 116558702747794)) (node (lf 65425170161687) (lf 10469212184) (lf 8560036932408750424090) (lf 65425170161687)) (node (lf 48934106505241) (lf 102258474139688) (lf 48934106505241) (lf 48934106505241)) (node (lf 17114783975) (lf 1117015860944044086) (lf 17114783975) (lf 17114783975))) (node (node (lf 10537361549) (lf 94561490010123) (lf 96768163708966) (lf 10537361549)) (node (lf 175926222913568) (lf 116553870278680) (lf 972878686393663536) (lf 175926222913568)) (node (lf 123710025195679) (lf 1008900880973856812) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211543) (lf 9371900858127027437632) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597603) (lf 3162443) (lf 8412724220483030745172) (lf 1597603)) (node (lf 125355399856260) (lf 12483387450) (lf 7305604284502109274124) (lf 125355399856260)) (node (lf 129206509478091) (lf 864776894657495068) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407277777063) (lf 981886979388424244) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1433759) (lf 3187075) (lf 936825696562053132) (lf 1433759)) (node (lf 792728653582860428) (lf 14630469643) (lf 7453277320681902964756) (lf 792728653582860428)) (node (lf 5839167571) (lf 1035913683047989276) (lf 5839167571) (lf 5839167571)) (node (lf 131407411994831) (lf 1008908577555300406) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10604437638) (lf 85771235524636) (lf 93468555034646) (lf 10604437638)) (node (lf 11585104751532957909034) (lf 837764092583575576) (lf 8191210137324945391642) (lf 11585104751532957909034)) (node (lf 136354476007636) (lf 1116994970222805032) (lf 136354476007636) (lf 136354476007636)) (node (lf 1007723) (lf 8412580091001303466042) (lf 1007723) (lf 1007723))) (node (node (lf 6375858207) (lf 11543085067) (lf 118758665027626) (lf 6375858207)) (node (lf 5570617411) (lf 981901273039798296) (lf 936859785516154954) (lf 5570617411)) (node (lf 12986944728738600452128) (lf 7084387488397454164012) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3391773) (lf 136352327729216) (lf 3391773) (lf 3391773)))) (node (node (node (lf 188423) (lf 3408215) (lf 1117012562409111638) (lf 188423)) (node (lf 57727112241189) (lf 9328836680) (lf 7453250294686092181516) (lf 57727112241189)) (node (lf 44535388872717) (lf 954848888547098652) (lf 44535388872717) (lf 44535388872717)) (node (lf 57731273498665) (lf 119852807815220) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 14027202705) (lf 9059893259) (lf 909817292937314340) (lf 14027202705)) (node (lf 12819226791) (lf 1035953267949748324) (lf 7305631311597431685142) (lf 12819226791)) (node (lf 102762974726248130400632900) (lf 126454307012636) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 974899) (lf 123151745351734) (lf 974899) (lf 974899))) (node (node (lf 85232590831888008332066826) (lf 1008892087498440732) (lf 104463939911706) (lf 85232590831888008332066826)) (node (lf 1581213) (lf 125351036878872) (lf 7969741127546529169444) (lf 1581213)) (node (lf 122610245001371) (lf 13690830888) (lf 122610245001371) (lf 122610245001371)) (node (lf 140203773386943) (lf 8634031091878768312378) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 53330676293661) (lf 5771788299) (lf 15570763880) (lf 53330676293661)) (node (lf 55531042086981) (lf 1026940568519524376) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772459235) (lf 11543314476) (lf 15772459235) (lf 15772459235)) (node (lf 3522857) (lf 704584) (lf 3522857) (lf 3522857)))) (node (node (node (lf 24740957921293) (lf 3490145) (lf 9150639022727563657306) (lf 24740957921293)) (node (lf 129204361732267) (lf 116557561380948) (lf 5682272796012252938260) (lf 129204361732267)) (node (lf 6376005711) (lf 8412580074508629049372) (lf 6376005711) (lf 6376005711)) (node (lf 61030211084331) (lf 1026937269984591924) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 14161207443) (lf 3624075275) (lf 90169349013516) (lf 14161207443)) (node (lf 3691421747) (lf 16643981323) (lf 7969885235038023893014) (lf 3691421747)) (node (lf 48934106488855) (lf 1053936877918584872) (lf 48934106488855) (lf 48934106488855)) (node (lf 958565) (lf 1035944469373550646) (lf 958565) (lf 958565))) (node (node (lf 18143888236565) (lf 105557411561483) (lf 118757993938976) (lf 18143888236565)) (node (lf 140200686117051) (lf 442392) (lf 855785095410728998) (lf 140200686117051)) (node (lf 6241755165) (lf 1026943867054456872) (lf 6241755165) (lf 6241755165)) (node (lf 3383707) (lf 128655343566906) (lf 3383707) (lf 3383707))) (node (node (lf 1008911880453079184) (lf 102263909990454) (lf 127556637229126) (lf 1008911880453079184)) (node (lf 47834058006599) (lf 16643981336) (lf 47834058006599) (lf 47834058006599)) (node (lf 59930162274341) (lf 11543429164) (lf 59930162274341) (lf 59930162274341)) (node (lf 3506485) (lf 15435874376) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1138821) (lf 3506497) (lf 128656551526476) (lf 1138821)) (node (lf 29140078370853) (lf 136348502523958) (lf 7453151215494289850380) (lf 29140078370853)) (node (lf 57730333745221) (lf 774704902646890524) (lf 57730333745221) (lf 57730333745221)) (node (lf 61029808136231) (lf 112155286749236) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81605370723245044590002182) (lf 3391859) (lf 9933119508) (lf 81605370723245044590002182)) (node (lf 11068532859376786292772) (lf 126453166162006) (lf 7010483405318030360596) (lf 11068532859376786292772)) (node (lf 53331750395977) (lf 9150503880653881835548) (lf 53331750395977) (lf 53331750395977)) (node (lf 7315742765) (lf 1117018059967332404) (lf 7315742765) (lf 7315742765))) (node (node (lf 30238247673875) (lf 128652189450264) (lf 107762072190996) (lf 30238247673875)) (node (lf 11437512784544503578646) (lf 3489988632) (lf 7305676349792728727578) (lf 11437512784544503578646)) (node (lf 53332287332377) (lf 125351036895272) (lf 53332287332377) (lf 53332287332377)) (node (lf 1693419988264583272) (lf 1144039658134208566) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10537312397) (lf 837764092583575563) (lf 108862791794726) (lf 10537312397)) (node (lf 106115691389105) (lf 125351037042712) (lf 891817192172601406) (lf 106115691389105)) (node (lf 140202699612319) (lf 837764092583657516) (lf 140202699612319) (lf 140202699612319)) (node (lf 3326231) (lf 8412697187890150195264) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2483134469) (lf 3391821) (lf 125358553464916) (lf 2483134469)) (node (lf 30239724216359) (lf 918839882200645643) (lf 6272613637970259607564) (lf 30239724216359)) (node (lf 129207314800843) (lf 85767678754844) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407143526599) (lf 12482723892) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1187857) (lf 3416479) (lf 720658412006014998) (lf 1187857)) (node (lf 7449485359) (lf 1144034161448697946) (lf 7969876226739257507860) (lf 7449485359)) (node (lf 5839151123) (lf 8412697168098940895260) (lf 5839151123) (lf 5839151123)) (node (lf 140203773452495) (lf 1116994970222805046) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 48930482233365) (lf 837755301926486044) (lf 107762206408726) (lf 48930482233365)) (node (lf 12819325099) (lf 94563771711512) (lf 8560199061995336056858) (lf 12819325099)) (node (lf 1794139) (lf 12885426216) (lf 1794139) (lf 1794139)) (node (lf 1007709) (lf 918836583665827898) (lf 1007709) (lf 1007709))) (node (node (lf 14966595743) (lf 1144008872681259052) (lf 107763951239216) (lf 14966595743)) (node (lf 14161584323) (lf 1053958868151468056) (lf 1044957171689521246) (lf 14161584323)) (node (lf 123710025113761) (lf 102266124582956) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178785) (lf 981896874993221704) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1368199) (lf 3391835) (lf 1117015860944044118) (lf 1368199)) (node (lf 1333122667058085924) (lf 1105992) (lf 7453277316283856453644) (lf 1333122667058085924)) (node (lf 114912724082885) (lf 1026906483658768412) (lf 114912724082885) (lf 114912724082885)) (node (lf 66527500738633) (lf 589876) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1812111379) (lf 112159246352395) (lf 104465953677374) (lf 1812111379)) (node (lf 35737416605737) (lf 1117018060974129252) (lf 855785094336987158) (lf 35737416605737)) (node (lf 102762974726248130400518164) (lf 139648446742556) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 811091) (lf 136347495497782) (lf 811091) (lf 811091))) (node (node (lf 120407194837147) (lf 1026906483658555403) (lf 114359544709146) (lf 120407194837147)) (node (lf 35738356244535) (lf 136347495333912) (lf 828759099465662500) (lf 35738356244535)) (node (lf 122060489179290) (lf 1008922871206674472) (lf 122060489179290) (lf 122060489179290)) (node (lf 140203706269886) (lf 12482953274) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 87046200935750735069642768) (lf 123154362794036) (lf 114361960628286) (lf 87046200935750735069642768)) (node (lf 125908377182403) (lf 1026943867054456856) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007363) (lf 8265060173910305767468) (lf 15504007363) (lf 15504007363)) (node (lf 3260715) (lf 14630469704) (lf 3260715) (lf 3260715)))) (node (node (node (lf 80999653353768227677749252) (lf 3391845) (lf 125359358771296) (lf 80999653353768227677749252)) (node (lf 129205167022243) (lf 1026937272601968724) (lf 828744804740546580) (lf 129205167022243)) (node (lf 6375989319) (lf 9371810766343270563868) (lf 6375989319) (lf 6375989319)) (node (lf 61030076604459) (lf 1117009263874179124) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1220629) (lf 9060286488) (lf 12349177868) (lf 1220629)) (node (lf 3691405331) (lf 1144050654123114616) (lf 828750302701420570) (lf 3691405331)) (node (lf 103367511432038939215151174) (lf 3624304680) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523817079) (lf 119852807929910) (lf 8523817079) (lf 8523817079))) (node (node (lf 51129237069845) (lf 5771689995) (lf 93469494558756) (lf 51129237069845)) (node (lf 140200551866527) (lf 102260353220632) (lf 1044936279760633894) (lf 140200551866527)) (node (lf 69825498701915) (lf 1117018059967332392) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260685) (lf 9372062984415078187066) (lf 3260685) (lf 3260685))) (node (node (lf 2885984291) (lf 116557561364534) (lf 122059347443786) (lf 2885984291)) (node (lf 98530627489893313900199942) (lf 837755296490520604) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076771388835266596) (lf 119858310889516) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3424567) (lf 17046683720) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204359) (lf 3211591) (lf 1026937269984608340) (lf 1204359)) (node (lf 55528894341157) (lf 954865384912748602) (lf 5903633720499123699724) (lf 55528894341157)) (node (lf 12101532535098593321028) (lf 8043555121041219354652) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 108203214755541699262988326) (lf 123151745204276) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1433745) (lf 3252619) (lf 13288513606) (lf 1433745)) (node (lf 97318390292621) (lf 136348502523990) (lf 8781370836397368541204) (lf 97318390292621)) (node (lf 123709085556881) (lf 8486457122796149047324) (lf 123709085556881) (lf 123709085556881)) (node (lf 13429720636300764741676) (lf 1117021358502264884) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 47832447000599) (lf 139647037456408) (lf 118757188632596) (lf 47832447000599)) (node (lf 16644571321) (lf 5771690008) (lf 8781415875692177211418) (lf 16644571321)) (node (lf 66526963769417) (lf 139646432886824) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905775456441) (lf 15704342582) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 2214846487) (lf 94563771711499) (lf 122056931524646) (lf 2214846487)) (node (lf 12953526433) (lf 139646433034264) (lf 1044939579503476798) (lf 12953526433)) (node (lf 1144037465621381278) (lf 954857684640120876) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3522841) (lf 8634085138372831739968) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630814725) (lf 3277139) (lf 128657088397396) (lf 4630814725)) (node (lf 88859811084653856798556166) (lf 1008911878707740736) (lf 7453205258689818394636) (lf 88859811084653856798556166)) (node (lf 8634058124478226456714) (lf 1035913683047710748) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 9076870068535266394278) (lf 954868679756480564) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 3288604689) (lf 3539325) (lf 972859991139221526) (lf 3288604689)) (node (lf 7449468967) (lf 1053965467167572064) (lf 8560262109091584475156) (lf 7449468967)) (node (lf 14295916739) (lf 9371927859933582409756) (lf 14295916739) (lf 14295916739)) (node (lf 1076488969238724782) (lf 105558888153142) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1261056276323049494) (lf 954848891969896476) (lf 118757322850326) (lf 1261056276323049494)) (node (lf 105015911276699) (lf 1116987273641295896) (lf 7453277327278972731424) (lf 105015911276699)) (node (lf 50033349713947) (lf 5771952168) (lf 50033349713947) (lf 50033349713947)) (node (lf 2089087) (lf 1035930175722291258) (lf 2089087) (lf 2089087))) (node (node (lf 12819095703) (lf 102258474123275) (lf 127555160834096) (lf 12819095703)) (node (lf 15235342531) (lf 119852807929880) (lf 8191327250706466537534) (lf 15235342531)) (node (lf 123709958062240) (lf 105564659515436) (lf 123709958062240) (lf 123709958062240)) (node (lf 3178789) (lf 1026937269984591944) (lf 3178789) (lf 3178789)))) (node (node (node (lf 221195) (lf 3211615) (lf 16643981398) (lf 221195)) (node (lf 32438747504683) (lf 112159514869836) (lf 909828289194442764) (lf 32438747504683)) (node (lf 114362968260804) (lf 7084387479601361141788) (lf 114362968260804) (lf 114362968260804)) (node (lf 136904835916005) (lf 981896874993221684) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 5570224147) (lf 85770966892568) (lf 122058139721822) (lf 5570224147)) (node (lf 11215908654132681310224) (lf 1117019160485757030) (lf 972878684648833046) (lf 11215908654132681310224)) (node (lf 119311307415701) (lf 837764092583575592) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023651) (lf 1008918473160097846) (lf 2023651) (lf 2023651))) (node (node (lf 120409073901723) (lf 10469212171) (lf 91270202834976) (lf 120409073901723)) (node (lf 34638576148527) (lf 112155286749208) (lf 882806693040783396) (lf 34638576148527)) (node (lf 6241869909) (lf 1117009263874179112) (lf 6241869909) (lf 6241869909)) (node (lf 3227907) (lf 9371927876426256826426) (lf 3227907) (lf 3227907))) (node (node (lf 123708011454623) (lf 128652189450292) (lf 114362363281476) (lf 123708011454623)) (node (lf 125908377182341) (lf 1117015860944044056) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876069) (lf 954857684774584364) (lf 1876069) (lf 1876069)) (node (lf 3457325) (lf 1035951066443415624) (lf 3457325) (lf 3457325)))) (node (node (node (lf 112710479126669) (lf 3539301) (lf 136354475212896) (lf 112710479126669)) (node (lf 8633913990596238000266) (lf 14228185172) (lf 8559964871516177481748) (lf 8633913990596238000266)) (node (lf 14027448519) (lf 981870486714122268) (lf 14027448519) (lf 14027448519)) (node (lf 109412288176132714901618730) (lf 125351037157428) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 46732801155093) (lf 116557561364504) (lf 111060070252556) (lf 46732801155093)) (node (lf 29140480991253) (lf 85765531074584) (lf 7969714100451206758426) (lf 29140480991253)) (node (lf 53332287348821) (lf 112155286732840) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523800679) (lf 704566) (lf 8523800679) (lf 8523800679))) (node (node (lf 10478164982626875817996) (lf 125351036780555) (lf 107763145932836) (lf 10478164982626875817996)) (node (lf 9371810785588751483038) (lf 1144016568389681176) (lf 828759099868315690) (lf 9371810785588751483038)) (node (lf 69825364451415) (lf 16643981352) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211535) (lf 1026926274868215872) (lf 3211535) (lf 3211535))) (node (node (lf 11208532131) (lf 119852807667723) (lf 122059750096976) (lf 11208532131)) (node (lf 1035941177349128326) (lf 954848888546983964) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 128108474179749) (lf 8486529189186280128556) (lf 128108474179749) (lf 128108474179749)) (node (lf 3440955) (lf 116561923440716) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1335435) (lf 3342663) (lf 1144030862041071700) (lf 1335435)) (node (lf 125905692565637) (lf 981886979388424203) (lf 6125012663782550487052) (lf 125905692565637)) (node (lf 99740291179273090748661770) (lf 94568469331996) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 128108608643271) (lf 864793387331960884) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1695883) (lf 3449251) (lf 720652914045222924) (lf 1695883)) (node (lf 11879686309) (lf 1008926169741606923) (lf 7969741118750436147220) (lf 11879686309)) (node (lf 1008921229322190992) (lf 9371900838335818137628) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 13503516619794991923246) (lf 918836583665713206) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 84023517546408279781031942) (lf 774704900767711243) (lf 84672461881366) (lf 84023517546408279781031942)) (node (lf 16644571321) (lf 327704) (lf 909828290133966874) (lf 16644571321)) (node (lf 103972048137830297584173080) (lf 102260353220648) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 136905708339384) (lf 864793387868880954) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 4228112411) (lf 1008900883591462956) (lf 12349423658) (lf 4228112411)) (node (lf 1597507) (lf 1035940071326973976) (lf 972886383511928902) (lf 1597507)) (node (lf 53332689952801) (lf 1026915279751790636) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277083) (lf 9371972915721065496640) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11074183301) (lf 3473749) (lf 139652204838996) (lf 11074183301)) (node (lf 126455045701766) (lf 1116998270033264704) (lf 8560027917512914272268) (lf 126455045701766)) (node (lf 44535388921925) (lf 1144000075715215388) (lf 44535388921925) (lf 44535388921925)) (node (lf 9076870067985174806694) (lf 1144019866924613684) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11879456909) (lf 3441023) (lf 972865488697360416) (lf 11879456909)) (node (lf 16040468655) (lf 1117015861950873696) (lf 828747003898052630) (lf 16040468655)) (node (lf 981901281160872082) (lf 123155772080156) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1007733) (lf 12885426230) (lf 1007733) (lf 1007733))) (node (node (lf 50029859676187) (lf 85767678558219) (lf 87971265249306) (lf 50029859676187)) (node (lf 1581243) (lf 4832264216) (lf 7674701306558673305632) (lf 1581243)) (node (lf 104576584816600607743361050) (lf 139646433034280) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 14093884496544902398014) (lf 112162668904506) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 35736342749213) (lf 116557292929076) (lf 13557497930) (lf 35736342749213)) (node (lf 1613893) (lf 704536) (lf 1613893) (lf 1613893)) (node (lf 6913040483) (lf 94563771940908) (lf 6913040483) (lf 6913040483)) (node (lf 3227943) (lf 119852807929928) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1269899) (lf 3342687) (lf 123159932829786) (lf 1269899)) (node (lf 58827831861283) (lf 1053954472319729740) (lf 7674728317161321299980) (lf 58827831861283)) (node (lf 114362968211596) (lf 9371783744745506291740) (lf 114362968211596) (lf 114362968211596)) (node (lf 16644907238) (lf 1144026463994478644) (lf 16644907238) (lf 16644907238))) (node (node (lf 12013707411) (lf 94567328481304) (lf 81373255860236) (lf 12013707411)) (node (lf 864788446912544912) (lf 15704612970) (lf 7969849206241004863510) (lf 864788446912544912)) (node (lf 117112082825364) (lf 981879282806915112) (lf 117112082825364) (lf 117112082825364)) (node (lf 1859763) (lf 1144026463994478646) (lf 1859763) (lf 1859763))) (node (node (lf 8043618172539944263818) (lf 1144000076319801372) (lf 107762877497376) (lf 8043618172539944263818)) (node (lf 69823216672799) (lf 123151745204248) (lf 1071957877390688292) (lf 69823216672799)) (node (lf 6510321741) (lf 704552) (lf 6510321741) (lf 6510321741)) (node (lf 3350935) (lf 125356808634426) (lf 3350935) (lf 3350935))) (node (node (lf 864779649745649808) (lf 136348770959412) (lf 111063962566726) (lf 864779649745649808)) (node (lf 1026937276495052932) (lf 1144039658134208536) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 59930162520101) (lf 8634031084182186917932) (lf 59930162520101) (lf 59930162520101)) (node (lf 3375413) (lf 1144037459110920264) (lf 3375413) (lf 3375413)))) (node (node (node (lf 7526974222789667537028) (lf 3441003) (lf 128658162139236) (lf 7526974222789667537028)) (node (lf 26941055131661) (lf 1144030862913814612) (lf 7010456383720266088468) (lf 26941055131661)) (node (lf 14966972619) (lf 10469572636) (lf 14966972619) (lf 14966972619)) (node (lf 129207851638955) (lf 1008926169741606964) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 117108525670547) (lf 119852807421963) (lf 82473304375316) (lf 117108525670547)) (node (lf 1387172460461588500) (lf 85767678558232) (lf 828753601236353050) (lf 1387172460461588500)) (node (lf 53332287348809) (lf 123151745187880) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986798647) (lf 1117012562409111606) (lf 7986798647) (lf 7986798647))) (node (node (lf 88521223397517) (lf 327691) (lf 118758262374436) (lf 88521223397517)) (node (lf 35738356162593) (lf 1053947873035026456) (lf 909828291207708714) (lf 35738356162593)) (node (lf 105785658228184424395685918) (lf 94562832252972) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3326223) (lf 1144019866924679232) (lf 3326223) (lf 3326223))) (node (node (lf 11476983971) (lf 123154631229494) (lf 130856380121176) (lf 11476983971)) (node (lf 44535120453701) (lf 1026906483658653724) (lf 44535120453701) (lf 44535120453701)) (node (lf 125909249589412) (lf 9371972904725949218860) (lf 125909249589412) (lf 125909249589412)) (node (lf 3211583) (lf 8412697194487219961932) (lf 3211583) (lf 3211583)))))) (node (node (node (node (node (lf 548883) (lf 3408193) (lf 8634103159368411021388) (lf 548883)) (node (lf 8338730055520019054755) (lf 1105974) (lf 828743704692031500) (lf 8338730055520019054755)) (node (lf 57730333745223) (lf 774704901304713244) (lf 57730333745223) (lf 57730333745223)) (node (lf 57731273252903) (lf 102258474139700) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 253969) (lf 3342703) (lf 136355146301546) (lf 253969)) (node (lf 59926672416805) (lf 125353386082390) (lf 6125039689778361270292) (lf 59926672416805)) (node (lf 1712209) (lf 8412634117704157593628) (lf 1712209) (lf 1712209)) (node (lf 1071985919098699946) (lf 1117015860944044084) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 116558232961156) (lf 125353386082328) (lf 96766955749396) (lf 116558232961156)) (node (lf 65424633159703) (lf 1116978477548142616) (lf 6494019610548032061466) (lf 65424633159703)) (node (lf 66526426882073) (lf 105557411676200) (lf 66526426882073) (lf 66526426882073)) (node (lf 139654621749478) (lf 1144037459110920246) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 88521223348365) (lf 94567328546860) (lf 12349390886) (lf 88521223348365)) (node (lf 12953575609) (lf 5771952152) (lf 1044936280431722544) (lf 12953575609)) (node (lf 140202833862863) (lf 11543150636) (lf 140202833862863) (lf 140202833862863)) (node (lf 3227927) (lf 981890277923536960) (lf 3227927) (lf 3227927)))) (node (node (node (lf 7158066364012550996100) (lf 3195211) (lf 8486511196778003169364) (lf 7158066364012550996100)) (node (lf 1026915284114751620) (lf 1116994971498381370) (lf 7453178237092054122508) (lf 1026915284114751620)) (node (lf 120410282221763) (lf 85766739230748) (lf 120410282221763) (lf 120410282221763)) (node (lf 135805324288199) (lf 1008908577555300404) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1695903) (lf 3219847) (lf 675621316220600340) (lf 1695903)) (node (lf 3288719403) (lf 14630871130) (lf 936849887495585812) (lf 3288719403)) (node (lf 6107603027) (lf 10469687324) (lf 6107603027) (lf 6107603027)) (node (lf 131407411994799) (lf 1026922976333217846) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 18143619768341) (lf 85770967105564) (lf 96767089967126) (lf 18143619768341)) (node (lf 11585104751532957909018) (lf 864785690750451736) (lf 7453376403172240179226) (lf 11585104751532957909018)) (node (lf 16644776148) (lf 1144016568389681192) (lf 16644776148) (lf 16644776148)) (node (lf 1007707) (lf 8486367067296275890234) (lf 1007707) (lf 1007707))) (node (node (lf 10805829787) (lf 11543863340) (lf 127554758180906) (lf 10805829787)) (node (lf 6644359235) (lf 1008922871206674456) (lf 972891881070067792) (lf 6644359235)) (node (lf 12986944727638820388896) (lf 7822257251347178405932) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3440925) (lf 139650862661696) (lf 3440925) (lf 3440925)))) (node (node (node (lf 319495) (lf 3490135) (lf 1026943867054456918) (lf 319495)) (node (lf 57727649128487) (lf 123154362794056) (lf 7674611223571009454092) (lf 57727649128487)) (node (lf 59928820162573) (lf 85767678771228) (lf 59928820162573) (lf 59928820162573)) (node (lf 66527500755017) (lf 123151745351732) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 936845490254913676) (lf 9060024331) (lf 936838890701586468) (lf 936845490254913676)) (node (lf 16040452263) (lf 15301640199) (lf 7453205264187376533526) (lf 16040452263)) (node (lf 102762974726248130400632852) (lf 9371981903129110954012) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1007715) (lf 126450682888246) (lf 1007715) (lf 1007715))) (node (node (lf 85232590957989897477251082) (lf 1008892084880637963) (lf 107762474844186) (lf 85232590957989897477251082)) (node (lf 1417373) (lf 126450682724376) (lf 828755800930730020) (lf 1417373)) (node (lf 120410684874907) (lf 1117004865827602472) (lf 120410684874907) (lf 120410684874907)) (node (lf 140204243271902) (lf 116560715481146) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 35736342700049) (lf 9328836660) (lf 15973417070) (lf 35736342700049)) (node (lf 97926090784102505085681668) (lf 14630469656) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369789635) (lf 1144008871808401452) (lf 15369789635) (lf 15369789635)) (node (lf 3162411) (lf 136347495612488) (lf 3162411) (lf 3162411)))) (node (node (node (lf 24740957888517) (lf 3514795) (lf 136354072559706) (lf 24740957888517)) (node (lf 129204227498147) (lf 981901273039798283) (lf 5903633724897170210836) (lf 129204227498147)) (node (lf 7449747535) (lf 8486367050803601473564) (lf 7449747535) (lf 7449747535)) (node (lf 59930565173323) (lf 1035944469373550644) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 12013756563) (lf 9328574488) (lf 91268860657676) (lf 12013756563)) (node (lf 3959857203) (lf 16644137080) (lf 8191327228716233981974) (lf 3959857203)) (node (lf 47834326425623) (lf 11543085096) (lf 47834326425623) (lf 47834326425623)) (node (lf 958549) (lf 14227767350) (lf 958549) (lf 958549))) (node (node (lf 18143888236557) (lf 9060286504) (lf 122056528871456) (lf 18143888236557)) (node (lf 140200686117039) (lf 139646432886808) (lf 891813892429758502) (lf 140200686117039)) (node (lf 1826911) (lf 15033172008) (lf 1826911) (lf 1826911)) (node (lf 3178765) (lf 9371999934020294885434) (lf 3178765) (lf 3178765))) (node (node (lf 1008911880453062800) (lf 105562176487478) (lf 130855172161606) (lf 1008911880453062800)) (node (lf 56630151028807) (lf 774704900767809564) (lf 56630151028807) (lf 56630151028807)) (node (lf 107598678076773038304280644) (lf 1116987273641639980) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522869) (lf 15704342600) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 136353133035596) (lf 1204357)) (node (lf 55528357437477) (lf 136348770959414) (lf 7969660049559096819724) (lf 55528357437477)) (node (lf 57730333810761) (lf 7527046286976412385308) (lf 57730333810761) (lf 57730333810761)) (node (lf 65427854647335) (lf 116553870131252) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1187979) (lf 3424627) (lf 10738376736) (lf 1187979)) (node (lf 11068532857727317475340) (lf 128652189450326) (lf 7305631310497920057364) (lf 11068532857727317475340)) (node (lf 53331750363153) (lf 9371864809538799108124) (lf 53331750363153) (lf 53331750363153)) (node (lf 7315693645) (lf 1144039658134208564) (lf 7315693645) (lf 7315693645))) (node (node (lf 47830433718291) (lf 1105944) (lf 108861583835156) (lf 47830433718291)) (node (lf 11437512780695877238806) (lf 105557411561496) (lf 7453250302382673575962) (lf 11437512780695877238806)) (node (lf 66526426865737) (lf 126450682740776) (lf 66526426865737) (lf 66526426865737)) (node (lf 1693419988264583256) (lf 15435874358) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 720662262378037388) (lf 954857684640038923) (lf 111061815083046) (lf 720662262378037388)) (node (lf 106115691389089) (lf 128649974579224) (lf 936853188446388286) (lf 106115691389089)) (node (lf 1144037465621479630) (lf 864785690750533676) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3408153) (lf 119859653066816) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630618117) (lf 3457357) (lf 9150611997831264501844) (lf 4630618117)) (node (lf 56628540153895) (lf 954868679756480523) (lf 828750301761896460) (lf 56628540153895)) (node (lf 129207314768067) (lf 981870486713958428) (lf 129207314768067) (lf 129207314768067)) (node (lf 135805726941383) (lf 1116994970222805044) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 2214731789) (lf 3441021) (lf 738672810515529750) (lf 2214731789)) (node (lf 3154468903) (lf 1026943869403299936) (lf 7969885233938512265236) (lf 3154468903)) (node (lf 6107586627) (lf 8486484144393913319452) (lf 6107586627) (lf 6107586627)) (node (lf 140203773452463) (lf 105557948629046) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1261025489527685140) (lf 864776894657298443) (lf 108861718052886) (lf 1261025489527685140)) (node (lf 12819325083) (lf 1008900880973791256) (lf 7969741125347505913888) (lf 12819325083)) (node (lf 52233044189259) (lf 1144019866924613672) (lf 52233044189259) (lf 52233044189259)) (node (lf 958557) (lf 102260353335354) (lf 958557) (lf 958557))) (node (node (lf 10671579287) (lf 3624304651) (lf 108863462883376) (lf 10671579287)) (node (lf 15235326147) (lf 14227767320) (lf 1071984267011932264) (lf 15235326147)) (node (lf 123709622460577) (lf 9371783753541599313964) (lf 123709622460577) (lf 123709622460577)) (node (lf 3211553) (lf 1008918473160097864) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1630343) (lf 3440987) (lf 15301640278) (lf 1630343)) (node (lf 1333122667527872550) (lf 1138760) (lf 7969786150348663422988) (lf 1333122667527872550)) (node (lf 114912724082829) (lf 1035913683047727132) (lf 114912724082829) (lf 114912724082829)) (node (lf 66527500738601) (lf 136347495497780) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5570207763) (lf 9060401163) (lf 108864000188486) (lf 5570207763)) (node (lf 35737416605713) (lf 15436144742) (lf 882806692101259286) (lf 35737416605713)) (node (lf 119311307530437) (lf 9372062967922403770396) (lf 119311307530437) (lf 119311307530437)) (node (lf 811059) (lf 139646433034294) (lf 811059) (lf 811059))) (node (node (lf 102814874558611) (lf 1026906486276390940) (lf 118757591285786) (lf 102814874558611)) (node (lf 69823350956091) (lf 139646432870424) (lf 7305703376888051138596) (lf 69823350956091)) (node (lf 120410617757850) (lf 1026937269984591912) (lf 120410617757850) (lf 120410617757850)) (node (lf 1148553160883421374) (lf 8412697184591615311930) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 87046201075363972919820304) (lf 123154631229492) (lf 118760007204926) (lf 87046201075363972919820304)) (node (lf 125908377247941) (lf 1035951066443415576) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007331) (lf 8412634126500250615852) (lf 15504007331) (lf 15504007331)) (node (lf 3309867) (lf 1117012562409111624) (lf 3309867) (lf 3309867)))) (node (node (node (lf 81000833945388945089052676) (lf 3424613) (lf 9371972933313251541088) (lf 81000833945388945089052676)) (node (lf 6862972516324592599178) (lf 1035944471588290644) (lf 7010438369321756573716) (lf 6862972516324592599178)) (node (lf 7449731143) (lf 918820090991411228) (lf 7449731143) (lf 7449731143)) (node (lf 109412288176133265261609034) (lf 1144030862041055284) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 29139004465171) (lf 112159246352408) (lf 104463000387596) (lf 29139004465171)) (node (lf 12550824099) (lf 85764591550488) (lf 7010483408616565243930) (lf 12550824099)) (node (lf 103367511432038939215151126) (lf 102258474123304) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147495) (lf 123151745466422) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143888187405) (lf 119852807553035) (lf 96768029491236) (lf 18143888187405)) (node (lf 864796144299262110) (lf 1026922976333217816) (lf 1071957877524906022) (lf 864796144299262110)) (node (lf 53332690001999) (lf 1144039658134208552) (lf 53332690001999) (lf 53332690001999)) (node (lf 3293453) (lf 918839882200711232) (lf 3293453) (lf 3293453))) (node (node (lf 2886000675) (lf 9060401206) (lf 127556905664586) (lf 2886000675)) (node (lf 98531217785703672605851654) (lf 864776894657396764) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598678076773038304034852) (lf 8412724198492798189612) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3522871) (lf 8043735291414593568844) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335431) (lf 3227975) (lf 1035944469373567060) (lf 1335431)) (node (lf 55528894275589) (lf 102263641784378) (lf 7231799293808627335180) (lf 55528894275589)) (node (lf 1663051) (lf 8264916049926136627228) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118569510) (lf 125351036895284) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1695889) (lf 3375481) (lf 13288562758) (lf 1695889)) (node (lf 11611234469) (lf 139647037456470) (lf 828752501322055700) (lf 11611234469)) (node (lf 123159329751244) (lf 8634031075386093895708) (lf 123159329751244) (lf 123159329751244)) (node (lf 1957999) (lf 16643981364) (lf 1957999) (lf 1957999))) (node (node (lf 47832447049751) (lf 139646432641035) (lf 122055723565076) (lf 47832447049751)) (node (lf 16644571321) (lf 123151745089560) (lf 828759098794573850) (lf 16644571321)) (node (lf 53332287234073) (lf 864793387331960872) (lf 53332287234073) (lf 53332287234073)) (node (lf 136905775325369) (lf 16643981366) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 4228128799) (lf 94567328825388) (lf 127554489745446) (lf 4228128799)) (node (lf 12953460897) (lf 954875276826345496) (lf 1071961177267748926) (lf 12953460897)) (node (lf 1144036915530023070) (lf 94563771793452) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3162395) (lf 123158187999296) (lf 3162395) (lf 3162395)))) (node (node (node (lf 10000375941) (lf 3375445) (lf 9150639019429028773972) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 1008911876090232843) (lf 7969714092754625363980) (lf 88859811120685952352403462)) (node (lf 8634058123378647646346) (lf 1053928081825628188) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8781695141208057757862) (lf 981890277923356724) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 5436088337) (lf 3359103) (lf 765696606900404250) (lf 5436088337)) (node (lf 11879702699) (lf 1053965467436007520) (lf 8560289130689348747284) (lf 11879702699)) (node (lf 14295916691) (lf 8412724189696705167388) (lf 14295916691) (lf 14295916691)) (node (lf 1144045712696787118) (lf 1008911876090232886) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1261056276323049492) (lf 954848888546885643) (lf 122055857782806) (lf 1261056276323049492)) (node (lf 105015911211163) (lf 1144008871808172056) (lf 855785095008075808) (lf 105015911211163)) (node (lf 104576584825608357357961290) (lf 123151745351720) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 69826438225983) (lf 12482838586) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14966579351) (lf 102263909990452) (lf 12752191550) (lf 14966579351)) (node (lf 14161633475) (lf 123151745466392) (lf 7969930297422576746566) (lf 14161633475)) (node (lf 123709957996704) (lf 9371810775139363586092) (lf 123709957996704) (lf 123709957996704)) (node (lf 3227941) (lf 1035944469373550664) (lf 3227941) (lf 3227941)))) (node (node (node (lf 352267) (lf 3244383) (lf 17046683734) (lf 352267)) (node (lf 32438613270563) (lf 981896878281670732) (lf 936849886958714892) (lf 32438613270563)) (node (lf 936861435992506508) (lf 837755297430192156) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 136355080093924) (lf 1008918473160097844) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 5570256915) (lf 85771235328024) (lf 972891876976427088) (lf 5570256915)) (node (lf 864788446912544912) (lf 1117019160754192486) (lf 999900282413105174) (lf 864788446912544912)) (node (lf 118761551708356) (lf 864785690750451752) (lf 118761551708356) (lf 118761551708356)) (node (lf 2023635) (lf 1026932871938015286) (lf 2023635) (lf 2023635))) (node (node (lf 120409073868947) (lf 10470121500) (lf 96767761055776) (lf 120409073868947)) (node (lf 34638576148511) (lf 116553870131224) (lf 891813892295540772) (lf 34638576148511)) (node (lf 6241869901) (lf 1144030862041055272) (lf 6241869901) (lf 6241869901)) (node (lf 3260675) (lf 123157785346106) (lf 3260675) (lf 3260675))) (node (node (lf 123705863938193) (lf 425991) (lf 118760409858116) (lf 123705863938193)) (node (lf 1026937276964839618) (lf 1144037459110920216) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 59930430972003) (lf 8043735273822407524396) (lf 59930430972003) (lf 59930430972003)) (node (lf 3178801) (lf 1053965465221333064) (lf 3178801) (lf 3178801)))) (node (node (node (lf 112710479093893) (lf 3457383) (lf 139653010145376) (lf 112710479093893)) (node (lf 8633913991695749628042) (lf 14227767307) (lf 6125012668180596998164) (lf 8633913991695749628042)) (node (lf 14966989007) (lf 1008892084880998428) (lf 14966989007) (lf 14966989007)) (node (lf 131407411962059) (lf 704564) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 46732801187861) (lf 9060401176) (lf 114358605185036) (lf 46732801187861)) (node (lf 1387172460461703204) (lf 85766739034136) (lf 828752501724708890) (lf 1387172460461703204)) (node (lf 48934106603593) (lf 116553870114856) (lf 48934106603593) (lf 48934106603593)) (node (lf 8523800663) (lf 136347495612470) (lf 8523800663) (lf 8523800663))) (node (node (lf 10478164980977407000588) (lf 126452897726504) (lf 108862657576996) (lf 10478164980977407000588)) (node (lf 1144019871287591070) (lf 105557948629016) (lf 7453277332776530870314) (lf 1144019871287591070)) (node (lf 69825364451407) (lf 17046683688) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244303) (lf 1053947873035092032) (lf 3244303) (lf 3244303))) (node (node (lf 11476967587) (lf 119856096297014) (lf 127557308317776) (lf 11476967587)) (node (lf 126457193447558) (lf 85767678656540) (lf 126457193447558) (lf 126457193447558)) (node (lf 127558718603460) (lf 8634103141776224976940) (lf 127558718603460) (lf 127558718603460)) (node (lf 3473723) (lf 9150539935839179931724) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1597579) (lf 3408201) (lf 8412697198885266473044) (lf 1597579)) (node (lf 94569074278532) (lf 1026922976333217803) (lf 6272586616372495335436) (lf 94569074278532)) (node (lf 99740291233317385788735498) (lf 9371720694350722990108) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 128108608643239) (lf 102259413696564) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1302663) (lf 3473785) (lf 720652914447876108) (lf 1302663)) (node (lf 97318390243469) (lf 1008926172627337306) (lf 828755799856988180) (lf 97318390243469)) (node (lf 123159329751184) (lf 981870486714236956) (lf 123159329751184) (lf 123159329751184)) (node (lf 13503584176538181550126) (lf 954865381221548086) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 86871553228934) (lf 774704907143184412) (lf 87970996813846) (lf 86871553228934)) (node (lf 1531963) (lf 136347495235608) (lf 936849887898239002) (lf 1531963)) (node (lf 136904298930389) (lf 1026922976333217832) (lf 136904298930389) (lf 136904298930389)) (node (lf 136905708208312) (lf 7527136375461634375738) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 6375596059) (lf 1035922481624170540) (lf 104465013653546) (lf 6375596059)) (node (lf 4765294659) (lf 13690830872) (lf 999907981276201030) (lf 4765294659)) (node (lf 53332287299617) (lf 1035922479140749356) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293467) (lf 126456722931776) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13221666949) (lf 3490133) (lf 1008926169741606998) (lf 13221666949)) (node (lf 126455515504774) (lf 1144019866924613643) (lf 6272640659568023879692) (lf 126455515504774)) (node (lf 44535388921869) (lf 837755296490635292) (lf 44535388921869) (lf 44535388921869)) (node (lf 1908841) (lf 112155286896692) (lf 1908841) (lf 1908841))) (node (node (lf 14026940557) (lf 3473791) (lf 747687706351681572) (lf 14026940557)) (node (lf 11745452199) (lf 1144037459715145824) (lf 7010456384819777716246) (lf 11745452199)) (node (lf 1744981) (lf 9371954881531346681884) (lf 1744981) (lf 1744981)) (node (lf 1007735) (lf 1116998268757737526) (lf 1007735) (lf 1007735))) (node (node (lf 32437539397651) (lf 85771235803164) (lf 91269800181786) (lf 32437539397651)) (node (lf 1532077) (lf 116553870114840) (lf 8781541979780278698016) (lf 1532077)) (node (lf 104576584825607806998102042) (lf 954875276826345512) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 140204310388959) (lf 9371864826031473524794) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 35736342732825) (lf 116553870114827) (lf 13960151120) (lf 35736342732825)) (node (lf 46734412161093) (lf 136347495612440) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181475939) (lf 981879282807144492) (lf 7181475939) (lf 7181475939)) (node (lf 3309863) (lf 123151745466440) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1400971) (lf 3375457) (lf 125358956118106) (lf 1400971)) (node (lf 90067113590792198824411146) (lf 13691314252) (lf 7453376395475658784780) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 864776895194464284) (lf 1695823) (lf 1695823)) (node (lf 16644907236) (lf 116554004594740) (lf 16644907236) (lf 16644907236))) (node (node (lf 14161191059) (lf 9060122648) (lf 82472767504396) (lf 14161191059)) (node (lf 105564995960976) (lf 1117021359777448042) (lf 8191210135125922136086) (lf 105564995960976)) (node (lf 118761551593620) (lf 1008900880973791272) (lf 118761551593620) (lf 118761551593620)) (node (lf 1728691) (lf 116554004594742) (lf 1728691) (lf 1728691))) (node (node (lf 8043618171440365453450) (lf 1144000075715018763) (lf 108862389141536) (lf 8043618171440365453450)) (node (lf 96111964126363120197550110) (lf 125351036895256) (lf 7969885242734605287460) (lf 96111964126363120197550110)) (node (lf 6510321693) (lf 136347495612456) (lf 6510321693) (lf 6510321693)) (node (lf 3449251) (lf 9371972912422530613306) (lf 3449251) (lf 3449251))) (node (node (lf 1008894837821505680) (lf 139647037456436) (lf 114362497499206) (lf 1008894837821505680)) (node (lf 1026937276964839556) (lf 15435874328) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 55531981545509) (lf 116559775957036) (lf 55531981545509) (lf 55531981545509)) (node (lf 3391797) (lf 1053967664244621384) (lf 3391797) (lf 3391797)))) (node (node (node (lf 7527046280383705464964) (lf 3457387) (lf 136354743648356) (lf 7527046280383705464964)) (node (lf 24741897609229) (lf 119855827861590) (lf 7305604288900155785236) (lf 24741897609229)) (node (lf 16040714443) (lf 1116978477548503068) (lf 16040714443) (lf 16040714443)) (node (lf 130857656139978) (lf 14630469684) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 117108525670533) (lf 119856096296984) (lf 84672327663636) (lf 117108525670533)) (node (lf 34638307680279) (lf 1026906483658555416) (lf 7231871359099246788634) (lf 34638307680279)) (node (lf 66526963769431) (lf 426024) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986667575) (lf 1026943867054456886) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805813403) (lf 1138728) (lf 122056797306916) (lf 10805813403)) (node (lf 175926223028272) (lf 12885426200) (lf 1071957877793341482) (lf 175926223028272)) (node (lf 105785658223678075989245982) (lf 918828887084269612) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3195157) (lf 7822338327135587500096) (lf 3195157) (lf 3195157))) (node (node (lf 12013854883) (lf 125351036895243) (lf 127558247841886) (lf 12013854883)) (node (lf 48933166964805) (lf 1035913683047612444) (lf 48933166964805) (lf 48933166964805)) (node (lf 127558718357668) (lf 126455380754476) (lf 127558718357668) (lf 127558718357668)) (node (lf 3277119) (lf 119860458373196) (lf 3277119) (lf 3277119)))))))
set_option maxRecDepth 524288 in
private def p36141 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x221434f552d812e0b7a3bec77d011954ae13c82daaa53135429543058126029416d42ff860a0bfc9f047738ee60232a48d49104695486a90808c911b22b444686d29a0b0d3c6825527807a0402a92c32106bd548e1bd82deaa431de43ffc8830ffd547e05282deaa3b03440cd805706420c0c0a194fb2a371e1c3cd549980120234a4c8752aa33216c3e75517871a0c72a8ac0d92a21544e054849eaa23012c0db8120aa17012c06c950aaa1f012c091550d8096542e0d48120903b200c40e5509871a0b7aa59d4b30119541e0fb821eaa0b1dd4046549b86420234a4d8142aa0720cc1c25501817a0b5aa65c03d299553fe3848318a9fb0364a6454fb81a2046212fc32104bd53e62a984a90ad214e2a7bc56920dd53d605294e8a9e7015c12f54dd8dc65372a78c2cd07093e8e1668fa2a9df0d3c1bf54ed91761fce45687f2a9d7220c3e654e981260b7a734c0c105bd0fce027847507520fca61bc7cf10b61dba14fc0bd053e0b5a419c89b10111d763ae883296932eb45a48e6901e630da5d6cbad01e203d464b4bad975a03dc58154e78e1a53963998899115a22aa3e1c8890f85538e02594e181b2048a387c6e3094e144c2aa870e8ec31d8441f54df8942168aa6ec6ed0e19536e45d884d915a2132a6cc6f30e1a0c2c123837ea9af1e1c3e5489b913a226aa6ac77b0119534e4238867118120e64568838a83b1ba409382f8900b1ba417382f88f8f1f1ca0e82d08fe30dfc40287f08e7b1bdc2b8873ca9a30b9c17b54cf8c824f6aa45c2eb06b20c9aa38c0bb291522de45c88b728e1533623c80aaa99707d410f54c9809606d408f54c784c2531604694990f91530e45287c68f7b22543de54c1836a0496025812485ab0dec16a54bf808a02343ed811ca97b22e43f854bb814e0de23ecc6e905ee51bc38642d38f921f641694769914e1da23ebc7d705a54f86369873327c2222a3b2c6e30eca51c2a5cc7bb296f229c3e454af808e52baa5ac19302ce023403794b38ee622943b3475d811a1d743be47778eee023240bc895102d52c63ac82d2a95f07bc11a54ad830e0772a55c3a309d20fc2a54c06d05a21da43ecc8a70fb1529e03094a588e602aa3c4c78901191e1e44a87868fb71e1c44a87768f131de43c481188eb31d643ed548b80b6061ca4554a38422361aa50c2c50473013411c549f91061e723dcc8a50f7152764538798a9371e64a4cc8a70ee920a63ce88831051525e3d681cca91b0234a4687ac82bb01740ae549581b2047aa49c7af0eff229c3bf422980be08a2a01c06128051efe3ac87be90f722b443d54918f7e02343ac877a84530b04139422184420044114548f85a21f5e04687d7291b22943b9548b806e01eaa44c093290f02541bc5485809a0b140fa8238a907135408354818dda1ceca3fd3d10e1551f602783a907ed4f4e0098025043d1d9645b8765115322a439947ef965a140c594416180ba05821b9c6ed27a50dc61b980a506e11d8e3b187eea8bb51743f8547b83fe0804370470f898e20fc38787618ec22282a3cc55f0382168aa3bc07508b951d637786470e1551ce0a08172a8e31bb4a30544ba8961fc2a37c8990fbf22b43ef475f91361d7c404837ea8db21943b0880d070151aea038026900b1d9440254698df21cf2a33c1c9070151961c0830d28c720143f4c8b90fd15186391873c8fc31f841c0875f1011517e45b945d91721f72a2dc2f928131ccca0487e0a8b31b8c3875457822a0c32a2ac2e5045e0c2a447c88f0da520ee44e883a9097212c45c87a2a8a71c043a447938ec21e4aa28c5052269513e42888670ff1513645c884aa89722e444b54498ebe1fb4186544789da511641b88439172210aa21c7a7288322743f0543f840a0b0c138543d8dfe1404a1dc11509dd50e6160826ea86f0afc1385435879e1152a19c51f0e3550c62158454a85f1684250c89b113a218a24bc497012e1282a16c6f906a60c2aa15c6e709ee12942625429801e008c1ec542783ee0a5c137542581ba04029f4c3b127d1508ea1191f3080a4782a11d41523ee101c8ef542182020084112541f85a61ee4a0ec8a50fad506e04980970b21506624081b70b21505e04b80a703bd5056207840323c9504e02783f2a82320643c4c8830f11503e30e86270dc1503604e80a3004d502e399886f28132274457540783f207ec3705405809e11ec1f9540388fa10e2a00c7010b1d4ffe38c852aa7fb380c19f8f68a7f706a40ee53f981be12f29fbc47703cf06b42c841e183ce024c0f053f58e021c7a9f9c5ad27e311dc24f53ef872e030416e53ed81820e6416f53eb8e021c1432b53e980c211ec218459380c20eac9f443f5809e0ea41fa458f8b26029c2c753e9889a11cc21853e788ea0fca9f2c6f30a321c3a9f1c5370e66212c9f0c8b911514f7e1618272a7bb07f413753db8dc61c342f493d9913221b6456886ca7af1ccc3ea888911614f562a98538a7a71c3439d93d1912e4f3e45c88b6a79b1b8c37885070e1d4f2e074815aa78f4f1c81493c989f2412a9e3c4ff0a1640629e2c6e30ca6145438853c38dc61bcc38753c1896a12dc01353bf8dc61c3c36282f69ae71a346b953bd8e520bac1a68324848307f415f8240a777154c3938569095214da777d3bb1d86145477753bb89fe140c762424b845e092a385c6e30e15) (ReplayFast.packedGroup 6 0x5140e5831f0ad60dec1b891ed0e8a1a0c58d5523a3da47c41bd874506e1548600b821eaa1b0c7c1b7479d82861e7413154f9a80e089aa70c18b03b953461648746a96b04948985439a2c2047ca1c91bc83f7087c0fd8684a96700e405d82a32957062c03d54a98e8a0b241bb5491859202aa169c2a705a5522e2fa83dca90322549b181010be6037c3708715063151a6a26856b0a6d50fe05f845300fd048eaa98122986f01b461b8260a8730e3c18954378e66203c1c043af875e0eb43705427861650963f487dca8470a9c13d81ed05a70b4c13047b78f6e1f2aa10c16b1171501644988650b4122ce1548243016200b414288b2a7ab030c24c48319062224a3fec263296e1ff245cc0cd115515ce0d2857282470a9c09148b58562548a459c053295122c602994b2915f011ca4848ad815e52d2455c2b12a41097e02b825e914f0acca9748a588d652aa3b2c7230ec90dce3918372913b18fca114895807a5082448c1952a81223e394948a911300f410f48878e465202442c72328d119d639286748ce71c9433946718e4a19c2337c7250cdd14fe393853e8a771c9c29d45378e4e14da2f5c6e50bd517b637285ec828701540a14233808e08ca038c05300e1098602b8260828b01540a2414980aa05221f7c04907dd01b6029806c883b016420e43ed80920fb21f8c04907e1051e02a8146846f011c11b4235808e08d208ec0450239046e022811a8233011408c441b80b2106a037c05300dd01ce029807285f71ba417d42f98dd20be217ec6e905f9132637384c8899b1b9c26644cb8dce132a263c6e7098d0bde37482f684c7015c131441f80b2107a386c6e30e191ce63918738864b1ca4192453d8e4e14f229cc7270a71220e39393d486571ca419543298e520ca2193c729064d1c463718710898b1b9c262473b8e461cea2f7c6e50bdd179e37285e68bd31b942f4486f913a223a3f6c89d0fd91e4644e879090cf2274437482d915a2242412c8ad10591f4645687d08f4b22b43d24755912a1d523dbc8950f6d1e0644a87808ee722943b94751914a1d42408c8a51049203e408880e8ff720443fd47e790221f9a3e2c8110f891eae40887aa8f2b20443ca486590ce2192428c86710a1211e4338846907f219c41f483190ce20c2411c86710451ea643387a890ff222443f4877911221da417c889105d2086444882090e32224438475b91721d6a43cc8b910f1200e401888690bb200c42e484990062122409c8031025216e42d88848963220c2584859910621623d9c8830f651d4e45387528e6722d4399489391661cca448c8ab0e65222e4588732910322bc39946d391261b4a41ac8910da51d6e44586d28d2b220434a44b1906a12c2004c75b00111d5e3ab80088eab1d5400447538ea600223a8c75100110d7e190819d05620d7a9b4c19326d14fce37494d0a7cf1c9ca7c473d8e461cf29eec05f287d4f2e02f9436a6ef017ca1c5363807a5092952c05f284d48d602793e6a41b030c9f9443180c210c2041c05b010501fe02d807e88670184219443780c210da11ec04d047908ee026823a847f013411f427780be09da137c05f04dd09c602f827084e7017c13947cf80be4f7213ac05f04e901f602d807c80f7016c03d408180b60202090c04b02411f1e02e93ca82b701740ad415980ba05620afc05d02bd0fde02783f687f3013c1fc479f87625012120c04d048115de16494cc823f047c8e541238f8e098208fc577023e048c98c936326ee493402a819d05660c840f782630f9e216c3cf92352a1a4a92091d2912296463c8d182ab009607bc9068122a92b44440b590f4a66b012ca4a411f8aee538498c936326ee01540ce8321056607bc13187cf10b61e7c08f92a5a66a4da4a7192a4a6d3015406681650285047e02581a9023e003c0649368a9c353848d155498ba2009aa92c7e30fab22243ea54e18aee54948c7914b00965524a709110aa930aac0f780cd2a42551e0b291609c57016c71553698176016ca9081631c574da403d4bad975a38aaa92c577252306a4092523580aa032406c814302d64a92906c0c901b2548491a816702ca483291ad23502d64a42a91c0570642098c3e7885b0ede5484000806caa43015c0ce83212a8e050a3ccc0570f661ebc44188a70f9a1e64a9154fb833a011c18194faa7ef16b49fb45778aee472a9b4c34303b920062d781e08f930154aa445778f92463a2b9c573297e04742bb878b10020d8a2b9c5750ae654841b147c9a6d2452c1598055033a468c19081ef04c61f2445387fd2a4a46f4aa9c37b062555460d685ab03bd0fee02783faaa9f06b42cb554d8e961c0418b554b8186127aaa4c1492a8f1e7413155458e3214a2a75c5ab035a16523ced4eb0f394da618191309003216c40052d3a6d20c0c969482b900620aa3cbc8a50f2d550e23c8458aa83032c0938118aa7f07d41638238aa7b06a405554c58126025c2cb53dfa98a098a3bcc05f27bd02363bc808caa3b011ca8e553b818a54e623b80aaa96752cc0384c55987e0d4c62a478391061e0aa9bc16303b91dd60468775104f229c413443580c210d2a9ac39903b954ce0a088d68fb702343ed811a8873018421c552f833a0154a975531812e02a416d552f81a20c0ca5f552384c600140a1466b8cd64f823bdd52306c11a7e046877b10b6)) (q (ReplayFast.packedGroup 6 0xb722b9c2af03de011c02b8191035606a40d691cb226247b419080d1060615cc3e454d781820abc0f7914b2222535c0b188b9072206ac0f285af0b5a47ac8f68129033e4262a6bd1bd01820e649fd81e1226216bca56c12923d5051e08f80c1231e0abc0f78047028e452c8f494ad0ffa4b4e0c481dc8ffb0e448e583210ffa4b4a0a3c11f231e00048de914b073247a406082af03de011c02b9111295a07740f2816311720aeca609131033604a48f585ab23da11940a354ad832206ac0d691cb295a47b21dac3b507661b82a56c46527bd526e02b82b129354f7e02b82b106424f7a000c0012345525615d950ca6770a84a38479d85760e34a864799875e0f62044c47507f500068a58001015a463c08f94d701121e6487a80af22c246f4a7e933b22611e6604491bd057602b41c6829f22c202dca8691e8853f06aca5640898112525487a80af22c21e64a9740d7868e0b5a044c0ad222255bcaa391bd0112021c04280cd03de1e7418f82bb008e0e34a60829f226245e4018836f014e06e48f680d70f0e1d5408d839d09d2504c8ee40d7811202b43e580d6a9af53ec8c780010112538ca6b54fba31e07bc0008089015a047ca7d88b9a39622e488854fbaa8e058c8de93fb29af07bc8e59131064253eca6b8262aa8f551c8885535894e14da119c7bd046554762cc849e800300048d1550d818a0b7aa34c8892843008408053fb835254d2000d18f023e00049fd914aa8331aa43a353fb855e07bc9fd8093017a030487a916102ce064ca0c9099a26246f4a7e909922220c7c066879ca833064c15d82af03de03443ce831f06de0e348de53fbaad246f299dc38d035654dc3cc4147828e541206bc0d705ad426e2e285f6a13306d415d838d06dd1e660d5839105760abc0f7819b01a21226a86879c828f0b5ca5b80d784f20982000d18f055e07bc02b8047023e035c05e80c1018a452c8e5916121ea4cec8f4832102ce1e643ce82632ad6073400094b70ece5414244806e81af452c8c782af03de015c023811f28324fec99d94212132426c8e59161064222ac45a956b0f32098c00080d705061d9c0e687cd296e01bc2ae949f2a0a22a4a348146a843059c8b053fb83de4fec8e594212a3a4444a859130aa7b0af416b53fb80c60abc0f781632396525419082630f961f343c387ff29f64b4c9fd9130a833463c15781ef00ae011c08f953d2ae64cec8e590f522c20c84a8e805b0f32098c89881cd0f9a52dc0258599293e54140a3845f0a5a15ac8f681b7283202ac8ee82bd08de47c2ab9d53d231e0abc0f7811f239643d419088ab2a3a098c06691310f9a44440d487ff030e4b4c0ee553d823e55dcab9918f055e07bc02b8047239643d4190819d00b6098c3e594b70f0e5414a7d845f2262012ca9e557382c6047cab99577a1ea0a84abb533b833a064c99d557782c601ec8b0803702ca4442ab9c11f2ae655d605281dcaae70e648de5571818a126a969c37b07320d7ca8592d2aadf0aec1c882deaadb06e41b7556b86420ac43cb94c32ad60014131556b864206740a15569871a0aec16f553b857606e4a9d47b783da09843db8218aacf1ae435b85cb0d0915de0da804b0aed559609080232825558e0e6806f2ac31da43d7555f875e0f72aaec48107f5550624083f8aa331714342411f823e46f2a1cc3a902471204a09411fa362048c08f918f287254648a5552385ce0c92a8cd1a32a465504aae9541005207bc05a82a9024e04ac87a911123d609f40b3802f04c2474ca8c84d50ede041c039802308760f62aa9c09501260dbaa91c1ef0552548caae8047055207bcaa9555da1ea44c401594fd2221554e0688055016a43d413e81672aa60982aa0c1ef0552548e87a80b502ce30de13e8c368247048c8d854818bea0f6c7d1c0250449167e38c865e8247048c8d141fb870e0dda091c11f231e011c0f7859f0246090c123917923de00e4a1c948122225504153914b2222059406680b522f200e405f80572aa6098413c807b068a07ec7d154b5a97a22a22cfd18f03de011c08f859f012a024c04b80ad0176048c121824722f2452c8f4916123de00e4a5a911129030634a4054b583260a9c0b280cd0f3a0c7ca5a82a700ae548c13082cd03961eb43b9846308ce11948ee91f123da188c3a286b8aab70ea4a095491804a0f6a2cfd18f03de011c153805700b6047c0918243048e45e48a591e923de00e4a1c8193017252443b994d50f5a54641308279059a01ec0b181cf0b32167caa291ea8247048c8a555598e32149aaabd41f0469525e3b9949685ab130c07d42d3816a0b4a091d439231e047c0918095012602fc8f480b5032607bc02382a700ae555ca6a95190eb2098c18f82d506dd555e232846723da47c43a28b1b86f20cf41bb4123823e463ca1c8b1b031a047c8c79439163607bc01b80b500ae01ec13c8122aaab063403d549188be1194231846723da47748f881b9009e5242a8dc11b2a360512aa9c1930f9a52dca4f87b32a0a05140e6845f0a5a15ac2cc91ed03721642a91c7cd296e1ecca8281cb08ca119ca9154b5824e52d258dcb1b22225506093952fa98244c2a68d4d106dd2c6e0f782a72a5e098413d8b1a8f071e0c3ab4b1b84f245e401c81fb163554be05a8193008e0a9c02b87cd296e527c3d99505222205940669369039a) (q (ReplayFast.packedGroup 6 0x586617c96138fce210295cc4b30a9d484eb09830324ca4ae40b79212ac2f026400d8120ac2b186c370561380b60174974927702de4872a5ac72900be017419590b7296958463468259065619c443f87f6ac1f222c43885e6a4f3016c02f805d243e4bac0b79278955b2ab41ac89f6ac13026c04782dea9fb53f433855ef861a1d8c3864a5b94ba546452d544982822a8a4eac7291059261e4c3868d13a92b7656e868d134d4a3639495eea447016c02e9209a412488a918c6f32c114826904928d02d648c2977d4491179488e91192eeac1b1d8c186527d8fce49f2b05c05b00ba4bb4910816f24f558261868a05a8b21d8e3b188a29403018402f868d0d2228045025607893e1162b02c2e728b51d962b383590ec92806a8c8a00ac071bcc17582f92c03509418655ff8ec2131aafec09b011e0b6aab0d561110157eeace84c4abf31c9c41655f790da20b436385e8a4fb228c3865223a4fa05bc911520982ca059c904523782d648daafac03b00fd57ce36086cd09d957c637487df105a0a2417e55ef8d1a096445494bd064957b610182050dc157ae0fa823aabd3569caf3c34700f91d4602381eb0ea15796068846eabc702c405a90e2abc306c419b8158abbf06ac05555dd835a02aaaedc48307f157660fb826eabaf06ac15d839106dd0c8e394832311190fae068819b008a54143bb94bf0ea61ef41f58236a77f0e0440388090fbe226c9df55d58c8e19047f048b7916e225aae9d3d90e1957462df85ecab9f0104aaf55cd8dc653949e154dba9b614e2188c3130e3d0c2618486c5062148fe15382a9247d572e01e8106ab9318c411d55c7833603440a155c585760dbaae1c86511250b5601982d4ab83017c16080aa8fb7039c0b0446f808a1f6a0f6c1ed04fe53ca1f7c46f0c060fba0d7c1af01c204821d8c47b076156fe0d8833705820dba170c33726ed0b66170809505b156f6a208808ab770d649e193d128c156e674b95b799fe193c74555b58b7a17a2ad9c4a509ea131aad8c4a509ea1cf4263883b1179042e06d8158820b042c0078104ab5f1b6c2fb55ad8966135a952c2c3254956ae28f9596893b02fc24e43b187620feaad4c86710f90f7e17d86cf0bd90f5e1eb801307bd569e05f807eab4b00ec22895a387560f62ad0c71b0daa17e2acfc2e50fce0bdaacec83f1125566e0dd85b4ab3315b42a985a2ab2f12cc26c53258d124c92acac83910da179c36684c4ab2715d429f559189661372ac7c34f0651562e37685c508561524ac5867eab1b0f3c26e558b8d2e159c39c558985ca0d4c18643ad8db617e42fb8041075a0f62ac3c3cf0bf956163fa94411009560e2b3854aab0313e4ab584c6aaff171433f557d88561522abdc7a9112555e643085a0aaef054c2a555738b92009aab7c56d0a7555ae41f956991425162ab0c83b098d55263769458aa8f2264a2c55398b92171c013533b8abe4ceaa9bc4b30a9154be36b8548a5a71554969483390660e020e9c1d703a602aaa95c4a90a7d547e07b8176aa2b13e49ef54fd90fe222aa6bd4bd0f4552b61348680a92b1ccc35f9458a823539438553fb85ce0caa992c05900ae4c929efd4e528b14cee02a8053038a05d2992c5bf0ce54b4e253853ca583016c05d80aaa57f003c10f41cb8396558403651f1807601f221ac43508720eac22e51ed807a089284cd1ed033642628f6d1ed257e068c99251ed834206740d292c0a133067c0ce92de917306b40619538823b011427488a528220472455c5cb0cfd1ffe15e87cd88f21ad23e4c05d0b0e160c055801502b51cde0d780e102b115ce2a187c686c7172c35b436180da55840e6435f83420c0c08c429f81b6069c0bd815884c705640ae80e90a91000600091a2838f0b6c0c3c0a90935051e14e8888823f0d0403d4087801e543a000d14b030e051c8c78001023e0a7c1b191bd010e0abc0f79161038e0d7c89894fd01b2472c19082630f9a1ffc1b087350242029405381b723da1cdcab391f086bf0d7c3ce91ca86c70abc0f78572853f061c0a3829f22c1061e8de914b023e0e640a380ad030e4fec1a382e0830f061c0a38087015a463c08f83992262525406881ef23960d8c45581ad2a6d061e0a38187053f02dc8f44187a2c21f2484c8147231e047c8de8087015a0e6489891e901a202cc87a8187053e55441b147c9a2c2051c8c7811f237a02b41cc951f11710d8e15781ef239647b4190830304c61f243e587cd0f0e1ffc08e857506c522e6056956f117142660a38001023e42648b091e901664cec87a5099a22252b489848b9815a07bc1cc81dd02c622e245ac0c505b51ff61c9950c8ef7174caa444898a5a164222fc4770b29035e06b81dc828f463c15781ef0002047c0a3914b22c215cc8de914b0912031422f95692395117e24480c5055e064c0f7804706424f7c1af826322621f3406c87ff0ffa117c87a81672a5622d222fc2af01b21ff4025845f018a016c05581b723da11c48f895670e6a1dea3fec0a5024112268de91e90ffa472c15d82af032607bc1c694fd22620344ab48093017a43d40b384888ffb064c0f7804727be11948f6835f2a2a44c21afc1ef055e0c8413187cd0ffe034418188ab037e0d7a2b9d16103264444aa38127213222e20a3d18f055e07bc000811f0182051ca6b914b0ffa15cc96954fb8576) (ReplayFast.packedGroup 6 0xd544ab89cb0dc6026c02d805f003a01742ac814105d61ca49849221257a0a0c39987fb064e0c0c11c92fc86ab269c097834512ae0d5453c82590d1a0bac02d801b001a017c2b194b5248605ac081929e86ab269c1aa834512ae1b8c394806100be0d5c5358ab70ac6546455886910e661f9c4f889ce86af269c097834512ae018402d805f00ba0d5c538951911ea29b4528869100d61594910814114d226dc2a6876514f90d5e1a289570e52158c1ab86f30dc62b74416889928b2144c4864357934e04bc1a289570ac623d4030805f00ba1a1436d854f06ad23d6030805f2a32016c00f800d24cd14d634b874c86af0bac394805b00ba14d452e892d06ad14d637986e30136018402d805f003a017434285bb0b9608ec00088f50d2601ac9f092210a6a2a9a47ac8f514a24f842538a56906b20d4492c83f098911862b093de86ab269c1aa846113da24924f8c21527e527b64f286e30e52018402f83451286235c2a993e5113220b4346869112a254644a74925868a24924c3ca712a3229b2492c12f08c21bcc371872900b6017c49c855b0a162494a2c88990fbe20b49f982890502490a494c8992785169634988f488c30d144944355934e1b8c394855f130e0d5450089ed11522794a2689f702824f9c4f84355930e157c4d386e30e5204bcb0b83550d2220b444c8461278613fc5324461ac2e04bc4d389870dc6157c39483550d2220b444c87330ff60bac4f28461064e05049e184ff150111864f2846102822a9a230c9e5154e0d641a589e52c2e04bc4d3898708c2157c371872906aa1a44454944d0b32027404c806100be4f9c54d85910e961b54342446b8d721a1a230c6e30abe1ca41aa86911152513417586f302c6166423089e508d62a8c49693e7151d11ae3948691115221e4175809d013209642df928d296a19c41a581410d2e2ab42c8874c88c31ca434888a900c2017453882590b7e52d43ad81410946153c53443558de6157c371872900c2016c028805f00ba481c449882d10ca22649f2945909fe0d54547951915110d5e035922086ab0bac2af8259251a4c24965924326fa0d5c1aa806502ce5794230846b0b49481e030805b00be1a4c34688f51596546453883cf08b5261e2af89a70dc61ca4097850b130e481c3799459113220b43488acaa4f71a5c39d52078a16157c3718a01105a2264a2c86f113e1261e2af850b24f620fc25f81630e52016c00d800d130e03dc08484c70d86516490395f11131261e030805f2a32142c2af86e30e52282c9e18899130e20b293dc6e30e52228444993c3140149e6945927b02ce481a937c1df03824bb2935c7df1009499e1ee845aa4470be450ac7e7114651624d8c9b124460c8450a522d8bd2484e43887e2a40b0b9407882f894b70b9417c4a1b8dc60d641b94a1580b60174909922293fb50249f949cb93ca2a9a4e3c8990fbe4fca4e0c5bf0bd104be0978318936f018402e85830a9926c602f92791362059c0b59288936349e402d805f240a0594916492da892254247ac06100be1a343488a5a825f0d1409748e9883214da473c4a7098d04be04d801d0472585c09788f5125a23a447380f1136123a64f289b711d223fc0a089c100b6017489f90e1060605bc8a2838f227926de4f280f1136e272c0a089c1022a271a4e0c05d223924b649488d7138224fc08a9451126123d600d800d0202585c02f805d11ea24a449688d7124a0bac17c87dd0fd224fc175961e938327944a1809d0132147c49f8591129204542b4913691eb04bc4f2801b001a040404d801d0472585c4e088f52c4a23a24f2c06100ba4ae247ac9c100360034080961711ea286c08a90fc91eb270400d800d0202023cb0b809900b6017c02e88f5022a27940ef910103822a124f2c9c1025e006c00681012b5658a24e0c12f00360034080961700b6017c02e89e511ce26c447a82e705f21f943c987a9138215642af89f72b5627f24e0c9c1026e07044fe851f22292706279812b2b2e05cc0a089f6825f238409789e511ce24a44d889ed05ce0be43f2883f0ac658844f848f5a4d6499c1c7926e91c328544e088e101ee23d24e0c0f301e2270250ac8d7124a03d449c412f80c2017450a812f0ac6155449688d7124a250c17582f90a9e15343ee84a3127e159c42186ff022a13ec2774a1580360034080961700be017447a8a1513820bac17c87dd0fd22994b0fc6ff022a49ac186412f803600340809617025e235c87e8115127d04be00d800d0202026c00e82392c2e587c47489b705ca0be43f287932c4e06ec1c7812f22160c0c882562780b6017493381151435587e00d800d0202026c00e82392c2e587cb13562b83824a4a933d2652402059c9335629ac2e026c00e82392c4f5894175805f00ba58a417c87dd2c4e49ac08a83031502050493b526ba4d60c84932562980ba272c4e38141022a4992b13c2eb0fd252f419381411502515e37f9456ac4b0bac02e88e111fe0be40a087dd24ca49dca5e8303064d587e00d800d0202026c04c806100ba15342a785670946587c2c183792c4e589448c5627ac3a2a6cb12c3592215587e175801b001a040404c808f03be588cb0f82f90fca20fcad984c70a1a23e2b11c9052c3a2a12b10c4a509f6131ab0fc8e103824402b0ec5630dfe045427d80f309de5114263561b898e)))) (q (q (ReplayFast.packedGroup 6 0x2c00b918d23ca258c325824522ee08945208ace92c7013c0258963225d27a6521871d15622a044ddc40523fd259e4f4804b14d6013489189bb0096002c00b8967045e292c3818a41149208941089120956f23b4026804b0016005c8fc8ab715621c6c90b913523262954903822522fa090c1c991b2a42f243c04f809103ca459455c81c91471485625284c4a40f1954503822f159d480612191b2968b484c17b4a5d809e47f430691e0948f449c094910694872974476c8ed148e2a0c28b8a42948f14042828a4691db240447684fd11ed2ac6051809f1561297652e80a30122127c8f94ae1809e012c8fc913709ca478a56ec4e515212ade051809f0e3e2ac6380859495374704095912894bb028c04f8a5d0b2a2a6a556d1592212012c553c12722512a8e899812722252a7e00a800b020d2a6e4fe91f4951f027c04881e5068a077a542c04b226e459c093911693ef156c4fb4a6194c203d44e143638c720d8c31d4a81809e4e7a53ec353110a0dfc53cc80f118529c612191b493cf27e40e489e694db1f7c17c4a2b948e23b40e48a2a94cb2a0c0e48a3094bb29744fe804b14aa44ca52eca5d0e321c040518091093e2992535c11514852996027804d0016005c53282251482477c8fb91910c0e2b3a483ca41120d24d6050809105bd237e49a88de94d3584c4024a65a3ee45ec0268245232129760518091093e46fa52bc34305b5295646c896392d604544b14a51a2e2090c8d44a41809e0134512c5c30c71282e02791ba9403002c00b822493fb028c048849e93ef12944fb9445287927de07a95b2915f0aa445749f183360674a3249eda8c60e024e7c1eb056a08d226dc0130032007c01293c109b5272e24183fa937b029c04b81e493631a942e58632935b11444d3c3ab086126862a18160933f51ec11c499b808a068ca6a499787721b82047c091011e0eac01f80269323066c0688165024e546a4c3c3d5007a17f24abc8330e2125460c1810a929f076c24a85b6929311fc33b83b90865250e37886f31de924fe21a845890f321e43ee48f391e624fc57f80f5192524fe07880f7175123ce5a28c3301e6399246fc8d511e603dc46f4935927e248407a8934927f03cc07889bc92734a6494d84e524d124c644c886d0bcd212e42581748d9b1c143a345ed8dde1c2a1efc3c307be132436686d10bda484c17c43df907a210443887e707bd24b61e1891f8b7e179a48cc6c30d8a586a486c4b30b5a16bc2a5829f2b2d2416376870a91ff156cad848f98b8a5464952867e91eb10ac22d48f18bf217dc02095a291bb1a4410782cd0521235e1a9838088d700ec041428386860002081c6e913f9019e4bf8653149d0196381871c800328940979617141601941a282830002265c081871f08d6019c4d04103923e018400d800d00ba147c081899111ba129407981152c3a499493985670a6615344cd40678cc2027404d80990e061c044cf86bb06f226b434c8359272d000609783452c2e000449f806712a2096402f88d7022a4b2a033c93f00c2007c006805f2a3211ac4a7871f0a3e24e446b893107ba04541e192ce800304bc2d283452c2e027404c805d00ce14b40a080010e3e1c042358597264223c412c8a8f0aea2b82478c05f00ba4c22000c05d00b64884035801b001a017c28f81032c1616bc2d593210002095452e8a5511e2096408a92ba84ab018402d845880030034030801f00be0174330951911ea00041ee8a5511e2045412a4067825e16941a2961700ce23e412c890508d61c7c28f88f511fd11ae04e809b00c2017c36a87030e0211aa47fd61700b6006c0068103121a2a045348a5711fe01ac079811524012436b0b809b0132018402e89b70a9a0de42d589b0920b018402e8aa3151e27942a6854f14e2159c251961d1219019e1ac890500ce018402e89b70a9a153c54d8a7d0ace128cb0e8918920b279428f93f51559019e1a585a5068a2ab438080670e3e16ac3a548f985d6026c04c805f064a1fd441d937b06f21c044db871f1502147c53488ff11c3158c079962085070a0c57348d186961d222b7c28524850d5e10785ee80cb0d141ab8065025e15bc4f288d1127d15be032893f00ca15ba468c09d01320174540859111c115be097805b003e00344cb8a65148a24b452a806b077e0f64929435780c201742b3854d00ca04bc1a2835715021694030805d00be00042998099011e0174542893f24de23e21abca81132e017c02e8259127e0504984425580b6017412a8a570a664472032c34500c9095e030805d0a99095612a921b087a485a12ac43f08824b8209fc2af0ee5019e00d800d020226c2032c09d01320d5c2c88a0b025e585c047801f00ba504c0ef8957120a045495e8065129215a44a14065833e018402d805100be050409f899b11a22a7c2b781c12586485496392c504aa095c032806707465262482c8ff0ad224124abc05d2642255ca9988fe92af045496b48e182824c822d2c09b003a08e21abca0b00c201744f2854d0a9e159c25189a7125a0274047806100b6007c006805f09320f641ab893914d62944520806b091a491c92e82590782261a1abc92d0b4a1ca4470855b06ad24b604e808f00c2016cb0348e1ac4625221abc6e72b3a0d5a3b2c2f30dc10d5e47095b286ab570c2d142839416585c09789a7068a) (q (ReplayFast.packedGroup 6 0x245602682a9054e460a489d5e3009e0134025804321e6438c87290f521ce437c91f8195048611a4a4748fb8142005c13c826f0c12439413d90e886eb001c00a800b06ea1efe1a081008f5b49f452d437588a6182c0038005021e0284a86801723da18fc1de85ad090e0dd4473826f0f7e18243d648e7802a002c435c34702011efe548898b1306201446d87e30a0a208420a47ad809e012c87c90f321c649cc86f460984fa0a148b64375809e012c8d791b322ae49cc89341cf8142006400a800b002e0f74084834704de54644d180a1013e0dd456c8a2115d228e412c834f233d043e5708a90800b182c003804f000a16a48e191e3095a47fc200860f23b100160038005021e073c1fe86090c1e46e2304c609095b1c6425646098c1e476a256c015001648ca11bc0a101220b6a0e7c007000a043c00a800b237e47dc38c9232821f1014200860f23a90016003804f23be0014205860f23a100160878005009e46ec8f28719009644bc2798ae30de21c2c44b884309da12a447d811513e5043e02791bb23ca1c6454a8005009e46ec8f2871923c601348c6804b225e13cc051809f13de0c1c181870b239222643ef859713860c5c4028365142d034e2aa88e6800b013c8dd91e50e32182c8f185ab22be02dc025912f032a01348c69097212a010c2c187ad021e2a5454b86ed29ba226444b93cf28c21ce4159830308ce52fc3bb800501a603543de888d0c1208da087c4f3009e012c897804d231a46ec30591e30b56457c0ca80b723ca1c642c184ad022a2834027804b225e13cc026918d2376182c8f185ab22be065405b91e50e32160c25686f10e16226444b87df279e210c8fe804f009a46348dd810f05660aa48e49517235d043e027804b225e478c3058583021e5184a0e89de821f013c025912f021e478c3058583000e297c574804f23c61eb405b873908ce073a3d6c04f00b201548ee85452291073e027804b225e06540218773011a1eb4a4f852d009e012c8978195002a002c0808163028a073c8a4834f02a60be44d944ad8086231448988f7122a1bc4a6e8897279e210ca30873909da0acc1818467095a1e22307c4d5153d182e52f8ab889d70d1c4ce43a78d8a0be21d2c8990fbe296a003c00703e7013c88741f18682056a003d11714be001c4f388ed0a524452003c04d220a012c87e91090146010c9379101032a49cc88a85a9222629245328463080a0ff405b8719000e0fa427384eb03e20c040f9805300b2015486e911121fe15144d64301809a4414050809105660aa48859509220d07ce0ca808d29aa1ecc3df830083e344548848719211a0134882908b03d607cc0f8910310d6225c2fa85eb0e162b32180c195046e045418d837b03a107c60f981f10eb5001e846804d220a012c87e908b0086233c54a8301074a0acc1818777297e205c00380d301aa0fc4307860b25110e9688d908b24d10c0630682b50eee205c1f88007074e0e94a5f830706024a26385875b112d49ce09584e511ed49be2d585ad222a100c8895269a2160dcc3a28a96956b1d843854aaf877a16ec2f885cb155e2ad434485e6a4bb127c8894a5f8b32279c52f925ca4cf1f8c3e1824c92ef2b543298976a4cb10048ea525d93ce28ac0518091093e14a48f949098b7e1a242f4490792265164a3a87110dd6242431f864d120d491e2e185f89587191c3268ac294e329c48cb482390462282921c65f0cba170c2fe523394a204028f6c5f523d918ee3ef82fc8c6f18ec36a8636a44b027c04881e4a4370064005948aa42f17d45005207a40e4bc40b59232a40f05bc0b29224a3fb1b4436284ec956f1bb439c4a75885619fa16bc2a105ad28ae4f38a2b14bf145427e8a949457013c48d8a2b23c1246e4f38403080a0ff45718711113220e448d8a750ab650ac548491b9236279c201848d14be0ff451591d7079e197a48dc9e7080a100c24683fd013e02448e291fb1562476ca949119156e243c0938a811236079255bc405080647ec4f3852094bb027c00a815b068205820fdc0a1013e07ea34fc04d2326010c8fe8a5d056a1a7a528c345062d292e44c894b8fbe0bda48dc09f01220054005833d072a0d0c1a2807b02b2246c499c921220243740b390fe92432484871816b227924860b7816521c1246e4ac8921123624cc38883cf1132252c4368a43842a1a442f74a2b93ce14a2505c09f0122079455648cd80a6016446690ed08a246f24f3c09f0122290c55b8a4b13ce1c645158a5103ca282c1fe91b909aa2ab44874a0b8e32282a528ca0b01420244026801900160ff48c391b907ba25ec2fa82df14a12b3e3f088049457027c525809103ca2adc4f3871914564562535c04f237610148e24a65809e4464202910e93cf279c04f8a4b012207940258a651456447a532c9e7121e29ac50349e7813e292c048890f03ca290c5408a65156204544f34ab1809e012c89c8405225d2a060279169080a457a52ac7010e390d5e34883569497259c4874a49809e443c1fe910c92cf259c5488a07022a2adc38c89e9809644a2086c111021a52624b3cab71486012c4b389e912c6101489c8a550096258c202913907fa476c02691970e2e006400580171492290411283dd230213541219119236a049c1cc91689493258c202804d232e2b3c11783e913dd258e38b804f009a) (ReplayFast.packedGroup 6 0x1e6ca5b82b30122002c47690f3296601ec14d917704f246840f5825e91db00ac0b580fa8f37013c025912f0196058c0c580fb005643ca3c0c395009e028404f88ed22920dbc027804b225e032c048800b063e0cfc08f90f3005605acae380fb0f021e6a476c09f002a05fc19781588227013c40c80d7000a012c89791bb121e049c089915f0f7e08de02791df0b56478c232804d231a028404f80910086006400580170e32147c11b83d908760e540ee816303160d041a390f304de014c01580b300de4684473c13f0ecd1efe1ca831c8f5f013c025912f032a032c026918d0142027c3df81cd0f621ebc3c3949d06be47241c3836f063e0cbc9b491488f7f013c0b790f3013e024402780150016058c0b287bf00f523260b795629033035c027804b225e001440c915f1047049c4874819809e012c89785ad0b5e478c27191e0902b17dc209c6db09b9035e02780d72375043638588230825035e02788ed23c214a438c8963121d00160518091000a127c06b804f021a12b68dd91b907fa46fa086c0d7021a08da1bac04f22ba458c1fe915e846f013c0c4c14723a2477c20591e4828f12b48ed83fd23ed043646480052a8900d687b83fd21e1001606b88c9000a013c11b810d028e00d48af8189221d00d601a910d0312457201ac3750b5e00d4304c91522ad00d602583750b5e447c2749101080245a4180846d0552205430488fb2bc600d21bac3fd06ea06248b1477180a60aa4058877c828f043406b88c9009e46ec8dc915907fa16bc8df410d846e166406b8005009e06640869109237646e423683fd073e46fc0a387710c1243b23b8c77101460244021801500a602bc017877d05660abc24d91b7233a10ec037816302ce0fc6af09142828f013c8dd804b225213a423680a30142207442e83f10afa180430687350d72471a086c8c9009e04340a3910e8c13239c304410d9192035c08680048edf012c89683fd226512b6202926486eb2924889410d80960dd408690fd095a44e21bac401221a051e1ba8983153d043627480a1002e043440c89b3223243ec1ba814711ce0d048da826f0edd26ce00580170e32087c1a1831c9033002c00b82a3043d04362748819223246042ff88e71326270c10a8a86806b027c0218015073e264c1a3833f06ea056488190dd21fe07ac01a805307d60434af248fb91f60d041ba9103050a437211bc0d711920014027804d00960054005918d230e448c882918b09d210048cb88e7102a040430482370682264c47d91849307147c52848198e32490a40ac719002e1db418e4071850a01c23aec5af13f912462e185f683e713a447b40d79192002c00c80d707b213540f980050096260a06bc8c9002a002ca4180d68603012c0cc81a3223d035e00281f31192035c18084910eba13a40d18599087611b405180a1009a010c88991051442446422684530b5e181c88890dd220222941d180af102a206440b882710b21ddc20e857d056a198439a86b722351d7600281f3119226cc06b849109d20ef4279863f0e321054410889f0b3f1c4454a4491809643f2180c0d70146024492e40d7800a07cc23689b31192101488c859f079e035c2cc93fe81af2884180804b21fa068c21d80a1013e02440218491016e02e488091070732035a248c75d09212886029805921ba1144888459f83e626cc20291190b3e232250bc17f03b928361c6893493e709649de460f8ec21c420f9c8c90c1e07ca4f7c7e705f9277e2a6853314fd26ce46489b309aa44224d9c00b002a041c88449ada3760ffc8dc49a38de251624c5c70d28de0be2464c005009e012c4c591e1119244d24c5c98b00092676203840d23a1262e027804b131644bc2718a90931713845484983919243f24bdc3950b692546050809114ae543248ac393126923262748a9083db0abc0f6460b8d22085417e810fa42617ba003c2af295d0016002860b000e043c4644913916e5372464c5b9031300540058189020121ae02781cfa376470420191be821f182c002810f009e012c2d681cf237644a48e0927322b1073e0518091039e126a3dfd1490f7b0cfc0ac476fa34e09f44c942d1a3ca0ffc8ed41cf8c16001c002810f14be073c16843e7855207ac14283e68c130244005955487cf22c403883e70ed61ef411a436186de4722168c2d106c245f4026919301421ff430491b286c30b442d680a1009e0d848bb876f0ffa46ba3b7c04d009e4634304c24312f50d8602583ff225a4574095804b225a06548ba80a10122005c1ba8163068e06341a2834105ba09bc87891ad015e1824016836086eb0054005810085a30054005801710d622220e7c007002a002c3df837514be001c3058005021e10ec226845305a2073c22980070c160014087837514be10ec22682d1063a1d66380871a839f027c4a880a3039e165c269854e85a316b419e875905a2005c3b6c34311111d660278393236a46bc20391b286eb114c226843b0c16001c002810f0b5a297c04f804f009a012c00b91ed06ea0cf41688387072625448d591af230a46cc8ab9127236243ac8a084e508d202bc45342d186f60d0c47d95e30142013c0258043002e09bc4648913122a0b448bb912122fa454c8bc8195130611a4a4642d1809a012c01680710eda1dbc3d9875905a2090c8c991552246260e095819503a1))) (q (ReplayFast.packedGroup 6 0x1c41f3876b022208ca037c02b2ab2006400583d907e210ec0598053080a118c050809f0122013402180171502465c2d589bb072a068c0ee8163068e0d04037826f0ece04fc8d343f18a561c645478a8087cb570c2d3435f81ae0d7c52c8a5309d228aa1afc48d15710c1e0ca80b508dd0ace02a805300ae028404f8015002e0acc87090e9066209bc1a381588567015402c80910016047caf4844f2295072e05781ca8543028404f8091002a0e4c16e834705420cfc0ac892112a50a5605087fc846312f437041f382de0594914403380662b7406b41d181da24840c788d48067035c183803307ca23da019c307000a07cc4629165009a464c11680d700660c0c8e781d122ca47cc3bf85b9120107460ca804d2326032c051809100861e748d982a9016a023423787b309d22b8424f80a1013e02442cc81d1039a0dec0b1816506ee1f248a74033918a0654026919301960284048804311221e141188789016e02bc05a91f321f246cc46791d7073e00cc24591a5052a0b6a118c04d23260aa415991b3141a473a0f9c1f3060e238a0f9c0d703e647cc118822d000a032c183846307e201348c980a1013e024418191cf06ee1cd42d894a906be1f248a780550e86066c34f91b28e871ebc116469f81721a7a1afc22d000a032c18381f323e6035c23183f106bd08c611680d703e61ef400280cb060e47cc23183f10146028404f80910086078c0b187430462473c3b9836f063e21ac046846f293e13a457095c703ce054c8a7486b83e647cc43581a3022e28ac541486b845a035c0f991f3000a032c183846307e21dcc118809f0122078c3a187bd037601348c980430f12068c51589e7146a2af448a89cd12e246cc12193be8f7b01348c980a105524fb48d94773817224548d94231809a08c48c9474380a6015487c817d229d0fc6026919300860e641c791b3239e0aa405c83030342232a0f9c30701ae028c04881f3093d0e0e432880c83e716b40f991f8860f035c00280ed013e02440939165060e475c1fe91f3070607942d684df23f213a4530438381da27f426f87bc860f0014116812722ca0e5406b800501da08b40939165060e47cc04f809103ba0d7e0b184630196028404f8043002e062c0bf8347068243e48a7826f0166066c8d2949b06de473a183c09f0122237c8f589fd0b5a47e44bd84e903ba05fc4ef914e845b0014116830713d204a48e04307809644a400280ed045a2ab406b809f01220d7c18384e9238616ac0f289670a510d7e00280ed045a2ab406b91b907fa1d748df4307860e08b400280ed155a035c04f80910eba46fc231835f22e20e0c50581dd0b56470c0d183f1087623340b1804d230e0284021801703160d1c1a090ed04de02cc03788e723390fc62d580a301420064005801707b2133c529818b02fe0d1c1a090ed0a96264c137843f086209fc8d1438387e208b400280ed155a076449d80f113850d7e116800506be43b40298307009a461c27980ed155a06ec06b809f0122010c00c800b08c6101453580b30bea486c1ed843b0e86282c0ee85ab0a3e058c8e18a31152a01bc0d187110ece228c3b9880f05520acc1c1474394d617d400580170686089a1f8c22d000a03b45478aac86bf08b400280ed29662ab2183c22d000a03b4556802b006243b4a59917084630c0c503422d809644a406b81f3045a035c11891bf07fa46e4535840510d613cc8e185ab123627e44f38abd2386012c894804d230e013c1818307236e244c3858abf11321d143a1886d238e18345598aaf0c7908b611891bf01ae118c002804b2252032c02691870142027c048804322b223140ca80b70efe24041f8878706be224408d91b709d2470c116808d0f6607440e6837b02c605941bb87c9228508b60269187045a23621f8c04b225206540269187008600543d88777039a0acc157816302ca46dc1f8919c8463028c0488935093d046601580530196065411b80af0ed61d9c3c387550ee608c408c4935926a035c2d785ad2382470c27088f6926b012c89480d722b249cc47b91c109d216a48e148fb889a126a476c1a309d2046a465c8cb0f11237e00c800b089a164cacb83d8919f024400584532bd1229e04f8091001638aa423c34300f52066142806c8f7b076446f47af873224d23cdc09f012253823bfc5990efd1e0637884ed108e55a216bc77f1289047e04f8091002a002c0c287bd00f5044e005952081af013c00280a1012246ec089811f22be035c3c080af016a43cc8d7839305ad1e062cc804f009644bc09387ae8eff1674515423782de08da245c05703de1d4a11bc0af00dd047e027811f23c2012c89780cb046e122c4fe91de89174894027804b225e0e3c8e481a1009a46341cc91af05520c0c3bf80b9091652fc4538053229205f4879448b89162ae211bc04f023e47842d7804b225e16ac8f181a3046e032c3bf81d906391dfe026804f231a012c897809f012255440ee81df23c60e641c785af034646bc8e491df055202e41818465119e52fa08fc04f009644bc09488f682270014027804b225e032c026918d237603b404f80910032005400580d71032477c08991e10252138c27b840923c647442dc878123920d7c3c2877f0f3623b48a48a5d02b2565c2a2833f023e11641ec48ed809e012c89780cb009a46341af87850efe) (q (ReplayFast.packedGroup 6 0x15c9fd435f842a0a3a180c1d90b6d0b5e0a980a08573513429e42b38caa18d431982c50902556c2fd82a183ea08e214dc0f52c410a5637b8738846f0d943a4422d857208fa10cc021001e08920fdc33b067e4f720f9c0bb295505f60fa823c828f17142fc4143817e020208fc47f058619ec35a4113807a0422074c5550ac6158464240d795f62bdc2878b06819b07cc91b92f4817347dca0a91fa814703a44d040a18966152a04fc1b3021502460598467116101fe2ac947280e31b841d7806f8b9e009a036c6ed28fe1ce2027c1fd2795012e07094c880871744214867e806b00d40218c0704223062021c20d041e30ca01acbe717fa08545f440338d6202a4359402b807601ea00cc4fb0a02141c81540178d1e179a00ac6ef0b7a24c4386400b8b7a1904386889910da223439585e6800b001406b80150016012c02691352246100c1ff8407226644b489c88cf12a2437c89389fd002e44dc27092172242090c4b54017809644d42d6911f242e04b40b7912111aa0a141a388da8017002c00a80d70146024400b83bd093e1dba00bc00b151e012c00a80d7000a028c0508091009a010c00b9123223e00cc896801922661264467843b089a437c898802b02de11a41d182370ece1e5c408841b083a14b43308a5d223a03340c988ad02860abc18f82772249006600a804b009a448c11680d7000a118c558877f016e485c890803103d6245489382a90032437c08f8035223a0d1c0b2894480331dfc002816f050a13ac16b400b803216a42d7804b002a035c002911f226e0c0400582b3009e437a005c46d0096024400588cf2bd2047c896843b089e44741cf9131019a0594299841b10520512027c04b002a006406b85af0b5244dc180846d223e001401580af02de012c02691230086254489382a92a0a1da440c806d224209e408940358066024402580430016047c03f807b223a11440c580cd2262447c1d18193293100ce050804b002e015c0298055224a437c88e829b066209ba00cc015009644cc55880d70ede006490b91208033012c00a9133045a035c5588719000a245489380b9080a118c026912309e6010c01881eb048623644c088c712d60aa41f483e10de222bc11a870b0f76225c450875310861e4c0678135033213ba00ac04f00660014065822d01ae03b4487812700e201bc29384dd0966051c1ba85ab002a0ff48ec84e903f629fc1fe80a3012200640058a530862474c21f8533006a451c0be807c802b16ac051809f003200548fa91d509d229fc0fd8a53086247a42998441229a00d40be815a83f711741ca879a828f028c00c85af0b52459c14a84e922ae29fc52e913d0a664584218844f21c6578c0fd40718a5201be38c8147090e1d741f1840122b9013e10c8033045a013c38c800501ae01bc15080710c7e0ef427984151042227c48342a1845a013c019875d0e3218fc03783bd09e6035c20a8821113e2a3c2d591f509d2167a088c555094e1312038c719019603b40518091009a010c8aa9163119e254487191570056578c0fd852b093210ec1e78071022107ee02691550552014c02185990b522a140d1846d09d21dc4a5f885d060615f48ad873503f5013e0378033045a035c00280ed014602440268219121e0f8c1f3835f009e0a848aa91630c0e2b5456183cf093216a454584e915090a86026875d2322181c4bb404f87ce0d7c04f8091009a006400a800b009e0f6c520870503f60c5c1ca8345067a45548ad807d02b20c0c4908926809f0f9c300835f019603b4027804d07d618e42e583e706be133c076804d008614a4237915522c6233c22685a921c6458454282a108d222940d19157103a1dc2237c0a3013e024400c875d0b560e540ee879b02fe11641f8c54b08710fae30087050a5207ec3df804d22aa458c8ad844d0b5206841819161023a2a121f3c01900160f741f38a410e2e149a1f3c04d07c60f9c30391910eba45521f3ca6f01ea274a1afc7170a3e279c274835f150e0f8c328896a87c747dc3ae916886bf028c048804d079e290424c8a8b23ee181c8c84233907221842d34219904600120e8c73927a25162037c005104601ba09fc02b119101be019822d00de2a3caa28a80822328048a9406f80de035c2028033045a04440e8813f21f5074638c87be827f229c0ec879a8223024400590e30222579c03f4111a1c611445408719090e197ca1a852680df035c2438033000a032c116802b016601bc09f81110a3e07445409161087e0864a1a865e843301348aa80430032002c1ed88ef0bea454c038860883a3147c3df4111951e00640058a810e32074408883da83a3121ca1a8218827f00cc00280d7045a01bc09f81d1079e2a3c54087190433197c54041d1827e0d7a088c5d500a601345479155150217d4088915322ae07ac1548243050a08643da87b90ea20f8c11a413f800a035c116803300de147c09f87bf150104fe019800501ae08b4037851f0f7e00cc00280d7045a01bc28f80190146002c09f83db086217d48a980d7009a45540f580b3000a00ac0318053080a118c243822d01da16dc08885670a8a160c8ab8921031e44f4154895912ba22cc1f58353122504fe026915500de147c059802b00c6121c021843b079e16dc08891571402454c03881d10a8a2972088c393063901c60f582a90486) (ReplayFast.packedGroup 6 0x13fc5a05295a52a33fa94cccff0ca6393294ac6491d211ac637186b0949b2934283851b1f7d29365c58503176d00160028a4ca5070bbc1788026a4e717241034eb5a8b21bcc3788eb4a4df1ba4a2d526989fe14645de50658e4e1c948325265914652524b8c97108b5497622d9243817e127a91fc0a90b2103ee07d9493039948de1b2874aa46714a426b5229879e48961d58432a4370bbc2e486e09c033804345868d1ba5485e2468fcc8ea31d4429c5211a10e1a3470151fd8d1a36828f6c4f309bd24b625186d1125947ae36b84cf0e3546c610682f6852b15d414a51ad8aea2ada8d3c6390c6a46962419412a34715742a98ffe925b24b426e519da80e087a433c4a910cd465e1068a60a2f31bcc4e9514f804e0bbc038500d8ae251e2700d00d0d263802422c7df108941f683e864d1fcd450683e86911c011eee3dd86bf0d96488a89bd4dd12974f6c44c86cf129544ce3628b44a23b00dc03d489d913a1c4288dc1c102e5445e3d387ab28821ccc36582faa2231ba43d387ab28821ccc36582f88ee3157c3b8510b895214da4aec56d12b943fe10a821119bd232e07881bf119543ee10a821119d143d62ba856d209943c68788c310ab239f2878c5530abe30ba3ddc6e30f75438e37193dea1c312342d050df8dc6504284bd3d90e15423625984d72b2e0eac845c03f07b51eee4e988810d8a1eea6b2c20d1ac9411e1de80ed09b94116279904514b54006800855d0abe321a822c0ed2b2d401e2b28bfaa00340042b28cb69caf401c72b85651861401e2ae855f185130ce72c856518653dfe2598e2b808200f426e4df78db218e23afc75f0e19374634495d3123d353e254901a990b1a444164925924a21ca631c4a5208930de10a821119ad04660238118970f15542b08ffc9037216c40d4ae981ea131a2ecc5d927c12b0e3f38ac295c708e431c4ae180820f7237ac6990dea1ce256ec2e5111a551a56cc3c52b292b562ba9046959b083c9ed4ac38d8a0bda55fc0f511a92af605d807a957303cc5a74ab3841a353a558d61909992abe172803505ed28865108872955b08446754a9f8ae21ce21b6c15506da152c54bc6d70e952a562de86ef299d2a4617286fd0eb518462e086990c212a3e2ff85f907a655ca545d21305f92046408841495071b9cafd48938dce2a0c4494a8781ea2bda542c2151387270c9e14a83907e0a6a540d619053529fe28793c294df1c043a349e98dde27a2535c0390105299610a8a6185ca0bda4cbc3b7132d27be4f7873294a31a245284a5f8b821a643374a5dab3e1cca52cc7e705f5295e23f80aa94a7294c348868f1ba1294e6fb8693200d2946346868b1b9d292e36b854a94934f5c1474a418a1628e607b88d4946b3dfc2b28c6294630714a1b4a2b88e616c246ac91911a9232e1a988ca944320fc2664a0d94b6282ea37870a940f4a0c94a81672421280625d81570a9527f610895b493f311cc21949e98c821c324f3c7e50fce20fc39986c90995277e3a884ca93a71ba49ef49cda81617a24e1c2e5149526ee2818b8c936711cc24f49a18e0618f24c9c80505f20b947534983838a06fc5e64981913a51624bbd46f0e21219e2ba85368917219c2454971887211cc22e47898f1231924b5c96b1fa6146c5e6496b8a2a14645c64967838a2c0a4b1c5a309421c2a4aec5712081256606d810092a70a7c2da495186a61ff24a2d2430bfd1826378860887070e0c1c2493b909a55e249ac0230026041a498c02102c124b607682f8924f540ca2c491b8df20d4c39d4915877210e2487c4a52085241e38285c30c792406a2e952291ef1ca4374960491df20fc43948e78e0a18f2471c3b9075617da3dfc7bf1179237e27c850f1f89236e28593c891b313e473b48d5a8b21d4e44c87df10721d4a467c209077a17f2466ca4b0e21232e3f08a5a8f671c8c3d943a7905a220444c9441074e1c32458c6550b8622c2464d57b02f1231e3b984c68923195424848c5ab3a132a459c71922b122c63818632915f1f7417b48ad822a5142453c6992061229607b80f516111d76286875c913b18ec44c40b9913a02e2448d59511312066252881890fb03cc387486f802608920f2c0a503c921ae9fd945d27e5217645b94588c230fa430846758b821a6433a4829869e3d32411c86f10fa19ca410c3c328552076a09863c846713d407b81c50466105240cc0f70de256021d2c3a52785204642087e714b51ff641993c28f9f0f4c3e4c21d0bf91efe44d94dc8f7b332c07b903a8f77510417c47b98dc61b9c73647b5834e02aa3d9c82d113253723d7c7f327791e76391882d113224123cdc2b705bd1e5e44c870a8f1307045bc478581ee1dfe2668773ac260bf23b8c1c502e51dbe0fe82bf04ed1dae380874a8ecf142428584f51f8d1d7628484f5170d1d4e26387518da20be23a1c89b0f4d1ace39186ed27bd1ac6a7287108d3f1bb43798e1a8cf314242858e4e8c1313fc9ef459f8df256ea0cec0b1186d04fe0ce949a802b190400a40af815e04fa08ec1a3023907ee36e81fa8afb1a244964573894a5872275c4a92b2512662a9956e84bf0ac412f43738dc60dca0ffc1ff0479122e34495d088df0b1cae4446386a6221220ac55b2b650fae05f95e8814706cc05143e7836615ca1f1c67927b90f8615f87ce873f054c2a6437580aa))))) (q (q (q (ReplayFast.packedGroup 6 0x20ce419870cacc703c4911566188461522b2fc36906ce02aab2ec5830b6d522ea459622acb707142af85a2916f22dc48256598ada2212b2bc03b007e063ab2ac68107c218f2b29c05b00c2116ab28c05d00c2153aa06d1d7281a47eab27c3b101121152b26c5c7079a17dab25c127224d2d461a78b50ac93157430456258b92086c2fc41e5812a07927d4d6251f51591e0d5818eac8b0d4c3af563582725912b0fc2590519566eacd8380954f4564553910890f321e4338552385ce59029bcc8a30e154d461e7845c99e733dc67983bf19e94d26106961ea68f09ec1bf4f678e521c947b34f558e4e1ca47aa4831879a12d426e46c58d8a5182284c27b2a451126246855b0a12112436488308adf4dd42b79346926324c413743e58d2612342ae83e4a49f0184b1a523ba4764de4927827f26a149261a68326a47748ec13d8285249148ee91d827d26915916129958eac870d4c1a78d8cac830d3c1934d199a32158468d559d8ab6169a0a8c1512b390ade15b82bd0d0158fe18d9390abcb1714af2563da70249441429352abcb17e4af2963b808217dab1cc1f704e9512636e81f9289158de0d88160a57f008495f56358756009a3cec6e30f3958c6b189114ac67032c08d5631a26a58be09391649c5f38bc6c4562d876e10c2b14c4b324651f863f082f68f731ba43dc5627858a08eaac4c6f92b1158967b6834d1e35588e1a78380ac3f1d9cade93f2ac3b10bcabf540d880247826a7c4bb02a2353c811d3cb0a9d353e2a4854b08660544a064c639a9e318c8115619829a152ab06c6931a91582e376960d2a91570e36b91a69d7f570c75f5607869e3a6aae9cd151a4e0d346974d05abc634146835269aba645c2526d2691499581610695fb859a0a2aaf4c20d27e53a5607286e09c5f38bc12c8e94abcf10148dd55e58b8a1a14a8385f8a87f00eca1f55d3aba646a2af1c35306b2345aaf0c2c7047550f6376943c83a31bb40e84f2b8aba578275fcf2b06b23afaaf0c48d0b4d53b61a7946129da0ca2ae9c243230d57469e0802701fa1362a4ec5670f7d2dd61a68b74a7ff52745e18575176d1d763ae93fe97972f2cae4c5691781571e17983ae9e4300fc0834eb39e420d6475955c386a60d3c75655bb8fda22f2ad9c0dd01be1b82ad8c3130e39538637694e0ab27564c8d455a39a723f943248feaab3f08bca16559d8976152aac9c247230d118637184f908c138a67148cef045e381a7ddce5b091a39323dfc7bf156d16ce24d85b2972b3eec5ca851109ee2f027ddd01d176614147dd4b959f9213ec5ca5581897210caabdc2bd0e91500e73b85031c9910862108458886b40ec5f284fb20a9108621a8421280555e6abc8dbd0a362cb2abcc5030a0e2ca26eac8df2032141c5d74dbb9b76143c27c8dbc9b7737542818dbaaae740d4ab98bbb09ee2e3aab9c51109f63f0aab7c10f05ed55a62548de4aac73dc4757811516ed556637686f31e3155562ba8e76a26f085489b55518c9a3712aa2c1530a9d54ce2d885b90b0e074aa94c5bf0cdd5486326864f1a7150ee2ba943a921f129c487551b8aaa1584769437785760ddaa8bc35306fd50ee254943aaa2b160cabb55099c06085474b55038fa20a3aa0ad4151151538637b86f91ded536e20b853c9a9f129c6a75133892a124c0554dc185ca44cc8bc46098dc61822597cb2f0a363702899c4f309b203b493745cda26617a2037c5cd00dd53563798acca9a70f2426e44ef8dee045423194d309dd533e28c84ff16592b362df868915992176376885ca993156c73554bf89fe142c6ea54b58c9e35da566c64f15992b763798adc9d6b226475a4859a82a1f72422c2f9108a13ba2bdc08d10b215eaa59c6f7095215d4a6d9460a95f41742aa9028a95718fc9f04aad842a2ab2a54c56920ad2ab65568d8aa283450434686891bf1517e231945f14c152762b685711769270610889c0a937156c6ef53df8ab64f7aa4ac20f1619524e1088ce6a4271f7c496888c9383298490989c0a91f08545a2cb4513815236a33948bab7a0be2a41c7df0f1d184e1178612a8ff514c242876aa8f311f42c84a538e020c42528ca5114a551d61da83faa8e723bc2f7546581ea5862a2ec037020d516e163899ea89317dc020821ea82350447df84fb171550f6a2c93d10e751dd63ba841c8567170c159543781ca543aa17c7050e911ace37186b2a82b513429c541189ee14445db540b89ea3f129ffd01909fa3ee29f6c56727cb0d2c3b553e1862629529efc55320414f76010802509792a0607a8a80a7b320b445d8738a79711f421953c98de22ad4a1553bf877e50aa9bec56120094c262ae8ff4a5fb121c2b385a0a5eb0b949374abf8a262afa978c20925c3170c2fd52cf8de25452417c5670e95142628483bf091a1314224882f10794b2ea179458a58f004401283d8a05749943f382f70d961b149ef4d519aa2191c3248d32a03740d43468dde9aa33edc3298d509d0f0b94379830a8ecf0b341bf46798cf2393c74385091cd919e63b386790a2a39023b3ce470a1e398a00cd02b0ece49a45d88019203540ae81593c9258d40ae809902b0a063eca49dc55312754b1e7ed84f720994b162b8856d208524ee9f3856912754b0e23e847f14dd4aee37986f11c214ae695c8e810ad239ea95cc5710ada39c2952ce850a32) (ReplayFast.packedGroup 6 0x5263038a8c816702cc3038ad28167026c00e823b0132006c0598a03151a04848918115121504fe32889788167006c04c809b003a08ec0598121224502ce04d801d047601848c783a308d2016c873805d227e017c8c187350092027404c805101a2066c1f691950e8a46241588321083613948c9813f0b2214b40a487a1293e20ac046841f016202cc33091850ffe464209fc5a90b5646448aa80b302ce04fa20dca450c862a221f6c05d227e066c030918f074611a400f800d09d214cc2bf885710aa205c41383ed0836100421d83db231507b60f68ae70c7e1c0c04e809b0b4a0d8a0f6cae70c7e29540f694aa959743a48b68285233525fe38285cb2de9001e4bf800715cd0d8619091c884bf026c04c8b1a800f18fc381871d0c02001c0f6c33d025d001e04d801d04724634006972500be468412281ed2972001a0f6c05f234207bc02e914900b643cc04d809904fe07b412f831f06c125feb938acb0c8a25fa8f3d1e70c0a4632b93c9790136003400e823b231a0914b92c22522ed499e93382faae47009401182f2adf7170cb7d4413879e104cac357218e4a1a2c2b2882cae3f1a244e050978c9a1bc484b571d804612e4b8dc54f2d6e152284bd097123d5c6639896ef8c9e5bbab8bc4230b021522b8ac05f00c254623e4c3d50f915c4e05e807c85d3172410d958681df0ba407782f89f47157c4164e83882e536259ccb3916ae03dc57a4d858de649f45304cfd99fa3a0c1078d849bdf01047d183dc9acb43fc6b28deeae231b3c17b56c9889e02fcb6454e5a9ca27a2b7bc6912ded5c3e1548234815f0664057570d88a647c264dc6f3106530ee64d80f518755c2e2898bdeae13193c82757078a262ee29ffcb4115fa03dc5d14bcba7fe2f2c5eb57058b961a02309c6fd0c255c0e9b692d906064e52b80c5cb2dff1a8c34056fd8ac649bab7dc1fd0c790ede1db8541087125de076880509e625dab7cc54f013e1522468c69711a15bde10a85ccab2b56543cb56f58d4618caa48c01129215bce01b8082ade30b144cf56ef84221732159d453056629bab76c3cf09ad5bae259957cadd31a8c53756e786b21bcc32496870ec65372242c48508fa22aa31ac7050d4618d2b43c22f2d0d29c65389180aa770114024912ea26f1bb43489136a88f29bca9d9452956f15b455b40fb8196065407d541f807e135a976d215094a511a910c35905d60c92474c4a911d13c9e79392ed2441487614280b1283d3e8606d80df0a953c9e0b792209d7705bc0b2921c832f3e8479383591d7502de0cb80b70ef95b9601986b5090a1d2a949c2c304ed4a3e23a83f88fe34ef41a687f0a50f597c3a544f18da213c253cca7911ad4a062d880c30b6949fe3738563105920a67c5882920ad482e93f920aa4074a1c901520fa41e4a040b39292a4ff4a3c0b3927ea50f49dc0b39286a44348bc0b29220a5db05ac97656e1adc65b846ba4d019ada340410a8ce89d1b08341078e8cadc75b8cb728d6a9b3b5b9c70b820d1b395b9e108820f1af15b963208d70adc71924327907aadc341fc3229082adbf194483f56dda24e04ac8d956dba2fa04ac89056d9ab660402135c6a704d61a02b6bd5ed04dd5b560d8833704c55b4e28186f10ca61c2ca3791b0a56f11f44d352b1a56e13a495856d18a5a056ab67c5f5044d5b36af69376ad971c2432f56c988e6126ab63c3db00460402b62c5b508ee55c2b61c6f30de23b0ab60c1252d7f024c053849aa44b11cc91256bd882e1522b5dc06b1669571e00795c6ad730bac19356b783660562b5ac1b70249592eb259106ad67010401383cd044d487e02b8055243d571e01183da9973009401195c698cf32e458081c918cd5ac62e182bf8caa17e20fec1fd057e08e2233c47108ce16823aac045008e0c3a255c7870eaa12acb1956af8856153ab56c5830a955aae163823e94db03d45364a2b8b0228ac2a456a98a26158c871494ba88601fa2e6c94b0d8217324a5c94b0e195a9e07b856311a91d863b089a295bb1ba456e56a589e6270a113c041044d0d562af8354ad4703b426c56a18dde1a6439c569f8db6152c2a783b927955a7623e8430917f21dc45f569b885e1522b4cc5591059541637185650f651276227849ca7cb159c9f28380a9e713e4b3b9548a96f183430293a0a5df1be49778884a94b069c02e80c329491da60d3815880e70e8c234804900b2066c3be9505105652dc3b4841b29e605040395697a8f608f2139c27304de081433f56938b8a1a0230cc6192d260c3a30bc22f0c2d207e41c881ead2b4dac1819390905f0d2c417569389ce1d6a334c2af0cd20a042ee87b6ad23172ca56568f8dee4bbc39e568d94f2588a9f3c14127cd5a2e07b8a5aad130b9c193568785d60c2ab42c7f306495a0e2b184ccad03049c8b4567f8e520b9c3ad567d8fbe1ca4173892d0eb559ee8c3860d237557feaff870aacf30bac1a6830aacef2264b3ac839242959ce20985fcaa53049cb39407980f2116aa6cc6892a51247e344891e9eab1c8c7aa4f678e463d9a4f8c6e329b1002e372800a8327064c4f842b38e060acab39c1952c6532163728c84abef1b94afb56718aae2202a32c29b05ce5192b37c7010e8e0b243b5566d8e0a1abc3a4566b81ee20129dfc561277d59a601f83d8aa8f1bc4aa35667a8862012b32c1db2cbd)) (q (ReplayFast.packedGroup 6 0x1b9c7da4fa38d263e8a7d9d01d0a262f025d3c6850cfe0b0c35c475d8eba50447d98ba70a0a404a8cfc4d5233d531e02b94c6a9cf4afc08954d1ae460ed2a66c22f022a0c3a098c115026152e61368206a9571a8ca295499807e1354a148106a917147c39054838dce5582a3cc6f3289f1b8ca7353e18e520bac446488b8dd2222c39988710fce4f82a25c691042a21b43ef93e1ae2217a293dc5bb0d8249ec34053db96d24a1636d96aea4f3271caa4522b8cca5a12912c4ff1345485e1a7873ca1c31574870520f894a1bc4aff520b85ce55ba903c4b308565be426e4b6788565be214cc5c516d22c3447a81f700720a645b351e78c4a5aaa8e5c7050b0e1ab43a3509d88fa42728d0c15902be06cc2a4519f807e24d41ee402f80c609f42b7402d805a00bc8ba519b876a504a8ccc2c52ad9399e04a9574951f008401292c7151e0f725a3c03f2abd22964528e6701e603dc5a34e67975603c4733518f817602023c2c5630f094616382874aa30753443a5516f869a0d647be46c791021b1c2f3516d8bee426c2e38970826303c4098948314b545ae1da83f680db18f431c86970c7e01b28a2d2171ffd44fe321864b1ad544ee2c29618a263142c86f512ba2a6455c1219154a24b0cdc05150f38e52438a877c34d037e326a875c3c5002d43a61e884dca1cf1b1c9ed50e58d861afc2b19560a13f1c440988793114142761d58438a12b008c0098100a123424407980f51871424664c80f11cd5295e52b8c9101e2398252bc0f301ea30ba026c061009a0b1c52b4ff380c211f4aee4fa9999603c474b4f9da0ba4b148344f85836651e27b1c1b302c13d468e0912902524422792d5e10d013c8e54491e09193427484f88c89e2703149f84a9b9536456275fc2e52cc513362b180f714d21332524c69300d615945244eb78516549417b4ea98d2e5a4a752d409232d3a5618684e3110937de1ac82eb1b6f0454283960a9b4b09649104d29911e0d6409c958310b933c61a9876697f713e45d9c4a5078a15842624b8185ca29b444c93cc96eb009c2e9826d16d310ac3424b6780f6025405f943104e12d4e05f807a80ef01dc1e8845a96a30b24aef4a27820a2a9a3bbc0b50eed215642a8a2706a60d645b44b2b8362591a58dc425115523ee23988fa962f51ec11d4777855a1dda586c5c50bf92b8e0628ae295e302a411d4ae78cee0fc2027c33f009e0cea571c2bd299909deaf6827695bf0ecc26e4ad786860b7a1dbc681076d2b4e09080e31d292b2e1da9234958b11349124ab9ab0a5a22554c6212c292a363b395bd23612a268eb83fd23e518c6392863094f3144c28c902494e33c9c93c4197832e3d8c1a68f1294bb3c347ce834d1ebd29165228eb906b23c92522c353069e3a9a51ec19706a60d3c7544a319462363c6d283591b6d28c6b218da3069a36ba513c85516ea2e0242ac85516cd283e75f8fa894074f0c78649dd9d6e0d6479149a990362eca4bcc9791352304407a8c06935303c40798d8092f32cac57880f7164518c639387291ea111be241846f0c6200941fd495b807e0422485cb0d162603dc57748d3a38a461c1229170914b2c0464a80f51869215eac991c490ab2d445a9481b914a2ae461e48179036205a413c34f06a63a9240dc81b039207045f7481b9a5206fc5fd4817962e2c3c0e28aee8b4b441c2d291188fff039c0ac45a5848e44122bfca710b4a15fc2d2916e8f432bec27b8afc8d770d4cb0346a19dd63d241a68f848cdb33c461b8d2a8b4b29c41248245230915fe123916a88c31a4c147438383920e0c2d1444b868a041220fc3dd004a089a20dc5630aca3fca03fc1c500fd0fbe378846087db03dcb7e4361a786512c9de40cd819a483a141c0f10f75019e1e79652800f019c003425f94f2118a003c09d003e504c003425da89e14f212dc6d90dba18ca0fdc06b089505162af8a30827f0cf400040b3aace1a0a058c6ff022a580204dc2e7291502660df80f1250901ce0b5922a800f001cafe8073067e0a0a039d609000d017e903920a800f001c04c833f00e60d94006801d0c7e087c02f93e11351026604d809905060dba039c25f000d017e02d805f00d32b2c03490e504f643aa034c27d04fe45ba003c0072e2a018402d805100be017431f8167027e234c5078adf147a0d840599617144e07ec1a69145233e43bc8e591ab2256096c12c825d016211a41d1819b01a201cc04694990832527c034814481675c5404d81ed01650d86003971515be1c9451e8a0f0136017c00e805d0c7e2b5c11d836107da289c19d833f13ba1b7c36e8341135259442fc895b0d1a2aa4104855914b90fb60fd834d0c0e462209fc0070136007431f813f0e020fb42e18ae287db514cb8a809d01361ad21b0d0950c0e424209fc00706c22b4c04d80072e2a027435d801d047604fc8f34361ae2a027404d86b7116107ee02f805d23420d848a4413f8c0e04fa0f6c2a1248d059e19e82828293026c04c800106dd02ce31b805f00ba0cec0fd8df6800f07b400380990036003400e80b3027e181c501890b024225e41128149022a0914890413f8136027435c809b003a08ec0b340b38136007411d80b3027e059e8cc860315a504fe39a809900c2006c02f8607158a280c0a48121027e242c08a9125226244ec1578469074619b4350881b07dd) (q (ReplayFast.packedGroup 6 0x96a95cc67f0d0a0b0cb6b507d8582590a4f3d6b529821daa40ac3cf102923164f382f90d961b44462477f8e621dfa73ed425061d39ce2e481f50bf11d8e1a696870ec61e2a67ec91f2b5253623b7c32d0edd32fe6b28cfc994332ac6508575197d36f683e90868f6b01743da4db9a57239cc73e48e99b7a36e42ba88e886f30de499ed5211fc248e63298d6a86f33facb6f8d7484f709ec91c41a18e8e0de20cac19503424cf2913c05300b2489aba4c54108fa58b2ba3c37d270d32ce6678cb30aea32a2ba2c4f920795d0e70282cd1f4d4ed61668e02a7674f0426e53b1a76613a427193b0a7674ecc27293b4ae830574075573f8dc25cf625d84b9004d5cee78b8fa5069a3da2b20c6db2c8132363a48596990732046468c8301d24b3ab9cd50d01525ca2b9bc5b9035a16c2629c5c518a62e9a4adc74b0b6a55d42d841138226256c2fe50078aba401ab9ac51b0a062ef2ab3cbe51f523da47d28e972ace42227b6c7230e523db202fc3e900bd5cce7bc8c7d2e6307147ec426183de0abc13056858ba6099c340506f8dd2158c07b89ee9d135a14645855f200931760ab84bb01d50cd60d883350ffd2d0e04980a7093d295e5a18a5718b917ae2de82110bd539ce74485751ce52b5656a906e9f9315b42b48fc8a5fb50c497e957c938f271c38553d1a7864f4448d572f842a040a6c5c20f0422362aa5bc565172d4ebe6de8b291b2235f40988c0ca6db4ebca5b936c8d0f17442178686ae5b424458280f716955cae2c0854cae53031424f4fdb949a3f6c2808b92a823504484451178dd2445c0bc52db949a2efc7e385172099138627084e325b550ae22c802b08a9207e348868f1ba5104627b942b103e1042b93c3471995081e1338206adff466c31e56678db612cc25a96ff087117ae32285eaac275bb436d9586ac0719740a355298fbe15aa03fc0f100fd29a638d84f314d152c632e909aa8cf584c0694e378e4e1ca471248839c6e30940a08e1c864f1fcc42683270da2220a03fd66700fd3ce628b813696d703d453449f18de6262a4c8c50f0e210e9e37183a68ffb1aec79c47b198be03c45bb478b8dde1924386456b90c2201c0e4856b28cd168e1a38c7c8ad720bc2d143078b8a1b82153cc5701e22daa0e6cc6b1c7603c45bf40cb869a0bac9e187fd2462226445181270332032ca9487f3101e1e1c9de96b906fe1ec402b82a702ca264405a83070ad607320c9d5192d26046e23f843081a31bcc1a682eb2c060be43ee87e70fbe1fa4a5e88a3100e3a1cb5c89f107020dfc154819301a204ac05a811b29621e2ab92c1ab23055c7609590fc93531a2c72d481b903626a464e80f11cdd006e00d81008213008c0098108ae2308249234f959286262a636c5b503522ec262ac14101ee3e52629c6a7115521660a08859100931067038c3f01ee3a7a61dce3118ba03dc7a44b4398aa295e6298c6d06b231023a8ca57174a03dc5a141738ab205cc3d387a3288251343a84bb1a50207742da494b900a06fc4a54a6994d2034a5a6cb4d187603cc0788e6c969b2ec458380f716995c3670e888f1c11070e23882ad0332070c3eb564181d601ba362c34f0d8a5902b7ec55f13a95bd639486b09f533ea45f256858aba159465e5683869a5ae2629c34f069a314ab3ec55b18612d1617382111689559e0df809a9f2b599cab34cbb9e8e316c07b8e2c97a3259c7ca8cbb037e2f42b31cbd316fe0714582565395ee317c0e48c76aca328acab7494992921522b23c1652c4529761a7885c94733304745902d147241fa522ca4514b9590e36c86df04ed58be073815e89db12a42ba84ec8e7b0d6439e561f86b2221278dd4e10dfe3c6a56cc68f15b155d60619574953f1bdc54f4427884e5c72b0cc68d2c3d23a62ab88e89a9f00846a756098db65822a8fc5632a3d585e06293d6ac2b0314a9e46358b9618d2135c5cf04d51276239849ca43f014c90f560b817e5c32224c6e708914b3e37392ce906b1b9c41a4b458d122d12815c6e920554996371926493cf1b9c4f3481d8e062072119c5630465002e377800a8233049c08c4d4f801e353ab04c4b92b8550ee37b943aa91f1a34a47435f8d220d7a0cec2a70339581e094962e886b375421a436d8b1a0db2520c56314812b7e1d48ade9fa33ef47e885711f953e163cf83f308b115162a28f84a8d700f4a3551df8202041401f95aca3a300ec1d5845107b524c619b8093012a0d1c4984f239e462a26544840307fe4752791cf2323a210248ef516b8a3e16c2634c6d50dba45aa5bec0ff01fa01ba162c2c5047d259e4b381c1039231a24b3c96716f9411e388889910da226c37187bb208e1b1aacac55d078a142caca56018b4214dc243841708a922464488710abfb0d34af646178c96185a84fc115213d54fe37e9686a9bf537c4d148b18e0622c4512953f248d185e37f83e90c2d57b61759456abbf147c26c40e581b2039426c54158ab20504a0a55dd8b86561a56cc56115b11ece37187b2ab7b56b45629536ab070d34b5c81650ff955d623c8b50956b2ad4088556fa502126c2d8556d81ee5a0a20fc041083d559e07b856302e5557e00a83bd13d22264b3e8896a6ff4dfc92d827d271150468418699210d4f5e23c849ea43b090c90e429180d615949eb8290a03b08341078e8aa0271a8c4554fb58dca) (ReplayFast.packedGroup 6 0x1584440883b17f63f123d7c0050e0a472c9434301800a1c042c1966f0ed6253c1b4928722664b0cb95830104c5005e2b083c529b21b043618925002d1e5e56c87968ee308442de82e5152222ba35ec5cb2ca90bee7dc86bd1fc23f3479b83431b8a15545c88e4d05ce03d410a82fb0fca20fc14d8fc48d9f094c34046bd9f721af438086cf0c7e3cdc7e68e4d14d203d45c846cf9e6e1b3c7e685551fc237147268691042a012444546cf9f9a0d1c7bc8e4d18fa2e440df8c548d7b3ee47f58f371f9a39345c8851316d5179627c8fc48017393437782e70fb21794005457b809215ec3798fe50e1a1a8cb82889904a61eba2bdc6ef0b7a0bac2bd46878cbe25fc9f490128cef1b5cb169749283115ee3ad889713d111b6b789452873b196c52a43838d1e3f8219dc72d0e561904823433187aa261c26e4083810611ac01c8b0c82330adca8040498e463fb4bab833109e65d4c08c80491fb2502c7dc433988562da4b6a854c866301247dc86cf06821cb436586c918fa393407b961a85631a8cabf96930f3e5bea113c65d0bf10696002973d2d36009a08cc5832eb61b5cabe96508133160c36d86d50a9219dc5d94049800a1b3cba981a506da12cc19d84dd00920f5408c870125b6279401d8341044e162c05597552b5607841e8849701320b2c0634099aeaa5d4c19d81a52b561b3c25984dd009200ec1a081e107aa0f447bf959709e6046419f86870132089c2b3872d05620cc471983831c8d0cc6baa833b0d9e5d4c02484b309ba0f541e88f7f00760d040d295ab03c2565c279833f0d0e0264007836d02421c0407890a7211a558a04ccb7715ee2cf404c8b8c85631cb462f838318ed089e38084b314de1dac05095370cee0cd437041a5aeaa0c5c8494049800a5d4c259833b09ba27943678725009204644189283034a3fa438088450be21b820d2c725171e5d547bb97530676565c27986cf0e5a1cac932879506823b247e18c7b022a06fc09a41198e4a2e3cba9833b2b2e13cc3678e93034a04643808fd701e20d0463d41198e4a5d4c19d959709e604620d2c7252ea60cecacb84f30a3e04667e18fe90d7a268a024c0052ea612cc19d84dd2b2e2794baa86cf0e4e0ce408c85c510624a0c370947d0e0214a42cc85832d5a54dc1b681af06620cbc21683172d26432c86790cd216243543558057056201240d2975908da02ac056857a82331b3cba984b313ca0cec26e83392b2e13ccbaa872d0e560cfc1ed8025073a0f241d58adf068211aca9b854f0b0606bc09c81e10a521c0496d823b092e089c08c868712ce2ca4726821501e23dd47e991110ee12ca659e82151719259e613821518f11a1e6d88b29275e06fc6064119a152428486290c3217e431c85c90af08d210fc08c4099842a0264850806b17050f6e00283db2d5e055c5ba4339800a1c142e586a30dc20bbc1789283249e1a1c19c854e91931dec37046bd8e4a3f7cba984b3067613741de872d0e561af444c889b10da36f43634845800a12cc26e89e5102a20c41ea921b2506009c37081572d3d0ceeba98fc7216a1c0407697550d9e1cb4395896709e61354b4881e1067600f401b8fd7161a23d419f8dc5108a23247198c5f1ee63dd47b7806b03822e2a464c72d0e5642346138e3f00d606fc464508d8e5a1b2c39582f90fbe15ac63b8fd31f5e01ac0df8b8b842a445a422c72d0e562e2a19dd7552ea63f1c85a969103c2259c27986cf0e0203b4259872d0e564234370810102ae280406c854f0ace3f5c19f85c50cfa5abc19d8dc5069621145c5cb7715ee2e345c18b8b167a01ac10a81c5222d211636486bf215a3abc71988451ee142b685e8e0b1c86309c08a90aca17b1b2c36486bf291a3efc4228ec49faf5d5439687250d963ddc5c78fd728da3a4a846c2f10201259e36783412ea612cc26b803f0d9e3f1c85a87012eaa259c846854f02ae477a846c0050966135c4f283ab08564a0c183908c92cf07843928b8f1f863f5c4b38501217942d6380851f2eb53f1e076975309665d54367872d0e565d743cf90b50b065454b56836d035e2ec42798317219e435485884e91f8e1eec72150b58d9e0d042948fdb2eaa078485e965329c642d4b989562aebb5d4c25986cf2a6e55142a7858302ae14a48ef477b800a1dea4b3c9671fad5d6e0028583136e256c5d95759a1aa54dc274879f219d5a461a086cea1d71a8cb484bb38b061d1a477d0eb11de2eca96dc36b0d561d22856c1bf21593f6e7ed92da9d53094c75457578e4a3f9abaac33d0d9d5d4e3938fccaea31a8c36655298b0616d2a36d52905f11b3e3948f368ce351b42d343258e0a46143a3834b0d2e0c943678670ae9f196c3ac53e38e4e4f8aba6c3c909ad0cde19b815c8f3703043cd509f8a0e427aaffc6bf0d9257faba5c20913855b7e18c839aadbb1594a274845822a0b94422512ba246090c890412ba2565b7409596db0486448ab4ad4330a3e1b5c26c52c9822a4b22b38c2e515014d1e1a6934727790fae1f5818ea7631c9cb3852dfa7624b7aacac4ff29bd27c617289f0a9b31a3caca476189f21d842b194d88bb3176454152d5ad2a4b52b43c4d51e41590e381871ea513129494448e78d46239aad4ca750db655f2a6cc4f924294b769d892dca84b12cc3e34d0f8dde1bcc687425b8dba1b6436f863928b6)))) (q (q (ReplayFast.packedGroup 6 0x3f9a141c07f2152002c7f082831fd631f42af85591fb23f3419e834312a637142798ecb150a39323ddcfc506960d9479b95ed0fd61fccb5c81390282433c7e6463d877a03b48f642839fc218248548feb18fa0a0c7264609911601fa141cb91050615ee2838fc482e7045496c4145adca1d22027d1cb0e0a370436d86df096a469c8cd822b12fe18cc743895b06960f9c027407f828a294c03f8145215205cc0f08fe118fa3facb998fd917221464457863d11b643acb708657268505ce854807f028a05cc86a8fe122223fac5c88e4d1f8a3f3407885070ab21eea0b9c36d0b062ec203fcf79028a42a4005804902e63cdc7f08fd9172231f4726855f00fe0b9c0788fcd24de12ccacb88db16ce24920b9c1450af642a40058953149e3cdc5c88c7d1c9a3f3485081bf01e205042b38172854f012462b8e1f1d360a9c97a457b9fd63f840a290a90af6002c63e97331fb23f142af84ff0c1115ee854800b0092254c5278f371fc23fac4a18c7d1f8a3f342548fd311b6249488b88db0dca15ec765513392b61d1a88bc63f2dc2472c85f4fd38ab21b8ca0a944f0ace5b84366870512b51826024860929be236c49285670ad25bac7e649538966565cb56858312a53eb67d091de908b15642b28fac828b3de40058fd31fc22114888851f21521b94279804921aa5ccc0a28fd8908b211429448af9fb2157c7f58379115d211686a8fe11fa613cc00580491fd63f144a18b91279a06fc44c88a310f6203c1c0834b2222438c2ac85651f9a3ec42c184b30bb254dc3a688451fcd444619f863ca19b155c6374fd39ef2002c7e990a90a3e1c042798c7d1e6e3f645c8855f1c9a15ac078926a9fa743347e990d51ef20de45c881bf0cbe4ce286ad0a918f9433e25996aca19b002c18d851f1ef23cdc7e28fd9172227b476550bf8d4642fa798c0eb21d2009a62bcc570ab23cc263bcc770aca157c7d74c7798ee15746374187812a061a865d6bf0b6d431e2db90c5ad7e460a85fc043282625fa85ed0bf0e993f4e00590a91fa6147c0f04fd3a152078418a85ab217a1d2c8c2874d27d65b84aed93ad272a4e847e9929125b1430e04b80a703b942fe0d5836ea17b06ac85481dd012a0dba854c34521513926106820f1c911116b6d915288830b9ca47443f888210f6222843f087a494a222d399088a4952220d257274a11049cd4149829231e285cc58921631ad43a64161ac6e05842c4874aa1530d048544fe39c9e2cf42838e429f833f8c5c685071f8142be1de90ad925a2b727e7c5071f553ef67e78b890a0e3ef2854cf7921523f8479b8e4d17223f640e483471b8a08549f987df100e53c469c50a9950e002c853c51f14a54286380895b14dd27b61a681c913da57b2849c42b2025122e24587f49c8f391c2ae8e3ea11b1a8c3bc5047a3062cac3a54ff38c72469c7f4d72323353f7e18b865f23893f5e36d86df2dfd3f4eab184e91e5e0d347614a878cbe0de418e91c486ab2a0c543414586aa4fb40a24fc7817a02027e1c1bf02613ed608a92e2800b00149d947b5800a1ed27bbc0052e7d3dd6002973c9ee70014b20495b800a256a7b7c00528d52df60028b7c9d930014aba4e83800a3fca547c005151d01be002806e9c670014a534ae3800a2b8a5a8c00516a136f600295389b630014a234c7b800a5aca63cc0052cbd317e002966497f70014a524b8f800a493a5c5c0052ba12dde002913296eb00149414b6b800a453a038c00500e12ca600295c095b3001496041d3800a074a45cc005117102ae00280aa804f001401345d7800a4f02005cfb90bae002c7f08c7d0ac6393407b833f1b8a3f1410a8b91159f1dcc14d4a8381ee03cc59e4967878a2e0a4b1c56929bd24963478fb091b71a247f3463d8d2237122ecc5832af9175e1a0800a882b0014a9943838b065ab4ac0854c86031e7c31e42fbaa5e2eca005c00b1f7108ce0df80f1159d002e17d800b0bb208cc1808f371fb2156c2eb4301936e0c02119c5d905f63ed41c188db124a3f847ec97331ef231f40248e4d01ee3f1425284f5082a08ccab08841090e1a243d58fe702f210ac0318458924b158c2ad8c7691b70e0c79b83471fc23f646e286910ab60124b978e4c906b10ac2a6438380161c0417d85830e960d2c79b8f7917223f141c18c7d068e371472693491a710e0e2b183828bcb4ac493a45e1822a3f122edc2630a99176679b8fb91f6215842ebcfc517220e0ea328e4c80173fac7f08f3705f63ed40248fb90016160c7ec88db1f8a156c76586f1094a0bac1c185d90bae178441a43838de2129486f870b113220e49f085db2429002e0058fb907063f8479b82fb00923b2c2f28fd911b6156c44591791c99222e34883431b8917960028ecb05d6293c4a787af1fca222c2de8493250e597c1a186d70e9a3714b56957d0d2e04e4b088fe680173ee47f082fb0016159c2c18fc50de20de47ec855b11b6012486f89630d225ccc1a38dc480175b0c1bc8fb91f6a0bec79b8fe1070617947ec855b11b6012486f86891fce10acabe90130946002c7f245e58bca3de47658943278622643f99683277a04e412996ad27b6128c7f385bf27c122be02486b09117160c29385b0908b1a5c74147d98b061f621c1c3831f711f66bad956f0dae28aa361ca830d86438a1c1cfe11f6a01247d88feb0706) (q (ReplayFast.packedGroup 6 0x48e48b7863f054e4ecc71f916f24720a9c31f85c30bf208249d980490dc64a647658a610fce1a2c39942a7a47207b638487fc809f013c1a082a70f62472c38293ed1fb248e40f6916f009e1c2431f87fd2766170c0038ff310961b7c25b84b323364df46e18633058e074c4459419082a0f5426983ea911713cc26792f11385212e91c87090ffa170c15387b123961c1431f916f1fe64fb47ec804f2766001c370947b2e460bcc0078d4f1716370c27993428f63013c1a093ed22de48e431f87090ffa4ecc0f68fd91c3e1aec51582e50de6270c5029231048a236a153d23903da1c24027863f22de1ff49d9800706823ec44928e4712b6212c259923307aa0f346a780271fb60a9c382947b1e590a9e37994591386226444b88a30fe6258c4078f7d268e371a027d2390c7e45bc38487fd276638fc15393ed2472001c8b7863f1a6a5b0c7f380490dc622a487187e909e61ec402792988f6348e438486e31fce0124454944d0c7e222c8b742a7a47245bc31f87090ffa4ecc71f93ed247245bc31f87090ffa07b469a96c31fce012437188a90e66438c3f487e709e65064474870512a63cb411582a71fc659e43d8880483db0d140f64e1f967a370c7288e431362387a425d1a310963f2a7ecd2391fce01249f686f31456438a7d8d3ed24723f9c0248e4d1fb245e427f8fc49c7f3ec42b28c7c945748e4422c57b172107b631f916f24721c243fe93b303da211471f8565184d211691c863f22de1c243fe93b303da4fb442284b31a6a4f0427994192b2e28ac7df922912b2153a9e0c63f0e121ff49d993c118f907b669a916f24724fb4379863f0e121ff42e18fe7009223a438291cb067a3fcc87184f328320f34a0986330d5e07b2474c6e324723f9c02488a9289a45bc9f6863f0e12222e3fe93b32816222c4748dc6a833170c31f92e109be135ca6593d32b85502e91c8e4d247201243718fe70e661f9c8cb8d389a6b48e49f68dc50de648e431f916f0e121ff49d98c771fce0124871863f0e121ff49d98c771c9a012437187330fce465c69a53eda4723b2a722d0e52b2d370e71f85571c8923a64748dc2a473194c7e986530c7e48e42e185f91a225d2c94c4c8ba7da322c2ab8cb0a7db15942ac8ffea7d7160c9f552839d26361c71d92831c5928165028e86a7d70cd43a553c18de6159475f8b9ea767170c92b52398c9a48e29d7d5e7237d3b4e2b285591da54eb66568557190d4e962ac8ffca2df4cf42e1929922de3ee499e85c30c7e4a648b785c30bf20824765939b91be270a8b7c63f0bf20824329916f138634429ccc5612b994df60b0814d0b06460a9a1d71113853d9639487251ec94c261068d388d874ac43614fe79fce1a346e252e3822239fa965c7dd0fd250b2960cee10aae3b42958c6c909894a1e682873aa50709641b052798a36143c5d4523f814a48fa4a4c6db0b0625245d95275939655743a3526bad2654643548430a4cb4afc9e9821f097a501a4d4c9a91d253cb62e18a250752469a731cf2d1856157c731468b9fce1a2c7d85257879e17da6e0ce2d1d32370471d5255a4aa4c2481452558ab64df252fca5f0ace5af2929c111098a15847ff524f87de396a790c0df1e41486e69f856517e947b62b08bf29a6734cc8b7c50f1aa541266b3855b1aa535ce6b98ce6a04f409c69c86491fc9409e32986471ae1405eb068cea9eb716142db4f49801e0f548b7863f2c9a001c2fb86db0daa3d6a792c4052225356607b8c0c9a9b09047924d4b9ab2352c27f8d4c9ab3142c27c90490c9235626a6d0270c9235326a5d0170c92352a69bc7291e9131be63381bf038a2f3a606cc0d0d2631ba69acd3509fe34da8b7c0070c7e17fc2fc83d51b79453e36e914ea2a70f3cad796eca29f51242fc41e3812e029c0f15015a02a15548204509aa92228c40788990fe60d3c93c850929dd3abe7579707202932262b08c88a22f2f342858ba8a0b715947f84c758e5231d256acad520b54446050847d21c909ce1398682a1cb12ccb7c50d58aae3242867c4b30dc143367df8026a15359d445d4fd38a06146c58a4f2f8a0e146c7974fcd8b2a06cc2a74d339a6a13e46994fbfa83e13627d9c6ed0aa615b49654f5b9ede137272fc8d9167e141c72f4f33ae8a3eca796c5632cf93c7607990e48c13154c3044ec189522162148c693052121662ac88589d5f141c27c8ba89033158c40c4e9b8ac615546564dc1869e50f263ac7251eb51ff61bc87fc908b21148668c748ffb3b2c00587fd11321f7c7f08e4d05ca0bdc1088d389b7f0c649d540fb824e03ea193c3592cb215b40a083271175315ea1193bc949f3f442b685751f7d26c608a82eb06b226c4a2b496386b24f3ca5e89631109270608a968e93631fac97787f312c7159c4b196b892ff04542ba92ee92c704e4050495b9d82157476249259e66157479648ab81ee262a3fec70d29ba1bcc76746bb8d763abc35d916f1e3911ee35289b108f622aa35dc7fd069a1aec7674301860222aa46dcb11022a34d2457d5c70009222e0248d7d1b7e12cc6e0484b8aae3eba3ddc55f289d182627f8962850716f437786e32abd04c6425853c80173b2c8548c7d1722002c7ec8e4d1f8a01fe0e085010261002e7f08609001601fc1418b91215231f476587010a3e50ccba7863f1a7239344e087bb2956) (ReplayFast.packedGroup 6 0x2d023c1c6f3009e1c3444c886d09e60b944c580ed09be0ef448f8783079e260c78d8c2d9732140c5c1498395fa140c57b47838fbe1c2485685031f8119b60e6851b0a0e0d1c379804f0e121c3444c87df1fc6481463942d58de61c3444c87df0e4a42b43448dd1077a137cad680ed14b630b47e58e70819f00c4386889910f61c9437185bf264a3744105888d019e0e843c182d48af7073428d857a839b073478a8983039a013c379870b11321f7c6648e928983094c9104251842229820e6c1cd16ca13040e68ebd1c32013c6888da10e22227c3e182cd041a0942260c04f09820d1c0e68e190e2222843c98c51037e03c409b44c19d7a07360e689830982013c379870b11321f7c3718b052e422e7c3368baf2d162d2a336cb4b1e1219b452d41cd9a56260c0e6804f0de61c2c450879311321f7c6d98f91240a465c60e4d2b9306013c90e41cd9306013c379870b11321f7c0e68db311421e4c44b87e91a563e4661c81bf026a045473b4d2ba40a34ac1a68f909e3b06fc7fc4db39802481467f49839306013c379870b11321f7c58e83471666465c5a54d2b8de629843af82431d0d32de1668de4930732dc4c1804f0de61c2c44b87e911321f7c695834706824a0a695d197068e3794afe83411b5932de4c1804f0de61c2c44b87e91aba57f459fc3411a452bce19f8d869307013c379870b11321f7c6968e3b232e0d1c6da466d879e03b41049672898319b4260804f17b61bcc38588990fbe33049028e8a8cdb130402786f30e1622643ef886d0e4a1a24484866d130636cc579927f167d260e336804f09821bcc38588990fbe21b44848db30d121c947358f1d187119b602786f30e162264436891f0fbe1c943368983169519b602786f30e162264436891f09821f7c39281cd0de61c2c44c87df130632dc6958c38898313045ed804f0cda1304384831b209e045432f91ed25b11306260804f0de61c2c44c886d1212083c34496ef068e361a260c04f215e354c2608cfe8cdb013c379870b113221b43ef83470cd94876379870b11321f7c0e650afa15e33fa71ad27f1c69486e3468c369c7303fc07e8dbc9b6708442608b13240a2fd2695c1bf0de61c2c4508793022a04d261bc55f0d6119b63368d2b1b66465c71c466d921230dc336820f1af5480eb969091175d073671d81cd14b525464a8941d2b11130634493c3112e1c9437982e50982274a541c6930ac20efc361435595060d546134ed58ac63b528f6c125298206a40528093272a4ce41a382dd2e8d42b673a8ca3240a2ee284fc0ed213d3fe663581c919793e4619f8c5a996f39dc4c1c9c3077a177c8564789996e260c3c48f909e371ba4b9043658dd259fa0a4c3650291005e28580168ec71bbc3b14ebf8de23c6a276c6f709d92a3e35f8ebe803b007454743b788fa0eda1dcc6db07713c8636c8ff889a7134c790433783620cda83ec055244d0cce199907ca34712d4a69516f8aa6580274ac6f71d2912ae37494e481ab035425551318552487288bc72529f91b1e37286c6a1cf156c8984449877e112284bc65511613afe39590e695cf1bcc75f402f859600ba547c011151d0ee61dc8ae69677140c84b4a918dd22a42081c729020527ce59189f3167532de6328aff039232da857c71111321f7c43687250b7e42bc48f511196be03c46264e558ab23952506c6f3141943561df93bf022241027ebc6d71fad255e1a58956a0b7439421980a702164442803c01927553fe636f93eb2d593fce1e183c1172d3fc637083af09a659a23adc04f289d130637185bf1ba213043ad4fef9e06156c7734fd99fb2158c2aa8c489fb33b842ac8c449f971564a3c44f1822a13c4a2b4fb19b2a49fc6044f818b0659747bed7250e9519067b086411eb93c763718f1d2d513d265e6855f15fd3c265b289c316953c06b848d5c81cb0394a874ef3a09e19048294ee5895215d4a0a4d098de6342276bd3ad0aca4e9276ac56115f13b462b392ec9d771c14bad4e4786ca4612664ccc9240a2f82641c0e9190615942ac8fee991338542858e0e97173c2c3208f0e88372e2c20d8c889c87390c61585611851390e2b185651ca5320e39680e921aa320a71fd2cf1ced2ff65fe85651a85387e76b8565189919263248d109b8f29847734dc39e16193c6884d4f9dea141c5b24d4188ee11e40d04d3594e22bfa690cd211932157c8144d218ab6158c65e4c95921e494a647ce850a1639aa630c6f10de63bc2324c6491e1d1a867a386a1069e3aca62ecaff0aca2e6a56ac2e51d5525764ae8ad498971bcc3778f08947b4fcc5308ea68aa310cc2a84197947a065a039d2031d7601cc9744bf38e521c946904b87970e3fc42ab901e91d323a45f947b18dde1ec25f9d05b19252e2e20d8c949107220cb864a799116270c72b4a359e02142c77242f185e23172515ca79222d28167c0834d1e7d222e445855f0aca3b524adc95b193a1584647495b8ac615947fc4949946a158c2b08c60924b401c6a0855f17e523a62b18561190d236e009807a9117310c2ae8c4a9097212c76885651889212e2b1856118851ff690d856323d91ec637886f31de5013e02790268d1715945ce44158ac603dc55843eb85ca0fb2153c6d51291013e027923922de1c24003863f054e1ff42e196251e9217e4b26820917164a64b528eca854f))) (q (ReplayFast.packedGroup 6 0x1d1a96cd2d9004d4ebe342867f0d565762863d26b075654623bcc779218d455e28f93f4991b160c0a886df0db2323260dc23b2c4e306a865c73f2a6d1de62d58f7c8e9316241b742298ef208a43a45005ad6a04940d490ca991b4df4b56474f84de4ddc05280a90d5632343a74f71a9825ad43a54f2f82ba06c40d9874a937726ec2a54ec38d26403a69dd64b22ad2456836868f20091fbe5e98b90875f25c401b8b5300f6115404b891485bb4ebca628d3b05b9035e386889911361fcc1d780d7185a1a4c3f743af8a36141c7978ec3277a3dc2118c3af04614ebeab780a717614b667ba92d8990f0efc1e18c86a68727949a153ad8d8227329d5c5bb25893e461de848728613d667ac8691028237b26ebcf910ac6155465845d98bb2158c2ac8dd6a74b1b5c14f96aca747050429e539587c25c0299ad3350d2252fa9c5cf5d0d2236b29b3d68326ce4ef251ac6ef0de628d279ecf3d0ac23d1a2eccc110aaa305219cc5830132176419c8a96a6df3d5c2ad8f469e0f4f7ca5749dd9b6a1a447cd48279e0e209c4ee536784a604e49ed53438ef6433a913d42b012a4c84139495b8e1a22646428e049293295c35088290ec2283a425c95b1096252287cd5051d392fc69138e02805b00b487c4b8d97e244624b3cb8512ce2e3299ac6911be13e667588125014e269a16ed73703ba16e215bc2b705b93c7e5c784589d6306bcb5a80a09d3b3a741ac83531e3d3a7674e834f1d61078e0f1954a9eb31a4460e49b39366116a0dbc737266a06dc2a54f079eb23e641a68f06a643025404b86b8a5e31e3c09952e98e464f6296cc42f07753ace759834f06a63a7a962c6850d0619fa960ca7114ad2e7e5cf868f17b5212e1a9884aa5271c0c29449cd8dca27325bdcc6f16f54a0e2f795b5078a402a93fc7270e523d3a929c7270e523d4a830d4f720c1068e0d19320a473163c7ce93a8a463207c6fc86932011487690e8b32a44f1a4483f521d8d222f6a803c65f06f2401a900d5312e5147be32b8bd4a00f14ac80351db8de6439a857d0af23254756b6285b89a7711dc24d4b0997b60f0c5d7499d86b22c22207c53323dd10368ed8d3b081a103c8ea42d1a81a267416851f7845e2c028f9d103048644128edcd3b23b610248fb51ed80460f728ebcd67091a351269ec075093d34ee8eb91f3081647ea698c4830e8d2fc6b409138939f34c469d8bf12a0a34f211ac9cf046a0aa49c5518b8aca32125e9d18b17a546463cf95db2afd3f6e0fe91e72d252efe5df8fda9fa7135c03385d6963f3f4c58f518b891a2e7a5dfca4d177d26b64d691c08c0b46341ff918a8c07180c30286072745180e9b3860326dd45be3cf84aca15f4644204918aa15b1e7c311957e8d070b0c13740618d021a0c030877a8afb15f4585504da32648048be4fdd807e0f722becce119ca2f9c2be8cda9fa34644201918c9f973f2c1cd4fc9812a3f227e5cfcb1686521c24f4fc9814a077a6afc79d1aad293e5278fd11f923f7258fcb1f0a0a357a825c4770b69071e06281c697ab4ebc8e24bbf97aa145c27e8bbe97ab2f54282904ca0470f3c24b4fe3892e3c8a7cecfe31f392886aa095db14dd15f62b180f3078628842be501f8caa01927fdc48d201d3e7682590770aea3e727f1d2c529523e727e5c0a929753f061e1947310413ef6a0b954a88230efc2084fafa2d222ce45991649f570efc1f484109f2340842ac8c989e77104c03383cf106225c401c800505d201ec04b80bf087250d272ac51b0a062ee23abc7570aca3952607cc0f0aca155c60a4c0f981e15646e54f2b9e76159462c4f1b80460562740cc3d0ab23a02784cf09185e15546154f098ac615647304ed3987a158c7374e519d36407c2ac8c929bbb12cc06783ab0a9d36ce0058e509a9f1bc427f90de8d8f548cb2388048943145479584a1278915ee2bd86c69a57143cb534c439da6310c2ab8c489993158c6264c83adee3022614d51b2581306e163874897c34fcc7514b99aab21c325c4cc1b01ee37725c1c70d0d8f226444d886d0d8d2cf63949478961f104c1e782e9043a001257bc68d0d61184e2e086990c2522ae17288aa93e71cc464149bbab7e1d32199c6d925260ccc3a4491f923e14542818ffa923f3eac27f8fae91b737848cb8d5690271c2432e47838d1a361a3abcc290aae30ba336c4a915210d4661c85591cfd045e1a88117061905961a6968302ca326a2bdc3bd2b2112c638284579e421b821e3c56528f10e8646d845685ab160c36641cd879e5642077c56922dd033e259902301410026004857b17c100260e68d4f001237540e64009819e07342bd80090de6013c38688990fbe226c27987ef0d1a247c6c28a5b041203b4b09959701af1b8c06b850317324ec45da40d797064ec45c44009839a15ec004804f0de613cc38482d50a062bdc06b8fc0801303bc2bd80cf039a00244dd8bb880131bcc027870d11321fcc004834113e503be2bd80cf164e2de4a6a8b0e81af1c9427987090d123744a2783bd0ab256b47de85031769033e1a381cd009e19b43c18e5f0de61c3444c87df019e5a2c5d740cf8e12035a004c6f30e1a22643ef8a5b1b0a00c444b87e905ca1d5443d87250dc61a242df93251ba2082c067927f28f222340778f1b0ab20e843ab80090962204c28183c68f071e0c48fcb3d0a06) (q (ReplayFast.packedGroup 6 0x359c69c8d110a2a475c86b94788603350c13593a5092e2494014870909e61c4468488a110ca359c69c8d4521c2475c3d986b121e6159c6bb90d91a46391c32e426b80520d0c13542f181e22d92135c26b0e120c640db91c084d7250c0148d430e1213cc385831911321f7c697833d200a09ac17891972bd23aaa178cb1d1a224814600426b9c322d2c73b8115225108d669c8d1119fe300428d8ae68463480c86e4207923e1a4c3a441b7ae6a21120c9c1411cfd00a63848009161a051c11a802901220c541e783bd067e0dc44a491b681233f6c88b865c8053358c0148235067e1c2418a944706e246da014c709001208d46b18b0d067e0dc41de8d432ab200a438588991072403442586a1242a20a2036c8290d760fa40cb40298e120c540148529238100a63848315238200245868709046a171403681470cba358caac8d430e16225c9e78fdb062a00a4259833f032612cc00486d901ce0c042a786970d4e02420c9c009028e3f6c38483151ac608d419f83711a862aa4b82829324d22c8468291b680db00243848235028e19748568d632ab2350c3858897279e3f6c18a802909662c341e685c50f920cfc1b89715004e5c6cb42826b040e10b434b862105c60244acb956f01da06dc2b3922325aa01b470d4091aab20dc426a8f9917f249a48db82df01822a9c42a40299ac600245868235067e3d54384837104f20ef40a385c51a8655640c992c728520bcc0af942f046218a431083152afe25244f983ab0b265a74ad28b8f272649449b2938f26364e5c86f8029033e011c22382b50121064e0048b0d079a064c0048b0d079a171411a87c91ac60cfc0a3826705e20024b8a80270bae0dc42e2870909b2538cad980dd062e1c1c55493912afe215421890c315350bc66b195591a861c2c44b93cf0e12002411a82670b8a1f2458683cd2e2a0c5c26a80270bae358caac833f06e2051c6a18fdb0cba0bc436c962f06021a5c5fc9269236e5c4c3cd92c085e313541e68aa92afe10c47cc80a72e810bbe15787b68513012463b86b0846b002458683bd028e17146a1870921a60c547ed82d911ce445c11a95dd07960f4c53a86970c420a241b8894919f60bbc1b98f3285df221c6ab876118090a262e2971516ea0bbc7bb42358012434c0a38fdb222e0b643848315161a0ef46a18235051249a49d289df0d7e3452144c009161a051c86982351fb6445c16c8709062a0ef46a192690e22226441c93a51abd08d600481471fb60b64384831524d2002486981471fb6445c3848d43274a273c58f8009161a08d426a88e707aa0f342e297151d620d2417782f0846b350c38490d30012051c7ed91170e2222643f987df161a0f5423582d9062a18049ac936b05124e1492c81eb191644c411a4bf9a50e2c82473d0d30012051c16c8fdb0e120c5458683bd1a86239caee926917f133ee9a9936504864e025fccd330e22226441c8bf919f6354a6b1c00921a6051c7ed911699172c341e681470b8a5c545ba82ef0bae2aa2473c009028e434c7ed8709062a0b646a185c523fa239c93493a51aee322c3d942ef85de43e26accd492762358a67dc1112ada33ea5fccbf902222fd269fc20d1b09277e38487fd0e1a22643ef883913be1ecc4e7850f1aad34563fe87b31a29277e3988d3f27d2143c6ac89de9abf1ff43618d5ea7d333d43498cd09a7f336c3498d3ea643143c0244ba7885629d45d3932108f250aa958d03120320fa47dc5195a56220b2869c0092197204c0a34f3f882e465272ed0cb2afd34be6c38c1d1b424814599428986e20024586846b1a86434c9ac9259272228c452b8d2f04fe0a240358e5d0d623b7479f8a5b02da4fea103cfdb040d47f631193e92afd465634b957ea1f3051c7ed94b884631c1c11850efa3fa3c5280bc50f0221403629384352c7d1d863b090569e571a3c3488d9299c3537444b86ed0e463384918944e99c33b5c79588e912c6387a40fc81f19c1350e31f8147009d34be5188a571d3a1a4c87c4d159a2a405ca3c4d278a024032670cce10d26350a122d17f048a4652590cb21180a34bc68a90ef1a4d5126b49957f04de02a44d354479052140c35d5435a93637c29dad3b51ae950be2e293c4a31f4f74a3d474f8e9e09d26a3c6a32d252f2605384328287463c0a185b885a32f2420c8ba08113002c1688089081a002a601cc031a8e01ac6745423a31a090c8d742f185e2009aa0fc5cb06014ed69da8fa4a83b18fc31a96e2a22f171438286a306011aa635586a90155234612c928d11a2445aa0cc3672cd9505637982eb2bdd5036805868f20f5502e35181fd2e094fb612984172a314fae6d086931db14f7e32e8856896312cc15384b0920f1a8c9ef8fdb120d099613280089ee71b747b94d098de234229efd0ad0cbd3cee41b87e9061d2db63478ed88a33146427f8b6c839b073479d4e73847a3f6c73953a599ce1a4c6a24b2faa524e94bad4749a99e2cba04fc10b013e1d2268dc70b21be226439486c91072131468d4dab8e4e1ca46d553db885623e24ddc9bb2d254f660538158a17318fc84d804ea1630294053836921713b0e7618e028e93029405383692161099635197052ea250bc1328748a72b4e5431a53c5846217f29e0d4fb0e994efeb3786b4a3df47bc0054b9b877e2e6a924cf571f2e492478153b388fe) (ReplayFast.packedGroup 6 0xc6497b46bb9c86236a255c02924620cf40a186bb11d25bdc66a8ce319b22f9c3948565095523a635d8707805248c4b7781428d7700a4918833d0d76343c6778cf517d21ca4b6e46bb8e1200a432c81431b0e083c18c935a8d0f5bdca27872719b9050e014814318c235ac74592310d7637e20a1c029103e3a2c3438a51067a31d40a188e90e0e31d452889491eb923a647484b11dad2526a3c8d9d0205050e0148c4b02862ff4a27491f8dc613e49444687805248c419e86871a3e2ff43948707a89e1bc46ad46878052207c745891f0e12050c2588686828700a43848659005237e48048f0b198208340358707247a13cc0a1491f9e1637e4757870691cf1bcc775481f8686207a46dca8f275a513a40fc029267a207a455d4b52101212eaa88df8903f212c01488e7068a207a425c84b00521c244558d8b0632197c9ad48ab909600a47478f0d1a7e37f2425c345109600a438488ab041e0c64b65935a90970d14a6e88990fbe00a448f884b11b5247e6e79231068a541460c4907ae32390a473cceb1ade5bdc681488b8a2a438240fc81f29ba22643ef87231116239ca258cf523162fa2473cb0b17ce33449028cd291b75bbc3d98c070aca35fa455c33d19c1222ea6e88990fbe1ecc70f8c5d18664814557484b8d223cac34782511afd2116b918996904b143c9e447d9841a4d323e6c7470f9a16da3cdd50b2a2216d23bcd04b0b711d8641c91948ea71ca43928f448e9312941b246c3820a1c945a490aa8a13508c8bb432b8db638e426e42079c8a565cad683ab20b507a6ad98112833b260c28d850718e50436616851b1f9d00c6b5f815880531d2401480311a8604341a0834727d63b647818eef1d561574b7a410d961a0ef40188d43033a09ac3d88ecb1dea3c3c0db83e902190676014834700520d141a080311c3236847558f191d962d9475e851b0a11035e1a180088063035c014819d0062081c6a186f31c020d045f9944f1ace15746a2419d833a051c048c709012100c601880d7868e00a2018c0290db207a401880290de6350c58683450656431c1a0825301ad0cae014834503d200c41038d430ea633fc17286f30e1a225c3f493cf11321fcc44d86e3274a3564af187611d2a34720f4c0290db200c427987d9033b350c10386f300521c3444c87f306820672018c029068e00c20cecd770ec2348a0bfc2eb065500c63a48709028e2c34018826b0cb900c60188029068a350c1a086f30e16228c40788970fd222643f987df11361b8c07d884b104a298207dc6931cfe4ec472d403180520d142e28b0d2e2a19846a186f30e16225c3f488990fbe16640b1870906821b0c1728a5b14c200c43cd8c8d0b0605443ec87790dae211472e833122765ab44dd84bf062e2e3c0c2817f0cf61aa40f4965d24e602b4062822b061e03ec9179331033a4cca422c029161a0d041de8d430de61c2c44c8839040e211439493a51aa64e646a248459e8e3cf490a8f4c8f37350c379870b11321f7c014834506821b0c451880f112e1fcc4228a610fd2212c4b1879a90970b947948f6b12a22dc2422c0291a861bcc38588990fbe2c341a086c3077a1fcc10393a51a3634643b088db0ac23522412c7610f373e9c9a38e048ec3286c75492208d8700a41a083451a861bcc38588990fe61b0c2598e3b1c5a5a0c69481392d5a3a62361cb0d077a350c379870b113220e43498e5b1cd615843614753868200a2103c2070e9300a436cc34500111a9e9718e6a840f1a9c3848029068e051c7ed82d9040d1a9e1a280288d27361c3498e5a888f08bc819442d81ee24643a9870a85131bcc45541fb93aa388a014c02903f60a247658c511a563b9a144c0291c3109ae8e586a30e0a404c5d989a6805300a41a1826b1a861bcc38688990fbe07ec14491970603377cb458c1c8513354cb458c0084d71bcc014834303f6350c38688991cbe20e47268e5b1b0e2a0c7354207863249a20fdc1fb068600a20fdc26b03f6350c10385151d96145463b80490dc61bcca3c870d181a22646e28fa3123d081e135830103f6350c9528f0309e61bcc38688990fbe465c223876083f710b46d08d4304d61a9c14486f30e1622643ef842d060207ec1038fc7092e1b647448dd3183a45e452d848d094205bc85246a79a861bcc38588990fbe07ec52d80ed1142219444c87df060207ec103826b00521c2470086a72a622c340a395970cba269c8098393247110b66a181fb06021c1c13593eb08591c1e3798a0b232d07ee13581fa8d771c3444c87df232e46c444586cb289d10b6388946f0d75081e180826b1a8610b410387070e921d8469f8eee8ec31d8428a804918ee51e46c84761982e366c6e685650de61eb4a3c80ed0e4e565c6f54749892e1c4444c87df0d763a246f88dc51ba61ac424690d6840f09ac10383011c02051c7ed842d20991c1e95281fa885b09ac24b83011a8613cc388889911421f7c432842d0d4e1aec36c8e891b8a374c24684f30e121ac418c90d08db309ac6f846bb841a465c445902a8d4f13cc13587091c02051c32e844727d6465c6e28dd321c2241c6f285711c09111e9f591971be110b627981fb8dc6350c3888899085a395c41282890d621c947498b0d077a3a1461c8d871cb612340fd442d8e563a1461c8d871f46396a180c26b124a350c24b93a50602)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31e429a43eb83f605b42ec86890e4a5bdc6f08da307d6307a2ecc5bf0e4a39bc34f8e1b1c620bac48f8e7a83f70d0c0fd96f71b42524c6c241fb8bb207ec749833d141612ac95d870d113221b42f390f112a1179e259842b240e5c6c1de80212756179a2ecc5d50bb21a2c8a096f72dde3392345c33d02da1af4b7b868b0f62236c38646bdadee368c60f86f30f5a03c459b45d99d2617646c3468b8d461c14809879f0d7917660b684ab067a3a6434883391c6e4aec1a8944e8b9b05b4144c9cf155a36120fdc28903f65bdc2ea85d9266a5bbc2e690ff006a290466d45d98ece292a0fdcd8705123a4c348833d1cc612ac37289a70d1626ec1de86f30e1a513c44c88a10e5238dc0fd88651c4e10aca1888f50a164bf45a986db00224b12144c33d02da12ac2ea895b2dee0a244a485d906723c545c48a0c8bb31764525cddf085a3072144cda31bc20a2460f495b82da12ac2ea8e9312b60ce44a489f294171a446c349f39e121c447358e7f1132129c41c9203098d256e769869f1c621ca44ad49cfadee368a4ddcd791912381c70a86910e5230da4d3cc07184630846158c310d221ca48ed49518dca20b4afb8e37042a36aa0b6c34302da537446dc8990fbe34ba0b6c16d0dda44dc7498acd19fd1ece3d985530ab232f23d9d05d0abe32c23c4c7890aa6156460b47899bd6157c60a47679be2157c60e464d89523d32258c7b329ba22643918c850dda1b946c38ded1b0a0b942ee9569111905b61a1872329ba2264372864d105a12ac3ef816d0b960cf43b385590ac61e2414184b12dee481459244b19c4612c47124789a9ba226439184ab0f125bdc7d884b11b311e267098e0f096312cc258476798a20a0c62d44b194ea55f434b949c8507537444c87f31436488434b86ce82db1c8ca6e88990dca193441687f30fbe0cf4258856305061d9c52d96f7240a05b44478b248ecf1c8ca6e88990dca20b444b8e6b1c5a258c1a84283a9ba22643918e192dee367c7d882831b1912c62ea8c392dee12c2326c69129ba22644cb8d868963302460380351b0912ae2ea84b10c9e12ac6a244b1896201241048d85009208245b685cc8963396c255c049041212ac347864d0b9912aeadb868f0092082446d85651cae390c25584b11879132e1738ad4896301241048a9511b630d4258875689570124104868f29ba226443685ef078217346134049805201248048049005212ac4dd84cb141600a402487672c9241b2265c9cf137600a400b804918c212ac80087670e12132c18b81e10f1242ea265c6e311024b3cb2490e3288240948228efe89571d9c0248017005212ac2b284cb134e22ac4f9895114171c9c82f49518dc62204a20895093e7002438485832ea25b824d3c0290092269a4e7c02900923a2a265c4ab0aca00a402484cb0ece1b8c39186b311523a2c82789cf05ca0d4c48349cf8052012478549bb809200a48274907a79e1fa474a47678052012425583c71e16413c4dd8b9e8c7b226445187df0fe6203c363457b8e123abc51c44cb802e00a40248f9a895701240148cc088af0f1426543a789660a9c22b41738d160e9c31e86b080930124255971902e6396a255c1730092193c3b386f30e1a22643ef82510af60cfc3278d7f139e12aa2bdc0290dc60f1c2bd47679c1a2db4b7741738092193c34796ef14161d9c39a89071cae1d5c25881728ecf282c2b2868f009227ccb77864f120e1d5c6108c3d29ba0d4c44b88a312c6203c6118767067e301a505c68f0092193c34583c10f665bbc0148db293e7012400b89f32e32159461249f38d1e0124b7789f30de60124347864f002e236ca27820f0e5235ec19f8e1c93e71a3c02480172dde3822024cd4500520124326c64d03d9012634780291416292c2e680490aca2fac01a833f17da0d345778bf7022a5052024c68f0f661a2c1e089f3009251e24f9c02913e5292e00b8a0b1a0e005c5f785650d1e5bdca3c8cd70e520cfc68b4a0b8052282c2b28be894171a3c34583c10f6636ca4f9c00b1d9d1a2e3718b830d821afcb0741738aae1594347801700521c240f686570782005420d8cc7189e32bc2c180a1194a0c5c34581af02e50f1e1e38e8a93bf3b54a5b8afa92cf3fcc4b349cf8d221a3c6bf49bb8a0e2b9a4d3cc6117b6254482787e70a0e4de24cbc7df289634ba4c1c7b3074e378407b8c1e874f0e9c35f86cb131525465ed8cc11d164814785468b8d162c024a4cdbb1d5e5bdc72f493189b23efcb6384d6924b03d456748e9879e3f4a199c2030665207e39695fe876f1b6c1db43b988fe0ee23fec4b52e9913c637f84f081ab468c7984045808a0352098c55902611dc61bd8c6e84af1ba43b841a584ae06923a8c0a918a51d1e0b18750866f24c419b47079f5a565a343cf1b13f1005e40f80290d0e0d1400b46bb94961d1a343c709009e5b84a05941c8af7275471043c78d1e396a00bc343002d050eb7b8ce6802f050c01483c724621aecb7789252dee337c6698cd90de61eb400b870d0d0e03b42bd8cda8d7733fc72b8d870957083c46d43c78286207c014833d246212ac1e387070ffa12c4b7b8c0f0d751ff63fe96f70d77335459e8cd2878f00a4918833d0d7633bc6768cf517d21ca41e346bb903e12ac382802924620cf438481431b0e083c35d84b11cfe3cbc7168c390282) (ReplayFast.packedGroup 6 0x47fa48fc5a5123e25240949127048e448a4a4d193048e46ca48fd1fb025244e246dc1fd045a0a92464c00f23d922fe45f913f0ca241ea45fd13f1ae122364de954a91070aeca29486fa8464d3a02fcb11162a2c6402f8aee90db0b14b5594528faf11ec1fb47cbac2e36c23e4c47914dd1eee1e785fe8f5b104c0144789a4fa0bf23b3cd6b059a37e23afc1c52b3907be0f782af298d1d569df8a6e8deb589caf094528dcb08741ea89448d9b172410d85fc8baf1b6c3e485d68d7b425426d46ada1b6437a34fc42b2bc91a2e4998b048d1355041d883f707661522337c3b1251e51f422a464d8b8a2e9a31ec3bd04122c3231ac5c5161a10ac9d746118a8216422f3c6f70dea22fc30842d38b8a0b4a2eed44501a517662e28a748b9b07d46a645bf84764f7458b45a7a88605e22c5d4c91d0916067cb855b1f0514d61668d868a331464a518ce68a33083c10a8cfe896326cc24b44ab8d22339a144c28916160844591447ba12a2b7a220d0952345108e2c084230bb50fb683a855d201d03feac880ff01fa1dec96c43eb878633f219dc7231a6d0c368548a9e834723d40d18d3d28610c0601c8b5285e31e7c7c2845a85a710ac95c42a9a0ea3fec7f54289842a5252141c42b286223d4962801116a509967428e2d1cee1ca46a7421788f642fa0e1c001068e070c2ea81ed2a42146c28195792dee2d020e1c001068e067c2ea81c30e123f7a105d16f08a907ee0a881a48387193c38485d52b72370c5428ce6834702a421281a304e506f62c596608347109423c8454833f0d14000419b8bae23220c9ce83276505ce0b981a3257905ce0cd819f25ad05c62c586ad0d9905b638485d50632401a0a6c42b029a15320b4c02510dd005e110801682cb10ac722413b9872158c7354015ae0207f431a4001aa42000400a813b067e1bcc3868997113101168d184b32b2243a41ed400182761bcc38688990fe605a400a89f11b0a5bdc172804500021b940b6925302ca22342ee85bd289e15643d98ded04ca418a0b2c17102ca19347a941719f1e12a47c5416d82761bcc38688a110ca22643f980151b0a27c40b480450956000400486e5067210ac809816d02e2059465d8f571e9a3d8425987bb09fe0cea0b8cf292dfa3e5a0b6c4ab00120ce43f9821105ca1bcc372872b0bba2234251957d2d5e159c09c92491a5a059428c965a82d3005409d86f300020024330870d2dee361444c821104161fcc3798c6b18b64ef41a68c9b05a61d7a00ac13b0de600043868899008a12ac00486e502d230e400a816d06a257e473f40159142219419c842b202605b471d8e851cee3a442af81c509fe00547c885a682db1a445794169800204ec00484ab18721bcc38688990fe638ec716936703265a0a09dce19027638644a18c5109960bc44c5404580020024255804502d205b40b8833f051105c62558001001201140b4816d0de6000438688970fd20b943aa96f71146203c9e788990fbe094419f81711b6a269423195171236070c46b4171adee30720b6ce99067e1bcc3868897279e22643918e3b1b0e118c48d8c850ace1a5cad4835082d3011470c813badee0cfc6d04045800200240b4827902da05c437982e51b0a27c438682111132225c45187f3279e1fa44078173008a05947b586f30eaa545c48d88d708c650b405a82a908e206f451187d6808b1bcc3868899112e1fa44f88d850416085c3728f291f4e1fcc1ba87290fbe481417286f30cc20d641419221111e3a1c18685bb04c204ec44680450f9505ce00086f30e1a228c40788990fe6361410880090cc2295c635838106fe02d462b8c5a82e305b45cc817118a23aac31e8f1882e3000475e416d80020024255869f0e1a22643f98e1902da0c047169683032630e20b6c0091c7a3874b868173050604e4942416980020024255816d0e1a2264451886d0fbe1fcc40781692dee28c40fd89f11b6a0e041f58c1d02ca05c42588dae87d727c4b7b85d526ce4e2c60581710bce260a0fdcda31812363c3638d8c82d300040b6870d1146203c44c87f3112e002425585d51c3207ec0b98c391c5a5a0c1a68f59070205a44a841fb8fe607ec180d3671c5907ee71e8c251c3a277439189631c6905ce4418e3c82db1bb437989cf0d3d0006a90834302da5bdc00086f10de6365a000c30102da00040fd86890e4a1c24b7b81731ba21e241de962882db000418081fb0d121c9438492bb1ba20ef4b1490f1289d027e6118259180d00061a1833d02da0c040fd85bf0e4a1b9400086f305ca1c346e88899077a484a000c16d060207ec3928689095605cc00096f70baa0fac330800b0882365c2ac8b3b1b320ef404f43eb8b9a05b619e81fb060205b495d86610956374434483bd0e4a0004a278351013f12cc2c195912d5a253c3d7809e82db0c040fd816d1c361a7c34487250e1a3744a2788a1077a3a043c995912b5a39ec07684f3169e04540994301867a0d0c0fd86890e4a0c041f585352dee176437982e50f760fb46ec45d99b3629046ca45358d121c9464186f305ca523c60b90e718210fae0fd83010d121c944d38e6328f226ea180c1fb0d121c942ea83eb2dee252438888990fbe0c047d844419812110461f43eb87d612ac00081fb0b7e1a2433085d512921c444f988990b0621ec4a787af2162176c20b84230cde)) (q (ReplayFast.packedGroup 6 0x48925c7c1d3170b160c5d982c90e950b6e16d8c792af52d062bf8b4124d12e0e11f8705133d272e4e5972328e9111e6ab84471dd52dfe7e6858e96f714b421c4b7390ae2c725a9d4370a952cf6a98834312a12cee24680b08b1714b42c9458185ca4b2c52d4403880602c222ecb4303bd037e082810101be135a146cfef167a1604146825916e61fc41669048851b11741468e9288bb1604146845c8b0334841a0936e851b162c69083410b020a349b74581a4aa2cf46908f0706823fbc5a9936f0b022cec9b387f5288229942c54b4fa7a64afc25e428da092171492a8b53167a1cc410695e90fc61f547838b6904a60a34166858088bb41245a78b53167a11742c04b738b022d4e1a28d20969f40d42ad9072967b2cf4a1a4b418e321d748264b3d868e348259dd02d0ab641b20d2ca01053217145b4826d07a6069259bc2091a85297e3988a5f2d412cd614c85c516d2099cac583d31ee92c9e16c8221269910c601195c72b2210c2592c7030a4d2c8e381871a86ab0d545c28c7101e23902589cbf519ee03c45894b21868617e492386d50db6051cb4b83130012234c38e8d74963f329c1f48cc4955b2ab4b3147718ee22dea212c4252a8655fa58cd66b0fba5134a5e92d327da4fea462c6e71189130626096928b4f157c07892050382169a52cc2eb1b4a0d643fa87ed28ad275643a82e514b11dfe37489d4811f11342c988fb092e52441eb95c7011e56aa1efc0f50efe0f7a58bc5f507ad262e4c591ce962b21bc82644e189c24b72588c6db0dba03aa582c115160a1c648f08b0b87ee008ca879134960b47941fb80232a1e44e2580c4cf07b92bce008942087b3003400f83d895d33f448c94ac39e2e28960cf8f0a920314b42c74885871616da142d35d27120a1492d422b9a0208ac74690fb1b11178679180b0845735b47468dfa83db535ca8f40b181623fac11581ed009e18fc0a382091d961bcc2f0945911321f7c5308e4c8bc302c40db8fea8457178479b80b11c9a08ac63e8feb12020d1c4424901a7e61f9c45189430e1922166e293091c9917862f0822b845639323c4c7331586513a115c0b11fd6058c1158049041202c47f58ecb0d6f06dc4e1422b910a08ac7f080b11fd60f3c85c822b1fc20f3c0588feb12022c3410486b709e6137c7e280ed0de21e2235bc0b11fd608ac7f083cf12022c3410486b7113924060b1822b1fc202c47f581cd01da27c4765488d92022012442cecb1f7203dc0588feb1baa0e92115c163016200047f540b1816231f47268ecb05ca08ac5c892050fba1fa4a2b8fc48df30454a2b92ef0fda159c404959a81630d0479b8fc51d960bac726822b061e3f8469c8b9101620942115c22b1fda3b2c1a98359111a3de235bc0f11721168e37c830b2b762212187cfc5057e3f941158fed1d961be47268b91022a0c3c6e28d3905ca08bc73e9196861f3b2c5c88115057e3f941158fed0df2393417285a3061e08bc69c45a397223b2c72687eb0fbe48142d142bf8b860afc125c7030caa170c248909707521adc8d3422b84963de4115888d867a3cda125cd39111a092c6e2488d84560cfc79b45e1868231f2286c55b01ea14342b587df10722232115cecb001608ac32a8fe51a7239345c886fd045e0b9c57487dd0fd21782115cd391c9a0b9c18f870100163b2c5c88ae90fba1fa47e286ff28ae04541a5830f28fe08ac1178a8f144a3f922f0c5e1061d092e1bd8ecb1c9a1c040059197041a0b34ad887e30c7e19543e1824b1fc92ba6af488051b8a03c42d14a4fad1a485a4dec3592a7d223617c86d115d121e6346825910f2201222ec2cd08b91d9eb8281fd283d1ade15080a92ab5117610696192a4a57a2159c2b300150c463b38f9a858f45f48bd840322ed079e163845d15e612cc18884df0a3e1c644de888d03ce12b40058a4f23850c4626786d70621117625a86df0dae2b2ca09848122d626f2144c28917b50b1e36b871b0dae50cc4de8af3096a12cc36f86db099e469c8cd8633058e11744b893d50d6e0624005445d937a469c0f0954b08ba10c4342834706820f82579caef099e1242577c6d70caa1c6a56ad2b70b2616c24a9c5830966565c4a98a012aee477a567c319180643b2566d1af23ca091c8c64ab38be608620f5c1eb2262090cb87477198ce1dc40e08f92955f090c8d54aad9ff2070478e8f9692b7479c4ad4a959bb62acc73249f3a37a470c299914292bb27cc4ae90508ea3013c376944e8c6b4574200915e80f30d0421580790c6910f6a8c87512bb101f619f8ead06860c54b938347152a1e7c94783f928fa1a241fb8455012e029c77e80131db605740a0807d087a4c7a54acd131e223b343258ef707d20d0c18a865d27412a3e7f4941293df1ba44f74a83966a09645b94a578c46576a0d1c42b05320d0403c81a294a304149454a4ba7ba501a4f9c95d20c1273e4e789f3164d21be4378a4b0486508c2729122949745dc2729120941b06ac0d6876a941758c45059607025a447a505d71d220127ce1668b3293bb377c1668f82939f0b345bf43b5876a49d2437c86f09ca449a270c4e125bd26eeae282bb29d104ae095904c93671daca2985890d51269e68295d2932f16ac3b4854a9317472420191cc930735744b1ccb71f15256ea29919914dd2546054952c929347dc57a4245848a) (q (ReplayFast.packedGroup 6 0x39da0fdce9903a23a4c37681a51c5a018c735813d1cfe1554726850f068e07ec33190f283a33a6409e8e7f01f608c4abf869703a23a640318e6b027a39fc2aa83bd29e639da118c417068e07ee74c81a51c5a04f473f80631cd630e40a092d310a61fec4478e1883a342e4aaa87be834b0cfc1a080631cd6236409e80fb00c6069485c8943077a55ac35341a58e22228c407833d1c76361c16794f119fd04f609e8e930e4a01e44d4804f00c639ac72d85610347250ca27413d83460d0c73b80790d2604f474c872300c6493c73541a3827a3a6439180631cd601e472d856103461a4c71f41a3827a3a6419f8e2d034638ec0318e6b0ace236452e41a39cee04f474c8e3b13b603ec03c8029067e38b410d821d1eea1bb40318e6b09f251646e088990d2e152c3f996352d2504f609e85832ea23a440d18343067e33fc71d8e2d0ec638620d1c13d0b065d444a180631cd601e472d85610d26068c7168729252a513a0d1cd8700f203ec09e85830b8a018c72d80290682280461c8a6b022601ac118413d81f601e4014820900c639ac72d85610dc6276c647813d067e1a4c6c381a52a32404c12981f71d221bbc0e88f752a8a30e40358a49051e1b243e9889b10761c2c0d184c483a3361c03c869301f600a41048e5b008242e41a085ed187222640359502834b01e409e833f0d26018c7428e6b1cb6105c22480b083470ef485c413d9c5a1ca40318c8f1d0a03ec73580791cb6158401481a3217239dc378813d0e16228443281a506861b3410e8e3b07de110c3af85a11872159c0fd41a59c5a1ca472d86932c91068e1de8e77027b018c6478e851cd601e472d8561172101e607d80631cd604f42e2842b04ca0a340d281a3068601e419e8e77275e0ef46a188251c99068e0318265051a3a1409e940301f6176434b8e6b1d32068c1de830d1ced069609e940301f6176434b826b1d3237040e88341034909ae0318265051a3a1409e940301f639ac73b9225113220e490a83bd00f301e414c426584d638ec1328e18834b159c0d2426b81f604f47268e770bb217145b482c300c639ac19e834506860a0caec813b077a350c4124265827a500c07d85c516d2094c2ec869727a20d8474c8e2d06820ce209ec0631cd6236409e833d001104f600483451c5a386417586f30012013c7498063027604f474c89050f3a0d6444c922b110d04f67168e930e4a013c0318e6b0dc6276c1a18d870f0609648738e850b06253c3d78e912162170473b85db094a105c41140fb83863a2a031c0b101f63a140318e5b027a099461c8cff094207143044265a532018c09e80491872396c07d8e850aba1a4c6c38a6b00d64a947268497091a4294358413da532018c72d80fb1d0a15741a386930682099207dd40300c604f407d8e7f1c32250c1a88e99054e160c1358e771c9a2d2c385889f112e21dc3f48843078e0d2ca2b84f105c60fa486787051d210f1e3a691850d2e3a4430b8cfe86a303ec73f8063027a00a47bf8351067a39dc70c8e2d1bee2d2a1a8ce1913b638ec00493d106a6171434b885d0d0258742b3825303ee009c1b08a011c5904f67458e19033e000471d93c3112e1fa45a583411cee57f471640fb80c6396c2ab8727128639dc25480fb18720124a2c90e311321a4c4d483c7109a0cfc09e426b80c618fc027826b252903ee4a1852d00c61b8ca2c889b068e03ea031c70900c60d441a283a3868e050a1a8c3a300c70f3c03190b92806250c38588970fd22d2c73b8345068238ec71695fd1c310c9624a947680c70f3c03182991cfe1c9c1a889432172500c23490de827b23e471684172745018e09e940300c504f674983cf21720c943c183430279018e4a183cf21722d2c03187430e15018e1a88e7f039a03b41e78c39088225c4031817902ee06fc0a08e3b067a38b2304c3431c7511a61e782991cfe2c3485c8731187204f473b8943067a12a43868e2d113223e40a0884d29b504f671d813d1d32250c73b83cf0e621c340048897279e226442682991cfe15d425491ad1e7e14da192c3a308d23a6409e8e3b0686361c2598c39079e5bb419e82992b2213cc7168f6521ca3a4c027871104b2105c61b88991d0a1fcc43d85830ce60c942e08e9088d3500caa486b31132225c1a8887b279e12cc0008e8b079e562cac88e9314be3a442e195dd130e040406b92be87470004745426b84d6426a167c2ab187104f661c813d055706fc5a5413d8c123a14155813d06a20ce4bad8583009e13cc4ab874a855739dc36b86d51c32070c74583cf24ae137431f909f169504f6a0186091d0a39dc4a18c390876275c4ec9459124e2264451884d101e0e041a582ab0e96159c2c18e7f0e4e12a488590e30a721e0423483a3028204f4716833f1b0e1e0c16787748c1330e42af81c51cee0dec30495951cfe159c259957d0011212e74983470f05060601b80db030204023ecc22f230d12166a3848507c23f5cb6b42dbaa620b6a327d67b238d14d63748ea48a0f06bcb5a8b52828708840a18df91d160c743ec41438a0e2e9c28c81431b0e36146d04143974e141c0a1851904420b643278e3b0a6a2e62327cba70a0e5bda0a1c14319fd141e5d38221109656e418a8dc30fb2193c5428b1d0a0e3c023ecc2d906221f646b54ba785b24ed4110822b17330c749a64b91acee) (ReplayFast.packedGroup 6 0xcfc29381010c060cc4115411381120134b2e8113176611e40844113acba160c36b8549212a27e2084cb850d6a2eca044c0890dae060cb5640898b061d2c04080890362054c8c140898b061d2c04083412aa62e14026965d0b0615347198bb3009a597423c8b850b061f340a6849a809b26dc2c1804d0112075c0bd96ad0a9a1b5c5c28193171d02262c1804d1f4202040448f7d165e1b5c4cb4089809a074c2c18fa1136e0db40ee86d70daa1524b5681ef0b624a045fd836b0e9a1aa456295bd0212044c32c808883df160c0ee86d70a920ec436a804d03a63e8404084f30b5e0c5c08296870c0612b48f782d11f8a3b347278b9318fe3f0c7bd41dd809a160c7d080812eb62e145d990c3020a5a1c1d381810d69074e85a810483571dcc2644173854a0d22056c189016101f625680b0809b01f404089b70b0602b43b5874b0e9a1b5c2a496ad035e069c0b986a9009a5534b7081ab0cb25c0a0d5c0091e2d05ce05685830e961b5c2a483b10ed601f404080c3062e47ba056c07d0102160c056809703ae030caa98173216a28843aa800b06720f5c32d818882e702040b8c33f028502b60d58081136e160c0568b51059211fc1b7839f03b902b60d5807d010207741a38583010229bc0a1407d8102160c03e80c1015a0cfcaeb874d057a0d1c861829e815b54f49e0407d8102160c03e854d0a92069c36b874b23062e145d995bf02a6546486186b480fb02042c1807d0e9a2ecc36b96ad14de0c5cadf9693001206bc05685af1ea22f92056c58300fa29bc2d8874d01022ecc36b96ad2b7e5a4c056811f8a4e48a4ac840ad8152430c0a990bc80fb02044db858308fe047c0b881d30d6a198419c85c5085e0fec283829f012602b494080c3017601f438090b50ed6460c478832f0e3254ec0b98609240607ba03ec0930672020418b807d005257ac32e885717aa34e20f7d0dd254e4a7c95192ab08ca09f40f7407d81020c5c19c807d06de1d0419f83a705c101f604083170a0e0ce403e82a685c32d349da92a2854f020418b823f27be2b3a03ec5c5054a173403e865d2e062f54ad1429f936e160c3da8b51152e5ab20b8c095170a1b5cb5680a5142e02064db8583067a02040b881d903aa317c0ef81db0bb602ac3b5874b0e9a1aac36b96ad053e1da40118433054e16c40ec8527039a5b8432b839523890a9e040858302e20cf44db8c5f0ed616bc486897b086a47020b8c0810686160c19e95292cba0d140b88a6f17661aec3a686d706d205242a481590216253c01084c305c25a4c218852682e30e441a28583129e05c4a9482a70a4e0e9c3a096de8847191c05842a78b0659741c88345067a141c04985db129e0a9c05f8f210e0242d43b586e1020a0e1c2a383c7954e1a2a1c8c583068602040a4876b02e25b7a175c3390d6905c6b2e8343057a22d2040c583067a029c040965d08e60d142ed408182e2029c04b80a90686160c19e81d90846176c040847308fe4b0c0c985b10e9a1b5c4cb838f07220084b1392bf00920baa168d587005109d610480ed0f59081e2cf8b6e833b1204698405f868a017a086d3f5071e1daa02fc34309e6185c5a583c7040e565c26c86db00be0cf42798bbf15aa0d0c2358be5005255e40ce810d041217d49d7806b009e498c6c2848c80bf13cc30b8343078e081c26c86d72b2e11ac3ac93f50caa21b42fa8f7107261f5c19e8f2f072a017c499886f15f9081e1ea84f30202037419e82070e021d642f88ff0840f0f54080802109e65bcc1038bbf12a6431c3419448840f0f342798207086e09d40db82d0878f13cc26f84d701be1b6c4c342d197c60f1c1688a832489185e8a99613068a0f3c2f984df130e037a304c31310da461a301c4b30a9656447bf89588bf31954591418191ea12ccac881812d5d17b6a0c851f03be42842dc858916ed171e0c196ae8abb170c923844924c9144e380852689e3149ca9444c38d0e098a1d6c4b3075913061aa88a507d24ffa250d15f024e44ba246cb6308322d6a242c3e916090b461688be288d300f4a344449ac7617e2221c20d26ad10b62e385fc87df1a6414243c797425aec583435182822c62175d269159d0b3e301936c853336746768cd3042a3432141c7fd219908ae0048315045645c2135c5630859099600c92a88463172c36741df83b60754a0c91cb015506b60d681de83a3538ca1b84dc8347123476c415fa4ae0f3c033832a827b102c88640fb81e603c470740cb969607444a181a502be38ec07d81a30b8a38b40318e6b027a39fc2aa84a70a2621f438794591872226444b8839109a1fa41a386a7077a2c349d784171c3214dcafe80ca82bf03ec0d281d103460d0c0fd815f1c3107ee35194192ea21c14242415f99fe0d0c0d180fb1d224a54739822f21960d140d28e2d027a39fc61c814101f6068c2e281d100c639ac9d792bf29ce105c0af92d324ee4c1442785f511364bfc26187108347013c74981a51c5a018c735813d1cfe129c37181a3109630e40a092bb0e1a226442692d30cce4f8470c41a380c639ac09e8e7f0aaa1c9c0d141d180c639ac09e8e7f0aaa1c9c74c81d103f63a4c3c1875083f7069474c8e2d03f60d6470c41fb9c323a6407d81a51c5a018c73588d92a9250f444c86970fe613020e8c1fb1d32074402794dd112e4f3c09e8e7f235a)))) (q (q (ReplayFast.packedGroup 6 0x11041d744ef8ad232d2264c4b32b2247442a744c38986291c094912a898747cc88344ab9e1e0fa477a42bd857a220a246c57f0135119608a912c88af0b94a2f835314fa090c2d14437a7e63d5a218c2a3031a44721f5c2e5284e296a1e0c3cf039a584c01e8384875b147cad584b30b8e05921d3c3471669074e37994411136298459b870c803b170c32a9419049617ec0e9801d04710e7e2de8251042219149164391867a2dc21c2c0df09bd0e0e108809a86db584c014436b962603cc07a8be886d323cc1e083c312ce32040788e5286cb46245579172867349a404d4331ac26196a17dc03f212a040484585f12b65097631a916881370bec1a08cff0136359c12e8b1c862f104c0a142fb9a46026c6b38d111aba0bec69689ed16390bee6888d5d19fe026c6b38b1d00fe0d146004173963a344404d828d1aa605cc67f42eba8ce296a170c287217d0b5e0be88da85ab158422b41dd814e07720b0c03102c10b26071950e85731554a9a42a780ce2c3a14fc0cb1d2d0a1e3528b1a84fb559c66540d981b21e6a138c6e70ec108d627c920e84571c9c77241dd8152350208bc6ff022d055607b84a7028221644178ab881372c7467f81091802020469680f1013504260aa8d770102042469641558062358405881551aea250c67f81dd1aa615542879459113235743ef8839242a20841de8d6b128a0d0410493f31a45077604081551aea250c05880311ac23574254850328b2226444b87df1aea33fc1a083471a4607740a14155806235840aa91571aa6155458e8d5d19fe59c4688415581020c4a084cd1102aa2c72040c345163a33fc60082711ac2156411a822b1a2203b4084808125e909c611a822b01da344452d87dd0fd20b946ae9457006235dc1ac833d1a45097e1df80b082e70b945408d5c8103097c19e8d23010205cc6bb408186860d146b993a50b8a300419e8d230e6202046b08d5d02820d442548d532b0e08249d793f3082e0ae43ee425f84be35aa0b9c2711ac234443988345180205040b98d5c84e3344439a825f1ad60d0c1a28d73274a1a7c2ec864d0c7e1a5c32a8a1b1ae9097e1a184aa82131c8c3938d770102358204dc23518020dec12f809b1aa6429c6bb88cb1a21026e12f8c01037e0424691809b18aa35dc0188d608213300413888070ac604244928d5c84e3300441c88e11ab9042660081bf070a35742b18109050e0cfc673425f9ace09766008d1100fe357211ac2351ae908de078855f223508ae6888c0119fe357408a920501e21f9441f88e11aa6147c072926d03f70e5450541559aba05546a981fb08c622f43f681152b1233fa0aacd5d02aa129427d84ee82ab05540df8c0106a60dec39a8d5d022a15d46b0850706264b341a0837083f7159c0aa81bf180235742ba8d6105ae26c469141559aba0d4c0aa8d670a0215c44e086d109dd05561a981551ac225fc1728cfe82ab35740aa8b3f2c46518cafe41559aba0d4c1bd8c0111ae097c40388090ace20e444d87ed11c24f34af68d531aea348c28f80a102aa2ec20f7c65525c107ae371878883bb4fcc1b282090b760b420ebc14104ba563a0e9c7030caa3cb42fd4193877a2ad20bdc6a30e0a08dc0fd417386b252ca0a9d7431aed047e4e78b1c821f2544ab8410995021b2c4494099a3521c648da408987821a3c3288211021e0942026d089069e3e92018c583010200c43829185009a02840d88098809b013401885271d7501360188ebb0102160c16a9751216a26dc8e586af011202ac084804d0e0a2e3c8c28ec915b23c848cd8f81062613cc3578a55203e18fc3128aa9001612e42568b0115c2004419f92690afa09c4034404d80623aec85a804d0e32047c0828151a406442208fc03105aa02244db87050d5e59745bb91cb0b065d441c1808102a2054c9be404d809a2952084c0c1018a5972044c0310b064614040836d137600c475d8093141a3d6c2c191850362153447d96c9082e5ab425d975106da42d416a869701020224ae583130211044e8a38401229104263008a550c4a461c8d490ed03d645c2044c491001606c40da8a0d165624cc044863f0e322a9c57f8afb07d62c0a044d609290a1dbc0b9404d81020c4a018c113009a160cb2e876b01121d54084808100621c043b58099865e460a018c1130b060134b2e80890eaa00c44db966f2a521dac08480ab017e063cb568b7701321c04569811f0e320f1a08fc18f075a002c499811f171a053666286431981047e0c7868a821306c441a96be81330134b2e80890daa02640844113823e5aac089411f8cba0134b2e80312a52160c08f80930a4e54dc47d9590823f020418b8113009a59740189529136e2b8c2938eb1154e2dca089c5830e9a02045d986d72d5a56fc36a8a6f02260c5c2a483b1058a0b3c84186810011044e089858314de195a089c58314de02043a68bb30dae5ab4adf8549009a597404480312a525a4c08f40898b0611cc23c82fa8063160c026965d1f4202240898339029a041401880a0829b02240a684b302090536089809901123c840a687010dc1053608985830112013419f808101323e8427881010662050a089c089009a59742c181130926042436b96ad029a1d340d8832f02150536026965d0226160c24981090dae152456296ad0daa1d54a9480891f42020417580a50216) (q (ReplayFast.packedGroup 6 0x19bc0be809b22a60a0c1a2839307dd03761a183450532037404d805f0eba0fac255840d253603ec452835507d208bc9af81f3268912ae2fc845d006a0a246ce807f1ac91176901929a881b08344bc911487d701849e982210bf20fdc3ae92bf2a1e445489a91e1072a0faa1f7cacd0b4a247c26043ebac0e1302165c4fb0a0240a214cc0dd08950a0e08295cb068e4afa06ec34505322bcc06e88e9007a584a06ec34505322bcc02f94e30ffa026c44a819101ba0d0c222820d1b3a22b46e240dd868a0a6444a80dd06860a220c8c09b00be01841cc8fc9282e08e4a098b1481bb01840588af30ffa0cf409780dd09a6064206ec06100be538c04d84d70506037416582c707262c5411c8365812a544a165d47d0e06503c38d4299867a137c26c91eb0c7e0d0c1e783bd00be0184a1b9597068a0e545058b7105124fcc3f187dd10e2513414c8aff179a4f9c5e24299a43a17ba127c20d042237e20e3c7270cd9069e146807f2ce240a20b7c115053245f202fc09b1cee071c0d3805f0e061c6c32a8345068605ba126d203220505be1108211220605bc5de41c780be1c0c38d8655209d069e02f87030e361954827806100be1c0c38d86551cee03b40d383bd177a18fc1a2803f02022254a7182110c76182c89084450f820d0cad9838f073209346cb861f06060d920d3c34500be1c0c38d8655112a42547e2819100be1c0c38d8e770caa0d0c2064191a2fa45d41ff840922ee48d48bd416f81e2329a0b5ca0b073212aa096c5f50cb504a605f8039108d03ee59c80fb188a03d461040c3941624cc4a44073933a2bd202fcfc520a604a45a58b590dfa08bc03983eb0186017ca3e81c680bf04a45ac90530dfa2d2c117807307d6030c7e2805f0661030e5ac886d0259017e0948b4b068a2d640398a5b0fc621dc43890530dfa08bc1f58fc50c960ef42f58bb900be21b47398bc10c262eea02fc06116b2030c882810500be04b65e083590721030e94e9373020a1c541e782fa80e7414c0948b59045e0d1457e8b4b01da03dc5d1812d049e01cc26f960b032249040b7816b265e4c0c0d380c2832309040be822d05ae48ec596412d87ee51f426d407380c20d147e2812915fa03b45a580f71746565c8298b59045e1c24039824f025a06441c7929127ee426416591232c661e34424851d0b321172165c061047e25ec7e4424f96b23f14574886d058a2f0419e898b06b22dc20c8cafd01da2d2c07b8ba3025a2484b0584de825b2bf40768b4b01ee2e8c38481af018602940538191047e448cb19878d1092547428e40c3ab2e04b2039d597012a024c11f833115d2582c0618073025b1f1c26c4129a0a60d1412782cb045e03b40308129047a0084a8781fa8253464c096812922aa4a4489142cb9c2203c4623424f9cee3f14829864b068a093c623822f05ca499c10683431825093e7e29053068a093c08291150a223b7c37e822f07d644144368b95067a0d647a0424f9f8a414c325824f06860fbc6cb424f80c203947e290530c9608bc172920524ce1f8c3ee8209041a1f0c3f4824f05960e54095833d10da0d0c6d489bd1bd112ae261904c88870884505849701622f4c144917a88673c3c5ef907b2062503410880f513aa4a0a206c2110a0502e605c947d08190fbe10682fd0fc61f0c126822f1de90c3e1088ee71fea08bc34795b510ea1f1412641c7a51e42ba030c30f038e0184b2183ef1c322d2c08a80b107d2141458592e529c64aba1f7c30f1ced0f1627b80b0861f0c3c030871f0dae0d1426b810522110c3e1e28343061d0f160e380612c86026c1179187047a0d14008802102024422187c3c52c861c847858da10bea0c3ca3e809b0956110a1e2c3bd038e018404d85eb04222a2a198c605232507ce1fb83f9004a2bc20e3d643038e41c49fa964303e6421419890530ae213f49d4954113590cc69fa964300c207cc842871f0dae3b1c7e2833106b20cf479a433191fe135c7db41f3838e590c83887212c86196c2fa834303e6414c6ff8d71016213f41069358838f0d0c38f86d7078a135c39095df068a00fc08080212d9e590c11e809b24d20e5c2dc8331038d0f16b219031068a07ccb2190531e1e33142b1967117bd0b56219971a850b0f14a3982d483e7590c7484061ac86018474885a300c2590c5ef80f52061018638f86d701da13642ed816307de171cb21872127ea0a146ab822f230e479c12082c502fa08f4116833d002200841cd8343187607cc0308de10ade096481c42858b8e0fbc39096430bb6058c1429187045e354a142d1e704820b140be823d045a0cf4008802107360d0c0f980610c121a649cb828506b2369a304ce93175a2e241ac963c8bb70fbc38f80ed0dae590c39085db068a18248f38241058a08f4116801100420e6c1a181f300c213646088c970d324dfa304c5c7230e08bc04d45db868a0fbc38f80ed0dae4fd426c8c9c87df4fd425f83ef068a206a1f7c3ef0bb60d1461c45db87de03ce0798b4a87df0d1425f85c70e42590c07b80f5013608bc8c391e704820b140be823d045a0044010839b00c20d0c0f98b0307de25e22e6c0f718a1171e2d18ee70b0638622d1c71f0dae5a8a2c1c0f516c915f674589f71e15151e89a91f909d2478223dc47b282507ae02781eb1d25140e1068de289e32d2c4028b70875f) (ReplayFast.packedGroup 6 0x30c03982cb016602e431f85bd11de396a080c05f013602cc0618073017218fc146819d032216f40d681db094a0a6c08088370e562a445b641db80e6026c05980b90c7e06741878190835b2e7c0808bae83232f6c039902d00c2017c04d80b3018601cc05c863f03221c54146857d28ca159c2b88f5d246e42020cec09b016601cc05c863f086506467429029122a12940c8906b20062f3c10880f50509064648a828d0df604045e68eff05360b9408a822f1e75040614689fd10e621d441f87e7053609445b240b98166030c0588497017101ce1a2807301660404020948100e604048f584d9024f2bcc3b641018d7a01cc06180b30162037444a84de81bb17e40d6407382021c1c06180b30136049c03980dd1796137c84a917f032217e40ce41ad87ee3f8a0c8cb4b051208445af8bcd15fe2f145ee832702570cfc5b840dd80e6137c0808707024e017ca7180dd212a01cc06180b3013604ac2228211032206761fb84970bc106462fc895d016214148fc412b95e64254a7180c303210376061805f1d0a36e428092e7022a30840e080dd26810396650857109dd01ce0308393024e01840808707018602cc072812b03fa061c0ce871500e617e424b82fb292208e404a8fc923e2282c1528289040101ce02f8187018602ccb4b823f058a0cf42698095014a3f24270815d141647c45b8893300e5067638d91eb0e0608f457984d8830f07cc381862b0e3504ae072812702021c1c061809b00be06740c3812b179645fa0ced291282e556c58a418781364134061805f02de3a1410880e5162a04aca3e85f9179905be27e80b0825b32fc14481c10069049e080809b00be01843ac87010ed629bc91b8f71071a479c58a819d0c46272a080c0610726030c08084b3247e163c25a8127054208e40968af309bd049e08086d70e3612d425b816f0686049a0b7c05f02465ad458a809a825b017cb5a80b30136048c58a886d0bf25064a488238824f0884a9385f509bd0406030812700be5ad4059809b09ae3efc26c8101025a37742a7834308fa4afc1c989312ab62c542fc8e72825b136426b80c30166500417d871a824f0f9c7df895909b1030e030897b00c20e541a180c30b721de4059849b012a017c072834508f6475404d81270bf208fc58a92bf2a4e5a5409684de824f030c2dc87790166126c030805f01ca0d1423d91d5013624c411086d709662c5438d94c523ce0e1ca2940c3868a02cc061812525225ad404980a70b65030e059809b00be030c38185f90e360f5c31f8089024e0d5407d83690a0a3ed2093c05f013602cc06185f90e061c6c31f8089020a02c4094805e81130f5c0828b4b01622e7c093816f01122d5a0b7c4f7255a3fcc5cd4089972e02245d4412793be2d2c47980fb04223f040448b968187030caa0928f0b61030e08280b300be030c452841b024e04a47258fb72ce23b1a094c5052229049e20d88a5169602c45ce8b6117560b941df84f71561030e059809b00be030c24381290162277c09383e90c964b1c086823d045e4632094c061020a07ea093c4870166026c02f80b113be0fa4325810d045e0cc40c3823e821b2d542088b5681870184059809b00be1784963823d016202e41f48b170a120e648ea40b38186018408681ff016607ec5a540c3868604340618345020a584c02f81ff01662d2c04d8129088a0a647058d790a0a049a094cd9d115a39246be410d80c20434b5a80b3169607ec02f806101662d2c7428501021a5ad41a1809b03b6506ca00858f0e360b1c1108129068204bc16d904d10da479c159816f28a104a611096b5035a04a2163c3450c2e04120edc1db068a0cf408281650781076e1a283430442017c08696b501663a145a5809b212a2bcc0c88128821b0d1408641278686018404d839928e241340fe8068821b043428380b31d0a1c1c082805f00c22d2c2808387072a1dac0938571103658ac61e410d868a043206ec05f16963a1428080dc821b017c03080b316963a14280834301360434a71810515e62224b09812907323f2411c904c8253140422280351b3a07049644127a5664b9c0939340821b017c0598b4b1d0a14040948a0b01bb043406e4129a9821dac06ecdb923f102ce1a1812901ba030c02f81ff0136076c059849304020a246ce8299915a02c2100c2c7016102ce06e806112f603740ed83450252030c02f81ff0136159c05981050402480c49c40b38532037490681db068a04a4061805f03fe026c05995ad09be135c1c28af30dae003438d865b0bda165c052830504722c52059c05f00c203740ff83450252030c04d83bd089a0cf41c9812f1c8a2c540fe83eb0b2e0e8405280b287d717b443643a1a282165c052823f04721c0c579871b141618fc1448bdb24162dc214cc0dd00c20e542dc4201842200d41448d9d0ae62a520edc34501ba1e7c10085b10b72120409181db2ab60e82100d28f246a1c0c19e94d0825303740ff8345025107fe94896b50b6904a603080dd0186584c08295a10e2a017c2fc866f013625ec1c98395162a16e4505886d2d5608f40ff8e732d2e1254008802104024f142a1807b0252103422e4129816255cc5ca87a109ee229c4908a068187088495f834500c2549ca8782990bea0cf42fc866f02fa026c4bd83952d6e16e409480b101860cc214cc0610bf2))) (q (ReplayFast.packedGroup 6 0x272453380f714b627d2079c04b01e625520b1d2d30a7a12a453140f381e629da095c12b0096257c0b58a3f02122aac02a805900a62a642548131037e245a095c1ad157602ec57281cb00aa0164029805702c6156409581e5039e563c0eb87f909461ea40bb80ed2bbe29da0f2c16300aa016402992d310a61eaca8f89d88257015402c84a90ab2014c02b81d7026206fc09541cf867e28620d6c1cb02d6042402a805900a606b45558a3f038a04c42548a98835b015402c80bb26761e8ca26849902c72a94084c10902c60cfc4da410982c605ac084833f142104260d681cf15ca07940848163267607143d387ab0f525104434880d14b65a2c1c080ed06961dac2b3965b09e6565c19f8a12839f07940188163067e3d5a084c109039e2baa0f2c16302120cfc51441cf806227ec5728701035a058c0b5855f067e2864508933b0f4a2dc4280856a835b058c02581a3867e24aa0b1c1cb02122b940b181a3039e2b04ad580ed0359073e0188e85030e00c474280f11205068e0b1805500a6068c0188e85039e40a20d1c10900aa014c53d81a30ff21ea4a8f89e0834704240d141638212058c02a805726761e8ca5e837506520d2c0848ae513c24cec3d588690ed6159c4e2965b0a022d2a0b1c52d009605ac02a8163125e26e41ba87f90f5208dc475410982d6042451d41cf83da0dd2084c05500ae04240e5933b0f4652f4ac7833f1445072e025895482130424572804b02d6015402981cb125e28dc19f8a1113720dd43fc87a92a3e28bcad583ad01da28b42b2817683970cfc511834f13b2012c4aa82331221042656d833f02d604240e581ce83b7015402b8a232b1e28ea0e7c05500ae26d4ac789b88397042419f83751445042619f805900ae1fdc43f93250cea2b444ec8a2315922b9402a80572d62082443540bb82d628ea025cae502d604241a0804b00aa015c05d8aeb1476288ca7686f71525046622795a68177012c55d8aeb0ae22a4a025c34700a2015402b870100964b0c08c80bb0ed629bc0e593132aa62d44975921f00aa015c24e93110b3a2aea0e5c67b045102ee08c804b068e015402b81cb243e073c0ed92eb0176079474141db80ae0154985805500ae0b64983837d1475073e02a805702320d1c02581cb243e073c3a283b703720d2c85b92c30e0216440ed969f08a2063426e828d134a2b6c4ec84cb251a288a0edc3b70dc2015c02a93152e46466497d881d15a20ec4306930c839f012c1a3811903961d1402b8055262a1a0402a80570b96174c56883b1261a1834b1392fa83974b0c38082290cf6514c0dc86112d99046602585450ed659bc0d8836e80970d1c025818503960d1c380805500b2015c9878229058209cc02c805500ae4c3c1a381cb26ee07dc97c820504060f8498087010452012c3a2908d2656062c08c92f32632090c98e81cf2652166c4b941cf95a21c0402a8059076a1c6499386072659072e1a3804b0e02015402c805728a6072c987932307c208a434183e3260207dc0c5811925f24bcc98c824306fa25920e5c347030a012e380805900a6015c922907d0452012c3b5945301460f8c95c404b8e02014c02c8057248a08a483e93772d9a080c89292612dd20ed4025925f05b24864274924d12c625b20d6c18713c1069e1fe80b083470dd44f0419d94220dd44dc4109868e04244ec4195ad0626ba084c1a3068206741a081950212014402a8059132a26341ba81870ff203b442895ab09b2266436b952b09d6159c89989aa82130d04511805500ae21ac10681088347147c1a0819d032a26fa0cec9d9122203d40c38a22832b015402b898f142621ac0c8c20d12d103ce2b1805500a6547c0798176830f56141ba416b867a288c4ec837505ce1fd4a208343134a46c44be4163946628fc0188a3682530d1c000401b8e12050a006c00d003500fe01f908b07b62d9a08dc1cf016104365519162820341c41178f0281cb38ac11240c385ee0a7a05cc68102361a12059c5191bf1022621b8e8480e70d1c9084061851223cc4bc820f06d5017ea708ebf20b100b605c87030e3600b431580b30186125c2fc807307ae1782016c0b90bf200b41a18220805b0404086805f00c2030c03980b90eba1c0c38d80b301362d041cc802d286e06bc164950f024a5ad47b8818f12662aa401180a723f203943b38550805b0184039809b0186017c05c8b41071a0e643ae81010bf202cc1eb802d021a1c0c38d863f092e0dec0b584430fde022413c913522ca43dc0b181950395040608680b90e061c6c31f80b30186125c2fc807307ae017c030875d051a026c5a0838d0252543c0b58100825301cc04d80c3168202cc00783452e250436039844a820302c43f791cf226a2a248578303021903765af8bdd16621c8c29a40b980e6030c059809b00be018405c863f02021d7424b8191033a40a406e80b10fde2d740c38bce81bb0a3414d80f5106e1fa406e8ec51faa1bfc17294cc81bb04a449a966901b90676030805f013602cc0618073017218fc38a81910eba125c0ce80b10346069c4568b05035e0b249488a89163e595c3cc41a38162125c3f78bdf030f08bc1f49371030e4eda0cec0b90c7e3c3c05980c300e60a3402f80b11dce3b640d18faa83231d747488e1916961214058410180e604047358e8b02023a4402f81011696) (q (ReplayFast.packedGroup 6 0x40843ef920514b629848218f71196203b41048115068e104c6f68fff092e451485983e48337417477d8bc71cfe410c03f8345196106560ca902120d22f1c77d819b0a3e060a0cdd05d0f660d141a090431f1e27b47a941959cfe12fc6eb83450682410c7c78f5305ce2f1c53687eb2bfa3bea0c3ce7f0162061c81083c3178e14441c183de8323147c0164187830e410c5e38efb0a3e39fc82e807f19620d047a989ed068a3e3a0c3d06903074fd4016831282ef1a3417388d082d751945f2416381ee3e52098c1c320bd04a673f8ded2dee417a08ccd851df503f65308be081e74fcc6c28ea2813302648d9402f8ade00bc13f934c818700e408c40bb87fe02c2045c52504c9021645f80b080f3234c04d40778dd21c1438090830dd61b5436b809b1e2e415411782e506860c543ec82c503fa2e0cb55823d067e1a0405280a90e9a0084012973b1ed2421cb5b812107f60c2c98d937b0b824b349c687eb09ce0c8a02ccf0b20da413c6fc84ff203a270a02bd3d3257e0b5202ac4cb0185014e10490ca80a318f4462404b80620062021cfc9117100de28f84d1079e16a424a8493086200dc0af860322d900de1e7845b007a197401b804315e64d8c301821f155225c414b9704808700f4033834701fa060ca838f6f07e21884b49403788820d1c9e940038136010c575804b017600dc44c8a09030e1e2c56885cb000622ec403891b19e21a5ca5689a48087061c05d804b006e22643c58ad1000643ac0d289a501e62822001ca2313b2015c05d8a09277a1fd4a20804b0fe200dc44c86f30e1a1facb3c8247010a000c045804313d22994aab404380ae012c05d8a09277a1fd40e9803711321bcc38687f10fd659e41238974806f010c19f87f30176015401b8195136900de0288209008600dc3f9804b06ea278c379870d1a8604a40bb405180a61fcc3ef80bb00aa0144b418375135d014e19f8043806e012c021805300b2058c0d681cf1a8601da029c04300a6263c0c889be80a7012c10480531a8600dc03bc9910161014e0b180438086014c4d289d9042a2b22029c0430fa2014c02b8059051e1a4456440438fa2061c02585c505a2082402140598fbe068a028c9b514c2278a021c0bb00a6015c0e589a4806f27643f98375144600dc19f804b00860d0402440438fbe1f441048a6113d606744c44037867e01e401b8043079e0882021c0790fbe02ec01b820905fa03b417b86d1067e1f4402980572b220d0402189992bf625ba021c84d0fa2015402c805300ae14f43988559051e247201bc079030e0cfc3ef804307a22c34496803708560d0442687d100aa0164029805700a100de3ef83d1125a21343e8805500b2014c02b807708b600dcac8805182620d7c4cc8051123904c602a805915422534028c5590a79010e02887df00f204c40c3816b004a008c25a8043085217441e483bb033618bc337416b80f205ac17281db00a2061c0f2826d004e0b9402a805901b6452c0c3804b0cfa075a0f2c2e50096061c02881e503f607b490f80db0ef6075e16881d683f7061c028805500b2015c987868501b61dea0f6c18708a22c340ebc1d70095079617281db8096104c0ebc1c313fd05ae19f80bb009601e43ef837b0e120be4076831682631b7c17182f901da468c8748b7480f3225c9e7807902620cfc3f9804b038605da098c079068e061c2e2833f02d501e60b18079041206b409881cf84121f4405d805300ae072e14582cd013506b63e880bb00a6015c4c7828b059a25a20b1c7d10176014c5648163131e23744b4416395921f4405d805300ae04c41af88dd12c104c64c280550fe61e94029813080f31fcc3d2805500a6058c3e880bb00a6015c03c89bf2c0a25a203cc187161a0ef4025884d1072015402c92d300f22a9405880310a1e0a3490a8a9280f32bac02c8055109a4b4c0258029030e2c341e583d30b8a1fcc05d837b00a22a940ed958b16ea1b5c03c41a3930a29844c4419d80a6015c2304187809602ec1bd800880f3012c1a090cf1526255453b881900f105fe32980b082ef27441ba8a1e82eb465c04d416b8fe6015402b816b135e05fc4da416b8fe60dd43ef87a50096015402989e312562984a8f820905a2284a0b1c985131e04c61ba951f131a0d0448e412b8dc620b49908270809705ac51d812b00962692095c09b025608344ec412b859a072c0298057051604ac0df8b4b01e62392095c7d5101653c2084c20d013503ce172805300ae0b341068eb68097012c02c810901e604ac4a08947124624f49dd88530ff60dd40d1412b81e604240b58053026204ac54e89f50b4e23f2095c16b147604ac0798ae51576156402a8059267607143d187a9289a20349f2853a8263015402c8053139226e474289c5038a12a409840f38212012c079817502c605dc4a08555126d05de2ac856314cd05d64e485591245058e0288ae502561c04079851f2266159c084804b02c60cfc49585591439058e572804b00aa01641ba81870ff203b442895df094614fc0ba894081e72b9409587010212012c028805500b203cc28f833f2266159c0b188530a7625044e48a1d030e05d607888fc82c70cfc025816b00aa014c3d587fb033a058c1ba8923055605d20b1c05500a624ac0ba81bf16e103ce02a805901e61e9c3d19441289a058c084804b1282) (ReplayFast.packedGroup 6 0x2c004407781de00c438087052106419484385c10e0203bc018829f0e0a420c6318f1715221f7403b8e03232e35d203bc701053e0d1c03b40538e0240ec00580f90e0200243828d5100a605aa0b6cee71bbe4d1c7a3416b853e361477340f981de00c4380870501f2420c6318e6d1dd240bc12b8d5481f3070c757800b038639947718f830dd651644e183a51132228c3f9880f01f23d0c19f8a9481f3560c9a38c93068e376a077c16b01de05b4816816b01de03e40cd86eb28b222643ef81c7005208246e341c782d6002c00480f9033603bc3759459112e210c814870504e640648188ee72042071c2b492b12be503e6380829e81df03bc0b5816d0336032c07c84a5046600a4ba58ef48467129482740f9851a066c0b5816d01de09fc13d819b02d61baca2c88970fd222643ef828d11aa03e4380816d0e0a413c51c907b1e160d045308f5d0ec60d84119877f0cd259e213dc28d033609ec0b5427f80163ad40058839098a131c1de80f71f36002c3758029217231ac10489c706823ca2077c16b02da066c14686eb04fe129c14294591132228441c884d10ca13141de906d01de413a142c28d033605ac0b6827f094e09ee3759459113220e426283bd04f509fe005800904e61c0436a827f053e3bec48789290fbe20e426288cf14c109fe005800904e6417a13dc70102d6002c0048705296109ce36a86d714ea1cfcabe416b8e020a7c380903b04021c043829083051a1ee4375809b1e2e415417284a502d60c7c13990870e4a170436987e7232e4ff2139c7011e2e026c38290831ce61f6419e831482d71c0482a816b1ed10806100870120fd080613987011aea1c04382908304ae318c3648645042216f43dc86d504f612941cf971f04021a3c81b869714ea3fda13dc70120a9095e12b872b073d09ce3808f1683371c0400c4189a31e306a0bbc19b031103362fa8338813f1fbc8df408b8a52125c1548bbf274d00be2b7802f04f6492a040c38f0739010e2d2809a8073271c620400b8686010c005808b068a033401c8177009e0cf40db809f0e2222643ef80b10196020426591b104a109c65208e9e82ef0b443d683cf075d00e6066800b01160d1495f80392a4e073201cd3d3019a002c04581770086292c10f83d3007225c2066c33d001603340bd90ca84cb09ac0888cb084a3377c1218c1c848f1c9cb4c42438a1e09aa066c00b02f6409c10487b124fa0332045c1770016010c014833d011617149d78677108a501c3a7926a81170d140db800b1c02010c19e8631009e00a410482350116437a11ac7571386310a113d2bf14962d3c3b241eb9292026a0bbc1b702ee0cf410487050dd6409c38581bd91321f7c066c709019905de382800b0daa1c24113400b8686067c0058709158637e406582e5209e5b4c04d4167833e1c240658ac319822b9c5ed411b954e34d207dcb711d4e481462c4059908a10e2021c343008600c40cf8058819f4fcc4e18ea680b3032c02c8d6a819b0154065409f836e03341468709013e08244a283bd019e406c14f8d731fce0834b5388251825033e0db828d0d61027e0db809f019b1ca43928753175a207a04fc09f0e120a7c4e190ee813f0a343ad808b8dc61b0437586f10de64aec0f58ea102ee365a021c3450085012e3848dbe8087033c01887090a4a033c90180cf0e12012c08290ab0686022c021820900620a3404f804f02f61ec487189810d25027e06787090096041485583430116010c1048031051a1ac444e86928117033c0828043041200c414687090686012c19e93db009e58e4361808b2542033404f889d1b0208d46c1409f809e03ec749921b013d03ee027889c819b0a3474290291eae24644e3408b809e0a344bc8af71691010e01880cf051a1c246a18343068a012c082852b0086491c0a392b5114a2d244bc86ef0d1a1ab2021c029068a00c407d83d30686033436b816701162af41c5874b0a82010c22c408b819e00a43848345020a0cf42138031019a1b5c08d8243070e480c045411b80621c24295839307121d2c0918f130235033638480fb0be206f406642438e125b7a0dec7050cb903360148345019e00c438480fb0a560cf4082804b06861b841698333037a0e2c1c483350a9e1144066923b180e30244bc83a4837b00a41a280cf00621c2407d852b067a06f4aad874b0b1a1ffc2a7844d0632046a07dc0cf0e12012c01885fd0daa17242e18243048e1d2cb5a94ff0bfa1b542e185c9068a04143848c1b25aa03ec0454247870e0e24b138338848700c429240cf80621c240678029079e58a2067cf7f0686033cacb834528d1033e384824280af12cc9e992bf00ae4f640674243806214a211bc0f9074908ce37d8748844b03dc175420f8caa1c0cad84205a4de1b44a414201845e1bec1728a610fc61f7443b87e90c3107ee20091d883db1124a8341e58a2a40a2001c003292d076e0018776816f000c05b41d78006266a0e7c0030ef90236001808c83972a9c5f241b3ad26197a0d6d31726ea0c849c041a3954e047a0cec1b103661daa0cdc719095906565718db0830f41a473f8195178e3bec1728187033600b4279851f2086408408a80f514da4bc20cdcefb178e39fc529851f208659c481041879df641a45e381951cfe1ba40c3905f0e0202c482e851703363e3c286856b0392))))) (q (q (q (ReplayFast.packedGroup 6 0x32e0bf809a816b39fc77d8cb100fe42e46a183cf04124e6c810407f85ca064c0b1902080c700b427980630a3e01fc6178e1316963984738874711c204544208795026501fe8218bc700fe00b4031851f1df6375cb38407f805a018c28f84f319223b845d287470169018e03f8063030d01fe0588e711dda40fc64f8bb5240a070407887e50f263ce2031c02d09e6032c0318c2f1c262d2c0e08d27022a218c3c8813480c7032c0318bc701e232c2031c06316b6296c3ee93cf0e7a0e42031c02d09e601fc624811500c6296a03fc7230abe070403f8d2710c21e943ef8179100a57c4751833f1b31032e01684f31d0a32ac77c8bc301e202d6902811500c71f943c98132802b00540008f9a802b005430087090cb2066405a806300a502d6000904f0332014c05a8709002a57544f880ed2346180405883f707d20c549d040b58332014c0248209002a57546c28062802b02d400a88ab01950056065863f00120054b7140cb8002032c83d80091b0a0824024870903321c1432f82168333000484080b5a67a076c1a980090de61c341b98913112e228c3f4880f06fe0ab423883530cc2235c0cc80b50d3a200c42d81cf03ae011c18441db83d200041a9860100121bcc38496e101360c445638cc10e1a0dcc48996e7045e227c44b869b1eba20cc43b93cf0fd209a40cc81bf03b6567c184927b0f0e07920f4c6010de61c24b70964483cb0bb4476861483a7102405841c7853e093c04d411782d2504a001c35305ca129417c87dd0fca1f7c483883f100e131c1c0856306a61fac40388bb285a515c08b837f08c6246c15a80b50af2000a0e1c3132915066e7dd8e848327361413a89f082d70a3437990e30dc60a3433c81d3110103f632e815e81ef4464792910e81a31c648844091a05a354c735821101222ebc8b882192b9644241a39090812327745934089820a4d541b4929680a703e407b870900a6002c07e80d101220c548658e73230e0824044816b1eae38a44e18271187d05ae02980fd0122022486582090196270c17386491199022686582090111024638480530b8a00e4b8a80fd051a064ca8c8091028e11242fb88e304120ef45ba87b10dc2128c00c9459113220e42628d5102d5064e07e826902db171438490cb0cba07b207ec03901ee0ac407c40f780a603441468001145603da079c0e9019503461a0834701a203cc38480f90b8a0d1c07e842b21264ebcb0140fd80a60d1c01482090e1200643848053051a03a414f40898e12352c51a870d11321f7c044850b1e8e4fcc14f40f3868e1c24005814300a64f1c07c80f30c7e350c9ca820908463a444e18f0e81e71c44451880f11321fcc005870901e63e0c0b6816a81e71c44451880f11321fcc3ef800b0326032c07e80f28327226441c811101f20ef458680390b8a089a0a8c50f03c904a6598868d17b1014e029834700a605440c9800b006202c44a180f90cc2032c77d812920423e3c6f68d8514fe17541a0850f0426083444c889711463d4c3f987e9101e071a0c9c03101f218fc211906306824e520a8c72701f200c401c8151033615540f481c30b8a089c4a18b0d1baa064a0e1c1e90196250c00581c31eba37e47858eaf1f36513c0ff8d8483d3066c00580cb01f218fc9ca81e90c82070c7798b8b1bf23abc7cd8201259d07a607c8031007217141138d428337002c0658f831e8e3b9c6ef834d2692026a0a8c34100a50346005801a80a7000401880d100a503de3848a3881df0ae4885901881a303e400580390b8a07a4384831b02a101de538843f144e2be2029ce510af500e6380829f00ee014c07780310e0a1c04375819b007203441a088df01ee0824b0141c7acf24d1c177836081fb37b47a98efb268e3e3a07bc0f72172108c1de90532a8e1f7c41c811101f903de4e189c71d5503460cd805311be03bc0188053033600e403b86eb01a2270ca2c82091132350c5868839077a0992068cfd90b9a235201cc0ef00ee00e40cd800b0cc2014c01886eb038e09e41a3833f00023a6c93f80d109f203dc7c68eb9044a319207bc4f9000210ec4d1881913a6225c6268c590d2a1fa41b094c304c259e2068c0011de23e246518f4b01ee0344b5341c781de066c02980310386071c80a8abf177108064e181ff85020d820e3c0ef0062014c0cd81c309f25a9c0e3872724fe0d0465641c78336070c785819b00a613e407780770dd61c1401881c3038e268c451880f112e1fa444c87f30cc2270c11b8201068207fc1b09347069a59e41578df528aa1eda100c053033613e407787010062070c74d8a3883ff3d3c2aa938b259d071e0058eb917022de201cc19b00a6237c01c819b0dd6071c19f8347000201241048a151479071e01c819b00a603bc01887010f721bac91881c703fe2e1c2b08555042a372a0ffd459113220e444d923103fe22043938ffd21aa02c20ffd459113220e40ff85e3192907fe10a8797112237246e58d930bbe12943938adc838f40ac4e18c288073066c077803100720d1c0e380290412270c61481fe838f066c46f80528073066c077805300621c14375803881d3270c0ff40398052082446f80e9067e409c4c08d85007103a646f80e9038e07fe9f5902a838f36144e184232e15066e077820100ee1c043828be50a2607fcb01831905063d4203bc07701f3) (ReplayFast.packedGroup 6 0x293453c8029041203ca027c47508f5002600b80150052035c700804f01f20024104833d00ae3d9c0db9559046a437a00bc0150052000438480170012049c0e64017879e426c18c85c50162197400b86e5054e037cb6c92930c4e00dc2564017879e426c18c843b016242b400b89ad095a166401b85a9060216bc0e89109238643b455380af22b102361788475248501fe00087090162002418a80b4802b0d141a380010db20054014870901620c6c03f8497011a02d684d80530959023624b831b01620f342fa808d03ee5794b498bd508fe504a046c3d5043d01fe1a380010db20054014807f079a0f5410f8001005217d4384831b0b8a07dc0fa82d901965a4c05c8857270e1a5c0188341134e0dcc0a9407f80021b642e2801500521c2484d807f0022008401281f703f219740d980b90c424d0a03fc0010db2426c02983470b8a5c5400a80ff00fe1b5c25a80b902da5bec1a0868280ff0d1c0148e2b043d0056000870901fa0c64384800100521b6403f83cf02be02c4856801480ff019c1e7832b02be0d1c0588345064a0c740e882b70416014c4d691a9006e16bc0d14053a15a4642014c0290db201fa014c0b70006000458683bd0b8a0b446a180b1019e3b9c02980011a86171416880b1161a0ef405b8003019e03c44508865112e4f3c44c884d00fe02d4384802902a240a40b5829f14e602344f840298dda00a42e282d1161a350c1a28f8312360d4c23186971066159cabf81bb089a16da029c0011a86171416880b1161a0ef405b8003019e014c81e40f180a65374473870c819f143c3079016816f00042e282d100a655646a1870d00021714168802916d201fc1a3834107c20d14029837111321f7c38482d9062a0a7c2658173236228c467d40b580a61cac35f872d0e1a0d0444c812b067501fe05880011a8601fc2e282d10e120a7c05b80532ab21c3444b93cf1132375441c87df0b8a0b440298b0d077a5c540148d43016a32646668265074e05d412840b59a860b943ef85c505a2014c135903d219602d46a98f4723620cfc6ef40b79dce090c628407f800200a403f95dd10261eea03fc0b100fe143c05b8709053e5a9c62840b7800202c403f8d430a1e1c4444c87df00121c241a1809b053e465c128407f81363b9c0008d430e121bcc38688990fbe002414f91970686377a00bc0b10632005629489ac80031c2400b80150746000200dce2b29f1005600b801b002e0d1c00a8f0a802f02c408c8017033e49e400580cf11321f7c1a288f301ea296c66488d4802f067c0588e55002e04640cf800b068a04c200bc0170006067c1a181192a92226444b87df0fe6210c5128a61016e0cf403f943b0aea081a03fcde300fe3d2a05bc017033e552444c8a25112e210c00186e3048e0d14651943b15fd02362b6859f0aa615b4b2c8ab71f665664445835d06b6119c24780b7011a20aca4f9369093214e433184af0839005e0cf81190016005c4b580cf11321f7c0788805074a3a9c1a0816681e312cc07684d90e12005c29440cfaa92280a00bc19f02320cf40b188990fbe264c076819f02320cf40b188990fbe0d1407d800b002e44441ac80f11985005e00b8345067a058c44c819f0162395408c80cf026e04e408d4163833e02c472a800b2ab2516209bc7df0fe65a2407d411b89661364b8b800b2d5e152c264804f0ace53ac1a288b72412330a067c4b3002e1364b8b8119033e0cf428380b11caa002c067854b099253ac1a283870235033eaac813928b222643ef87f3019e5a2417a8f5f16e23a9c6db8f4a802f0d0c00b41319e1a330c5738bdc81e303c45ee4119833e3a2a07ace6514b63b8a074c653013503660de9458808f2f940748b4a8007011c0014049862644a2023c3450091000e7c78e7f178e000c0988efb05ca0d4c4e0904280073bec0018131178e0464172835320ba147c37c90428007408406c8137041a342c5e380f5026216040238003208504de5e380f502620bf43ee87e91df60b941a994572085036606c8dec826b2a3404d4131830e046606c8ded20ce39fc058809b041a194c08c40d9868e012205ad4dd11321fcc50d80b5244101fe140922080c70f0c0584049978e02c40249067196239fc07889430a36018c0df945911421e4c09b406380c63e3a024ccb100fe0124031813101b2577cb4a84df096e058c0bc8a0b026a399c86181e715b2582cb9b4179aa2231b20b1c5f502c504d606c81310092196cb4a40d9830e01fc024813101b205e403181c30c7e04d40df8e7f0e6a05fc44a809b1f5e45f4861821108f6553c2a3904082ff2bcc024806302c60b7401e88e882f3141482141638092018cb0981870e6a0b7209ac063026a14147c3413580c601fc18991c08263041473f80f100fe4454288902080ff018c03f8cb1037e3e3a03fc0630092147c0828e7f026a442438b871909e604dc3c787df05f20b8c88090c31002466c07b404980c601fc82e8f8f1cfe32c47a981c502c6419c520902102f2082402481311a860db44bb841282f30b9c3f0834d1df5058e7a980631f1e32c40e28187149e410a03fc07f030e3bec03187351f1e39fc04d8f9d08ad01fe77d809b00c632c48338015034a05fc03f413581e203d464840b58d2e08c2031c063016a419c000905e816b018c8338e7f016a012410486b71df5)) (q (ReplayFast.packedGroup 6 0x16ac2c385890022010c38080ab008e0b64063803b0f32083c10f86f50096453a023c3450053060c00e85ab002e004428f9429287254441eb94990162425c06b40178022010c0238095002e00a401584590052005c02380950022095400e804300621c0484e92db13660d9c1a44017802e00a60c18011016211543cf8176802f1c040c1851f068a0d0400b803b031a06140148cb907b900a602381830a3e004412a801d008650e415e80310e02279c84b818900520c4c113833880532c446de4017830600742d58341068a011c28f801100621c0422c842107561aac02b80170051011e0c1851f0022095400e85ab0b0e162401887010156011c03a94770682116421083ab00ae063c01487db01460c1a02bcfdd2d0e1714ad94047808e015c0c187190a3e010c110810522e201848844057808e060c28f8105003a004405880430442016ca1c805701ed016e1108105016a015e479805700c219448c04047808e016c52a83d303060074a1c851f020a0044058804300621c042ae85bf01ee015c93281470afe05141c682d880b7060c00e94390a3e04142d5865513ce032a023c183003a004405884912a8205da00ec1830e02004428f8043008e007420f919f0b6e016cad883131efa03448b8834100c1016e00880470306147c00e83d70b6e0954380874b03be020200ec7010e96004444280310306147c380801d0312011c02195b106260b64066401d8306147c00e820e808f060c53780110162011c38c8a570959011e0c18a6f0e02004405895b1246e05dc2418a8e8023004402381830a3e0d0408240118062011c0c1851f126a4fe491a85a914de11e4380874b00865b3400886dd00b62d1c2c990972a321d5202dc10508f216a43a5805b01b60ee41a2818d2aa6116c24d405b820a0584a2e83b9068a116c8624011ab661b84083801105e5011e03f80af030616a453784792cde1c043a585af0162010c0188003008e125402e805b287e5b245bb8577068206745478b33154e1c6405c8b8c80ff01fc023c701030616a40578345008e02da03fc1830a3e01fc38085a914de11e405783450e9659bc2d780b100860174a1f96c906820c4c0608b0901210306248875511f22c32048ca550c7e060c5a584f30062000c0488111107a21c45218bda817302e40608533022503060fd91e28173474c20091dc80ff1c040c185a914de02bc1a2966f0e9616bc03f849500ba016c2bb8313154d01760c78b2b00ba2dda03fc701030616a45378479015e010c3a5807f0b5e00c4023849b031e0cdc1a08161257e01a205bc341208d02be0218701030616a43a58a6f00fe16bc28f80af298202dc5c68d3b2122026c2d28249290a440a05bc1830a3e480c38080b9016e13c205cc0310306147c27980030fca20fc0698bae816f0cf4ad840af8172060a03fc479018a0524b0a407780621c040ce81f102c101668a3853323a5015e1b5890a8087060c02b80310e02147c52580770b5216bc3a582a3068e010c1a1833f1e5e147c08289e72942083c1898aa7230e29c40f540438a3e015c03b85af05460d1c08280310e02292c058807f00861c6402c834301220cfc7978933190e46e202cc0770b5229bc02b851f0b5e0a8c1a387010062292c03f80af08f2016203fc8c92b9e0cfc179404380fe147c08291190e0201dc2d4874b0062015c28f85af015e29bc23c82a30086016619f8f2f00b1010ea428105000e5afc0ca8042815f29bc51083f3246a295c31685f702d101de03b8a212396556c248805700ee28848e5811680ef015c01887010a3e292c05882a3068e04140bb807707ae01044648f1e80ef17d4067405780621c0402b80af0126025c06080c5017a02dc28f8077068e0bc41498105127e5c0406c8b210b8a2b4c06540d98a3e0414058865b00fe03da03bc0b70a3e015c05780bd018a030404b809301b2556c3cf94132aca008c49a83470162147c018815b01be1c6403b40dfa40602d206cc0b70162015c057851f018a0304049817707ae50a4b4396b1068e048406bc0cb019f480c07b40cb8e32442451384c1237502de02b80af018a03042dc40af80ae0af456b40598a3e04144f380310e02116c49980592dd202dc05780b98e3201fc88440b7829a02c2048c51f012102d688c813d222502be28f81050062000c3808b8d16962dc403f8a690bca2e8a03fc51f2405015e0c18701067e0d0cad8871912b60ce2025c7190671011e2d480bf0f92126a014c18f1ec6028caef88c8802f29bc2c3945303725a4c594832d2aa5005628f82e911d1002e0188002801341fca848908800b06a40c74001836e000401482090e120a7c4a189c31302160c773400180520004005833d036e0824aac80d88003000400a8057001200a400b81b704121c2418d804b000a003c1ea8f7f007a543c26f807f046a16bc5538046801342544184005800200a400b80092e2a171405780050bea1c2418d80b101d24712002c0052b2207dc05c40af802a00a4234804b8e120c6c0db800100121714b8a8015005202c410e821b0bae03a405796d90096197431082970d01012e84d84d5009502be26e85f52389015e00080b101d2015c28d85151696064c5ae4057816200a402b80e9002e082438888990fbe02bc4e193f3067e3aaa057c7090632125c0cd91be80af005c00a80290412) (q (ReplayFast.packedGroup 6 0x1631f8085010e1c0ca1990230009001e0bb809a800b021c064863f010a1c0c1f98005015211e44cf8636800b021c038817f019218fc04287032866001c07086dd0b9e01bc5be801d08a60014092849f2e52035404a8345068e01a40a7826e80d318fca198341003601a45998db51b4236b46f289ed1be10016037814b000a3dca070c087019218fc04287030c66516c31c40c9810e18fc8f54071810e0324267807108ee05fc31f80850e0650cc0038b43092e023c24f972909120f2404a816902a205640108219013608e42bf40c980e211dc31f8087010a1c0ca19875916861652038c3f30c7e021c0428703286601c40f0839500c901c607080c9010e039c038802c81cf18fc04380850e0650cc556407189aa133c043817f0c7e0214381800700ca0d0c1c9825b003601c407580e702490326043817f0c7e0214381800701910386043817f0c7e0214381800701c20326064802d00ca133c12d80712b8e0864226833d0726098c073c09b014a267c2bf40e18086162c8b3913d0a664582064c3f30c7e021c04287032866078c0478b430c0250940b380c52da2057406480e101ce1b842dd85cb155a459c19f832f22821c9c847916122be447c8ad852f0a620bfc08e41678c7e021c042870328662d0ca1284970792023cb05817f000e01149f88f1308be0254170816702a305445b5416784ee059c1a4417f8c7e021c042870328660f4424b408782fe18fc18c808682ff408c1bc4179819e4eec0794087810e05fa042c179204602120c1c07709b105e631f81790322070a0bcc14d024305e404d40878c7e522c26a85af02be2a9c043863f2916001c2d784d502be2a9c0c3815f154e06bc0c1801d2d7e04820c3c3cf2d81060e2298a71031e03620bfd1c1238a05fc1f991ba81f3149c592871c818b11dc24440c181f203042b480c4830305949628169008a0084b5b400382ca000a058c405016105fe20380b082f3192c05841778ca202c20b9c40b016105c620080b082db0fa4058416b8a5a12f20aec52d02b9000e2a6800282d3153c00141658856000a0b0c42f0005055e2c2800282a3055c00140b58972000a051c4bb0005016e27a855b061900c629c885310a21fec46086c4801305e406c81690ab2000c018816d02be002405e80f3019626c4048403f80422bcca878160801305a4004833d007e0a1c0b680b108f60c740b883cf2bba0cfc256805b135a03fc08c8037254500260b680b1007e05a406c8559000612ccb8b800900020f3cac696ed2bba0c6401b847b0959002614f800910ea1f9c07f8a5b012100262ea80d706f2175419f8008807f05e40b480a3016a00fc0b680b102e605340b487310e5e02f406c80f3019608ac1f4800309661a240a881652afa10ac2d4922682a303f4019817e816b00fc0b68173029a1cc439783cf011202f406c80f3019608ac001864d2b2205ac06b80ed0b8221e414f403f82da02c40b9814d02d200fc1e7833d0cde0364079815f01d215641f481bf000600c432695912b5a05ac019933f100251c49a8403f82d200fc051c03102ed00fe058814d0002190c01f80d701461a2407e803302fe0fa407940a38006156405a81510bce028a01fc17702da279401f4173867e05ca0bfc6572dc24ee20bcc0df0aca03620b9c17302ef000c2ac80d882e705a41a18031022505b6050856301b105ae34b85d901f905a606c855f019d059e05c82a482c7097405840e58442467c553828922e102e6a0380e4816f0b9c17280b8815702ac12c80b68003000483f400980020022045c0010115058600081ca82bf00045f2405f8002017a026c0010099056e00083ec82a30004659414d8002420a0a4c0011c5d04f60009508826f00043de413180020aa2095c0011d85049e0008bf0823700047b6411980024ed208bc0012e75044e000827c822300045a6410780025c9a07fc0011f5103f6000941081f7000450740f9800243d207bc00127f903d60008aec81e7000482a40f1800239e2074c0011f49037e000900e81b3000466540d78002421a069c0011ad103460008df2819f000483a40cd80023c12065c0012111031e0009010818b000482c40c1800241e205ec0011ed102e60008eac816f000469240b58002333a057c0011bcd02ae0008ce88147000465440a1800240ea039c00100e502460008f16811300047014081879610b203fc54b000501de259800280eb197492b40619bfe0b347cf405d859a3af202dc29d05b1015ea3484dc809738ac8ce4047ab22000a022c5490005010e0508002807f11042598181007e011201dce9d140900a63cf91a52a6e29bc4ae401f8e464f8c33592e8803b00844574017905a1ccc08188070ff64d1a009c61f0c521b82008c183016200440148177002e00740218123004a004c1d9801f0e02087c246846f08d9007e0c1801d0246004c0129541002e010c38c86550c56088c19c4017805200740088183016205dc00b801f0245005e15e801d0b12161c05580bd0052060c2d580110162147c02181772a82048c0128023002624d403b818f002e016c10f81ee802f060c28f801d005200440588177024624d4aa0801700861c6432a91090442018404440298086005c01495f5012a00ea014c029002e060ca4c851f285200742d58077031d00ee0c180170a3e0f5c96383d9003a) (ReplayFast.packedGroup 6 0xd1c07481350111002e05e829f00060284005809101d20d1c04487290dd2005a005c28d0aaa002a001c003025603cc001808f0686061c05e80a10e62009e14f946502bd000e00181270686000c093805b030e0d1c06c80bd00020284031829f099a0f140794003804e000c07980730142033c048829f02222042013c00301ae1a34079808900e60d0c06c833f017a009c00580cb009a1bdc018873b0cca054414f403181d222ec46187df0fe6203c363829e804f03a405084a50e62050401380cb0aea00c2013c0a10072055414f40038e62171404180a101e612940298003004e17f402d80cb0aea01ac34b82951176213429b841708b6115405a843c80d7020c05080f300a6000c02d80cb0aea1714398867f082e03bc04180a101e6014c001805b019615d437b885111825184427883b0e6201acb10815e80d701bc02680bd06820442013c083014203cc02980030e620ef41e29215106e5134013841710ce032c02dc06b053d009e39880f3077a02841e29215106e4f3c041805300061714abf86850d2e009c1a08295019600e4809829f02220cb40a689190e9605b47684027aafe171434282c30e6203cc1de80a1078a485441b88430796020c02980032bb24b140a38021040605ac55492b9029a00e40b684ed0195000e2e297150e62002c0b280bf019655fc34283c5077a0f2c1e986f70d2e094c90a8837279e52f439c85670006011409c80a3004e09b405e93fb053d014e07980a101061714b8a8731019e006402981652afe1a1434b8253017e0ef41e583d3242a016c41b80cb297a404c14f814d0df605b497685670006011409c80a327f6009c13680bc817f0594abf85c50d0a0b0c2fe810b08b6576405ac3410601014e06780f30ad2006405085c50e62148405a83bd0bee014c32e80eb10be168424385e0816b033c0798569242a20dc075816081070d1cb8a80a1067e036405e829f0b8a1f3cb3583510fba0594a5e868504a6099c9fd8139016a05a4051802680d703cc050806b051a057cb38809080d7002c08e806b02220c6406a406b82be0d0405094650179010e14f804301fe01ac0218009011e23da021c345017e16640358729011e037c14f815b0dd2220441d8043014203cc00c825f2429010e04180bf0b320a7c035815b011e1ca4173926f01da1ba40c184f30086159c09894048087020c05f8599053e01ac0ad808f0e520c7c37488a9297a010c09c81172d11020e05f8599053e01ac0ad808f0e521ba4454944d01be03cc0bc93e70832035c0838082817f037c067800b0aae0a7c374806b0e52023ca0480bf01120a7c03595e9013502fe1a380cf0016037c2ab806b053e023c07f88f680d702fc05e80df067a0d0406d82d901120a7c04d80d90dd20834148806b14d6430206dc33d0231023e095808f017f0cfc05e408f82560d0c074831f017e002c067873102be072404740bf825602fc19f80bd0282041a05fc0bf068e04aa05fc0f30256044c06781310295023e07480f3019e04c40b781170ce100ae16c811f035a2dc200dc6550e0600b40c8871900362d0c1a19201044200ac1cd808f018a01dcb788338811f064400d802d092e0d0c90087190e061954110802b068a0cf41cd8b43017e1354267808f08a65bc4b66826324d200bc5388be6817f00b40c8801b092e0d0c90087190e0600ac1a28441067a0e6c5a180db012a025c05f845b29120684b7482290c362decb3386e1066a010a06dcb43093e11cc13189f3008500ae1a28fbc803700b438c8191003600ac03e8345006b505c23d402b80361954016871903221c0c26783451f920d0c11093ef0329006e1a2802d01b6135400d86550e320d0c015822101ca06bc538803522e1036e016871903221c0c03e8a570c56187403e879f068a507c22a80db08f6029c5698aa7013d036e03e879f08aa134484a833d0246036c4f9814e803700b438c80970036135403e834508f5006e0498655005a1c640c9834300360494072401b805a1c640c9802d0e320e5c2678703012a0d0c32a801b032b267c19c4193812e01f456f9412831f3ebc8b1840322bd02363cf8455011a125a058d1c5016246fa0c4d1b9034e46ea0abc15700fd053e0a78168830f0a7c1a08158803f1a3400f410b82ca115206dc0db23422f24085417fa3d214cc8fa4161829a1bec0b692ec82071c8c393800b019501ae03582d9023205fa041c12b01be1ba4044815b02c2050c04d82d90232083408180bd06820364041806b02ff428c1484161813605840b3c33d01790586044820d02b604ac0814113867e0d0c074829f01b202f4089800b02be03fc4a5415981d2032c06c80911196057a0a8c1111119053e9e5807e81034f4c040414b82de24ea05ac0b502c205a208ec555014103aea2693cf0b96033c0798179082e19fc8098697153e032a073c2050d92231a01fc0e72d6a0d1418c815f153600fc5538a27111213548b88945038d039e073833d02be0c641a280eb0e6e50dc03f40eb954e289c085804281cf0c140ea815702be0c641cd8345036206d40218a2681c301bc19e80d9017a3b0407940d5820a149c21a92a88193122c6d2406f868a480c1a2806e810f47fc207915080e3458c8af80b122d101be0c880fe80d302c4250401d803a0f3431f88b10e0618fca098f2d0152267a00ec4cf15dd)))) (q (q (ReplayFast.packedGroup 6 0x480c00c801b003a307410681ab094a329a00ec0010136001401684f3082a1e14172820d1b41006e0008003068a480c016800509e632645d78ee7240a1f943c98133022a406200cc001005a000c1a28019003a480c01481050e32006c88c93d3049605c41fb910e805300041de801d005a006438c82090bfd007604d8005049e088400dc003068a0414126400b80021c040ee947e800f0e74000400580020014001802d1696148c0378345020a001ca14950f21fa39dc08a8e18800f00040018345020a00b4291806f00222d2c0038cf919ee340c00d8ced0016045493881af024a50dc0ab4007800200b40018345020a148c037910d00022d2c01680190e321c5c0018345020a148c037911902e205cc8879113251e2b2c1648491000d006e002800319e500660008003068a0414016852300de4422003c005000605dc72c8e751cca385c12f8464800b0d1400280071d16003615f8000800f39dc7488001000600b4291806f020a05b4337910e800b2d2c0038001000600b4291806f1cee04ec735809b00c6588441e887106860d5c6c34003868600040c8800306ca0004002802d001a1c6400d800307e622c4110813f0e2e133c4cf863700722b8c2464003800200fc00d802d000a1c6438b800d0006543c0928021014a029c11c955b06c5000e000803f0036003401680050e321c5c26783450322000ca0b8fc9006a267c1b14003800200fc00d800d005a001438c8717068a064404d800109aa133c020879f2ab60ea4a1c8019013a02a401b8003171a05dc00e8028806f00dc4cf82448083000412d88b100e21b84110812d0b9601045a5804302ee4602021cf4902520372020cb8d021a01a4881403f8002006c006802d000a1c6438b84cf28322e0c01f8393091900fe020919c80370d0c00d4039800206445a1401b867a0004002802d001a1c6438b84cf025e5a5c00d848d006f4afca038c7a80370e4c002c00d000a0d141a1846b079e582c01b801b0cb500161a180050037000400d8064800b00040068039068a064400290231f7a196c1109339025a4d6a01cc001005a003401b801b0e261354267834501365a5c32d833d0be217d43709269060a0e5c56987ff078d00de000800d00ca00ce0588027a8fa46ea006c001001a011c013801b005a1c641a281910066240401b807d0f3e0fe41fb80a700465b444f94037800206441a28fbd0002009c1a1801b0066003401b96730cb500de0008027005a1c641a281910602480419e839b291212c2019c001005a0034023802700361c4c38c834503220cf4510865b00fa44247b8886d092e0d0c7de8b43154e461c26e81cd0826057404d86db275e030c7938948801b0004013801b005a1c641a28191212a2bcc00683f700661bd403e8343006e222419c40378f960002019c001068a06440168033004e006c84a83f70e323ef403e4033800200b4013801b068a42541fb8719032201f41a1833d24023f2a013c001005a0d1401386d70e061c5c1a184dd15e6222411e8078804f00040c883450e3a0d0c19e8395004e013c24b803324ae17fc40a86db007a015a019c163044204b401991808063497424b4027806202b4053879f090200641318026806745d40b8917680632a3c0564027810e009c018817f229900c60b98058804f47d40b991d8803f07845568a50802f407c0004003800657245eb40038aea000a004d1bb10ae5ce405840038ada2eda000c01700061cd414f8001068e0562001c01f0006009c06740038012000c033804301e9009e0048003002e032c02183cf05d20a9c4a285d705465bb401b9350803f166400480170006007c013806705d2175c01840278086031a00fc43b0086032a00bc00102320b64000831d2351002654380018006005c0048043003e009c19e8000804f1c142e18345039a261cb6c4001802e0024382801f068608a406b8221038e0de432f934b0156007c06b80090686071c0008379002e1c1411482210cbe4d2c0a48b450179007e00480430686005c170817b0cbd002619e800902be035c1a18089019603cc05e8a590121002600b85cb0686046c001802700ee007c0378089053e00cc04d80090302083409589ee80670d0c013801f03b200fa013c345053e03cc00f80cb0aea038200fc0f30196059c013829f003e033c0488327020d007e19e8167004e030400b801f019a0344b0f88bb0fbe465c069401f816e1ba425480c100be154c044801f01ae024407587dd02e9009e019800300ee48cc1de833d0686005c1e78001004e035c06580bd0112024409e80c880670c640454027850e009a018c5292dd9009e03b816516fe059400c40178686005a00cc0770089005e00c8017029a19740908027028e00cc07e9361006231a4a3e85fa80630534090865d01364ee40b680f1041a02ba013c14d024219749e983f723ca05b40794019802e000c0218075079e0d0c36d86d50096251200bc14d2dc219641a180010b7a071c1108127053e43242f489cd10ea00243f3834100a9002e27d85dd2875000e00180a102ce0d14004802701e5000e14f801704f2002c0048003026e23dc07b40178006002c05080d9053e005c06b87250112042483740178286002c09b80d901420024001801720de039c0818018802f002c09b80a10012000c028400b8682002c07d829f016e) (q (ReplayFast.packedGroup 5 0x960088045236d007e03491b6801b0044022809b002a00b401a8033003e009400691b700f201a41a3804922e204546ce402580220114a3e8025237500ce00a802d01f200ca01ad1bf002a00b40c4803501f20fe4aa081f3015216dc02a8856806b00548df818900220114016804d29a20fdc00691b700ba46e200cd01d01650056042801900720054b5a91292382013c8d484e50069013e02780150b5a5ad454d8019007202d494780a32705005600c8039016a00548d4803502da018404d4035803202ba00ac019009e00e405a928f002a02bc9c14015809e02d4947939f273a00d436b801509c615d496881af00fd013e05a80b6804f193c0584019816a013c01391bf002a016c32d80350dae006404580ab01420cfcb7691b700b201e41e291c0803302d401391bf251e0064027865b0bea014402d9269067e011402f4051816a0b140f9833f2376016c012c06d236d006604791c0802b470400c805b016a00940278035045a1b548c38077237e014405580390cb60aec3e7833f002a111c03191b680ef02d4013402580b641dc0b7805b20ad006605a805b210a013c05d80bd0152016c11e802500ee0fec00c938280ef02f411e805b015a0b5c054865b0d9a0d1c8e080772c1646fa05ec23f0177026c8c3822f00b63c62042c0b5010a02de01391be810b470494784970eba023c1e780850cb6471205ac04b0069009e05b80b5004d02de8e081d3237102d620191c0811f46ec05d91b880ef074c20191b907ea46ea01dcb3b007501be05a804280c70f1403c40018052000201dc03b00ee3b72000c63f0001017e04791b680bb017c031806e8007000c02e400980060022000c18f000100ae001802a802300440004015802a000205ac2bd0001018600180608077000c01d404980060122036c00300d902c600187708133026400040af8006260a056c00302a502ae001810e8147000c08f40a180060dda04ec0010006256a048c0032aa5023e00189a68117000ca7a408990da0002043c0032e71020e001882680f3000c414407780063a7203ac00317a101ce4f3800080e3000c8c1406f80062912035c003032d01a6001885480cf000c51840658006205a02fc0030d41016e9fa800080b3000c75940579342000202ac0031cd1014e52a800080a3000ca86404f8e420002026c7130001012e3818000808f1c04000404580060dc2021c00305bd010600181e0807f1954000403980060b6201bc71d000100d638f8000805b147c000402980062ab200fc5f51bdd007600084f31166058a00dc003062500660b69056800b000c901801e80070d0c00083450136001401684f30006) (ReplayFast.packedGroup 4 0x10400f8095012e08fc1fc800909aa00d403e801d010e01949348857007a17cc02696d880130014000801f012a08fc8c3809707f2024c0068041154e026c00889490012196c20983cf054e5634884807d06025094793401f800200340028041004a2a9c008801f01120b14116817d236e104c034833f0059007e012801123460fdc04d801f0012196c1e782a7039a01f41808425093d009600a8041212a135401983f700fa007424f8479004d0006002800d0082012c0128017000200a45538895006a2cf4934806522b100a600a80170096004400f80b90db6133c046805727ae01f200fc09b24d2010c01c806f05760cfc00f4001802a010404b8035154e026c00891a32826002401484cf017249a404380008053025c00a80112346504c0208029003900d600a8041212a135444a941300fa0074043926900c9009600680050066009404d4033802a2bcc26a8239012a02a423d849f00f9009600281fd001a01045538011004a00cc312861f0c561a04000863f16960104043802d067e0274022806916e22f6c99b8b4500e900ce0258036805b088414480a3269900962e1803f24ad004624b809e800b0014006c015005a00340829109002a00b4901800d868200540168011001a16a42d7802500f201a455391c3225224d427492352375))) (q (ReplayFast.packedGroup 3 0x1ec0014005859e01ac8db400380020494053950f004600dc02583fb00e6029435c802104764a44a7181af0116215c53882cf17fd000604d80030002005c1a38221003245c2001c001001a000c24b91bf000a461c04482c5068246dc01d80828007001c04d8001068200040228003048208b40be8347236e019c017818b031a0614553802a80070d1c8c38045002a13cc01c91b72b2601ac033822f00060262003c001001a014c0038089068e00e4040809b24d217d4004964f00f900261a080471686002c038849f006202540488145018a0592002c0050136402c1178ed8800b2cec080809a8003000400a8005001a) (q (ReplayFast.packedGroup 1 0x494a878003002a0004a1b80e3009a1b840458ab30671000e000950f0046003c0108125014e024c05294c100e600dc025823b0d720fec002833f0682) (ReplayFast.packedGroup 0 0x1b000250dc092950f014a00840718003000a004c11d40058002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36141 : (runProg 6 (evenMask 217) (s36141,get4 s36141 0) p36141).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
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
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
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
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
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
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h4 h28 h30 h56 h64 h68 h76 h84 h90 h91 h94 h100 h107 h110 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have good : Claims4 f s36141 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3611,Z5732,(R u1 Z5 1)⟩,⟨(R u65 Z853 65),(R Z4348 u91 91),Z6884,(R u65 Z853 65)⟩,⟨Z1821,(R (R (R Z4918 u56 56) u84 84) u120 120),Z1821,Z1821⟩,⟨Z2613,(R (R Z5307 u56 56) u120 120),Z2613,Z2613⟩⟩,⟨⟨Z297,Z3810,(R (R Z5861 u56 56) u120 120),Z297⟩,⟨Z1083,(R Z4592 u107 107),Z7064,Z1083⟩,⟨(R u71 Z2021 71),Z5002,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z5396 u90 90),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4022 u76 76),(R (R Z6733 u4 4) u68 68),(R (R Z487 u76 76) u90 90)⟩,⟨Z1355,(R Z4746 u76 76),Z7326,Z1355⟩,⟨Z2249,(R (R Z5086 u84 84) u90 90),Z2249,Z2249⟩,⟨(R u121 Z3045 121),(R Z5489 u91 91),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z683,(R Z4182 u84 84),(R (R Z6804 u4 4) u68 68),Z683⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z4837 u76 76),(R Z7688 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2429,(R Z5198 u90 90),Z2429,Z2429⟩,⟨Z3415,Z5607,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3656,(R (R Z5765 u56 56) u120 120),(R u65 Z31 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4410 u56 56) u120 120),(R Z6922 u28 28),(R (R Z912 u84 84) u90 90)⟩,⟨Z1898,(R (R Z4937 u90 90) u91 91),Z1898,Z1898⟩,⟨Z2644,(R Z5329 u90 90),Z2644,Z2644⟩⟩,⟨⟨(R u71 Z328 71),Z3863,Z6047,(R u71 Z328 71)⟩,⟨(R u94 Z1116 94),Z4627,Z7114,(R u94 Z1116 94)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z5022 u107 107),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z2851,(R (R Z5422 u91 91) u107 107),Z2851,Z2851⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4058 u90 90),(R (R Z6750 u4 4) u68 68),(R (R Z541 u76 76) u107 107)⟩,⟨Z1461,(R (R Z4767 u76 76) u84 84),(R Z7359 u28 28),Z1461⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z5111 u84 84),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨(R (R Z3123 u122 122) u128 128),Z5511,(R (R Z3123 u122 122) u128 128),(R (R Z3123 u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z722 7),Z4240,(R (R Z6822 u4 4) u68 68),(R u7 Z722 7)⟩,⟨(R u1 Z1668 1),(R Z4857 u76 76),(R Z7752 u28 28),(R u1 Z1668 1)⟩,⟨(R Z2475 u64 64),(R (R (R Z5219 u56 56) u91 91) u120 120),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3449,Z5646,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3715,(R Z5790 u107 107),(R u65 Z71 65)⟩,⟨(R Z969 u91 91),(R Z4476 u100 100),Z6967,(R Z969 u91 91)⟩,⟨Z1931,(R Z4953 u91 91),Z1931,Z1931⟩,⟨Z2668,(R (R Z5353 u90 90) u100 100),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z368 71),Z3885,Z6359,(R u71 Z368 71)⟩,⟨(R u71 Z1169 71),Z4671,Z7185,(R u71 Z1169 71)⟩,⟨Z2141,(R (R Z5044 u56 56) u120 120),Z2141,Z2141⟩,⟨(R u57 Z2939 57),(R (R Z5443 u91 91) u100 100),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z609,Z4091,(R (R Z6768 u4 4) u68 68),Z609⟩,⟨(R u126 (R u94 Z1536 94) 126),(R (R (R Z4790 u76 76) u90 90) u107 107),Z7483,(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2332,(R Z5141 u84 84),Z2332,Z2332⟩,⟨Z3255,(R Z5542 u107 107),Z3255,Z3255⟩⟩,⟨⟨Z771,(R Z4276 u90 90),(R (R (R Z6844 u4 4) u28 28) u68 68),Z771⟩,⟨Z1724,(R (R Z4875 u76 76) u107 107),Z1724,Z1724⟩,⟨(R u57 Z2518 57),(R Z5251 u100 100),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3509,(R (R Z5674 u100 100) u107 107),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3759,Z5827,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1046,(R Z4554 u107 107),Z7024,Z1046⟩,⟨(R u7 Z1981 7),Z4980,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2719,(R Z5374 u90 90),Z2719,Z2719⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z3988 u76 76) u90 90),(R (R Z6715 u4 4) u68 68),(R u65 Z424 65)⟩,⟨(R (R Z1234 u84 84) u120 120),Z4720,Z7267,(R (R Z1234 u84 84) u120 120)⟩,⟨Z2194,(R Z5067 u84 84),Z2194,Z2194⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z5465 u91 91),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z651,(R (R Z4127 u84 84) u90 90),(R (R Z6787 u4 4) u68 68),Z651⟩,⟨Z1577,(R (R Z4808 u76 76) u91 91),Z7566,Z1577⟩,⟨(R u62 Z2365 62),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3337,(R (R Z5578 u56 56) u120 120),Z3337,Z3337⟩⟩,⟨⟨(R Z807 u76 76),(R Z4311 u90 90),(R (R Z6865 u4 4) u68 68),(R Z807 u76 76)⟩,⟨Z1767,(R (R (R Z4898 u56 56) u76 76) u120 120),Z1767,Z1767⟩,⟨Z2572,Z5276,Z2572,Z2572⟩,⟨Z3566,(R (R (R Z5695 u56 56) u100 100) u120 120),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3616,(R (R Z5740 u56 56) u120 120),(R u1 Z18 1)⟩,⟨Z864,(R (R (R Z4359 u56 56) u91 91) u120 120),Z6892,Z864⟩,⟨Z1829,(R Z4922 u91 91),Z1829,Z1829⟩,⟨Z2626,(R (R Z5314 u90 90) u91 91),Z2626,Z2626⟩⟩,⟨⟨(R u7 Z305 7),Z3830,(R (R Z5872 u56 56) u120 120),(R u7 Z305 7)⟩,⟨Z1095,(R Z4600 u107 107),Z7070,Z1095⟩,⟨Z2032,Z5007,Z2032,Z2032⟩,⟨(R u62 Z2777 62),(R Z5402 u90 90),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4030 u76 76),(R (R (R Z6738 u4 4) u28 28) u68 68),(R Z491 u90 90)⟩,⟨(R Z1362 u28 28),(R Z4750 u76 76),(R Z7333 u28 28),(R Z1362 u28 28)⟩,⟨Z2253,(R (R (R Z5093 u84 84) u91 91) u107 107),Z2253,Z2253⟩,⟨Z3071,(R Z5494 u91 91),Z3071,Z3071⟩⟩,⟨⟨(R u94 Z690 94),(R Z4195 u91 91),(R (R Z6809 u4 4) u68 68),(R u94 Z690 94)⟩,⟨(R u94 Z1634 94),(R (R Z4841 u76 76) u100 100),(R Z7696 u28 28),(R u94 Z1634 94)⟩,⟨Z2437,(R Z5206 u90 90),Z2437,Z2437⟩,⟨Z3427,(R Z5619 u107 107),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z35,Z3666,(R (R Z5771 u56 56) u120 120),Z35⟩,⟨(R (R Z916 u84 84) u90 90),Z4419,Z6928,(R (R Z916 u84 84) u90 90)⟩,⟨Z1903,(R Z4941 u90 90),Z1903,Z1903⟩,⟨Z2648,(R Z5335 u90 90),Z2648,Z2648⟩⟩,⟨⟨(R u71 Z332 71),Z3873,Z6115,(R u71 Z332 71)⟩,⟨(R u7 Z1135 7),Z4644,(R Z7133 u28 28),(R u7 Z1135 7)⟩,⟨(R u57 Z2095 57),(R Z5027 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2865,(R Z5426 u91 91),Z2865,Z2865⟩⟩,⟨⟨Z550,(R Z4064 u91 91),(R (R (R Z6754 u4 4) u28 28) u68 68),Z550⟩,⟨(R Z1471 u30 30),(R (R Z4772 u76 76) u100 100),Z7384,(R Z1471 u30 30)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R Z5120 u84 84),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z5518 u56 56) u120 120),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z736 71),Z4248,(R (R (R Z6829 u4 4) u28 28) u68 68),(R u71 Z736 71)⟩,⟨(R u65 Z1689 65),(R Z4862 u76 76),(R Z7763 u28 28),(R u65 Z1689 65)⟩,⟨Z2485,(R Z5226 u107 107),Z2485,Z2485⟩,⟨Z3456,Z5652,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3732,(R Z5797 u107 107),(R u7 (R u1 Z101 1) 7)⟩,⟨Z983,(R Z4490 u100 100),Z6978,Z983⟩,⟨Z1945,(R Z4958 u91 91),Z1945,Z1945⟩,⟨Z2675,(R (R Z5357 u90 90) u100 100),Z2675,Z2675⟩⟩,⟨⟨Z387,Z3907,Z6395,Z387⟩,⟨(R u71 Z1175 71),(R (R Z4683 u56 56) u120 120),Z7198,(R u71 Z1175 71)⟩,⟨Z2160,(R (R Z5051 u56 56) u120 120),Z2160,Z2160⟩,⟨(R u57 Z2943 57),(R (R Z5450 u91 91) u100 100),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z625,Z4096,(R (R Z6772 u4 4) u68 68),Z625⟩,⟨(R u94 (R Z1547 u90 90) 94),(R (R Z4795 u76 76) u90 90),Z7508,(R u94 (R Z1547 u90 90) 94)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5147 u84 84),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨(R (R Z3259 u125 125) u128 128),Z5550,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z777,(R Z4283 u90 90),(R (R Z6849 u4 4) u68 68),Z777⟩,⟨Z1743,(R Z4881 u76 76),Z1743,Z1743⟩,⟨(R u121 Z2542 121),(R Z5259 u107 107),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3519,(R (R Z5679 u100 100) u107 107),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z265,Z3764,(R (R Z5836 u56 56) u120 120),Z265⟩,⟨Z1058,Z4560,Z7039,Z1058⟩,⟨(R u7 Z1990 7),Z4987,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2726,(R Z5378 u90 90),Z2726,Z2726⟩⟩,⟨⟨(R u65 Z431 65),(R Z3996 u76 76),(R (R Z6719 u4 4) u68 68),(R u65 Z431 65)⟩,⟨(R u57 Z1245 57),(R (R Z4726 u56 56) u120 120),Z7294,(R u57 Z1245 57)⟩,⟨Z2207,(R Z5071 u84 84),Z2207,Z2207⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z5471 u91 91),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z656,(R Z4151 u84 84),(R (R Z6791 u4 4) u68 68),Z656⟩,⟨Z1589,(R Z4813 u76 76),(R Z7591 u28 28),Z1589⟩,⟨Z2402,(R Z5176 u84 84),Z2402,Z2402⟩,⟨Z3373,(R (R Z5584 u56 56) u120 120),Z3373,Z3373⟩⟩,⟨⟨Z811,(R (R Z4322 u91 91) u100 100),(R (R Z6869 u4 4) u68 68),Z811⟩,⟨Z1773,(R (R Z4905 u84 84) u90 90),Z1773,Z1773⟩,⟨Z2582,(R Z5284 u107 107),Z2582,Z2582⟩,⟨Z3572,(R Z5703 u100 100),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,Z5752,(R u65 Z22 65)⟩,⟨Z879,Z4371,Z6900,Z879⟩,⟨Z1839,Z4927,Z1839,Z1839⟩,⟨Z2634,(R (R (R Z5318 u90 90) u91 91) u107 107),Z2634,Z2634⟩⟩,⟨⟨(R u71 Z319 71),Z3840,(R (R Z5977 u4 4) u68 68),(R u71 Z319 71)⟩,⟨(R Z1102 u30 30),(R (R (R Z4610 u56 56) u107 107) u120 120),Z7076,(R Z1102 u30 30)⟩,⟨(R Z2054 u56 56),Z5013,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u62 Z2790 62),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z499,(R (R (R Z4039 u56 56) u76 76) u120 120),(R (R Z6742 u4 4) u68 68),Z499⟩,⟨(R Z1366 u28 28),(R (R (R Z4756 u76 76) u84 84) u100 100),Z7338,(R Z1366 u28 28)⟩,⟨Z2257,(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),Z2257,Z2257⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z5501 u91 91),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z705,Z4216,(R (R Z6813 u4 4) u68 68),Z705⟩,⟨Z1640,(R (R (R (R Z4846 u56 56) u76 76) u100 100) u120 120),(R Z7737 u28 28),Z1640⟩,⟨(R Z2449 u107 107),(R (R Z5210 u91 91) u100 100),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3434,Z5632,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3677,(R (R Z5780 u56 56) u120 120),(R u1 Z43 1)⟩,⟨Z928,(R Z4434 u107 107),Z6937,Z928⟩,⟨Z1919,(R Z4945 u90 90),Z1919,Z1919⟩,⟨Z2658,(R Z5339 u90 90),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z337 7),Z3877,(R Z6195 u28 28),(R u7 Z337 7)⟩,⟨(R u7 Z1143 7),Z4652,Z7156,(R u7 Z1143 7)⟩,⟨Z2105,(R (R Z5033 u56 56) u120 120),Z2105,Z2105⟩,⟨(R Z2872 u120 120),(R Z5432 u91 91),(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4076 u100 100),(R (R Z6758 u4 4) u68 68),(R Z569 u28 28)⟩,⟨(R u94 Z1481 94),(R Z4778 u76 76),(R Z7424 u28 28),(R u94 Z1481 94)⟩,⟨Z2306,(R (R Z5127 u84 84) u100 100),Z2306,Z2306⟩,⟨(R u62 Z3191 62),(R Z5524 u100 100),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4256 u90 90) u91 91),(R (R Z6833 u4 4) u68 68),(R u71 Z745 71)⟩,⟨(R u65 Z1698 65),(R Z4866 u76 76),Z7778,(R u65 Z1698 65)⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z5235 u100 100),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3471,(R (R (R Z5660 u56 56) u100 100) u120 120),Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z194,Z3739,(R Z5806 u107 107),Z194⟩,⟨(R (R Z996 u4 4) u28 28),Z4516,(R Z6992 u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨Z1957,(R (R (R Z4963 u56 56) u91 91) u120 120),Z1957,Z1957⟩,⟨Z2682,(R (R Z5362 u90 90) u100 100),Z2682,Z2682⟩⟩,⟨⟨(R u1 Z398 1),Z3942,(R Z6551 u28 28),(R u1 Z398 1)⟩,⟨Z1203,(R (R Z4699 u56 56) u120 120),(R Z7250 u28 28),Z1203⟩,⟨Z2166,(R (R Z5057 u84 84) u90 90),Z2166,Z2166⟩,⟨(R u57 Z2947 57),(R Z5454 u91 91),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z632,Z4108,(R (R Z6777 u4 4) u68 68),Z632⟩,⟨Z1559,(R (R Z4799 u76 76) u91 91),Z7518,Z1559⟩,⟨(R Z2347 u125 125),(R Z5152 u84 84),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3317,Z5562,Z3317,Z3317⟩⟩,⟨⟨Z783,(R Z4291 u90 90),(R (R Z6856 u4 4) u68 68),Z783⟩,⟨Z1756,(R Z4885 u76 76),Z1756,Z1756⟩,⟨(R u121 Z2550 121),Z5264,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3528,(R Z5686 u100 100),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z270,Z3780,(R (R Z5844 u56 56) u120 120),Z270⟩,⟨Z1072,Z4576,Z7045,Z1072⟩,⟨(R u7 Z1997 7),(R Z4992 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2741,(R (R Z5382 u90 90) u107 107),Z2741,Z2741⟩⟩,⟨⟨Z452,(R Z4008 u76 76),(R (R Z6723 u4 4) u68 68),Z452⟩,⟨(R u121 Z1280 121),(R Z4734 u76 76),Z7300,(R u121 Z1280 121)⟩,⟨Z2213,(R (R Z5075 u84 84) u90 90),Z2213,Z2213⟩,⟨(R u57 Z3021 57),(R (R Z5475 u91 91) u107 107),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z665,(R Z4162 u84 84),(R (R (R Z6796 u4 4) u28 28) u68 68),Z665⟩,⟨(R Z1601 u91 91),(R (R (R Z4823 u56 56) u76 76) u120 120),Z7623,(R Z1601 u91 91)⟩,⟨Z2407,(R (R (R Z5184 u56 56) u84 84) u120 120),Z2407,Z2407⟩,⟨Z3380,(R (R Z5589 u100 100) u107 107),Z3380,Z3380⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4336 u91 91) u107 107),(R (R Z6873 u4 4) u68 68),(R u1 Z825 1)⟩,⟨Z1791,(R (R Z4909 u84 84) u100 100),Z1791,Z1791⟩,⟨Z2589,(R (R Z5295 u56 56) u120 120),Z2589,Z2589⟩,⟨Z3589,Z5711,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3647,(R (R (R Z5758 u56 56) u107 107) u120 120),(R u65 Z27 65)⟩,⟨Z887,(R Z4387 u107 107),Z6911,Z887⟩,⟨Z1879,Z4931,Z1879,Z1879⟩,⟨Z2639,(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),Z2639,Z2639⟩⟩,⟨⟨(R u71 Z324 71),Z3859,(R (R Z6005 u4 4) u68 68),(R u71 Z324 71)⟩,⟨Z1108,(R Z4619 u107 107),Z7088,Z1108⟩,⟨(R Z2078 u100 100),(R (R Z5018 u56 56) u120 120),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2836,(R (R (R Z5416 u56 56) u90 90) u120 120),Z2836,Z2836⟩⟩,⟨⟨Z514,(R Z4048 u76 76),(R (R Z6746 u4 4) u68 68),Z514⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R Z4763 u76 76) u84 84),Z7347,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2261,(R Z5104 u84 84),Z2261,Z2261⟩,⟨Z3117,(R (R (R Z5507 u56 56) u91 91) u120 120),Z3117,Z3117⟩⟩,⟨⟨(R u7 Z714 7),Z4223,(R (R Z6817 u4 4) u68 68),(R u7 Z714 7)⟩,⟨Z1649,(R (R Z4850 u76 76) u107 107),(R Z7742 u28 28),Z1649⟩,⟨Z2454,(R Z5214 u91 91),Z2454,Z2454⟩,⟨Z3443,Z5637,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3708,Z5785,(R u65 Z67 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z4458 u56 56) u120 120),(R Z6949 u28 28),(R (R Z964 u84 84) u91 91)⟩,⟨Z1923,(R (R (R Z4949 u56 56) u90 90) u120 120),Z1923,Z1923⟩,⟨Z2663,(R Z5346 u90 90),Z2663,Z2663⟩⟩,⟨⟨(R u7 Z344 7),Z3881,Z6295,(R u7 Z344 7)⟩,⟨(R u71 Z1161 71),(R (R Z4662 u56 56) u120 120),Z7173,(R u71 Z1161 71)⟩,⟨(R u121 Z2126 121),Z5037,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2876 u120 120),(R Z5437 u91 91),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z599,Z4084,(R (R Z6762 u4 4) u68 68),Z599⟩,⟨Z1490,(R (R (R Z4784 u76 76) u90 90) u91 91),(R Z7451 u28 28),Z1490⟩,⟨Z2318,(R (R (R (R Z5135 u56 56) u84 84) u100 100) u120 120),Z2318,Z2318⟩,⟨(R Z3232 u64 64),(R Z5531 u100 100),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4263 u90 90),(R (R (R Z6840 u4 4) u28 28) u68 68),(R u71 Z751 71)⟩,⟨(R u65 Z1704 65),(R (R Z4870 u76 76) u107 107),Z7832,(R u65 Z1704 65)⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z5247 u100 100),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3498,(R (R (R Z5669 u56 56) u100 100) u120 120),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3754,(R Z5816 u107 107),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1032,Z4526,(R Z6997 u28 28),Z1032⟩,⟨(R (R Z1974 u110 110) u118 118),Z4973,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z5367 u90 90),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z3978 u76 76) u84 84),Z6683,(R u65 Z415 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z4710 u56 56) u120 120),(R Z7255 u28 28),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5062 u84 84),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u121 Z2957 121),(R (R (R Z5461 u56 56) u91 91) u120 120),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z646,Z4114,(R (R (R Z6783 u4 4) u28 28) u68 68),Z646⟩,⟨Z1566,(R (R (R Z4804 u76 76) u91 91) u107 107),(R Z7527 u28 28),Z1566⟩,⟨(R u62 Z2358 62),(R (R Z5158 u84 84) u107 107),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3326,Z5571,Z3326,Z3326⟩⟩,⟨⟨Z800,(R (R (R Z4303 u56 56) u90 90) u120 120),(R (R Z6860 u4 4) u68 68),Z800⟩,⟨(R Z1760 u100 100),(R Z4890 u76 76),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2563,Z5270,Z2563,Z2563⟩,⟨Z3546,(R (R (R Z5690 u56 56) u100 100) u120 120),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z293,Z3801,Z5852,Z293⟩,⟨Z1076,(R (R Z4580 u56 56) u120 120),Z7056,Z1076⟩,⟨(R u71 Z2013 71),(R Z4996 u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2758,(R (R Z5388 u90 90) u107 107),Z2758,Z2758⟩⟩,⟨⟨Z460,(R (R Z4016 u76 76) u107 107),(R (R Z6727 u4 4) u68 68),Z460⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z4740 u76 76),Z7314,(R (R Z1311 u28 28) u30 30)⟩,⟨Z2245,(R (R (R Z5079 u84 84) u90 90) u107 107),Z2245,Z2245⟩,⟨(R u57 Z3031 57),(R Z5481 u91 91),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z678 u30 30),(R Z4172 u84 84),(R (R Z6800 u4 4) u68 68),(R Z678 u30 30)⟩,⟨(R Z1605 u91 91),(R Z4832 u76 76),Z7639,(R Z1605 u91 91)⟩,⟨Z2418,(R (R Z5193 u90 90) u91 91),Z2418,Z2418⟩,⟨Z3386,(R (R (R Z5595 u56 56) u100 100) u120 120),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z845 65),(R Z4342 u91 91),(R (R Z6878 u4 4) u68 68),(R u65 Z845 65)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z4913 u84 84),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R (R Z2608 u118 118) u122 122),(R (R Z5300 u56 56) u120 120),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3595,Z5716,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3613,Z5733,(R u1 Z13 1)⟩,⟨(R u65 Z854 65),(R Z4352 u91 91),Z6888,(R u65 Z854 65)⟩,⟨Z1823,(R Z4919 u84 84),Z1823,Z1823⟩,⟨Z2619,(R (R Z5310 u56 56) u120 120),Z2619,Z2619⟩⟩,⟨⟨Z298,Z3823,(R (R Z5866 u56 56) u120 120),Z298⟩,⟨Z1086,(R Z4594 u107 107),Z7067,Z1086⟩,⟨(R u71 Z2022 71),(R Z5003 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z5397 u90 90),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4023 u76 76),(R (R Z6734 u4 4) u68 68),(R Z488 u76 76)⟩,⟨Z1358,(R Z4747 u76 76),Z7328,Z1358⟩,⟨Z2250,(R (R Z5087 u84 84) u90 90),Z2250,Z2250⟩,⟨(R u121 Z3046 121),(R (R (R Z5491 u56 56) u91 91) u120 120),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u94 Z684 94),(R Z4190 u90 90),(R (R Z6806 u4 4) u68 68),(R u94 Z684 94)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z4838 u76 76) u100 100),(R Z7690 u28 28),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2430,(R (R Z5199 u90 90) u107 107),Z2430,Z2430⟩,⟨Z3417,(R (R Z5614 u56 56) u120 120),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3658,Z5766,(R u65 Z32 65)⟩,⟨(R Z913 u84 84),(R (R Z4411 u56 56) u120 120),Z6923,(R Z913 u84 84)⟩,⟨Z1899,(R Z4938 u90 90),Z1899,Z1899⟩,⟨Z2645,(R Z5330 u90 90),Z2645,Z2645⟩⟩,⟨⟨(R u71 Z329 71),Z3864,Z6059,(R u71 Z329 71)⟩,⟨(R u94 Z1119 94),Z4636,(R Z7118 u28 28),(R u94 Z1119 94)⟩,⟨Z2083,(R Z5023 u107 107),Z2083,Z2083⟩,⟨Z2862,(R Z5423 u91 91),Z2862,Z2862⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z4059 u90 90),(R (R Z6751 u4 4) u68 68),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1464,(R (R Z4768 u76 76) u90 90),Z7364,Z1464⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z5112 u56 56) u84 84) u120 120),(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z5514,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4242 u56 56) u120 120),(R (R Z6823 u4 4) u68 68),(R u7 Z723 7)⟩,⟨(R u1 Z1672 1),(R (R Z4859 u76 76) u107 107),(R Z7753 u28 28),(R u1 Z1672 1)⟩,⟨(R Z2477 u64 64),(R Z5221 u91 91),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3451,(R (R Z5647 u56 56) u120 120),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z88,Z3716,(R (R (R Z5793 u56 56) u107 107) u120 120),Z88⟩,⟨Z971,(R (R Z4478 u100 100) u107 107),(R Z6972 u28 28),Z971⟩,⟨Z1936,(R Z4955 u91 91),Z1936,Z1936⟩,⟨Z2669,(R (R (R Z5354 u90 90) u100 100) u107 107),Z2669,Z2669⟩⟩,⟨⟨(R u71 Z369 71),Z3886,Z6375,(R u71 Z369 71)⟩,⟨(R u71 Z1171 71),Z4674,Z7190,(R u71 Z1171 71)⟩,⟨Z2151,Z5046,Z2151,Z2151⟩,⟨(R u57 Z2940 57),(R (R (R Z5445 u91 91) u100 100) u107 107),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z620,Z4092,(R (R (R Z6769 u4 4) u28 28) u68 68),Z620⟩,⟨(R u126 (R u94 Z1541 94) 126),(R (R Z4791 u76 76) u90 90),Z7484,(R u126 (R u94 Z1541 94) 126)⟩,⟨Z2334,(R Z5142 u84 84),Z2334,Z2334⟩,⟨Z3256,Z5545,Z3256,Z3256⟩⟩,⟨⟨Z772,(R (R Z4278 u90 90) u107 107),(R (R (R Z6845 u4 4) u28 28) u68 68),Z772⟩,⟨Z1726,(R Z4876 u76 76),Z1726,Z1726⟩,⟨(R u121 Z2535 121),(R Z5254 u100 100),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3512,(R (R Z5676 u100 100) u107 107),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z247,Z3760,(R (R Z5829 u56 56) u120 120),Z247⟩,⟨Z1049,(R Z4555 u107 107),Z7025,Z1049⟩,⟨(R u7 Z1984 7),Z4981,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2722,(R Z5375 u90 90),Z2722,Z2722⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z3990 u76 76) u91 91),(R (R Z6716 u4 4) u68 68),(R u65 Z427 65)⟩,⟨Z1235,(R (R Z4722 u56 56) u120 120),Z7268,Z1235⟩,⟨Z2196,(R Z5068 u84 84),Z2196,Z2196⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z5467 u91 91),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z652,(R (R Z4130 u84 84) u91 91),(R (R Z6788 u4 4) u68 68),Z652⟩,⟨Z1579,(R (R Z4809 u76 76) u91 91),Z7582,Z1579⟩,⟨(R u62 Z2367 62),(R Z5171 u84 84),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3339,Z5580,Z3339,Z3339⟩⟩,⟨⟨Z808,(R Z4315 u91 91),(R (R Z6866 u4 4) u68 68),Z808⟩,⟨Z1768,(R Z4899 u76 76),Z1768,Z1768⟩,⟨Z2576,(R Z5279 u107 107),Z2576,Z2576⟩,⟨Z3568,(R Z5696 u100 100),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3617,(R (R Z5744 u56 56) u120 120),(R u65 Z19 65)⟩,⟨Z873,(R (R (R Z4360 u56 56) u91 91) u120 120),Z6894,Z873⟩,⟨Z1830,Z4923,Z1830,Z1830⟩,⟨Z2629,(R (R (R Z5315 u90 90) u91 91) u100 100),Z2629,Z2629⟩⟩,⟨⟨(R u7 Z309 7),Z3833,(R (R Z5957 u4 4) u68 68),(R u7 Z309 7)⟩,⟨(R Z1097 u30 30),(R Z4602 u107 107),(R Z7072 u28 28),(R Z1097 u30 30)⟩,⟨Z2035,(R (R Z5009 u56 56) u120 120),Z2035,Z2035⟩,⟨(R u62 Z2780 62),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4032 u76 76),(R (R Z6739 u4 4) u68 68),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1363 u28 28),(R (R Z4751 u76 76) u84 84),Z7334,(R Z1363 u28 28)⟩,⟨Z2254,(R (R Z5094 u84 84) u91 91),Z2254,Z2254⟩,⟨(R Z3092 u64 64),(R (R (R Z5496 u56 56) u91 91) u120 120),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u94 Z692 94),Z4198,(R (R Z6810 u4 4) u68 68),(R u94 Z692 94)⟩,⟨(R u94 Z1635 94),(R (R Z4842 u76 76) u100 100),Z7729,(R u94 Z1635 94)⟩,⟨Z2441,(R Z5207 u90 90),Z2441,Z2441⟩,⟨Z3428,(R (R (R Z5622 u56 56) u107 107) u120 120),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3670,Z5772,(R u1 Z40 1)⟩,⟨Z917,(R Z4422 u100 100),Z6933,Z917⟩,⟨Z1905,(R Z4942 u90 90),Z1905,Z1905⟩,⟨Z2649,(R Z5336 u90 90),Z2649,Z2649⟩⟩,⟨⟨(R u71 Z333 71),Z3874,Z6155,(R u71 Z333 71)⟩,⟨(R u7 Z1137 7),Z4647,(R Z7134 u28 28),(R u7 Z1137 7)⟩,⟨(R u57 Z2097 57),Z5029,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2866,(R (R (R Z5428 u56 56) u91 91) u120 120),Z2866,Z2866⟩⟩,⟨⟨Z553,Z4067,(R (R Z6755 u4 4) u68 68),Z553⟩,⟨(R Z1472 u30 30),(R Z4774 u76 76),Z7385,(R Z1472 u30 30)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z5121 u84 84),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u62 Z3181 62),Z5519,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z739 71),Z4251,(R (R Z6830 u4 4) u68 68),(R u71 Z739 71)⟩,⟨(R u65 Z1692 65),(R Z4863 u76 76),(R Z7764 u28 28),(R u65 Z1692 65)⟩,⟨Z2487,Z5227,Z2487,Z2487⟩,⟨Z3458,(R (R Z5654 u100 100) u107 107),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3733,(R (R (R Z5799 u56 56) u107 107) u120 120),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z992 u28 28),(R Z4494 u100 100),(R Z6982 u28 28),(R Z992 u28 28)⟩,⟨Z1950,(R Z4959 u91 91),Z1950,Z1950⟩,⟨Z2676,(R (R Z5358 u90 90) u100 100),Z2676,Z2676⟩⟩,⟨⟨(R u1 Z389 1),(R Z3915 u91 91),(R Z6455 u28 28),(R u1 Z389 1)⟩,⟨Z1182,(R (R Z4684 u56 56) u120 120),(R Z7228 u28 28),Z1182⟩,⟨Z2161,(R (R Z5054 u56 56) u120 120),Z2161,Z2161⟩,⟨(R u57 Z2944 57),(R (R (R (R Z5451 u56 56) u91 91) u100 100) u120 120),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z626,Z4098,(R (R Z6773 u4 4) u68 68),Z626⟩,⟨Z1553,(R (R (R (R Z4796 u56 56) u76 76) u90 90) u120 120),Z7510,Z1553⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z5148 u84 84) u107 107),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z5553 u107 107),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z779,(R Z4284 u90 90),(R (R Z6850 u4 4) u68 68),Z779⟩,⟨Z1744,(R Z4882 u76 76),Z1744,Z1744⟩,⟨(R u121 Z2544 121),Z5260,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3521,(R Z5680 u100 100),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z267,Z3775,Z5838,Z267⟩,⟨Z1062,Z4564,Z7041,Z1062⟩,⟨(R u7 Z1992 7),(R (R Z4988 u56 56) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2731,(R (R (R Z5379 u56 56) u90 90) u120 120),Z2731,Z2731⟩⟩,⟨⟨Z436,(R Z3999 u76 76),(R (R Z6720 u4 4) u68 68),Z436⟩,⟨(R u57 Z1248 57),(R (R Z4727 u56 56) u120 120),Z7295,(R u57 Z1248 57)⟩,⟨Z2209,(R Z5072 u84 84),Z2209,Z2209⟩,⟨Z3018,(R Z5472 u91 91),Z3018,Z3018⟩⟩,⟨⟨Z657,(R (R Z4154 u84 84) u107 107),(R (R Z6793 u4 4) u68 68),Z657⟩,⟨Z1594,(R (R Z4814 u76 76) u100 100),(R Z7593 u28 28),Z1594⟩,⟨Z2403,(R (R (R Z5180 u56 56) u84 84) u120 120),Z2403,Z2403⟩,⟨Z3375,(R (R Z5585 u56 56) u120 120),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z814 1),(R Z4327 u91 91),(R (R Z6870 u4 4) u68 68),(R u1 Z814 1)⟩,⟨Z1779,(R (R Z4906 u84 84) u91 91),Z1779,Z1779⟩,⟨Z2584,Z5285,Z2584,Z2584⟩,⟨Z3574,(R (R (R Z5705 u56 56) u100 100) u120 120),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R Z5754 u107 107),(R u65 Z23 65)⟩,⟨Z881,Z4383,Z6901,Z881⟩,⟨(R Z1842 u4 4),(R Z4928 u107 107),(R Z1842 u4 4),(R Z1842 u4 4)⟩,⟨Z2635,(R (R Z5319 u90 90) u91 91),Z2635,Z2635⟩⟩,⟨⟨(R u71 Z320 71),Z3841,(R (R (R Z5991 u4 4) u28 28) u68 68),(R u71 Z320 71)⟩,⟨(R u94 Z1104 94),(R (R (R Z4611 u56 56) u107 107) u120 120),Z7078,(R u94 Z1104 94)⟩,⟨Z2058,Z5015,Z2058,Z2058⟩,⟨(R u62 Z2792 62),(R (R (R Z5412 u56 56) u90 90) u120 120),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z500,(R Z4042 u76 76),(R (R Z6743 u4 4) u68 68),Z500⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R Z4758 u76 76) u84 84),Z7340,(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2258,(R (R Z5100 u84 84) u91 91),Z2258,Z2258⟩,⟨Z3105,(R Z5502 u91 91),Z3105,Z3105⟩⟩,⟨⟨(R u7 Z707 7),(R Z4218 u107 107),(R (R Z6814 u4 4) u68 68),(R u7 Z707 7)⟩,⟨(R u94 Z1643 94),(R (R Z4847 u76 76) u100 100),(R Z7738 u28 28),(R u94 Z1643 94)⟩,⟨(R Z2450 u107 107),(R Z5211 u91 91),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3437,Z5633,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3696,Z5782,(R u1 Z44 1)⟩,⟨Z938,Z4439,Z6939,Z938⟩,⟨Z1920,(R Z4946 u90 90),Z1920,Z1920⟩,⟨Z2660,(R (R Z5340 u90 90) u100 100),Z2660,Z2660⟩⟩,⟨⟨(R u7 Z338 7),Z3878,Z6215,(R u7 Z338 7)⟩,⟨(R u7 Z1146 7),Z4654,Z7167,(R u7 Z1146 7)⟩,⟨(R u121 Z2115 121),Z5034,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2873 u120 120),(R Z5433 u91 91),(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨(R (R Z570 u4 4) u28 28),Z4078,(R (R Z6759 u4 4) u68 68),(R (R Z570 u4 4) u28 28)⟩,⟨Z1484,(R (R (R Z4781 u56 56) u76 76) u120 120),(R Z7434 u28 28),Z1484⟩,⟨Z2310,(R (R Z5128 u84 84) u100 100),Z2310,Z2310⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z5525 u100 100),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4258 u90 90),(R (R Z6835 u4 4) u68 68),(R u71 Z746 71)⟩,⟨(R u65 Z1700 65),(R Z4867 u76 76),Z7779,(R u65 Z1700 65)⟩,⟨(R Z2502 u110 110),Z5241,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3472,(R Z5665 u100 100),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3741,(R (R (R Z5808 u56 56) u107 107) u120 120),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,(R Z4518 u107 107),(R Z6993 u28 28),Z1023⟩,⟨Z1963,(R Z4965 u91 91),Z1963,Z1963⟩,⟨Z2686,(R Z5363 u90 90),Z2686,Z2686⟩⟩,⟨⟨(R u1 Z401 1),Z3966,(R Z6555 u28 28),(R u1 Z401 1)⟩,⟨(R Z1205 u56 56),(R (R Z4700 u56 56) u120 120),(R Z7251 u28 28),(R Z1205 u56 56)⟩,⟨Z2171,(R (R Z5058 u84 84) u91 91),Z2171,Z2171⟩,⟨(R u57 Z2948 57),(R Z5456 u91 91),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z635,(R (R Z4110 u56 56) u120 120),(R (R Z6779 u4 4) u68 68),Z635⟩,⟨Z1560,(R (R Z4800 u76 76) u91 91),(R Z7522 u28 28),Z1560⟩,⟨(R u62 Z2351 62),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3319,(R (R Z5563 u56 56) u120 120),Z3319,Z3319⟩⟩,⟨⟨Z788,(R Z4294 u90 90),(R (R Z6857 u4 4) u68 68),Z788⟩,⟨Z1757,(R (R (R Z4886 u56 56) u76 76) u120 120),Z1757,Z1757⟩,⟨(R u121 Z2551 121),(R (R Z5265 u56 56) u120 120),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3530,(R Z5687 u100 100),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z271,Z3782,(R (R Z5847 u56 56) u120 120),Z271⟩,⟨Z1073,(R (R Z4577 u56 56) u120 120),Z7047,Z1073⟩,⟨(R u71 Z2007 71),(R (R Z4993 u100 100) u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2744,(R (R Z5383 u90 90) u107 107),Z2744,Z2744⟩⟩,⟨⟨Z453,(R Z4010 u76 76),(R (R Z6724 u4 4) u68 68),Z453⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z4735 u76 76) u90 90),Z7301,(R (R Z1282 u90 90) u91 91)⟩,⟨Z2242,(R (R (R Z5076 u84 84) u90 90) u100 100),Z2242,Z2242⟩,⟨(R u57 Z3022 57),(R (R Z5476 u91 91) u107 107),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z675 u30 30),(R Z4163 u84 84),(R (R Z6797 u4 4) u68 68),(R Z675 u30 30)⟩,⟨(R Z1602 u91 91),(R Z4824 u76 76),Z7628,(R Z1602 u91 91)⟩,⟨Z2412,(R (R (R Z5187 u56 56) u84 84) u120 120),Z2412,Z2412⟩,⟨Z3382,(R Z5591 u100 100),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z827 1),(R Z4338 u91 91),(R (R Z6874 u4 4) u68 68),(R u1 Z827 1)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z4910 u84 84),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2590,Z5296,Z2590,Z2590⟩,⟨Z3591,Z5712,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3649,(R Z5759 u107 107),(R u65 Z28 65)⟩,⟨Z897,(R Z4388 u107 107),Z6912,Z897⟩,⟨Z1893,Z4933,Z1893,Z1893⟩,⟨Z2640,(R (R Z5326 u90 90) u91 91),Z2640,Z2640⟩⟩,⟨⟨(R u71 Z325 71),Z3860,(R (R Z6007 u4 4) u68 68),(R u71 Z325 71)⟩,⟨(R u94 Z1110 94),(R Z4620 u107 107),Z7091,(R u94 Z1110 94)⟩,⟨(R (R Z2079 u100 100) u120 120),Z5019,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z2842,(R (R Z5419 u91 91) u100 100),Z2842,Z2842⟩⟩,⟨⟨Z515,Z4054,(R (R Z6747 u4 4) u68 68),Z515⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R Z4764 u76 76) u84 84),(R Z7353 u28 28),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2262,(R Z5105 u84 84),Z2262,Z2262⟩,⟨(R (R Z3118 u122 122) u128 128),(R Z5508 u91 91),(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),Z4224,(R (R Z6818 u4 4) u68 68),(R u7 Z716 7)⟩,⟨(R Z1657 u128 128),(R Z4853 u76 76),(R Z7743 u28 28),(R Z1657 u128 128)⟩,⟨Z2461,(R Z5215 u91 91),Z2461,Z2461⟩,⟨Z3445,(R (R Z5640 u56 56) u120 120),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3710,(R (R Z5786 u56 56) u120 120),(R u65 Z68 65)⟩,⟨(R Z966 u84 84),(R (R Z4459 u56 56) u120 120),Z6955,(R Z966 u84 84)⟩,⟨Z1924,(R Z4950 u90 90),Z1924,Z1924⟩,⟨Z2664,(R (R (R Z5349 u56 56) u90 90) u120 120),Z2664,Z2664⟩⟩,⟨⟨(R u71 Z362 71),Z3882,(R Z6311 u28 28),(R u71 Z362 71)⟩,⟨(R u71 Z1163 71),(R (R Z4663 u56 56) u120 120),Z7176,(R u71 Z1163 71)⟩,⟨(R u121 Z2128 121),Z5038,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2877,(R Z5438 u91 91),Z2877,Z2877⟩⟩,⟨⟨Z602,(R Z4086 u107 107),(R (R Z6763 u4 4) u68 68),Z602⟩,⟨(R Z1499 u125 125),(R (R Z4785 u76 76) u90 90),Z7455,(R Z1499 u125 125)⟩,⟨Z2319,(R (R Z5136 u84 84) u100 100),Z2319,Z2319⟩,⟨(R Z3233 u64 64),Z5536,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z758,(R (R Z4266 u90 90) u100 100),(R (R (R Z6841 u4 4) u28 28) u68 68),Z758⟩,⟨Z1706,(R (R Z4872 u76 76) u107 107),Z1706,Z1706⟩,⟨Z2507,(R Z5248 u100 100),Z2507,Z2507⟩,⟨Z3500,(R Z5671 u100 100),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3756,Z5817,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1038,Z4532,(R Z7000 u28 28),Z1038⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z4976 u56 56) u120 120),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z5370 u56 56) u90 90) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u65 Z418 65),(R Z3982 u76 76),Z6695,(R u65 Z418 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z4711 u56 56) u120 120),Z7258,(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2186 u122 122),(R Z5063 u84 84),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 Z2961 121),(R Z5462 u91 91),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z647,Z4116,(R (R Z6784 u4 4) u68 68),Z647⟩,⟨Z1571,(R (R Z4805 u76 76) u91 91),(R Z7529 u28 28),Z1571⟩,⟨(R u62 Z2360 62),(R (R Z5159 u84 84) u107 107),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3327,Z5573,Z3327,Z3327⟩⟩,⟨⟨Z804,(R (R (R Z4304 u56 56) u90 90) u120 120),(R (R Z6861 u4 4) u68 68),Z804⟩,⟨(R Z1761 u100 100),(R (R (R Z4891 u56 56) u76 76) u120 120),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2566,Z5271,Z2566,Z2566⟩,⟨Z3550,(R Z5691 u100 100),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z294,Z3803,(R (R Z5854 u56 56) u120 120),Z294⟩,⟨Z1077,Z4587,(R Z7058 u28 28),Z1077⟩,⟨(R u71 Z2016 71),(R Z4998 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2761,(R (R Z5389 u90 90) u107 107),Z2761,Z2761⟩⟩,⟨⟨Z462,(R Z4018 u76 76),(R (R Z6729 u4 4) u68 68),Z462⟩,⟨(R Z1312 u28 28),(R Z4741 u76 76),Z7320,(R Z1312 u28 28)⟩,⟨Z2246,(R (R Z5080 u84 84) u90 90),Z2246,Z2246⟩,⟨(R u57 Z3032 57),(R (R (R Z5485 u56 56) u91 91) u120 120),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z679,(R (R (R Z4178 u56 56) u84 84) u120 120),(R (R Z6801 u4 4) u68 68),Z679⟩,⟨Z1606,(R Z4833 u76 76),(R Z7643 u28 28),Z1606⟩,⟨Z2423,(R Z5195 u90 90),Z2423,Z2423⟩,⟨Z3388,(R Z5596 u100 100),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z847 65),(R Z4343 u91 91),(R (R Z6879 u4 4) u68 68),(R u65 Z847 65)⟩,⟨(R Z1817 u107 107),(R Z4914 u84 84),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2610 u122 122),Z5301,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3596,(R Z5718 u107 107),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3614,(R (R Z5735 u56 56) u120 120),(R u1 Z15 1)⟩,⟨(R u65 Z856 65),(R Z4356 u91 91),Z6889,(R u65 Z856 65)⟩,⟨Z1824,(R Z4920 u84 84),Z1824,Z1824⟩,⟨Z2620,(R (R Z5311 u56 56) u120 120),Z2620,Z2620⟩⟩,⟨⟨(R u7 Z302 7),Z3824,(R (R Z5867 u56 56) u120 120),(R u7 Z302 7)⟩,⟨Z1088,(R Z4596 u107 107),Z7068,Z1088⟩,⟨(R u71 Z2023 71),Z5004,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R (R Z5400 u56 56) u90 90) u120 120),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4024 u76 76),(R (R Z6735 u4 4) u68 68),(R (R Z489 u76 76) u90 90)⟩,⟨Z1360,(R (R (R Z4748 u56 56) u76 76) u120 120),Z7330,Z1360⟩,⟨Z2251,(R (R Z5088 u84 84) u91 91),Z2251,Z2251⟩,⟨(R u121 Z3055 121),(R Z5492 u91 91),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u94 Z686 94),(R Z4191 u90 90),(R (R Z6807 u4 4) u68 68),(R u94 Z686 94)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z4839 u76 76) u100 100),(R Z7693 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2431,(R Z5201 u90 90),Z2431,Z2431⟩,⟨Z3424,Z5616,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3661,Z5768,(R u65 Z33 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4412 u56 56) u120 120),Z6925,(R (R Z914 u84 84) u90 90)⟩,⟨Z1900,(R Z4939 u90 90),Z1900,Z1900⟩,⟨Z2646,(R Z5332 u90 90),Z2646,Z2646⟩⟩,⟨⟨(R u71 Z330 71),Z3866,Z6083,(R u71 Z330 71)⟩,⟨(R Z1125 u118 118),(R (R Z4639 u56 56) u120 120),Z7122,(R Z1125 u118 118)⟩,⟨(R u57 Z2086 57),(R Z5024 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2863,(R Z5424 u91 91),Z2863,Z2863⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z4060 u90 90),(R (R Z6752 u4 4) u68 68),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R Z1469 u30 30),(R Z4770 u76 76),Z7367,(R Z1469 u30 30)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z5113 u84 84),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z5515,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4243 u56 56) u120 120),(R (R Z6825 u4 4) u68 68),(R u7 Z725 7)⟩,⟨(R u1 Z1674 1),(R Z4860 u76 76),(R Z7754 u28 28),(R u1 Z1674 1)⟩,⟨(R Z2478 u64 64),Z5222,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3452,(R (R Z5650 u56 56) u120 120),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3718,(R Z5794 u107 107),(R u7 (R u1 Z99 1) 7)⟩,⟨Z974,(R (R Z4480 u100 100) u107 107),Z6976,Z974⟩,⟨Z1937,(R Z4956 u91 91),Z1937,Z1937⟩,⟨Z2670,(R (R Z5355 u90 90) u100 100),Z2670,Z2670⟩⟩,⟨⟨(R u71 Z370 71),(R Z3895 u76 76),Z6379,(R u71 Z370 71)⟩,⟨(R u71 Z1172 71),Z4676,Z7195,(R u71 Z1172 71)⟩,⟨Z2157,(R (R Z5048 u56 56) u120 120),Z2157,Z2157⟩,⟨(R u57 Z2941 57),(R (R Z5447 u91 91) u100 100),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z621,Z4094,(R (R Z6770 u4 4) u68 68),Z621⟩,⟨(R u126 (R u94 Z1542 94) 126),(R (R Z4793 u76 76) u90 90),Z7497,(R u126 (R u94 Z1542 94) 126)⟩,⟨Z2336,(R (R (R Z5145 u56 56) u84 84) u120 120),Z2336,Z2336⟩,⟨Z3257,Z5547,Z3257,Z3257⟩⟩,⟨⟨Z774,(R (R Z4279 u90 90) u107 107),(R (R (R Z6846 u4 4) u28 28) u68 68),Z774⟩,⟨Z1729,(R Z4877 u76 76),Z1729,Z1729⟩,⟨(R u121 Z2538 121),(R (R (R Z5255 u56 56) u100 100) u120 120),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3515,(R (R (R (R Z5677 u56 56) u100 100) u107 107) u120 120),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z261,Z3762,Z5833,Z261⟩,⟨Z1053,(R Z4556 u107 107),Z7037,Z1053⟩,⟨(R u7 Z1986 7),Z4985,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2723,(R Z5376 u90 90),Z2723,Z2723⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z3991 u76 76) u91 91),(R (R Z6717 u4 4) u68 68),(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),(R (R Z4723 u56 56) u120 120),Z7274,(R u57 Z1239 57)⟩,⟨Z2198,(R Z5069 u84 84),Z2198,Z2198⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z5468 u91 91),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z653,(R Z4139 u84 84),(R (R Z6789 u4 4) u68 68),Z653⟩,⟨Z1583,(R (R (R (R Z4810 u56 56) u76 76) u91 91) u120 120),(R Z7588 u28 28),Z1583⟩,⟨(R u62 Z2368 62),(R Z5172 u84 84),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3341,(R (R Z5581 u56 56) u120 120),Z3341,Z3341⟩⟩,⟨⟨(R Z809 u76 76),(R Z4316 u91 91),(R (R Z6867 u4 4) u68 68),(R Z809 u76 76)⟩,⟨Z1770,(R (R (R Z4901 u56 56) u76 76) u120 120),Z1770,Z1770⟩,⟨Z2579,(R (R (R Z5282 u56 56) u107 107) u120 120),Z2579,Z2579⟩,⟨Z3569,(R (R (R Z5699 u56 56) u100 100) u120 120),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3618,(R (R Z5747 u56 56) u120 120),(R u65 Z20 65)⟩,⟨Z875,(R Z4362 u91 91),Z6895,Z875⟩,⟨Z1832,(R Z4925 u100 100),Z1832,Z1832⟩,⟨Z2632,(R (R Z5316 u90 90) u91 91),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z317 7),Z3835,(R (R Z5959 u4 4) u68 68),(R u7 Z317 7)⟩,⟨(R Z1098 u30 30),(R Z4604 u107 107),Z7073,(R Z1098 u30 30)⟩,⟨Z2041,Z5010,Z2041,Z2041⟩,⟨(R u62 Z2781 62),(R Z5406 u90 90),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z496,(R Z4036 u76 76),(R (R Z6740 u4 4) u68 68),Z496⟩,⟨(R Z1364 u28 28),(R (R (R Z4752 u76 76) u84 84) u90 90),Z7336,(R Z1364 u28 28)⟩,⟨Z2255,(R (R Z5096 u84 84) u91 91),Z2255,Z2255⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z5498 u91 91),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u94 Z695 94),Z4199,(R (R Z6811 u4 4) u68 68),(R u94 Z695 94)⟩,⟨Z1637,(R (R Z4843 u76 76) u100 100),(R Z7734 u28 28),Z1637⟩,⟨Z2443,(R Z5208 u91 91),Z2443,Z2443⟩,⟨Z3430,Z5626,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3672,(R (R Z5776 u56 56) u120 120),(R u1 Z41 1)⟩,⟨Z922,Z4427,Z6934,Z922⟩,⟨Z1911,(R (R Z4943 u90 90) u107 107),Z1911,Z1911⟩,⟨Z2651,(R (R (R Z5337 u56 56) u90 90) u120 120),Z2651,Z2651⟩⟩,⟨⟨Z334,Z3875,Z6175,Z334⟩,⟨(R u7 Z1139 7),Z4648,Z7148,(R u7 Z1139 7)⟩,⟨(R u57 Z2099 57),Z5030,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2868,(R Z5429 u91 91),Z2868,Z2868⟩⟩,⟨⟨Z559,Z4068,(R (R Z6756 u4 4) u68 68),Z559⟩,⟨(R u94 Z1475 94),(R (R Z4775 u76 76) u107 107),Z7386,(R u94 Z1475 94)⟩,⟨Z2295,(R (R (R Z5124 u56 56) u84 84) u120 120),Z2295,Z2295⟩,⟨(R u62 Z3182 62),(R Z5521 u100 100),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z740 71),Z4252,(R (R Z6831 u4 4) u68 68),(R u71 Z740 71)⟩,⟨(R u65 Z1694 65),(R Z4864 u76 76),(R Z7766 u28 28),(R u65 Z1694 65)⟩,⟨Z2489,(R (R Z5232 u56 56) u120 120),Z2489,Z2489⟩,⟨Z3469,(R Z5655 u100 100),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3735,(R Z5800 u107 107),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z994 u4 4) u28 28),(R (R (R Z4502 u56 56) u100 100) u120 120),Z6986,(R (R Z994 u4 4) u28 28)⟩,⟨Z1951,(R Z4960 u91 91),Z1951,Z1951⟩,⟨Z2680,(R (R (R (R Z5360 u56 56) u90 90) u100 100) u120 120),Z2680,Z2680⟩⟩,⟨⟨(R u1 Z392 1),Z3931,(R Z6535 u28 28),(R u1 Z392 1)⟩,⟨Z1193,Z4686,(R Z7248 u28 28),Z1193⟩,⟨Z2162,(R (R Z5055 u56 56) u120 120),Z2162,Z2162⟩,⟨(R u57 Z2945 57),(R (R Z5452 u91 91) u100 100),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z629,Z4099,(R (R Z6774 u4 4) u68 68),Z629⟩,⟨Z1554,(R (R Z4797 u76 76) u90 90),(R Z7512 u28 28),Z1554⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5150 u84 84),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R (R Z5556 u56 56) u107 107) u120 120),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z780,(R Z4286 u90 90),(R (R Z6851 u4 4) u68 68),Z780⟩,⟨Z1746,(R Z4883 u76 76),Z1746,Z1746⟩,⟨(R u121 Z2547 121),Z5261,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3522,(R (R (R Z5684 u56 56) u100 100) u120 120),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z268,Z3776,(R (R Z5840 u56 56) u120 120),Z268⟩,⟨Z1067,Z4568,(R Z7043 u28 28),Z1067⟩,⟨(R u7 Z1995 7),Z4990,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2735,(R Z5380 u90 90),Z2735,Z2735⟩⟩,⟨⟨Z440,(R (R Z4002 u76 76) u100 100),(R (R (R Z6721 u4 4) u28 28) u68 68),Z440⟩,⟨(R u57 Z1251 57),Z4732,(R Z7297 u28 28),(R u57 Z1251 57)⟩,⟨Z2210,(R (R (R Z5073 u84 84) u90 90) u91 91),Z2210,Z2210⟩,⟨(R u57 Z3019 57),(R (R Z5473 u91 91) u107 107),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z659,(R (R Z4155 u84 84) u107 107),(R (R Z6794 u4 4) u68 68),Z659⟩,⟨Z1595,(R (R Z4817 u76 76) u107 107),(R Z7595 u28 28),Z1595⟩,⟨Z2404,(R Z5181 u84 84),Z2404,Z2404⟩,⟨Z3376,Z5586,Z3376,Z3376⟩⟩,⟨⟨(R u1 Z817 1),(R Z4332 u91 91),(R (R Z6871 u4 4) u68 68),(R u1 Z817 1)⟩,⟨Z1787,(R Z4907 u84 84),Z1787,Z1787⟩,⟨Z2585,(R (R Z5289 u56 56) u120 120),Z2585,Z2585⟩,⟨Z3575,(R (R (R Z5706 u56 56) u100 100) u120 120),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3644,(R Z5755 u107 107),(R u65 Z25 65)⟩,⟨Z882,Z4384,Z6902,Z882⟩,⟨(R Z1844 u4 4),Z4929,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2637,(R (R Z5320 u90 90) u91 91),Z2637,Z2637⟩⟩,⟨⟨(R u71 Z321 71),Z3854,(R (R Z6001 u4 4) u68 68),(R u71 Z321 71)⟩,⟨Z1105,(R Z4614 u107 107),Z7081,Z1105⟩,⟨Z2071,Z5016,Z2071,Z2071⟩,⟨(R Z2795 u56 56),(R Z5413 u90 90),(R Z2795 u56 56),(R Z2795 u56 56)⟩⟩,⟨⟨Z503,(R Z4046 u76 76),(R (R Z6744 u4 4) u68 68),Z503⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z4759 u76 76) u84 84) u107 107),Z7342,(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2259,(R (R Z5101 u84 84) u91 91),Z2259,Z2259⟩,⟨Z3106,(R (R (R Z5503 u56 56) u91 91) u120 120),Z3106,Z3106⟩⟩,⟨⟨(R u7 Z710 7),(R Z4219 u107 107),(R (R Z6815 u4 4) u68 68),(R u7 Z710 7)⟩,⟨(R u94 Z1644 94),(R (R Z4848 u76 76) u100 100),(R Z7739 u28 28),(R u94 Z1644 94)⟩,⟨(R Z2452 u107 107),(R Z5212 u91 91),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3439,Z5634,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3703,(R (R Z5783 u56 56) u120 120),(R u1 Z45 1)⟩,⟨Z940,Z4442,Z6940,Z940⟩,⟨Z1921,(R Z4947 u90 90),Z1921,Z1921⟩,⟨Z2661,(R Z5342 u90 90),Z2661,Z2661⟩⟩,⟨⟨(R u7 Z342 7),Z3879,Z6219,(R u7 Z342 7)⟩,⟨(R u7 Z1148 7),Z4658,Z7168,(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),Z5035,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2874 u120 120),(R (R Z5434 u91 91) u107 107),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R (R Z571 u4 4) u28 28),Z4082,(R (R Z6760 u4 4) u68 68),(R (R Z571 u4 4) u28 28)⟩,⟨Z1485,(R Z4782 u76 76),Z7438,Z1485⟩,⟨Z2313,(R (R (R Z5129 u84 84) u100 100) u107 107),Z2313,Z2313⟩,⟨Z3211,(R Z5527 u100 100),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z748 71),(R Z4259 u90 90),(R (R Z6837 u4 4) u68 68),(R u71 Z748 71)⟩,⟨(R u65 Z1701 65),(R (R Z4868 u76 76) u107 107),Z7791,(R u65 Z1701 65)⟩,⟨(R (R Z2503 u110 110) u128 128),(R (R Z5244 u56 56) u120 120),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3488,(R Z5666 u100 100),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3752,(R (R (R Z5814 u56 56) u107 107) u120 120),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1025,(R Z4520 u107 107),(R Z6995 u28 28),Z1025⟩,⟨(R (R Z1971 u110 110) u118 118),Z4966,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2694,(R Z5365 u90 90),Z2694,Z2694⟩⟩,⟨⟨(R u1 Z402 1),(R Z3974 u76 76),(R Z6559 u28 28),(R u1 Z402 1)⟩,⟨(R Z1207 u56 56),Z4702,(R Z7253 u28 28),(R Z1207 u56 56)⟩,⟨Z2177,(R Z5059 u84 84),Z2177,Z2177⟩,⟨(R u121 Z2955 121),(R Z5457 u91 91),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z641,(R (R Z4111 u56 56) u120 120),(R (R Z6780 u4 4) u68 68),Z641⟩,⟨Z1564,(R (R Z4802 u76 76) u91 91),(R Z7523 u28 28),Z1564⟩,⟨(R u62 Z2354 62),(R Z5155 u84 84),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3321,Z5565,Z3321,Z3321⟩⟩,⟨⟨Z794,(R Z4300 u90 90),(R (R Z6858 u4 4) u68 68),Z794⟩,⟨Z1758,(R Z4887 u76 76),Z1758,Z1758⟩,⟨Z2560,(R Z5268 u107 107),Z2560,Z2560⟩,⟨Z3531,(R Z5688 u100 100),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z288,Z3783,(R (R Z5850 u56 56) u120 120),Z288⟩,⟨Z1074,(R (R Z4578 u56 56) u120 120),Z7051,Z1074⟩,⟨(R u71 Z2010 71),(R Z4994 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2745,(R (R Z5384 u90 90) u107 107),Z2745,Z2745⟩⟩,⟨⟨Z456,(R Z4012 u76 76),(R (R Z6725 u4 4) u68 68),Z456⟩,⟨Z1296,(R (R Z4736 u76 76) u91 91),Z7303,Z1296⟩,⟨Z2243,(R (R Z5077 u84 84) u90 90),Z2243,Z2243⟩,⟨(R u57 Z3029 57),(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z676 u30 30),(R Z4167 u84 84),(R (R Z6798 u4 4) u68 68),(R Z676 u30 30)⟩,⟨Z1603,(R Z4825 u76 76),(R Z7633 u28 28),Z1603⟩,⟨Z2413,(R (R (R Z5190 u56 56) u84 84) u120 120),Z2413,Z2413⟩,⟨Z3384,(R Z5592 u100 100),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z840 65),(R Z4339 u91 91),(R (R Z6875 u4 4) u68 68),(R u65 Z840 65)⟩,⟨(R Z1814 u100 100),(R Z4911 u84 84),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2602,Z5298,Z2602,Z2602⟩,⟨Z3593,(R (R Z5714 u56 56) u120 120),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3651,(R Z5760 u107 107),(R u65 Z29 65)⟩,⟨Z909,Z4391,Z6919,Z909⟩,⟨Z1894,(R (R Z4934 u56 56) u120 120),Z1894,Z1894⟩,⟨Z2642,(R Z5327 u90 90),Z2642,Z2642⟩⟩,⟨⟨(R u71 Z326 71),Z3861,Z6041,(R u71 Z326 71)⟩,⟨(R u94 Z1113 94),Z4623,Z7103,(R u94 Z1113 94)⟩,⟨(R Z2080 u120 120),Z5020,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R Z2848 u56 56),(R Z5420 u91 91),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z519,Z4055,(R (R Z6748 u4 4) u68 68),Z519⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),(R Z7356 u28 28),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2265,(R (R Z5106 u84 84) u107 107),Z2265,Z2265⟩,⟨(R (R Z3119 u122 122) u128 128),(R Z5509 u100 100),(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z719 7),Z4226,(R (R (R Z6819 u4 4) u28 28) u68 68),(R u7 Z719 7)⟩,⟨Z1659,(R Z4854 u76 76),(R Z7750 u28 28),Z1659⟩,⟨Z2463,(R Z5216 u91 91),Z2463,Z2463⟩,⟨Z3446,Z5642,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3712,(R (R Z5787 u56 56) u120 120),(R u65 Z69 65)⟩,⟨(R (R Z967 u84 84) u91 91),Z4464,Z6957,(R (R Z967 u84 84) u91 91)⟩,⟨Z1925,(R Z4951 u90 90),Z1925,Z1925⟩,⟨Z2665,(R Z5351 u90 90),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z363 71),Z3883,Z6335,(R u71 Z363 71)⟩,⟨(R u71 Z1165 71),Z4666,(R Z7178 u28 28),(R u71 Z1165 71)⟩,⟨(R Z2131 u107 107),(R (R Z5039 u56 56) u120 120),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z2934 57),(R (R (R Z5440 u56 56) u91 91) u120 120),(R u57 Z2934 57),(R u57 Z2934 57)⟩⟩,⟨⟨Z603,(R Z4087 u107 107),(R (R Z6764 u4 4) u68 68),Z603⟩,⟨(R u126 (R u94 Z1530 94) 126),(R (R (R Z4787 u76 76) u90 90) u100 100),Z7456,(R u126 (R u94 Z1530 94) 126)⟩,⟨Z2320,(R (R Z5137 u84 84) u100 100),Z2320,Z2320⟩,⟨(R Z3234 u64 64),(R (R Z5539 u56 56) u120 120),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z761,(R Z4274 u90 90),(R (R (R Z6842 u4 4) u28 28) u68 68),Z761⟩,⟨Z1712,(R (R (R (R Z4873 u56 56) u76 76) u107 107) u120 120),Z1712,Z1712⟩,⟨(R u57 Z2509 57),(R (R Z5249 u100 100) u107 107),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3501,(R (R Z5672 u100 100) u107 107),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3757,(R (R Z5820 u56 56) u120 120),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1041,Z4540,Z7011,Z1041⟩,⟨(R (R Z1976 u110 110) u118 118),Z4978,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z5372 u90 90),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u65 Z421 65),(R Z3984 u76 76),(R (R Z6713 u4 4) u68 68),(R u65 Z421 65)⟩,⟨(R Z1232 u120 120),(R (R Z4712 u56 56) u120 120),Z7261,(R Z1232 u120 120)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5065 u84 84),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u121 Z2962 121),(R Z5463 u91 91),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z649,Z4118,(R (R Z6785 u4 4) u68 68),Z649⟩,⟨Z1572,(R (R Z4806 u76 76) u91 91),(R Z7530 u28 28),Z1572⟩,⟨(R u62 Z2362 62),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3328,(R (R Z5574 u56 56) u120 120),Z3328,Z3328⟩⟩,⟨⟨(R Z805 u76 76),(R Z4308 u90 90),(R (R Z6863 u4 4) u68 68),(R Z805 u76 76)⟩,⟨(R Z1762 u100 100),(R Z4893 u76 76),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2567,Z5273,Z2567,Z2567⟩,⟨Z3563,(R Z5692 u100 100),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z295,Z3805,(R (R Z5857 u56 56) u120 120),Z295⟩,⟨Z1079,Z4588,Z7059,Z1079⟩,⟨(R u71 Z2018 71),(R (R (R Z4999 u56 56) u100 100) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2764,(R Z5390 u90 90),Z2764,Z2764⟩⟩,⟨⟨Z473,(R Z4019 u76 76),(R (R Z6731 u4 4) u68 68),Z473⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z4742 u76 76) u107 107),(R Z7322 u28 28),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2247,(R (R Z5081 u84 84) u90 90),Z2247,Z2247⟩,⟨(R u57 Z3033 57),(R Z5486 u91 91),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z680,(R (R (R Z4179 u56 56) u84 84) u120 120),(R (R Z6802 u4 4) u68 68),Z680⟩,⟨Z1614,(R Z4834 u76 76),(R Z7646 u28 28),Z1614⟩,⟨Z2426,(R (R Z5196 u90 90) u100 100),Z2426,Z2426⟩,⟨Z3390,(R Z5597 u100 100),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z849 65),(R Z4344 u91 91),(R (R Z6880 u4 4) u68 68),(R u65 Z849 65)⟩,⟨Z1819,(R Z4915 u84 84),Z1819,Z1819⟩,⟨(R (R Z2611 u118 118) u122 122),Z5302,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3608,Z5726,Z3608,Z3608⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3615,Z5739,(R u1 Z16 1)⟩,⟨Z859,(R (R (R Z4358 u56 56) u91 91) u120 120),(R Z6891 u28 28),Z859⟩,⟨Z1826,(R Z4921 u90 90),Z1826,Z1826⟩,⟨Z2623,(R (R Z5313 u90 90) u91 91),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z304 7),Z3825,(R (R Z5869 u56 56) u120 120),(R u7 Z304 7)⟩,⟨Z1089,(R Z4598 u107 107),Z7069,Z1089⟩,⟨Z2030,Z5006,Z2030,Z2030⟩,⟨(R Z2771 u125 125),(R Z5401 u90 90),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4026 u76 76),(R (R Z6737 u4 4) u68 68),(R (R Z490 u76 76) u90 90)⟩,⟨Z1361,(R Z4749 u76 76),Z7332,Z1361⟩,⟨Z2252,(R (R Z5089 u84 84) u91 91),Z2252,Z2252⟩,⟨(R (R Z3069 u91 91) u107 107),(R Z5493 u91 91),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨Z689,(R Z4192 u90 90),(R (R (R Z6808 u4 4) u28 28) u68 68),Z689⟩,⟨(R u94 Z1633 94),(R (R (R Z4840 u76 76) u100 100) u107 107),(R Z7695 u28 28),(R u94 Z1633 94)⟩,⟨Z2435,(R (R (R Z5205 u56 56) u90 90) u120 120),Z2435,Z2435⟩,⟨Z3425,(R Z5617 u107 107),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3663,Z5769,(R u65 Z34 65)⟩,⟨(R Z915 u90 90),Z4416,Z6926,(R Z915 u90 90)⟩,⟨Z1902,(R (R Z4940 u90 90) u100 100),Z1902,Z1902⟩,⟨Z2647,(R Z5333 u90 90),Z2647,Z2647⟩⟩,⟨⟨(R u71 Z331 71),Z3868,Z6103,(R u71 Z331 71)⟩,⟨(R u7 Z1132 7),(R (R Z4640 u56 56) u120 120),(R Z7132 u28 28),(R u7 Z1132 7)⟩,⟨(R u57 Z2089 57),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2864,(R Z5425 u91 91),Z2864,Z2864⟩⟩,⟨⟨Z547,(R Z4062 u91 91),(R (R Z6753 u4 4) u68 68),Z547⟩,⟨(R Z1470 u30 30),(R Z4771 u76 76),Z7377,(R Z1470 u30 30)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R Z5114 u84 84),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z5516,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4244 u56 56) u120 120),(R (R Z6827 u4 4) u68 68),(R u71 Z733 71)⟩,⟨(R u1 Z1675 1),(R Z4861 u76 76),(R Z7759 u28 28),(R u1 Z1675 1)⟩,⟨(R Z2480 u64 64),Z5225,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3454,(R (R Z5651 u56 56) u120 120),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3722,(R Z5796 u107 107),(R u7 (R u1 Z100 1) 7)⟩,⟨Z977,(R Z4486 u100 100),Z6977,Z977⟩,⟨Z1940,(R (R Z4957 u91 91) u107 107),Z1940,Z1940⟩,⟨Z2674,(R (R Z5356 u90 90) u100 100),Z2674,Z2674⟩⟩,⟨⟨(R Z386 u68 68),(R Z3903 u84 84),Z6383,(R Z386 u68 68)⟩,⟨(R u71 Z1174 71),(R (R Z4681 u56 56) u120 120),Z7196,(R u71 Z1174 71)⟩,⟨Z2159,Z5050,Z2159,Z2159⟩,⟨(R u57 Z2942 57),(R (R Z5449 u91 91) u100 100),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z623,Z4095,(R (R Z6771 u4 4) u68 68),Z623⟩,⟨(R u126 (R u94 Z1546 94) 126),(R (R Z4794 u76 76) u90 90),(R Z7502 u28 28),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2339,(R Z5146 u84 84),Z2339,Z2339⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z5548 u56 56) u120 120),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z775,(R (R Z4280 u90 90) u107 107),(R (R (R Z6847 u4 4) u28 28) u68 68),Z775⟩,⟨Z1734,(R (R (R Z4880 u56 56) u76 76) u120 120),Z1734,Z1734⟩,⟨(R u121 Z2541 121),(R Z5257 u100 100),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3517,(R (R Z5678 u100 100) u107 107),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z264,Z3763,(R (R Z5835 u56 56) u120 120),Z264⟩,⟨Z1056,Z4559,Z7038,Z1056⟩,⟨(R u7 Z1987 7),Z4986,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2725,(R Z5377 u90 90),Z2725,Z2725⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z3992 u76 76) u91 91),(R (R Z6718 u4 4) u68 68),(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),(R (R Z4724 u56 56) u120 120),Z7287,(R u57 Z1242 57)⟩,⟨Z2204,(R (R (R Z5070 u56 56) u84 84) u120 120),Z2204,Z2204⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R (R Z5470 u56 56) u91 91) u120 120),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z654,(R (R Z4142 u84 84) u100 100),(R (R Z6790 u4 4) u68 68),Z654⟩,⟨Z1588,(R (R Z4812 u76 76) u91 91),(R Z7590 u28 28),Z1588⟩,⟨Z2401,(R (R (R Z5175 u56 56) u84 84) u120 120),Z2401,Z2401⟩,⟨Z3372,Z5583,Z3372,Z3372⟩⟩,⟨⟨(R Z810 u76 76),(R Z4318 u91 91),(R (R Z6868 u4 4) u68 68),(R Z810 u76 76)⟩,⟨Z1771,(R Z4904 u84 84),Z1771,Z1771⟩,⟨Z2581,(R Z5283 u107 107),Z2581,Z2581⟩,⟨Z3570,(R (R (R Z5702 u56 56) u100 100) u120 120),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,(R (R Z5750 u56 56) u120 120),(R u65 Z21 65)⟩,⟨Z877,(R Z4364 u91 91),Z6897,Z877⟩,⟨Z1835,Z4926,Z1835,Z1835⟩,⟨Z2633,(R (R Z5317 u90 90) u91 91),Z2633,Z2633⟩⟩,⟨⟨(R u71 Z318 71),Z3837,(R (R Z5969 u4 4) u68 68),(R u71 Z318 71)⟩,⟨(R Z1101 u30 30),(R Z4608 u107 107),Z7075,(R Z1101 u30 30)⟩,⟨Z2048,Z5011,Z2048,Z2048⟩,⟨(R u62 Z2789 62),(R Z5407 u90 90),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z497,(R (R (R Z4038 u56 56) u76 76) u120 120),(R (R Z6741 u4 4) u68 68),Z497⟩,⟨(R Z1365 u28 28),(R (R Z4755 u76 76) u84 84),Z7337,(R Z1365 u28 28)⟩,⟨Z2256,(R (R Z5097 u84 84) u91 91),Z2256,Z2256⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R (R Z5500 u56 56) u91 91) u120 120),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z700 u110 110),Z4215,(R (R Z6812 u4 4) u68 68),(R Z700 u110 110)⟩,⟨Z1638,(R (R Z4845 u76 76) u100 100),(R Z7736 u28 28),Z1638⟩,⟨(R Z2448 u107 107),(R Z5209 u91 91),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3433,(R (R Z5629 u56 56) u120 120),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3675,Z5777,(R u1 Z42 1)⟩,⟨Z926,Z4431,(R Z6936 u28 28),Z926⟩,⟨Z1914,(R Z4944 u90 90),Z1914,Z1914⟩,⟨Z2656,(R Z5338 u90 90),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z336 7),Z3876,Z6179,(R u7 Z336 7)⟩,⟨(R u7 Z1141 7),Z4650,Z7154,(R u7 Z1141 7)⟩,⟨(R u57 Z2100 57),Z5031,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2869,(R (R Z5431 u91 91) u100 100),Z2869,Z2869⟩⟩,⟨⟨(R (R Z567 u4 4) u28 28),Z4071,(R (R Z6757 u4 4) u68 68),(R (R Z567 u4 4) u28 28)⟩,⟨(R u94 Z1476 94),(R Z4777 u76 76),Z7419,(R u94 Z1476 94)⟩,⟨Z2297,(R Z5126 u84 84),Z2297,Z2297⟩,⟨(R u62 Z3189 62),(R (R Z5523 u100 100) u107 107),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4255 u90 90) u91 91),(R (R Z6832 u4 4) u68 68),(R u71 Z742 71)⟩,⟨(R u65 Z1695 65),(R (R (R Z4865 u56 56) u76 76) u120 120),(R Z7768 u28 28),(R u65 Z1695 65)⟩,⟨Z2498,Z5234,Z2498,Z2498⟩,⟨Z3470,(R Z5656 u100 100),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3737,(R (R (R Z5804 u56 56) u107 107) u120 120),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z995 u4 4) u28 28),(R (R (R Z4504 u56 56) u100 100) u120 120),Z6988,(R (R Z995 u4 4) u28 28)⟩,⟨Z1954,(R Z4961 u91 91),Z1954,Z1954⟩,⟨Z2681,(R (R Z5361 u90 90) u100 100),Z2681,Z2681⟩⟩,⟨⟨(R u1 Z396 1),(R Z3939 u107 107),(R Z6543 u28 28),(R u1 Z396 1)⟩,⟨Z1196,(R (R Z4698 u56 56) u120 120),(R Z7249 u28 28),Z1196⟩,⟨Z2164,Z5056,Z2164,Z2164⟩,⟨(R u57 Z2946 57),(R (R Z5453 u91 91) u100 100),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z631,Z4100,(R (R Z6775 u4 4) u68 68),Z631⟩,⟨Z1557,(R (R Z4798 u76 76) u90 90),Z7515,Z1557⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5151 u84 84),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨(R Z3263 u125 125),Z5560,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z782,(R Z4288 u90 90),(R (R Z6852 u4 4) u68 68),Z782⟩,⟨Z1755,(R Z4884 u76 76),Z1755,Z1755⟩,⟨(R u121 Z2548 121),Z5262,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3524,(R Z5685 u100 100),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z269,Z3778,Z5842,Z269⟩,⟨Z1070,Z4570,Z7044,Z1070⟩,⟨(R u7 Z1996 7),(R Z4991 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2740,(R Z5381 u90 90),Z2740,Z2740⟩⟩,⟨⟨Z446,(R Z4006 u76 76),(R (R Z6722 u4 4) u68 68),Z446⟩,⟨(R u121 Z1279 121),(R (R Z4733 u76 76) u84 84),Z7298,(R u121 Z1279 121)⟩,⟨Z2212,(R (R Z5074 u84 84) u90 90),Z2212,Z2212⟩,⟨(R u57 Z3020 57),(R (R Z5474 u91 91) u107 107),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z663,(R Z4159 u84 84),(R (R Z6795 u4 4) u68 68),Z663⟩,⟨(R Z1600 u91 91),(R Z4820 u76 76),(R Z7596 u28 28),(R Z1600 u91 91)⟩,⟨Z2406,(R Z5182 u84 84),Z2406,Z2406⟩,⟨Z3378,(R Z5587 u100 100),Z3378,Z3378⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4334 u91 91) u107 107),(R (R Z6872 u4 4) u68 68),(R u1 Z823 1)⟩,⟨Z1788,(R Z4908 u84 84),Z1788,Z1788⟩,⟨Z2586,Z5292,Z2586,Z2586⟩,⟨Z3579,Z5709,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3645,(R Z5756 u107 107),(R u65 Z26 65)⟩,⟨Z884,(R Z4386 u107 107),Z6909,Z884⟩,⟨Z1871,Z4930,Z1871,Z1871⟩,⟨Z2638,(R (R Z5321 u90 90) u91 91),Z2638,Z2638⟩⟩,⟨⟨(R u71 Z322 71),Z3858,(R (R Z6003 u4 4) u68 68),(R u71 Z322 71)⟩,⟨(R u94 Z1107 94),(R Z4618 u107 107),(R Z7085 u28 28),(R u94 Z1107 94)⟩,⟨(R (R Z2077 u100 100) u120 120),Z5017,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z2825,(R (R (R Z5415 u56 56) u90 90) u120 120),Z2825,Z2825⟩⟩,⟨⟨Z512,(R Z4047 u76 76),(R (R Z6745 u4 4) u68 68),Z512⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R Z4761 u76 76) u84 84),(R Z7343 u28 28),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2260,(R Z5102 u84 84),Z2260,Z2260⟩,⟨Z3107,(R (R (R Z5506 u56 56) u91 91) u120 120),Z3107,Z3107⟩⟩,⟨⟨(R u7 Z713 7),(R Z4220 u107 107),(R (R Z6816 u4 4) u68 68),(R u7 Z713 7)⟩,⟨(R u94 Z1646 94),(R Z4849 u76 76),(R Z7740 u28 28),(R u94 Z1646 94)⟩,⟨(R Z2453 u107 107),(R (R Z5213 u91 91) u107 107),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3441,(R (R Z5635 u56 56) u120 120),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3707,Z5784,(R u65 Z66 65)⟩,⟨Z943,Z4443,Z6942,Z943⟩,⟨Z1922,(R Z4948 u90 90),Z1922,Z1922⟩,⟨Z2662,(R Z5344 u90 90),Z2662,Z2662⟩⟩,⟨⟨(R u7 Z343 7),Z3880,Z6245,(R u7 Z343 7)⟩,⟨(R u71 Z1158 71),Z4660,Z7170,(R u71 Z1158 71)⟩,⟨(R u121 Z2119 121),Z5036,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2875 u120 120),(R Z5436 u91 91),(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R (R Z572 u4 4) u28 28),Z4083,(R (R Z6761 u4 4) u68 68),(R (R Z572 u4 4) u28 28)⟩,⟨Z1487,(R Z4783 u76 76),(R Z7444 u28 28),Z1487⟩,⟨Z2316,(R (R Z5131 u84 84) u100 100),Z2316,Z2316⟩,⟨Z3231,(R (R (R Z5529 u56 56) u100 100) u120 120),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z749 71),(R Z4260 u90 90),(R (R (R Z6839 u4 4) u28 28) u68 68),(R u71 Z749 71)⟩,⟨(R u65 Z1703 65),(R (R Z4869 u76 76) u107 107),Z7823,(R u65 Z1703 65)⟩,⟨(R (R Z2504 u110 110) u128 128),Z5246,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3491,(R Z5667 u100 100),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3753,(R (R (R Z5815 u56 56) u107 107) u120 120),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1028,Z4524,(R Z6996 u28 28),Z1028⟩,⟨(R Z1972 u110 110),(R Z4967 u100 100),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z5366 u90 90),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨(R u1 Z405 1),(R Z3976 u76 76),Z6675,(R u1 Z405 1)⟩,⟨(R Z1229 u84 84),Z4704,(R Z7254 u28 28),(R Z1229 u84 84)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z5060 u84 84),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u121 Z2956 121),(R Z5458 u91 91),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z644,(R (R Z4112 u56 56) u120 120),(R (R Z6782 u4 4) u68 68),Z644⟩,⟨Z1565,(R (R Z4803 u76 76) u91 91),(R Z7524 u28 28),Z1565⟩,⟨(R u62 Z2356 62),(R Z5156 u84 84),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3323,(R (R Z5569 u56 56) u120 120),Z3323,Z3323⟩⟩,⟨⟨Z799,(R (R (R Z4301 u56 56) u90 90) u120 120),(R (R Z6859 u4 4) u68 68),Z799⟩,⟨(R Z1759 u100 100),(R Z4888 u76 76),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2561,Z5269,Z2561,Z2561⟩,⟨Z3545,(R Z5689 u100 100),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z291,Z3789,(R (R Z5851 u56 56) u120 120),Z291⟩,⟨Z1075,(R (R Z4579 u56 56) u120 120),Z7055,Z1075⟩,⟨(R u71 Z2012 71),(R Z4995 u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2757,(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),Z2757,Z2757⟩⟩,⟨⟨Z459,(R (R Z4014 u76 76) u107 107),(R (R Z6726 u4 4) u68 68),Z459⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z4739 u76 76) u100 100),(R Z7310 u28 28),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2244,(R (R Z5078 u84 84) u90 90),Z2244,Z2244⟩,⟨(R u57 Z3030 57),(R (R Z5479 u91 91) u107 107),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z677 u30 30),(R Z4170 u84 84),(R (R Z6799 u4 4) u68 68),(R Z677 u30 30)⟩,⟨(R Z1604 u91 91),(R (R Z4826 u76 76) u100 100),Z7637,(R Z1604 u91 91)⟩,⟨Z2415,(R (R (R Z5191 u56 56) u84 84) u120 120),Z2415,Z2415⟩,⟨Z3385,(R Z5594 u100 100),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z843 65),(R Z4340 u91 91),(R (R Z6876 u4 4) u68 68),(R u65 Z843 65)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z4912 u84 84) u107 107),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R (R Z2607 u118 118) u122 122),Z5299,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3594,Z5715,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3653,Z5762,(R u65 Z30 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4399,Z6920,(R (R Z911 u84 84) u90 90)⟩,⟨Z1897,Z4936,Z1897,Z1897⟩,⟨Z2643,(R (R Z5328 u90 90) u100 100),Z2643,Z2643⟩⟩,⟨⟨(R u71 Z327 71),Z3862,Z6043,(R u71 Z327 71)⟩,⟨Z1114,Z4624,(R Z7108 u28 28),Z1114⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z5021 u107 107),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R Z2850 u56 56),(R Z5421 u91 91),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4056,(R (R Z6749 u4 4) u68 68),(R (R Z540 u76 76) u91 91)⟩,⟨Z1447,(R (R Z4766 u76 76) u84 84),(R Z7357 u28 28),Z1447⟩,⟨Z2280,(R Z5109 u84 84),Z2280,Z2280⟩,⟨(R (R Z3120 u122 122) u128 128),Z5510,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z720 7),Z4236,(R (R Z6820 u4 4) u68 68),(R u7 Z720 7)⟩,⟨(R u1 Z1663 1),(R (R (R Z4856 u56 56) u76 76) u120 120),(R Z7751 u28 28),(R u1 Z1663 1)⟩,⟨Z2472,(R Z5217 u91 91),Z2472,Z2472⟩,⟨Z3447,(R (R Z5644 u56 56) u120 120),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3713,(R Z5789 u107 107),(R u65 Z70 65)⟩,⟨(R (R Z968 u84 84) u91 91),Z4467,Z6959,(R (R Z968 u84 84) u91 91)⟩,⟨Z1928,(R Z4952 u91 91),Z1928,Z1928⟩,⟨Z2666,(R (R Z5352 u90 90) u100 100),Z2666,Z2666⟩⟩,⟨⟨(R u71 Z364 71),Z3884,Z6351,(R u71 Z364 71)⟩,⟨(R u71 Z1167 71),Z4670,Z7179,(R u71 Z1167 71)⟩,⟨Z2136,Z5041,Z2136,Z2136⟩,⟨(R u57 Z2938 57),(R Z5441 u91 91),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z605,(R Z4088 u107 107),(R (R Z6766 u4 4) u68 68),Z605⟩,⟨(R u126 (R u94 Z1535 94) 126),(R (R Z4789 u76 76) u90 90),Z7473,(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2321,(R Z5138 u84 84),Z2321,Z2321⟩,⟨Z3254,Z5541,Z3254,Z3254⟩⟩,⟨⟨Z770,(R Z4275 u90 90),(R (R (R Z6843 u4 4) u28 28) u68 68),Z770⟩,⟨Z1723,(R (R Z4874 u76 76) u107 107),Z1723,Z1723⟩,⟨(R u57 Z2512 57),(R Z5250 u100 100),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3505,(R (R Z5673 u100 100) u107 107),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3758,(R (R Z5825 u56 56) u120 120),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1044,(R (R Z4542 u56 56) u120 120),Z7016,Z1044⟩,⟨Z1977,(R Z4979 u100 100),Z1977,Z1977⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R Z5373 u90 90) u107 107),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z3986 u76 76) u90 90),(R (R Z6714 u4 4) u68 68),(R u65 Z422 65)⟩,⟨(R (R Z1233 u84 84) u120 120),Z4716,Z7262,(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z5066 u84 84),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u121 Z2963 121),(R (R Z5464 u91 91) u107 107),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z650,Z4119,(R (R Z6786 u4 4) u68 68),Z650⟩,⟨Z1574,(R (R Z4807 u76 76) u91 91),Z7548,Z1574⟩,⟨(R u62 Z2364 62),(R (R Z5163 u84 84) u107 107),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3333,Z5576,Z3333,Z3333⟩⟩,⟨⟨(R Z806 u76 76),(R Z4310 u90 90),(R (R Z6864 u4 4) u68 68),(R Z806 u76 76)⟩,⟨(R Z1764 u100 100),(R (R (R Z4895 u56 56) u76 76) u120 120),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2570,(R (R Z5274 u56 56) u120 120),Z2570,Z2570⟩,⟨Z3564,(R Z5694 u100 100),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z296,Z3806,(R (R Z5860 u56 56) u120 120),Z296⟩,⟨Z1082,(R Z4590 u107 107),Z7061,Z1082⟩,⟨(R u71 Z2019 71),(R Z5000 u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2766 u118 118) u125 125),(R (R (R Z5394 u56 56) u90 90) u120 120),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z484,(R Z4020 u76 76),(R (R Z6732 u4 4) u68 68),Z484⟩,⟨Z1353,(R Z4745 u76 76),Z7324,Z1353⟩,⟨Z2248,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z2248,Z2248⟩,⟨(R u57 Z3034 57),(R Z5488 u91 91),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u94 Z681 94),(R (R (R Z4180 u56 56) u84 84) u120 120),(R (R Z6803 u4 4) u68 68),(R u94 Z681 94)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z4835 u56 56) u76 76) u120 120),(R Z7651 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2427,(R Z5197 u90 90),Z2427,Z2427⟩,⟨Z3413,Z5598,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z851 65),(R Z4347 u91 91),(R (R Z6881 u4 4) u68 68),(R u65 Z851 65)⟩,⟨Z1820,(R Z4916 u84 84),Z1820,Z1820⟩,⟨(R (R Z2612 u118 118) u122 122),(R (R Z5304 u56 56) u120 120),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3610,(R (R Z5729 u56 56) u120 120),Z3610,Z3610⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36141 ok36141)
